import Nonblocking

/-!
A small total reader for the language in README.md. The only front end is
Lean. Unsupported input fails by returning none. Name resolution and all
width checks happen before an assignment can be constructed.
-/
namespace Verilog2Lean.NBA.Reader

abbrev Token := List Char
abbrev Tokens := List Token

namespace Keyword
@[match_pattern] def moduleK : Token := ['m', 'o', 'd', 'u', 'l', 'e']
@[match_pattern] def endmoduleK : Token := ['e', 'n', 'd', 'm', 'o', 'd', 'u', 'l', 'e']
@[match_pattern] def bitK : Token := ['b', 'i', 't']
@[match_pattern] def inputK : Token := ['i', 'n', 'p', 'u', 't']
@[match_pattern] def outputK : Token := ['o', 'u', 't', 'p', 'u', 't']
@[match_pattern] def clkK : Token := ['c', 'l', 'k']
@[match_pattern] def alwaysK : Token := ['a', 'l', 'w', 'a', 'y', 's', '_', 'f', 'f']
@[match_pattern] def riseK : Token := ['p', 'o', 's', 'e', 'd', 'g', 'e']
@[match_pattern] def beginK : Token := ['b', 'e', 'g', 'i', 'n']
@[match_pattern] def endK : Token := ['e', 'n', 'd']
@[match_pattern] def ifK : Token := ['i', 'f']
@[match_pattern] def elseK : Token := ['e', 'l', 's', 'e']
@[match_pattern] def assignK : Token := ['<', '=']
@[match_pattern] def equalK : Token := ['=', '=']
@[match_pattern] def lessK : Token := ['<']
@[match_pattern] def openK : Token := ['(']
@[match_pattern] def closeK : Token := [')']
@[match_pattern] def lbrK : Token := ['[']
@[match_pattern] def rbrK : Token := [']']
@[match_pattern] def colonK : Token := [':']
@[match_pattern] def semiK : Token := [';']
@[match_pattern] def commaK : Token := [',']
@[match_pattern] def mulK : Token := ['*']
@[match_pattern] def addK : Token := ['+']
@[match_pattern] def subK : Token := ['-']
@[match_pattern] def invK : Token := ['~']
@[match_pattern] def bandK : Token := ['&']
@[match_pattern] def borK : Token := ['|']
@[match_pattern] def xorK : Token := ['^']
@[match_pattern] def questionK : Token := ['?']
@[match_pattern] def atK : Token := ['@']
@[match_pattern] def zeroK : Token := ['0']
end Keyword
open Keyword

private def isWord (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''

private def flush (buf : List Char) (acc : Tokens) : Tokens :=
  if buf.isEmpty then acc else buf.reverse :: acc

private def lex (buf : List Char) (acc : Tokens) : List Char → Tokens
  | [] => (flush buf acc).reverse
  | '<' :: '=' :: cs => lex [] (assignK :: flush buf acc) cs
  | '=' :: '=' :: cs => lex [] (equalK :: flush buf acc) cs
  | c :: cs =>
    if isWord c then lex (c :: buf) acc cs
    else if c.isWhitespace then lex [] (flush buf acc) cs
    else lex [] ([c] :: flush buf acc) cs

/-- Every accepted token uses ASCII. Inspect raw bytes to avoid expensive
UTF-8 decoding during kernel reduction. Non-ASCII bytes cannot be part
of any accepted name, literal, delimiter or keyword. -/
private def ascii (s : String) : List Char :=
  s.toByteArray.data.toList.map (fun x => Char.ofNat x.toNat)

def tokenize (s : String) : Tokens := lex [] [] (ascii s)

private def decimal (cs : List Char) : Option Nat := do
  guard (!cs.isEmpty && cs.all Char.isDigit)
  pure (cs.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0)

private def nameOK (x : Token) : Bool :=
  match x with
  | c :: cs => (c == '_' || c.isAlpha) &&
      cs.all (fun d => d.isAlphanum || d == '_') &&
      (c == '_' || match x.reverse with
        | 'l' :: 't' :: 'r' :: '_' :: _ | 'i' :: '_' :: _ | 'o' :: '_' :: _ => true
        | _ => false)
  | _ => false

structure Port where
  name : Token
  key : Wire
  writable : Bool

structure Design where
  name : Token
  ports : List Port
  body : Stmt

def Design.process (d : Design) : Process :=
  ⟨(d.ports.filter Port.writable).map Port.key, d.body, d.ports.length⟩

private def findPort (ps : List Port) (name : Token) : Option Port :=
  ps.find? fun p => p.name == name

private def decl (ts : Tokens) : Option (Bool × Nat × Token × Tokens) := do
  let dir :: bitK :: ts := ts | none
  guard (dir == outputK || dir == inputK)
  let (n, ts) ← match ts with
    | lbrK :: high :: colonK :: zeroK :: rbrK :: ts => do
      let m ← decimal high
      guard (m < 4096)
      pure (m+1,ts)
    | _ => pure (1,ts)
  let name :: ts := ts | none
  guard (nameOK name)
  pure (dir == outputK,n,name,ts)

private def ports (ts : Tokens) (ps : List Port) : Nat → Option (List Port × Tokens)
  | 0 => none
  | n+1 => do
    match ts with
    | commaK :: ts =>
      let (out,w,name,ts) ← decl ts
      guard (findPort ps name).isNone
      ports ts (⟨name,⟨w,ps.length+1⟩,out⟩ :: ps) n
    | closeK :: semiK :: ts =>
      guard (ps.any Port.writable)
      pure (ps.reverse,ts)
    | _ => none

abbrev Value := (n : Nat) × Term n

def expect (v : Value) (n : Nat) : Option (Term n) :=
  if h : v.1 = n then some (h ▸ v.2) else none

private def value (ps : List Port) (s : Token) : Option Value := do
  if let some p := findPort ps s then return ⟨p.key.width,.ref p.key.id⟩
  let cs := s
  let n ← decimal (cs.takeWhile Char.isDigit)
  let '\'' :: 'd' :: d := cs.dropWhile Char.isDigit | none
  let v ← decimal d
  guard (n > 0 && n ≤ 4096)
  guard (v < 2^n)
  return ⟨n,.lit (BitVec.ofNat n v)⟩

private def binary (op : Token) (a b : Value) : Option Value := do
  let y ← expect b a.1
  match op with
  | addK => pure ⟨_,.add a.2 y⟩
  | subK => pure ⟨_,.sub a.2 y⟩
  | mulK => pure ⟨_,.mul a.2 y⟩
  | bandK => pure ⟨_,.band a.2 y⟩
  | borK => pure ⟨_,.bor a.2 y⟩
  | xorK => pure ⟨_,.xor a.2 y⟩
  | equalK => pure ⟨_,.eq a.2 y⟩
  | lessK => pure ⟨_,.lt a.2 y⟩
  | _ => none

private def expr (ps : List Port) (ts : Tokens) : Nat → Option (Value × Tokens)
  | 0 => none
  | n+1 => do
    match ts with
    | openK :: ts =>
      let (a,ts) ← expr ps ts n
      let op :: ts := ts | none
      let (b,ts) ← expr ps ts n
      if op == questionK then
        let colonK :: ts := ts | none
        let (c,ts) ← expr ps ts n
        let closeK :: ts := ts | none
        let g ← expect a 1
        let alt ← expect c b.1
        return (⟨_,.ite g b.2 alt⟩,ts)
      let closeK :: ts := ts | none
      return (← binary op a b,ts)
    | invK :: ts =>
      let (x,ts) ← expr ps ts n
      return (⟨_,.inv x.2⟩,ts)
    | s :: ts => return (← value ps s,ts)
    | [] => none

/-- In sequence mode, consume all statements up to the matching end. -/
private def stmt (ps : List Port) (ts : Tokens) (sequenceMode : Bool) :
    Nat → Option (Stmt × Tokens)
  | 0 => none
  | n+1 => do
    if sequenceMode then
      if let endK :: ts := ts then return (.skip,ts)
      let (s,ts) ← stmt ps ts false n
      let (ss,ts) ← stmt ps ts true n
      return (.seq s ss,ts)
    match ts with
    | beginK :: ts => stmt ps ts true n
    | ifK :: openK :: ts =>
      let (x,ts) ← expr ps ts n
      let test ← expect x 1
      let closeK :: ts := ts | none
      let (yes,ts) ← stmt ps ts false n
      if let elseK :: ts := ts then
        let (no,ts) ← stmt ps ts false n
        return (.branch test yes no,ts)
      return (.branch test yes .skip,ts)
    | name :: assignK :: ts =>
      let dst ← findPort ps name
      guard dst.writable
      let (value,ts) ← expr ps ts n
      let rhs ← expect value dst.key.width
      let semiK :: ts := ts | none
      return (.send dst.key rhs,ts)
    | _ => none

def parse (s : String) : Option Design := do
  let moduleK :: name :: openK :: inputK :: bitK :: clkK :: ts :=
    tokenize s | none
  guard (nameOK name)
  let (ps,ts) ← ports ts [] (ts.length + 1)
  let alwaysK :: atK :: openK :: riseK :: clkK :: closeK :: ts := ts | none
  let (body,[endmoduleK]) ← stmt ps ts false (ts.length + 1) | none
  return ⟨name,ps,body⟩

open Circuit

/-- Concrete acceptance is an additional proof obligation at each call site. -/
def design (s : String) (ok : (parse s).isSome) : Design := (parse s).get ok

def translate (s : String) (ok : (parse s).isSome) : Netlist :=
  (design s ok).process.lower

theorem compile_trace (s : String) (ok : (parse s).isSome)
    (q : Env) (u : Nat → Env) (n : Nat) :
    let p := (design s ok).process
    let code := translate s ok
    code.compiledStateAt q u n = p.stateAt q u n ∧
    code.compiledObserve (code.compiledStateAt q u n) (u n) = p.observe (p.stateAt q u n) :=
  ⟨state_correct _ _ _ _, trace_correct _ _ _ _⟩

end Verilog2Lean.NBA.Reader
