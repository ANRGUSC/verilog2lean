import Verilog2Lean.Sweep
import Verilog2Lean.Queue
import Verilog2Lean.Play
import Verilog2Lean.Validate
open Verilog2Lean.Circuit
namespace Generated
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def gates0 : List Binding := [
  ⟨32, 5, (.bin .add (.zext (.input 4 : Expr 4) : Expr 32) (.lit (1#32) : Expr 32))⟩,
  ⟨1, 6, (.cmp .eq (.input 4 : Expr 4) (.lit (5#4) : Expr 4))⟩,
  ⟨1, 7, (.inv (.input 3 : Expr 1))⟩,
  ⟨1, 8, (.inv (.cmp .eq (.input 4 : Expr 4) (.lit (9#4) : Expr 4)))⟩,
  ⟨1, 9, (.mux (.input 6 : Expr 1) (.lit (1#1) : Expr 1) (.lit (0#1) : Expr 1))⟩]
def bank_gates : List Binding := [gates0].flatten
def next0 : List Binding := [
  ⟨4, 4, (.mux (.input 2 : Expr 1) (.lit (0#4) : Expr 4) (.mux (.input 3 : Expr 1) (.slice 0 (.input 5 : Expr 32) : Expr 4) (.input 4 : Expr 4)))⟩]
def bank_next : List Binding := [next0].flatten
def outputs0 : List Binding := [
  ⟨4, 10, (.input 4 : Expr 4)⟩,
  ⟨1, 11, (.bin .or (.inv (.lit (1#1) : Expr 1)) (.input 8 : Expr 1))⟩,
  ⟨1, 12, (.bin .or (.inv (.input 9 : Expr 1)) (.input 7 : Expr 1))⟩]
def bank_outputs : List Binding := [outputs0].flatten
def design : Netlist := ⟨bank_gates, bank_next, bank_outputs⟩
#guard design.valid [(1, 1), (1, 2), (1, 3)]
theorem compiled_trace (s : Env) (u : Nat → Env) (t : Nat) :
    design.compiledObserve (design.compiledStateAt s u t) (u t) =
    design.observe (design.stateAt s u t) (u t) := design.trace_correct s u t
#print axioms compiled_trace
end Generated

set_option Elab.async false
namespace Generated
section
set_option maxRecDepth 1000000
open Verilog2Lean.Induct Verilog2Lean.Refute
def behaviour_part_0 : List (Expr 1) := [(.input 11 : Expr 1),
    (.cmp .ule (.input 4 : Expr 4) (.lit (5#4) : Expr 4))]
def behaviour : Claim where
  always := [(.input 12 : Expr 1)]
  start := [(.input 2 : Expr 1)]
  hold := 1
  first := 1
  invariant := behaviour_part_0
theorem behaviour_shape : shaped design 5 10 = true := by decide +kernel
def behaviour_base_0_proof : Proof := ⟨[⟨[(1, 2), (1, 3), (4, 4)], [5], [], [4]⟩,
    ⟨[], [8], [11], []⟩], [0],
  ⟨7, 8, 7,
   [0x9b9a968e8d21],
   [0x6202960a682920a382],
   [0x24844e27506003cbe8080038fc66f30600049e4080158fc41003d08982]⟩⟩
def behaviour_step_0_proof : Proof := ⟨[⟨[(1, 2), (1, 3), (4, 4)], [5, 6, 7, 9], [12], [4]⟩,
    ⟨[], [8], [11], []⟩], [0, 2],
  ⟨8, 8, 8,
   [0xabaaa9a5a4a3a0989796949392908f8e8c8a312f2e2c2b29262524232221],
   [0x14f0252025002540244024b027302480264026a026602430279026c027b026f026902590257027d025659035d5e03456103586903724b0374024d02],
   [0x8b4fb052af03008d48a950ae0300824bab54ad03005564a844ac03005366a64bab03005166a64bab03009873aa02002348a902006e5a715d9b46944a825f634e8c544f619a50594457538966a664a80e003f43a56aa703000f79a402003943a56ca30300376ca30200087ba20200077ba20200037d9d6fa103003569a0020099599f02009c579e0200234889729852814a7f0500286f0470000300784d9602006b4d96020062622602004d4d9602001f74970200187613020017761302]⟩⟩
def behaviour_links_0_proof : Proof := ⟨[⟨[(1, 2), (1, 3), (4, 4)], [5, 6, 7, 9], [12], [4]⟩,
    ⟨[], [], [], []⟩], [0, 1, 2],
  ⟨9, 8, 9,
   [0xcdcccbcac9c8c7c6c4c2c0bfbdbcbab7b6b5b4b3b2b1b0aeadacaaa8a2a1a09c9b9a9897969594939291908f8e8c8a312f2e2c2b29262524232221],
   [0x153809520236809380255808ca024d0095a02230094202270093e0224808a00233008dc0228124066e2400d5e02588094a0229809460225808aa0234808e20238928065701164045d011ac045f012cc04430118404b50111004b7012dce0035ba2c06b7459b808b74480d6e89360116e4301add6603512813e045ba988c045baace2042b960065d2f00c8a61019ac84033a12c06760124c044d011e8e2033e008e602],
   [0x415e095505d620a538755218568494a26362a93a3a500c9462f3230136424f8dc8ed724a48b6d43a408951c379fcf4fe59c58e6fc26bfc871522448bb190e00020aa0bab424a70e2a430a0199b55a9d1da786a6560a687caf04919f4b105139e24877a944c527428c5a6f3f9e9fc545a9a13e44892ce2c737e135fe438a87001062cc68040057112246b8c00c01052fc5c04008190e2a0200324c314010000ab58980800045ac4c0400821122402000096f110100002b78880800b725954d09f384411c5346169170f44c35224c4a9212e452280d32005a8190c6321c2d670a49c0024005b128a8694f11406b5032ce148e29a30b48b87a261a9126254909722a6400863190e16938004400bd33294925c374388a035a818870b59c2810005e120b6675211406b50310e16b38501c0108538748e6036430080061118be655511406b50310e16b38501c006842991046b43801006e4c114daa937a8ce29d4b11ce6fc058008899001117a86319994a43519b8369c1e9246a9f84a687c4684284287183a8c52a90b29c2aa506ab41eaa072c410ae03935fe737e0600033258ac040022264004461a18c6645590d526c0f81c00ad3607ccac3238f9363d24af08a444c8013a1b33a910c63379fc869d3d3f94e1554858200070935fe02003449aff0100190624a808009839bf00400471da02020021cf082010009a737e135fe0300218f08201000f67c7e80800743f1bc0400399f8de02,
    0xbaae66a99b29e6e04000708d2f36cd406000c9ba509c9a00c00ad32cc804001e926569a9880c001057c955b300180182448911a5e03000f88d2f0100022718ea865c03003e89d2d01000604b9027e5803003c8a12a24cac06001b9265602000415417568454e1d548654230362a9383c4f8e4c8c04d9088ef627bb55f2538c74dd2825c80871522448a7220a00176448919a5203002948715374a00600939224c515d19d48448910e2a06003b49cf429c8806000ba9c3aa90c1b1549d1d2ac20646026c84ad0891deca11813dea9f1b94574675210e2aaf9291224718e92e401400025671658c900600051cdf8a59180c002626bfd472101801d6558f92e4003000b4972001001c6527515e36558f81000b422448d31e018013c438a9c63a03]⟩⟩
theorem behaviour_base_0 : behaviour.base design 1 behaviour_base_0_proof behaviour_part_0 = true := by decide +kernel
theorem behaviour_base : behaviour.Begun design 1 behaviour.invariant := Claim.begun behaviour_shape behaviour_base_0
theorem behaviour_step_0 : behaviour.step design 1 behaviour_step_0_proof behaviour_part_0 = true := by decide +kernel
theorem behaviour_step : behaviour.Kept design 1 behaviour.invariant := Claim.kept behaviour_shape behaviour_step_0
/-- assert:$assert$/home/claude/wt/v3/tmpyqpfi038/dut.sv:4$8 -/
theorem behaviour_0 (s : Env) (u : Nat → Env) (h : behaviour.Assumed design s u) (t : Nat) (late : behaviour.first ≤ t) :
    ((.input 11 : Expr 1) : Expr 1).eval (trace design s u t) = 1 :=
  Claim.fact 0 rfl behaviour_base behaviour_step s u h t late
/-- n <= 5 -/
theorem behaviour_1 (s : Env) (u : Nat → Env) (h : behaviour.Assumed design s u) (t : Nat) (late : behaviour.first ≤ t) :
    ((.cmp .ule (.input 4 : Expr 4) (.lit (5#4) : Expr 4)) : Expr 1).eval (trace design s u t) = 1 :=
  Claim.fact 1 rfl behaviour_base behaviour_step s u h t late
def behaviour_links_0 : List Fact :=
  [(.over (.bin .or (.inv (.input 4 : Expr 1)) (.cmp .eq (.input 9 : Expr 4) (.lit (0#4) : Expr 4)))),
    (.over (.bin .or (.input 6 : Expr 1) (.bin .or (.input 4 : Expr 1) (.cmp .eq (.input 9 : Expr 4) (.input 8 : Expr 4))))),
    (.over (.bin .or (.inv (.input 6 : Expr 1)) (.bin .or (.input 4 : Expr 1) (.cmp .eq (.input 9 : Expr 4) (.bin .add (.input 8 : Expr 4) (.lit (1#4) : Expr 4))))))]
theorem behaviour_links_0_given : behaviour.gives design behaviour_links_0_proof behaviour_links_0 = true := by decide +kernel
/-- rst -> n' = 0 -/
theorem behaviour_fact_0 (s : Env) (u : Nat → Env) (h : behaviour.Assumed design s u) (t : Nat) (late : behaviour.first ≤ t) :
    ((.over (.bin .or (.inv (.input 4 : Expr 1)) (.cmp .eq (.input 9 : Expr 4) (.lit (0#4) : Expr 4)))) : Fact).Holds 2 (from_ design s u t) :=
  Claim.link 0 rfl behaviour_shape behaviour_base behaviour_step behaviour_links_0_given s u h t late
/-- rst = 0 and go = 0 -> n' = n -/
theorem behaviour_fact_1 (s : Env) (u : Nat → Env) (h : behaviour.Assumed design s u) (t : Nat) (late : behaviour.first ≤ t) :
    ((.over (.bin .or (.input 6 : Expr 1) (.bin .or (.input 4 : Expr 1) (.cmp .eq (.input 9 : Expr 4) (.input 8 : Expr 4))))) : Fact).Holds 2 (from_ design s u t) :=
  Claim.link 1 rfl behaviour_shape behaviour_base behaviour_step behaviour_links_0_given s u h t late
/-- rst = 0 and go -> n' = n + 1 -/
theorem behaviour_fact_2 (s : Env) (u : Nat → Env) (h : behaviour.Assumed design s u) (t : Nat) (late : behaviour.first ≤ t) :
    ((.over (.bin .or (.inv (.input 6 : Expr 1)) (.bin .or (.input 4 : Expr 1) (.cmp .eq (.input 9 : Expr 4) (.bin .add (.input 8 : Expr 4) (.lit (1#4) : Expr 4)))))) : Fact).Holds 2 (from_ design s u t) :=
  Claim.link 2 rfl behaviour_shape behaviour_base behaviour_step behaviour_links_0_given s u h t late
#print axioms behaviour_shape
#print axioms behaviour_base_0
#print axioms behaviour_base
#print axioms behaviour_step_0
#print axioms behaviour_step
#print axioms behaviour_0
#print axioms behaviour_1
#print axioms behaviour_links_0_given
#print axioms behaviour_fact_0
#print axioms behaviour_fact_1
#print axioms behaviour_fact_2

end
section
set_option maxRecDepth 1000000
open Verilog2Lean.Induct Verilog2Lean.Refute
/-- reset sets n = 0 -/
def reset_when : List (Expr 1) := [(.input 2 : Expr 1)]
def reset_values : List (Expr 1) := [(.cmp .eq (.input 4 : Expr 4) (.lit (0#4) : Expr 4))]
def reset_proof : Proof := ⟨[⟨[(1, 2), (1, 3), (4, 4)], [5], [], [4]⟩,
    ⟨[], [], [], []⟩], [0],
  ⟨7, 8, 7,
   [0x9694928e8d8c8b21],
   [0x3101470534149053c14b052a783],
   [0x1e842a26506004cdc71f203006210a040034fc327103004a10a0402fcbc00800c84281000744002]⟩⟩
theorem reset_shape : shaped design 5 10 = true := by decide +kernel
theorem reset_given : check design reset_proof (reset_when.map (.at 0)) (reset_values.map (.at 1)) = true := by decide +kernel
theorem reset_after (s : Env) (u : Nat → Env) (t : Nat) (h : ∀ e ∈ reset_when, e.eval (trace design s u t) = 1) :
    ∀ e ∈ reset_values, e.eval (trace design s u (t+1)) = 1 := after reset_shape reset_given s u t h
#print axioms reset_shape
#print axioms reset_given
#print axioms reset_after

end
end Generated
