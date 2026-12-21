"""Build a shared Lean proof term. All simplifications require theorem applications."""
import struct,sys
from functools import cache
from pathlib import Path
sys.setrecursionlimit(30000)
ops={}
dag=[]
def term(op,*args):
    idx=ops.setdefault((op,len(args)),len(ops))
    dag.append((idx,*args))
    return len(dag)-1
@cache
def lit(i):return term('lit',i)
Z=term('z');O=term('o')
@cache
def mux(i,l,h):return term('m',lit(i),l,h)
D={Z:(10**9,),O:(10**9,)}
def mk(i,l,h):
    if l==h:return l
    t=mux(i,l,h)
    D[t]=(i,l,h)
    return t
@cache
def neg(x):
    if x==Z:return O,term('nz')
    if x==O:return Z,term('no')
    i,l,h=D[x];u,p=neg(l);v,q=neg(h)
    return mk(i,u,v),term('nm',lit(i),l,h,u,v,p,q)
@cache
def both(x,y):
    if x==Z:return Z,term('zz',y)
    if y==Z:return Z,term('zright',x)
    if x==O:return y,term('ol',y)
    if y==O:return x,term('oright',x)
    if x==y:return x,term('same',x)
    i=min(D[x][0],D[y][0])
    l,h=D[x][1:] if D[x][0]==i else (x,x)
    u,v=D[y][1:] if D[y][0]==i else (y,y)
    b,p=both(l,u);c,q=both(h,v)
    if l==h:t=term('mr',lit(i),l,u,v,b,c,p,q)
    elif u==v:t=term('ml',lit(i),l,h,u,b,c,p,q)
    else:t=term('mm',lit(i),l,h,u,v,b,c,p,q)
    if b==c:t=term('collapse',lit(i),x,y,b,t)
    return mk(i,b,c),t
def exact(x):
    p=term('hit',x)
    return x,x,x,p,p
def unknown(i):
    t=mux(i,Z,O)
    return t,Z,O,term('low',t),term('high',t)
@cache
def inv(g):
    x,l,h,p,q=g
    t=term('n',x)
    u,upr=neg(h);v,vpr=neg(l)
    return t,u,v,term('inv',x,h,u,q,upr),term("inv'",l,x,v,p,vpr)
@cache
def gate(g,f):
    x,l,h,p,q=g;y,b,c,s,t=f
    r=term('a',x,y)
    u,m=both(l,b);v,w=both(h,c)
    lp=term('low',r) if u==Z else term('lo',x,y,l,b,u,p,s,m)
    if v==O:hp=term('high',r)
    elif h==Z:hp=term('killL',x,y,q)
    elif c==Z:hp=term('killR',x,y,t)
    else:hp=term('hi',x,y,h,c,v,q,t,w)
    return r,u,v,lp,hp
def prove(g):
    x,l,h,p,q=g
    assert l==h
    return term('pin',x,l,p,q)
def disj(x,y):return inv(gate(inv(x),inv(y)))
def run():
    f=open('circuit.aag')
    tag,m,i,r,o,a=f.readline().split()
    m,i,r,o,a=map(int,[m,i,r,o,a])
    assert tag=='aag' and o==33 and m==i+r+a
    for j in range(i):assert int(next(f))==2*j+2
    regs=[list(map(int,next(f).split())) for _ in range(r)]
    outputs=[int(next(f)) for _ in range(o)]
    nodes=[tuple(map(int,next(f).split())) for _ in range(a)]
    names=set(f.read().splitlines())
    assert 'o0 ok' in names
    for j in range(32):
        assert f'o{j+1} result[{j}]' in names
        for b in range(2):assert f'i{1+j+32*b} arg_{"xy"[b]}[{j}]' in names
    xs=[exact(mk(2*(31-j),Z,O)) for j in range(32)]
    ys=[exact(mk(2*(31-j)+1,Z,O)) for j in range(32)]
    rs=[]
    for j,row in enumerate(regs):
        assert row[0]==2*(1+i+j)
        init=row[2] if len(row)==3 else 0
        assert init in (0,1,row[0])
        rs.append(unknown(64+j) if init>1 else exact(init))
    for k in range(48):
        env=[exact(Z),exact(O)]
        def push(g):env.extend([g,None])
        def get(u):
            if env[u] is None:env[u]=inv(env[u-1])
            return env[u]
        for j in range(i):
            push((xs+ys)[j-1] if k==0 and 1<=j<=64 else unknown(64+r+k*i+j))
        for g in rs:push(g)
        for z,x,y in nodes:
            assert z==len(env) and 0<=x<z and 0<=y<z
            push(gate(get(x),get(y)))
        rs=[get(row[1]) for row in regs]
    ok,*bits=[get(u) for u in outputs]
    print('AIG',ok[1:3],len(D),len(dag),flush=True)
    assert ok[1]==O
    goals=[(ok[0],O,prove(ok))]
    lt=exact(Z)
    for x,y in zip(xs,ys):
        lt=disj(gate(inv(x),y),gate(disj(inv(x),y),lt))
    for j,(x,y,g) in enumerate(zip(xs,ys,bits)):
        v=disj(gate(lt,y),gate(inv(lt),x))
        assert g[1]==v[1],j
        goals.append((g[0],v[0],term('join',g[0],v[0],v[1],prove(g),prove(v))))
    return goals
def save(goals):
    conv={}
    f=open('term.bin','wb')
    def visit(i):
        if i not in conv:
            op,*args=dag[i]
            if op!=ops['lit',1]:args=list(map(visit,args))
            conv[i]=len(conv)
            f.write(struct.pack('<B'+'I'*len(args),op,*args))
        return conv[i]
    roots=[[visit(u) for u in g] for g in goals]
    f.close()
    Path('roots').write_text(''.join(' '.join(map(str,g))+'\n' for g in roots))
    Path('ops').write_text(''.join(f'{n} {a}\n' for n,a in ops))
    print('proof nodes',len(conv))
if __name__=='__main__':save(run())
