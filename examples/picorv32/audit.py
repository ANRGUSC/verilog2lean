"""Compare the unproved sides of the 33 equations against an independent
unrolling of the AIG. No decision diagram, simplification or SAT calls."""
from pathlib import Path
from hashlib import sha256
import struct

def digest(tag, *args):
    return sha256(tag + b''.join(args)).digest()

z = digest(b'z')
o = digest(b'o')
def var(i):
    return digest(b'm',struct.pack('<I',i),z,o)

def source():
    rows=iter(Path('circuit.aag').read_text().splitlines())
    tag,*sizes=next(rows).split()
    m,i,l,r,g=map(int,sizes)
    assert tag=='aag' and r==33 and m==i+l+g
    ins=[int(next(rows)) for _ in range(i)]
    latches=[list(map(int,next(rows).split())) for _ in range(l)]
    sinks=[int(next(rows)) for _ in range(r)]
    gates=[list(map(int,next(rows).split())) for _ in range(g)]
    names={}
    for line in rows:
        if line=='c':break
        key,val=line.split(' ',1)
        assert key not in names
        names[key]=val
    assert [names['o'+str(k)] for k in range(33)]==['ok']+[f'result[{k}]' for k in range(32)]
    fixed={names.get('i'+str(k)):k for k in range(i)}
    port={fixed[f'arg_{p}[{j}]']:2*(31-j)+b for b,p in enumerate('xy') for j in range(32)}
    state={}
    for j,(key,_,*init) in enumerate(latches):
        if init==[key]:state[key]=var(64+j)
        elif init==[1]:state[key]=o
        elif init in ([],[0]):state[key]=z
        else:raise ValueError('init')
    for tick in range(48):
        net={0:z,1:o,**state}
        def get(k):
            if k in net:return net[k]
            assert k%2==1
            return digest(b'n',net[k-1])
        for j,key in enumerate(ins):
            net[key]=var(port[j] if not tick and j in port else 64+l+i*tick+j)
        for key,a,b in gates:
            net[key]=digest(b'a',get(a),get(b))
        state={key:get(nxt) for key,nxt,*_ in latches}
    return [get(k) for k in sinks]

def expressions():
    codes=[]
    for line in Path('ops').read_text().splitlines():
        name,n=line.split()
        codes.append((name,struct.Struct('<'+'I'*int(n))))
    data=Path('term.bin').read_bytes()
    pos=0
    pool=[]
    while pos<len(data):
        name,fmt=codes[data[pos]]
        pos+=1
        if name=='lit':
            value=data[pos:pos+4]
        elif name in ('z','o','m','n','a'):
            value=digest(name.encode(),*(pool[j] for j in fmt.unpack_from(data,pos)))
        else:value=None
        pool.append(value)
        pos+=fmt.size
    return [pool[int(row.split()[0])] for row in Path('roots').read_text().splitlines()]

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Checks require Python assertions')
    expected=source()
    actual=expressions()
    if expected!=actual:raise ValueError('AIG and Lean expression DAG disagree')
    print('Matched all 33 raw outputs',sha256(b''.join(expected)).hexdigest())
