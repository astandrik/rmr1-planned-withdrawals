"""Independent literal checks of boundary examples, with no data files required."""
from itertools import product,combinations
from collections import defaultdict
from fractions import Fraction as Q
from dag import fit,spectrum,ranges
from inputs import START
def check():
    for blocks in range(1,7):
        H=4*blocks+2
        total=set();alive=set()
        base=0
        for j in range(blocks):
            z=4*j+1
            base+=3*z+3
        base+=H-1
        for raw in product(range(4),repeat=blocks):
            pre=0
            for j,offset in enumerate(raw):
                a=4*j+1
                dates=[a+1,a+2,a+offset]
                def count(t):return sum(x<=t for x in dates)
                if not (any(count(t)==1 for t in (a,a+1)) and
                        any(count(t)==2 for t in (a+1,a+2))):break
                pre+=sum(dates)
            else:
                total.update([pre+H-1,pre+H])
                alive.add(pre+H)
        assert total=={base+3*j+i for j in range(blocks+1)for i in (0,1)}
        assert len(alive)==blocks+1
        if blocks==1:assert sorted(total)==[11,12,14,15]
    fixed={1:START+2,2:START+3,3:START+5};flex={4:START+1}
    obs=[('a','horizontal',START+1,START+2,Q(2,3),Q(2,3)),
         ('b','horizontal',START+2,START+3,Q(1,3),Q(1,3)),
         ('c','horizontal',START+4,START+4,Q(0),Q(0))]
    g,_=fit(fixed,flex,1,obs,horizon=START+6,compact=False)
    assert {s:ranges(b) for s,b in spectrum(g).items()}=={0:[(11,12),(14,15)],1:[(12,12),(15,15)]}
    # An incomparable pair of uniquely represented top points.
    z=defaultdict(list)
    for pair in combinations([1,2,4,8],2):
        z[16+sum(pair)].append([sum(x>t for x in pair)+2 for t in range(8)])
    assert len(z[22])==len(z[25])==1
    assert min(a-b for a,b in zip(z[22][0],z[25][0]))<0<max(a-b for a,b in zip(z[22][0],z[25][0]))
    # No benefit may be due to strict, non-same-day rank rules in a toy model.
    allowed=set()
    x=(1,2,2,3)
    for i,j in combinations(range(4),2):
        removed=[x[l]for l in range(4)if l not in (i,j)]
        if min(x[i],x[j])<max(removed):allowed.add((x[i],x[j]))
    assert (2,2)in allowed and (1,3)in allowed and (2,3)not in allowed
    # The unconditional three-run phenomenon of the separate strict model.
    z=set()
    for x in product(range(1,5),repeat=4):
        y=sorted([2,2,3,3]+list(x))
        if y[3]>=y[4]:continue
        z.update(range(sum(min(t,3)for t in y),sum(min(t,3)for t in y[:4])+13))
    assert z=={14,15,16,18,19,20,22}
    print('PASS 1-6 moving-window blocks, unique crossing top points, strict-date examples')
if __name__=='__main__':check()
