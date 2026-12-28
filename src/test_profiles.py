"""Stress the proof against labelled records. No clinical data or external packages."""
from collections import Counter
from itertools import combinations_with_replacement
import random
from toy import test,solve

def main():
    assert test([1,5],1,5)['noninterval']==1
    assert test([2,2],2,3,[(1,3,1,1)])['rejected']==1
    assert test([1,2],2,3,[(1,3,1,1)])['feasible']==1
    small=Counter()
    for H,ns in [(3,(2,3,4)),(4,(1,2,3,4)),(5,(2,3))]:
        for n in ns:
            result=solve(dict(n=n,H=H))
            small.update(result)
    print('EXHAUSTIVE',dict(small),flush=True)
    rng=random.Random(3804)
    trials=Counter()
    for _ in range(3500):
        H=rng.randint(2,8)
        n=rng.randint(2,7)
        m=rng.randint(max(n-3,1),n)
        dates=sorted(rng.choices(range(1,H+2),k=n))
        base=sorted(rng.sample(dates,m))
        ref=[sum(x<=t for x in base)for t in range(H+1)]
        boxes=[]
        for j in range(rng.randint(0,6)):
            a,b=sorted([rng.randint(0,H),rng.randint(0,H)])
            if rng.random()<.19:l,u=sorted([rng.randint(0,m),rng.randint(0,m)])
            else:
                mark=ref[rng.randint(a,b)]
                l,u=rng.randint(0,mark),rng.randint(mark,m)
            boxes.append((a,b,l,u))
        lower=[rng.randint(0,x) if rng.random()<.4 else 0 for x in ref]
        upper=[rng.randint(x,m) if rng.random()<.4 else m for x in ref]
        trials.update(test(dates,m,H,boxes,lower,upper))
    print('SEEDED',dict(trials),flush=True)
    assert small['noninterval'] and trials['noninterval']
    print('PASS lower and upper vectors, compressed moves and all nonterminal slices')
if __name__=='__main__':main()
