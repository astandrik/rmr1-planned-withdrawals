"""Enumerate selected raw inputs, explicit withdrawals and each completion day.
No path-based pruning, gate logic or calendrical compression in the reference."""
from inputs import START
from itertools import product,combinations
from collections import Counter,defaultdict
from functools import lru_cache
from fractions import Fraction
import random
from dag import fit,bellman,spectrum,ranges,fixed_profiles

A=START
def literal(fixed,flex,H,r,obs,due,hit):
    n=len(fixed)+len(flex)
    supports=defaultdict(set)
    for row in product(*(range(day,H+2)for day in flex.values())):
        dates={**fixed,**dict(zip(flex,row))}
        for chosen in combinations(dates,r):
            if due and any(dates[i]>due for i in chosen):continue
            kept=[t for i,t in dates.items()if i not in chosen]
            def read(t):return Fraction(sum(x>t for x in kept),len(kept))
            def meets(kind,a,b,p,q):
                if kind!='crossing'and not any(p<=Fraction(i,n-r)<=q for i in range(n-r+1)):return False
                if hit and kind=='horizontal':return any(p<=read(t)<=q for t in range(a,b+1))
                return read(a)>=p and read(b)<=q
            if any(not meets(*z[1:])for z in obs):continue
            for new in product(*(range(dates[i],H+2)for i in chosen)):
                full=kept+list(new)
                t=sum(min(w,H)-A for w in full)
                supports[sum(u>H for u in full)].add(t)
    return dict(supports)

def test():
    counts=Counter()
    rng=random.Random(81874)
    for _ in range(2200):
        H=A+rng.randint(1,5)
        n=rng.randint(2,5);m=rng.randint(max(n-2,1),n)
        r=n-m
        x=rng.randint(0,min(2,n));mx=H+1
        f={i:rng.randint(A,mx)for i in range(n-x)}
        u={i:rng.randint(A,mx)for i in range(n-x,n)}
        due=rng.choice([None,H,H-1]);hit=rng.choice([0,1])
        b=[]
        for j in range(rng.randint(0,4)):
            a,h=sorted(rng.choices(range(A,H+1),k=2))
            p,q=sorted(rng.choices(range(2*m+1),k=2))
            b.append((str(j),rng.choice(['horizontal','horizontal','crossing','age_band']),
                      a,h,Fraction(p,2*m),Fraction(q,2*m)))
        # All free intervals extend through H+1. No condition after H. Later
        # placements, including those in the compressed tail, are interchangeable.
        exp=literal(f,u,H,r,b,due,hit)
        g,why=fit(f,u,r,b,deadline=due,hit=hit,compact=False,horizon=H)
        alt,_=fit(f,u,r,b,deadline=due,hit=hit,compact=True,horizon=H)
        assert bool(exp)==bool(g)==bool(alt),(f,u,r,H,b,due,hit,exp,why)
        if not g:
            counts['empty']+=1;continue
        assert alt.endpoints()==g.endpoints()
        have={s:{y for lo,hi in ranges(v)for y in range(lo,hi+1)}for s,v in spectrum(g).items()}
        assert exp==have,(f,u,r,H,b,due,hit,exp,have)
        expected={s:(min(z),max(z))for s,z in exp.items()}
        assert {s:(v[0][0],v[1][0])for s,v in bellman(g).items()}==expected
        if not g.ready[g.mid]:
            assert fixed_profiles(g)['bounds']==expected
            counts['fixed']+=1
        counts['feasible']+=1
        counts['values']+=sum(len(v) for v in have.values())
    print('PASS calendar vs independent labelled histories',dict(counts))
    # Small boundary tests. An empty horizontal grid, an impossible tied hit,
    # individually possible readings not satisfiable by one retained mask.
    def query(x,r,b,strong=True):
        return fit(dict(enumerate(A+t for t in x)),{},r,b,deadline=None,hit=strong,horizon=A+4)[0]
    def box(i,j,s):return ('B','horizontal',A+i,A+j,s,s)
    assert not query([1,2,3],0,[box(1,2,Fraction(1,2))])
    assert not query([2,2],0,[box(1,3,Fraction(1,2))])
    assert query([2,2],0,[box(1,3,Fraction(1,2))],False)
    a,b=box(1,1,Fraction(1)),box(2,2,Fraction(0))
    assert query([1,3],1,[a]) and query([1,3],1,[b]) and not query([1,3],1,[a,b])
    print('PASS denominator, tie, and incompatible subset controls')
if __name__=='__main__':test()
