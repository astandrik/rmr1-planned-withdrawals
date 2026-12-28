"""Enumerate successful event orders and check local moves against full histories."""
from collections import Counter
from itertools import combinations
from functools import lru_cache
import random
from rank_check import enumerate_masks
from priority import decide

def test(days,H,k,low,high,B,counts,force=None):
    masks=enumerate_masks(days,H,k,low,high,B)
    if not masks:return
    dates=[sorted({p[h]for p in masks})for h in range(k)]
    m=sum(len(w)-1 for w in dates)
    if not 2<=m<=10:return
    # An independent scalar-coverage test avoids building the event poset.
    if len(set(map(sum,masks)))!=1+m:return
    P=tuple(max(x)for x in dates)
    C=tuple(min(x)for x in dates)
    strict=all(y>i for c,f in zip(range(1,H+1),B)if c in days for i,y in enumerate(f[:-1]))
    @lru_cache(maxsize=None)
    def edges(x):
        out=[]
        for h,w in enumerate(dates):
            q=w.index(x[h])
            if not q:continue
            a,b=w[q-1],w[q]
            y=x[:h]+(a,)+x[h+1:]
            if y not in masks:continue
            if b-a>1 and b<H and tuple(sorted(x[:h]+x[h+1:]+(H,)))not in masks:continue
            out.append((h+1,y))
        return tuple(out)
    def walk(x):
        if x==C:yield ()
        for h,y in edges(x):
            for q in walk(y):yield (h,)+q
    def priority(x):
        while x!=C:
            if not edges(x):return
            h,x=edges(x)[0]
            yield h
    def departures(order):
        x=P
        for i,h in enumerate(order):
            if h!=edges(x)[0][0]:yield i,edges(x)[0][0]
            x=dict(edges(x))[h]
    paths=set(walk(P))
    if force is not None:assert paths==force,(days,paths,force)
    canonical=tuple(priority(P))
    poly=decide(list(range(1,H+1)),k,low,high,B)
    assert (canonical in paths)==bool(paths)==(poly['reason']=='yes')
    counts['families']+=1
    counts['unsuccessful']+=int(not paths)
    if not paths:return
    assert canonical==min(paths)
    counts['multiple']+=int(len(paths)>1)
    counts['orders']+=len(paths)
    counts['strict']+=int(strict)
    for p in paths:
        if p==canonical:continue
        q=p
        for i,h in enumerate(canonical):
            if q[i]==h:continue
            j=q.index(h,i)
            assert all(z>h for z in q[i:j])
            q=q[:i]+(h,)+q[i:j]+q[j+1:]
            assert q in paths
            counts['insertions']+=1
        if strict:
            # One certified descending neighbor per noncanonical vertex
            # suffices for a path by induction on the inversion count.
            i,h=list(departures(p))[-1]
            assert p[i]>p[i+1]
            neighbor=p[:i]+(p[i+1],p[i])+p[i+2:]
            assert neighbor in paths,(days,H,k,p,i,h)
            counts['strict_descents']+=1

def run():
    counts=Counter()
    for m in range(2,9):
        H=2*m+3;d=(1,3,3,*range(5,H,2),H,H)
        B=[[min(j+d.count(t),2)for j in range(3)]for t in range(1,H+1)]
        for a in range(5,H,2):B[a-1][0]=0
        words={(1,1)+(2,)*m,(1,)+(2,)*m+(1,)}
        test(d,H,2,[0]*H,[2]*H,B,counts,words)
    print('FLAT 2 to 8 intervening moves',dict(counts))
    assert counts['families']==7
    counts.clear()
    d=(1,3,3,5,5,7,7,7);B=[[min(j+d.count(t),3)for j in range(4)]for t in range(1,8)]
    B[4][0]=1
    test(d,7,3,[0]*7,[3,3,2,3,3,3,3],B,counts)
    rng=random.Random(87350)
    for _ in range(4000):
        H=rng.choice([5,7,9]);k=rng.choice([2,3,4])
        d=tuple(t for t in range(1,H+1,2)for _ in range(rng.choice([1,1,2])))
        if len(d)<=k:continue
        B=[]
        for t in range(1,H+1):
            last=0;f=[]
            for j in range(k+1):
                last=rng.randint(max(j,last),min(k,j+d.count(t)))
                f.append(last)
            B.append(f)
        high=[rng.choice([k,k,k,rng.randint(1,k)])if t<H else k for t in range(1,H+1)]
        test(d,H,k,[0]*H,high,B,counts)
    # Extra draws with guaranteed positive room at occupied dates.
    for _ in range(1600):
        H=rng.choice([5,7,9]);k=rng.choice([2,3,4])
        d=tuple(t for t in range(1,H+1,2) for _ in range(rng.choice([1,2,2])))
        if len(d)<=k:continue
        B=[]
        for t in range(1,H+1):
            last=0;f=[]
            for j in range(k+1):
                last=rng.randint(max(min(j+int(t in d),k),last),min(k,j+d.count(t)))
                f.append(last)
            B.append(f)
        test(d,H,k,[0]*H,[k]*H,B,counts)
    assert counts['strict_descents'] and counts['insertions']
    print('ORDERS',dict(counts))
    print('PASS least-enabled greedy direction, insertions and strict-progress adjacent descents')
if __name__=='__main__':run()
