"""Independent literal check of the order criterion. No previous referee code.

Enumerate labelled subsets, read each hit at every integer time, and enumerate
all finishes in the first non-top slice. For every ordinary cover, require a
monotone path of literal profiles through each intermediate total. The test
compares SETS of edges on complete paths, not just the existence of a word.
"""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product, permutations
from bisect import bisect_right
from functools import lru_cache
from random import Random
from singletons import build


def count(x, j):
    return bisect_right(x,j)


def before(p,q):
    return all(a >= b for a,b in zip(p,q))


@lru_cache(maxsize=150)
def label_options(dates, k):
    states = {}
    for retained in combinations(range(len(dates)), k):
        key = tuple(dates[i] for i in retained)
        first_free = min(v for j,v in enumerate(dates) if j not in retained)
        if key in states:
            assert first_free == states[key]
        states[key] = first_free
    return states


def direct(dates,H,k,tests,bands):
    eligible = {}
    for x,first_free in label_options(dates,k).items():
        if any(not lo <= count(x,t) <= hi for t,lo,hi in bands):
            continue
        if any(not any(low <= count(x,t) <= high for t in range(u,v+1))
               for u,v,low,high in tests):
            continue
        eligible[x] = first_free
    return eligible


def survival_bridges(eligible,H):
    # Each list is the ascending multiset of dates of k retained records
    # and one freely completed omission. All others survive the horizon.
    # With equal length, coordinate order of these lists is equivalent to
    # reversed pointwise order of completed cumulative counts.
    totals = defaultdict(set)
    for x,first in eligible.items():
        for u in range(first,H+1):
            y = tuple(sorted(x+(u,)))
            totals[sum(y)].add(y)

    def joins(x,y):
        start = x+(H,)
        end = y+(H,)
        front = {start}
        for w in range(sum(start)-1,sum(end),-1):
            front = {z for z in totals[w] if before(z,end) and
                     any(before(p,z) for p in front)}
            if not front:
                return False
        return any(before(p,end)for p in front)
    return joins


def covers(paths):
    n = len(paths)
    edges = []
    for i,x in enumerate(paths):
        rest = []
        for j in range(i+1,n):
            y = paths[j]
            if before(x,y) and not any(before(paths[z],y) for z in rest):
                rest.append(j)
        items = []
        for j in rest:
            y = paths[j]
            rank, = [h for h,(a,b) in enumerate(zip(x,y)) if a != b]
            items.append((j,(rank+1,y[rank],x[rank])))
        edges.append(items)
    return edges


def language(graph):
    """A labelled ordinary ideal uniquely identifies a state reached so far."""
    ways = [0]*len(graph)
    ways[0] = 1
    for i,layer in enumerate(graph):
        for j,ev in layer:
            ways[j] += ways[i]
    ok = {len(graph)-1}
    essential = set()
    for i in reversed(range(len(graph))):
        for j,ev in graph[i]:
            if j in ok and ways[i]:
                ok.add(i)
                essential.add((i,ev,j))
    return ways[-1],essential


def all_arrows(hits,H,days,paths,events):
    # Uncompressed test from the first manuscript-only AI review.
    P,C=paths[0],paths[-1]
    extra=set()
    for E in events:
        h,a,b=E
        if b==H or b-a<=1:
            continue
        for u,v,l in hits:
            if h>l:
                continue
            for i in days:
                if u<i<=v and b<i<H and count(P,i-1)<l and count(C,i)>=l+2:
                    f, = [e for e in events if e[0]==l+2 and e[1]<=i<e[2]]
                    extra.add((E,f))
    return extra


def check_prefixes(paths,H,hits,graph,complete,guards,out):
    """Recompute the endpoints from each walk. No success assumption.

    Count visits rather than distinct rows. Two histories can lead to
    the same row and disagree about validity of their previous shifts.
    """
    p=paths[0]
    first=min((e[0] for e in guards),default=None)
    def respect(seq,h):
        if h is None:
            return True
        w=p[h-1]
        if w>=H or not any(l==h and u<w<=v for u,v,l in hits):
            return True
        end=-1
        start=len(seq)
        for i,(r,a,b) in enumerate(seq):
            if r==h and a+1<b<w:
                end=i
            if r==h+2 and a<=w<b:
                start=i
        return end<start

    def step(i,seq,lowest,valid,slack):
        out['prefix_visits']+=1
        if slack:
            out['slack_visits']+=1
            assert valid==respect(seq,lowest)==respect(seq,first)
            if not valid:
                out['prefix_rejections']+=1
        else:
            assert not valid
        for j,e in graph[i]:
            h=lowest
            guard=e in guards
            if guard and (h is None or e[0]<h):
                h=e[0]
            more=slack and (not guard or all(
                count(paths[i],d)>count(p,d) for d in range(e[2],H)))
            step(j,seq+(e,),h,valid and (j,e) in complete[i],more)
    step(0,(),None,True,True)


def stress():
    """Opposite controls for one-edge compression."""
    for k in range(3,25):
        for start,H,w,length in [((1,3,4,4),6,4,4),((1,3,5,6,6),8,6,5)]:
            dates=start+(H,)*(k-1)
            hit=[(w-1,w,1)]
            z=build(dates,H,k,hit)
            assert z['graded'] and z['status']=='success' and len(z['order'])==length
            assert z['arrows']=={((1,1,3),(3,w,H))}
            assert all(z['times'][h]==[H] for h in range(4,k+1))
            if k<=7:
                loose,correct,_=explicit(dates,H,k,[(w-1,w,1,1)])
                assert len(correct)==1 and len(loose)==length-2
    for k in range(4,17):
        dates=tuple(range(1,2*k+4,2))
        hits=[(2*l-1,2*l+3,l) for l in range(1,k-1)]
        z=build(dates,dates[-1],k,hits)
        assert z['status']=='cycle' and z['graded'] and len(z['arrows'])==1
        assert all(z['times'][h]==[2*h-1,2*h+1,2*h+3] for h in range(1,k+1))
        # The unfiltered rule has k-2 candidate pairs on these empty languages.
        a=(1,1,3)
        d=(1,3,5)
        t=(2,5,7)
        assert d in z['ordinary'][a] and d in z['ordinary'][t] and t in z['relaxed'][d]
        assert {((l,2*l-1,2*l+1),(l+2,2*l+3,2*l+5)) for _,_,l in hits} <= {
            (e,f) for e in z['guarded'] for f in z['ordinary']
            if e[0]+2==f[0] and e[2]+2==f[1]}
    for k in (0,1,2):
        z=build((1,3,3,5,5),5,k)
        assert z['status']=='success' and not z['arrows']
    for sample in [
        ((1,3.5,5),5,1), ((0,1,3),3,1), ((1,3,5),5,3), ((1,4),4,1,[(1,2,1.2)]),
        ((1,3),3,1,[(4,7,1)]), ((1,3),3,1,[],[(4,1,1)])
    ]:
        try:
            build(*sample)
        except ValueError:
            pass
        else:
            raise AssertionError(('invalid input accepted',sample))
    print('PADDING 44 cases with k=3..24 and 13 infeasible many-level controls')



def audit(dates,H,k,hits,bands,out):
    out['inputs']+=1
    d=direct(dates,H,k,[(a,b,c,c)for a,b,c in hits],bands)
    model=build(dates,H,k,hits,bands)
    if not d:
        assert model['status']=='no mask'
        out['empty']+=1
        return
    assert model['status']!='no mask'
    out['nonempty']+=1
    paths=sorted(d,reverse=True)
    graph=covers(paths)
    bitsets=[]
    P,C=paths[0],paths[-1]
    assert all(before(P,p) and before(p,C) for p in paths)
    events={e for links in graph for j,e in links}
    assert events==set(model['ordinary'])
    for path in paths:
        bitsets.append(frozenset(e for e in events if path[e[0]-1]<=e[1]))
    assert len(set(bitsets))==len(paths)
    for e in events:
        must=set.intersection(*(set(bits) for bits in bitsets if e in bits))-{e}
        assert model['ordinary'][e]==must
    different=any(any((f[2]-f[1]==1 and e[2]-e[1]>1 and e[2]<H)
                      for j,e in moves for _,f in moves) for moves in graph)
    grade=len(set(map(sum,paths)))==len(events)+1
    assert grade==model['graded'] and different!=model['separated']
    if different:
        out['outside']+=1
        return
    out['graded' if grade else 'weaker']+=1
    if any(v>H for _,v,_ in hits):out['cross_horizon']+=1
    if H>dates[-1]:out['empty_last']+=1
    if len(hits)>1:out['multiple']+=1
    joins=survival_bridges(d,H)
    complete=[[] for _ in graph]
    for i,layer in enumerate(graph):
        for j,e in layer:
            x,y=paths[i],paths[j]
            assert bitsets[j]==bitsets[i]|{e}
            out['covers']+=1
            direct_ok=joins(x,y)
            if direct_ok:
                complete[i].append((j,e))
            # Compare with the literal tail shift, independently of the new arrows.
            r,a,b=e
            new=tuple(sorted(x[:r-1]+x[r:]+(H,)))
            assert direct_ok==(b==H or b-a==1 or new in d)
    answer=language(complete)
    out['words']+=answer[0]
    out['accepted' if answer[0] else 'rejected']+=1
    levels=set()
    for u,v,l in hits:
        if 0<l<=k and u<P[l-1]<=v and P[l-1]<H:
            assert count(P,P[l-1])==l
            levels.add(l)
    guards=[e for e in events if e[2]<H and e[2]>e[1]+1]
    check_prefixes(paths,H,hits,graph,complete,set(guards),out)
    higher=guards and levels and max(levels)>min(r for r,_,_ in guards)
    if higher:
        out['higher_pivot']+=1
        assert not answer[0]
    if model['status']=='impossible slack':
        assert answer==(0,set())
        return
    def predicted(pred):
        return language([[(j,e) for j,e in layer if pred[e]<=bitsets[i]]
                         for i,layer in enumerate(graph)])
    loose=predicted(model['relaxed'])
    short=predicted(model['exact'])
    assert not higher or not loose[0]
    assert len(model['arrows'])<=1
    by_level=set()
    for l in levels:
        pivot=P[l-1]
        candidates=[e for e in guards if e[0]==l and e[2]<pivot]
        if candidates and count(C,pivot)>=l+2:
            trigger,=[e for e in events if e[0]==l+2 and e[1]<=pivot<e[2]]
            by_level.add((min(candidates,key=lambda e:e[2]),trigger))
    assert model['arrows']<=by_level
    older={e:set(v) for e,v in model['relaxed'].items()}
    for e,f in by_level:
        older[f].add(e)
    assert predicted(older)==answer
    out['by_level_arcs']+=len(by_level)
    if model['arrows']:
        h=min(e[0] for e in guards)
        assert {e[0] for e,f in model['arrows']}=={h}
    if model['order'] is not None:
        i=0
        for e in model['order']:
            j,=[dest for dest,ev in complete[i] if ev==e]
            i=j
        assert i==len(paths)-1
    full={e:set(v) for e,v in model['relaxed'].items()}
    all_edges=all_arrows(hits,H,sorted(set(dates)),paths,events)
    for e,f in all_edges:full[f].add(e)
    assert short==answer==predicted(full),(dates,k,H,hits,bands,answer,model)
    assert (model['status']=='success')==bool(answer[0])
    assert model['arrows']<=all_edges
    out['short_arcs']+=len(model['arrows'])
    out['long_form_arcs']+=len(all_edges)
    out['reduced']+=int(len(model['arrows'])<len(all_edges))
    out['too_loose']+=int(loose[0]>answer[0])
    out['extra_words']+=loose[0]-answer[0]
    assert answer[0]<=loose[0]
    if loose[0]>answer[0] and len(hits)==1:
        assert dates==(1,3,4,4,6,6) and (H,k,hits[0][2])==(6,3,1)


def explicit(dates,H,k,tests,*,expect_grade=True):
    eligible=direct(dates,H,k,tests,[])
    p=sorted(eligible,reverse=True)
    edge=covers(p)
    assert (len({sum(x)for x in p})==1+len({e for a in edge for _,e in a}))==expect_grade
    join=survival_bridges(eligible,H)
    def words(i,enabled):
        if i==len(p)-1:
            yield ''
        for j,(r,a,b) in edge[i]:
            if enabled:
                if not join(p[i],p[j]):continue
            elif b<H and b-a>1 and any(count(p[i],u)<=count(p[0],u)for u in range(b,H)):
                continue
            for tail in words(j,enabled):
                yield str(r)+tail
    relaxed=set(words(0,False))
    actual=set(words(0,True))
    return sorted(relaxed),sorted(actual),p


def examples():
    dates=(1,3,4,4,6,6)
    x,y,rows=explicit(dates,6,3,[(3,4,1,1)])
    assert x==['1213','1231'] and y==['1213']
    res=build(dates,6,3,[(3,4,1)])
    assert res['arrows']=={((1,1,3),(3,4,6))}
    print('EXACT',sorted(res['arrows']),x,y)
    dates=(1,3,3,5,5,5,7,7,7)
    loose,words,rows=explicit(dates,7,4,[(3,5,1,2)])
    tail=sorted(w[3:]for w in words if w.startswith('213'))
    assert tail==['124','142','214','241','421']
    assert {w[3:]for w in loose if w.startswith('213')}=={''.join(x)for x in permutations('124')}
    for x,y in combinations('124',2):
        assert len({w.index(x)<w.index(y)for w in tail})==2
    assert all(any(w.startswith(v)for w in tail)for v in ('14','4'))
    assert not any(w.startswith('41')for w in tail)
    assert (3,5,5,5)in rows and (5,5,7,7)in rows and (5,5,5,7)not in rows
    print('WIDE after 213',tail,'of 6, full counts',len(loose),len(words))
    dates=(1,3,4,5,5,7,7)
    loose,words,_=explicit(dates,7,3,[(3,5,1,1)],expect_grade=False)
    x=build(dates,7,3,[(3,5,1)])
    assert not x['separated']
    alt=[w[3:]for w in words if w.startswith('112')]
    assert alt==['123','132','213','231','321']
    assert len([w for w in loose if w.startswith('112')])==6
    print('NO COMPARABILITY after 112',alt,'of 6')



def prefix_check():
    """The last arrow has to be recomputed if testing a truncated walk.
    A direct check of all switches distinguishes slack, the capacity-only
    shifted predicate, and all hits on the shifted row.
    """
    dates=(1,3,5,6,6,8,8)
    H,k=8,3
    hit=(5,6,1,1)
    eligible=direct(dates,H,k,[hit],[])
    raw=direct(dates,H,k,[],[(5,0,1),(6,1,k)])
    rep=build(dates,H,k,[hit[:3]])
    p=sorted(eligible,reverse=True)
    assert len(p)==10 and p[0]==(6,8,8) and p[-1]==(1,6,6)
    assert rep['arrows']=={((1,1,3),(3,6,8))}
    assert rep['graded']
    joins=survival_bridges(eligible,H)
    edge=covers(p)
    words=defaultdict(list)
    prefixes={}
    def walk(i,word,loose,capacity,truth,events):
        prefixes[word]=(truth,events)
        if i==len(p)-1:
            for key,flag in [('all',True),('slack',loose),('raw',capacity),('full',truth)]:
                if flag:
                    words[key].append(word)
        for j,e in edge[i]:
            r,d,s=e
            x=p[i]
            guard=s<H and d+1<s
            shifted=tuple(sorted(x[:r-1]+x[r:]+(H,)))
            allowed=not guard or shifted in eligible
            assert allowed==joins(x,p[j])
            more=not guard or all(count(x,q)>count(p[0],q) for q in range(s,H))
            walk(j,word+str(r),loose and more,capacity and (not guard or shifted in raw),
                 truth and allowed,events+(e,))
    walk(0,'',True,True,True,())
    assert len(words['all'])==6
    assert sorted(words['raw'])==sorted(words['slack'])==['12113','12131','12311']
    assert words['full']==['12113']
    assert (6,6,8) in raw and (6,6,8) not in eligible
    assert prefixes['123'][0] and not any(w.startswith('123') for w in words['full'])
    ok,seq=prefixes['1231']
    assert not ok and (1,1,3) not in seq and (3,6,8) in seq
    print('PREFIX',len(p),'rows,',len(words['all']),'orders, raw',sorted(words['raw']),
          'literal',words['full'],'stranded 123, bad 1231')


def pivots():
    # Embed a movable unit followed by n guards. Prefix records are fixed,
    # trailing records have to stay at H. Repeated hits and endpoint bands
    # leave the pivot mechanism intact. No other test here uses this grid.
    counts=Counter()
    for h,tail,n,g,last in product(range(1,5),range(3),range(1,5),(2,3,5),(2,3)):
        early=tuple(2+g*i for i in range(n+1))
        w=early[-1]+1
        H=w+last
        k=h+2+tail
        dates=(1,)*(h-1)+early+(w,w)+(H,)*(2+tail)
        hits=[(0,0,0),(1,1,h-1),(0,w,h),(w-1,w,h),(w-1,w,h),(H,H+1,k)]
        bands=[(1,h-1,h-1),(H-1,0,h+2)]
        audit(dates,H,k,hits,bands,counts)
        x=build(dates,H,k,hits,bands)
        assert x['status']=='success'
        assert x['arrows']=={((h,2,2+g),(h+2,w,H))}
        assert x['graded']==(last==g)
    assert counts['inputs']==288
    assert counts['short_arcs']==counts['too_loose']==288
    print('PIVOTS',dict(sorted(counts.items())),flush=True)



def run():
    small=Counter()
    for H in range(2,7):
        for n in range(2,7):
            for dates in combinations_with_replacement(range(1,H+1),n):
                for k in range(2,min(n,5)):
                    for u,v in combinations(range(1,H+1),2):
                        for level in range(1,k):
                            audit(dates,H,k,[(u,v,level)],[],small)
    assert small['too_loose']==9
    print('SINGLE',dict(sorted(small.items())),flush=True)
    mixed=Counter()
    rng=Random(4482399)
    for i in range(5000):
        H=rng.randrange(4,12)
        n=rng.randrange(4,10)
        k=rng.randrange(2,min(n,6))
        dates=tuple(sorted(rng.choices(range(1,H+1),k=n)))
        original=sorted(rng.sample(dates,k))
        hits=[]
        for _ in range(rng.randint(2,5)):
            a=rng.randint(0,H)
            b=rng.randint(a,H+2)
            level=count(original,rng.randint(a,b))
            hits.append((a,b,level))
        bands=[]
        for _ in range(rng.randint(0,3)):
            t=rng.randint(1,H)
            y=count(original,t)
            bands.append((t,rng.randint(0,y),rng.randint(y,k)))
        audit(dates,H,k,hits,bands,mixed)
    print('MULTIPLE',dict(sorted(mixed.items())),flush=True)
    examples()
    prefix_check()
    pivots()
    stress()
    print('PASS complete path languages, exact singleton reduction and two-level obstruction')


if __name__=='__main__':
    run()
