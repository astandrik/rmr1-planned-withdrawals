"""Tiny examples for the order theorems. Standard library only.

Enumerate concrete retained records. For an edge, independently ask whether
each intermediate total admits a profile between its endpoints when one
extra omission finishes by H. Compare that literal test to tail decrement.
A word is printed by rank (starting from 1). A word in a "dead" list
passed every test so far but has no further enabled step before the goal.
"""
from itertools import combinations
from collections import defaultdict
from bisect import bisect_right
from dataclasses import dataclass

@dataclass(frozen=True)
class Example:
    name: str
    dates: tuple
    k: int
    bands: tuple = ()
    gates: tuple = ()
    hits: tuple = ()


def enumerate_instance(spec):
    dates, k = spec.dates, spec.k
    H = dates[-1]
    assert tuple(sorted(dates)) == dates and k < len(dates)
    masks = set()
    one = set()
    for indices in combinations(range(len(dates)), k):
        x = tuple(dates[j] for j in indices)
        if any(not lo <= bisect_right(x,t) <= hi for t,lo,hi in spec.bands):
            continue
        if any(bisect_right(x,t-1)==pre and bisect_right(x,t)>cap
               for t,pre,cap in spec.gates):
            continue
        if any(not any(bisect_right(x,d)==level for d in range(u,v+1))
               for u,v,level in spec.hits):
            continue
        masks.add(x)
        for j,release in enumerate(dates):
            if j not in indices:
                one.update(tuple(sorted(x+(u,))) for u in range(release,H+1))
    assert masks
    lists = [sorted({p[j] for p in masks}) for j in range(k)]
    P = tuple(max(t) for t in lists)
    C = tuple(min(t) for t in lists)
    assert P in masks and C in masks
    steps = sum(len(t)-1 for t in lists)
    ordinary = defaultdict(list)
    exact = defaultdict(list)
    relaxed = defaultdict(list)
    separated = True
    for x in sorted(masks):
        guard_seen = False
        unit_seen = False
        for r,beta in enumerate(x):
            old = lists[r].index(beta)
            if old == 0:
                continue
            alpha = lists[r][old-1]
            y = x[:r]+(alpha,)+x[r+1:]
            if y not in masks:
                continue
            move = str(r+1), y
            ordinary[x].append(move)
            guard = beta < H and beta-alpha > 1
            guard_seen |= guard
            unit_seen |= beta-alpha == 1
            if not guard or all(bisect_right(x,t)>bisect_right(P,t) for t in range(beta,H)):
                relaxed[x].append(move)
            direct = all(
                tuple(sorted(x[:r]+(u,)+x[r+1:]+(H,))) in one
                for u in range(alpha+1,beta)
            )
            shifted = tuple(sorted(x[:r]+x[r+1:]+(H,)))
            assert direct == (not guard or shifted in masks)
            if direct:
                exact[x].append(move)
        if guard_seen and unit_seen:
            separated = False

    def collect(graph):
        accepted = set()
        dead = set()
        def visit(x,seq):
            if x==C:
                accepted.add(seq)
            elif not graph[x]:
                dead.add(seq)
            else:
                for label,y in graph[x]:
                    visit(y,seq+label)
        visit(P,'')
        return sorted(accepted),sorted(dead)
    actual, dead = collect(exact)
    aug, _ = collect(relaxed)
    greedy = ''
    p=P
    while exact[p]:
        step,p = exact[p][0]
        greedy += step
    return dict(P=P,C=C,grade=len({sum(x) for x in masks})==steps+1,
                separated=separated, exact=actual, dead=dead, greedy=greedy,
                greedy_finishes=p==C, augmented=aug, paths=len(masks))


def run():
    prefix = Example('stranded', (1,3,5,5,7,7,7), 3, ((3,0,1),), ((5,0,1),))
    large = Example('different-long-spacings', (1,3,3,6,6), 2)
    mixed = Example('unit-step', (1,3,4,4,5,5,5,7), 4, ((3,0,1),(5,3,4)), ((4,0,1),))
    blocked = Example('false-positive', (1,3,4,4,5,6), 3, ((3,0,1),(4,1,3),(5,2,3)),
                      ((4,0,1),(5,2,2)))
    original = Example('five-of-six', (1,3,3,5,5,7,7,7),3,
                       ((3,0,2),),((5,0,1),))
    flat = Example('flat', (1,3,3,5,7,7),2,(),((5,0,0),))
    narrow = Example('one-hit-priority', (1,3,4,5,5,6,7,8),4,hits=((4,5,1),))
    cases = [prefix,large,mixed,blocked,original,flat,narrow]
    r = {x:enumerate_instance(x) for x in cases}
    for x in cases:
        print(x.name, r[x])
    assert r[prefix]['grade'] and r[prefix]['separated']
    assert r[prefix]['exact']==['11123','11213'] and r[prefix]['dead']==['1123']
    assert r[prefix]['augmented']==['11123','11213','11231']
    assert r[large]['separated'] and not r[large]['grade'] and r[large]['exact']==['112','121']
    assert not r[mixed]['separated'] and r[mixed]['greedy']=='11234'
    assert not r[mixed]['greedy_finishes'] and '114123' in r[mixed]['exact']
    assert min(r[mixed]['augmented'])=='112341' and '112341' not in r[mixed]['exact']
    assert not r[blocked]['exact'] and r[blocked]['augmented']==['1231']
    assert len(r[original]['exact'])==7 and len(r[original]['augmented'])==8
    assert set(r[original]['augmented'])-set(r[original]['exact'])=={'112312'}
    assert r[flat]['exact']==['1122','1221']
    a=r[narrow]
    assert not a['separated'] and a['P']==(5,6,7,8) and a['C']==(1,5,5,6)
    assert a['greedy']=='1123344' and not a['greedy_finishes']
    assert min(a['augmented'])=='11233414' and '11233414' not in a['exact']
    assert '11234134' in a['exact']
    print('PASS labelled examples, literal interpolation, relaxed tests and obstructions')


if __name__=='__main__':
    run()
