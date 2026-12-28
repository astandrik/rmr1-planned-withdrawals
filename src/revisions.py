"""Direct boundary tests prompted by review, separate from the optimizers."""
from itertools import combinations,product
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
import sys
from inputs import rows

def reread(t):
    points = rows(Path(__file__).resolve().parents[1]/'inputs'/'segments.csv')
    assert len(points) == 101
    halves = 0
    for z in points:
        twice = int(z['x1']) + int(z['x2'])
        assert twice // 2 == int(z['x_mid'])
        halves += twice % 2
    assert halves == 45
    print('PASS 101 pixel centers, 45 lower half-column conventions')
    dates=[]
    rg={5077:697,5167:848,5093:1005,5094:1180,5200:1189}
    for r in rows(t/'database.csv'):
        if r['sex']=='F' and r['arm']=='2':
            dates.append(rg.get(int(r['tag']),int(r['exit']or 0)))
    print('Filled and substituted',len(dates))
    assert len(dates)==50 and min(dates)>=580
    gone=[593,860]+[864]*5+[937,966,971,976,1097]
    assert Counter(gone)<=Counter(dates)
    retained=sorted((Counter(dates)-Counter(gone)).elements())
    assert len(retained)==38
    def count(v):return sum(x<=v for x in retained)
    def all_by(v):return sum(x<=v for x in dates)
    tests=[b for b in rows(t/'rectangles.csv') if b['arm']=='F2'and b['tolerance']=='base'and b['category']=='A']
    for b in tests:
        assert any(F(b['lower'])<=1-F(count(x),38)<=F(b['upper'])
                   for x in range(int(b['a']),int(b['b'])+1))
    assert len(tests)==11
    assert retained[22]==912 and all_by(912)==30 and all_by(949)==31 and count(949)==23
    print('PASS 11 hits, retained count 23 first at 912 with 30 exits and at 949 with 31')
    feasible=set();completed=set()
    for m in [2,3,4]:
        for keep in combinations(range(4),m):
            x=[1,2,2,3]
            retained=sorted(x[i]for i in keep)
            if not any(F(1,3)<=1-F(count(j),m)<=F(1,2)for j in (1,2)):continue
            if 1-F(count(2),m)>F(2,5):continue
            feasible.add(tuple(retained))
            for fill in product(*(range(x[i],5)for i in range(4)if i not in keep)):
                completed.add(tuple(sum(v<=j for v in retained+list(fill))for j in range(1,4)))
    assert feasible=={(1,2),(1,2,3),(2,2,3)}
    assert tuple(map(min,zip(*completed)))==(0,2,2) and (0,2,2)not in completed
    print('PASS missing common coordinate optimum after a denominator union')
    # Both illustrative completions total 30 with one strict survivor.
    ex=[(4,8,8,11),(2,8,10,11)]
    assert all(sum(min(y,10)for y in x)==30 and sum(y>10 for y in x)==1 for x in ex)
    assert sum(y>3 for y in ex[0])!=sum(y>3 for y in ex[1])
    print('PASS distinct profiles for one selected pair')
if __name__=='__main__':reread(Path(sys.argv[1]))
