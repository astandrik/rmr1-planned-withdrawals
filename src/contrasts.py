"""Compute exactly which female contrast pairs share a joint realization.
Use completed survivor counts and total integer days for both 50-record arms.
"""
from pathlib import Path
from collections import defaultdict
from fractions import Fraction as F
import sys
from inputs import rows,dump

def merged(raw):
    result=[]
    for x,y in sorted(raw):
        if not result or x>result[-1][1]+1:result.append([x,y])
        else:result[-1][1]=max(result[-1][1],y)
    return result
def intervals(s):
    return [tuple(map(int,p.split(':'))) for p in s.split('|')]
def feasible(v,x):
    return any(i<=x<=j for i,j in v)
def run(t):
    curves=defaultdict(list)
    for x in rows(t/'joint.csv'):
        curves[x['case']].append((int(x['s']),intervals(x['runs'])))
    out=[]
    for d in rows(t/'differences.csv'):
        if not d['case'].startswith('F2.') or not d['mean_min']:continue
        arm,control=curves[d['case']],curves[d['control']]
        by=defaultdict(list)
        for s1,one in control:
            for s2,two in arm:
                for a,b in one:
                    for c,e in two:by[s2-s1].append((c-b,e-a))
        exact={z:merged(v)for z,v in by.items()}
        assert min(x[0][0]for x in exact.values())==50*F(d['mean_min'])
        assert max(x[-1][1]for x in exact.values())==50*F(d['mean_max'])
        assert (min(exact),max(exact))==(50*F(d['rate_min']),50*F(d['rate_max']))
        for diff,v in sorted(exact.items()):
            out.append(dict(case=d['case'],survivor_difference=diff,percentage_points=2*diff,
                            total_min=v[0][0],total_max=v[-1][1],mean_min=str(F(v[0][0],50)),
                            mean_max=str(F(v[-1][1],50)),support=sum(y-x+1 for x,y in v),
                            blocks=len(v),runs='|'.join(f'{a}:{b}'for a,b in v)))
        if d['case']=='F2.loss.A.base.0.free.oct.hit':
            assert feasible(exact[1],2322) and feasible(exact[25],6167)
            assert not feasible(exact[25],6253)
            upper={x for x,v in exact.items() if feasible(v,6253)}
            print('L extrema at smallest and largest survivor advantage',exact[1],exact[25])
            print('125.06 days occurs at these percentage point differences:',sorted(x*2 for x in upper))
    dump(t/'contrasts.csv',out)
    print('PASS projections of all paired female cases',len(out))
if __name__=='__main__':run(Path(sys.argv[1]))
