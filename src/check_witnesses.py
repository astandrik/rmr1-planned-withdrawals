"""Standalone verifier. No dependency on the graph implementation or input parser.
Read integer and rational inputs from tables & test each proposed labelled history."""
import csv,json,math,sys
from collections import Counter,defaultdict
from fractions import Fraction
from pathlib import Path

def check(ok,msg):
    if not ok:raise ValueError(msg)

def read(d,name):
    with (d/(name+'.csv')).open()as h:return list(csv.DictReader(h))
def denominator(x):return list(map(int,x['m'].split('|')))if x['m']else []
def direct(row,w,individuals,requirements):
    n=int(row['n']);m=w['m']
    check(m in denominator(row) and 0<=n-m<=12,'denominator')
    check(len(individuals)==n,'cohort')
    rules=row['rule']
    dates={};open_set=set()
    for tag,i in individuals.items():
        if not i['exit']or row['policy']=='loss'and int(i['conflict'])==1:
            open_set.add(tag)
            v=w['flex'][tag]
            check(int(i['lower_if_open'])<=v<=1296,'time outside release interval')
            dates[tag]=v
        else:dates[tag]=int(i['exit'])
    check(open_set==set(w['flex']),'substitution')
    drop=set(map(str,w['withdrawals']))
    check(drop<=set(dates)and len(drop)==len(w['withdrawals'])==n-m,'mislabeled exclusion')
    if row['deadline']=='oct':check(all(dates[t]<=1167 for t in drop),'deadline')
    retained=sorted(dates[i]for i in dates if i not in drop)
    releases=sorted(dates[i]for i in drop)
    if rules!='free':
        check(len(drop)==12,'prescribed number')
        rank=[10]*4+[18]*4+[26]*2+[32]*2
        if rules=='ranks':
            cut={j+k for j,k in enumerate(rank,1)}
            check([u for k,u in enumerate(sorted(dates.values()),1) if k in cut]==releases,'exact rank')
        else:
            for j,u in enumerate(releases):
                seen=sum(t<u for t in retained) if rules=='strict'else sum(t<=u for t in retained)
                check(seen>=(10 if rules=='first10'else rank[j]),'ineligible exclusion')
    for name,kind,a,b,p,q in requirements:
        # Direct survival fractions. Test every possible integer reading time.
        def height(t):return Fraction(sum(x>t for x in retained),m)
        if kind!='crossing':
            check(any(p<=Fraction(j,m)<=q for j in range(m+1)),'grid '+name)
        if kind=='horizontal'and row['test']=='hit':
            check(any(p<=height(t)<=q for t in range(a,b+1)),'missed horizontal '+name)
        else:check(height(a)>=p and height(b)<=q,'failed bracketing '+name)
    c=w['completed']
    check(set(c)<=drop and all(dates[i]<=z<=1001 for i,z in c.items()),'illegal continuation')
    z={**dates,**c}
    check(sum(x>1000 for x in z.values())==w['s'],'landmark')
    check(sum(min(x,1000)-580 for x in z.values())==w['W'],'area')
    return True

def run(d):
    cases={r['case']:r for r in read(d,'cases')}
    data=read(d,'database')
    pixels=read(d,'rectangles')
    demand={}
    for key,row in cases.items():
        arm=row['panel'];n=int(row['n'])
        items={r['tag']:r for r in data if r['sex']+r['arm']==arm[:2] and (n==52 or r['cohort']=='1')}
        boxes=[]
        for x in pixels:
            if x['arm']!=arm[:2]:continue
            if x['reader']=='H04':
                if 'H4'not in row['reading']:continue
            else:
                if x['tolerance']!=row['tol']or x['category'] not in row['reading'].split('_')[0]:continue
            a,b=[int(x[k])+int(row['shift'])for k in ('a','b')]
            boxes.append((x['label'],x['kind'],a,b,Fraction(x['lower']),Fraction(x['upper'])))
        check(len(boxes)==int(row['boxes']),'omitted box')
        demand[key]=row,items,boxes
    need=defaultdict(list)
    for row in read(d,'runs'):
        k=(row['case'],int(row['m']),int(row['s']))
        need[k].extend([int(row['low']),int(row['high'])])
    target={(*k,side):f(v) for k,v in need.items()for side,f in [('lower',min),('upper',max)]}
    checked=0;negatives=0;observations=0
    with (d/'witnesses.jsonl').open()as history:
        for line in history:
            w=json.loads(line)
            row,items,boxes=demand[w['case']]
            direct(row,w,items,boxes)
            check(w['W']==target.pop((w['case'],w['m'],w['s'],w['side'])),'extrema ledger')
            observations+=len(boxes)
            if checked==0:
                for key,value in [('s',w['s']+1),('W',w['W']-1),('withdrawals',[]),
                                  ('completed',{str(next(int(t) for t in items if int(t)not in w['withdrawals'])):1001})]:
                    try:direct(row,{**w,key:value},items,boxes)
                    except ValueError:negatives+=1
                    else:raise RuntimeError('accepted a mutated certificate')
                try:direct(row,w,items,boxes+[('bad','horizontal',580,580,Fraction(0),Fraction(0))])
                except ValueError:negatives+=1
                else:raise RuntimeError('ignored extra box')
            checked+=1
    check(not target and negatives==5,'missing checks')
    print('PASS',checked,'labelled endpoints,',observations,'reading constraints,',negatives,'rejected mutations')

if __name__=='__main__':run(Path(sys.argv[1]))
