"""Audit all earlier digitization choices from the pinned source checks."""
from pathlib import Path
import sys,csv,os,math,hashlib
from collections import Counter
from dag import Graph,fit
from inputs import calendars,select,readouts,inputs,rows,LOCK,H,dump,HOME,PANELS

def scenarios():
    for arm in PANELS:
        for dates in ('dated','loss'):
            for reader in ('A','AB','H4','A_H4','AB_H4'):
                for tol in (['own']if reader=='H4'else ['base','wide']):
                    for shift in (0,-1,1):
                        for cut in ('oct','open'):
                            for level in ('outer','hit'):
                                yield arm,dates,reader,tol,shift,cut,level

def join(y):return '|'.join(map(str,sorted(set(y))))
def scan(animals,px):
    for arm,dates,reader,tol,shift,cut,level in scenarios():
        f,u=calendars(animals,arm,dates)
        boxes=list(select(px,arm,reader,tol,shift))
        n=len(f)+len(u)
        tested=[];ends=[]; special={}
        for r in range(13):
            for mode in ['free']+(['first10','ranks']if n==50 and r==12 else []):
                g,reason=fit(f,u,r,boxes,mode,LOCK if cut=='oct'else None,level=='hit')
                values=sorted({g.m-k for _,k in g.endpoints()})if g else []
                if r==12:special[mode]=join(values)
                if mode=='free'and g:
                    tested.append(n-r)
                    ends.extend(values)
        yield dict(panel=arm,policy=dates,reader=reader,tol=tol,shift=shift,cut=cut,level=level,n=n,
                   allowed=len(tested),denominators=join(tested),Y=join(ends),
                   Y12=special['free'],first10=special.get('first10',''),ranks=special.get('ranks',''))

def previous(checks,out):
    old=Path(checks)
    orig=rows(old/'EXP-C87/summary.csv')
    a=rows(Path(out)/'replica.csv')
    def key(r):return tuple(r[k] for k in 'panel policy reader tol shift cut level'.split())
    reg={key(r):r for r in orig}
    assert len(a)==len(orig)==len(reg)==len(set(map(key,a)))==1080
    diff=[]
    for r in a:
        x=reg[key(r)]
        for k,v in r.items():
            if k in ('denominators','Y','first10','ranks','Y12'):
                if set(v.split('|'))!=set(x[k].split('|')):diff.append((key(r),k,v,x[k]))
            elif v!=x[k]:diff.append((key(r),k,v,x[k]))
    print('Earlier summaries',len(a),'differences',len(diff),diff[:6])
    assert not diff
    oldpx,now=rows(old/'EXP-C87/pixels.csv'),rows(Path(out)/'rectangles.csv')
    def vec(k,t):return {(r['label'],r['tolerance']):tuple(r[i]for i in t.split()) for r in k}
    assert vec(oldpx,'panel first last lower upper test')==vec(now,'arm a b lower upper kind')
    print('PASS all 221 rectangles including time, vertical bounds, and intersection semantics')
    prev={int(r['key']):r for r in rows(old/'EXP-C87/cards.csv')}
    observed=rows(Path(out)/'database.csv')
    assert len(prev)==len(observed)==202
    for rec in observed:
        z=prev[int(rec['tag'])]
        for k,j in [('sex','sex'),('arm','arm'),('cohort','cohort'),('conflict','conflict'),('exit','age')]:
            assert rec[k]==z[j],(rec,k,z[j])
        assert int(rec['latest_clean'])==int(z['valid_age']or 0)
    print('PASS 202 keyed date records')
if __name__=='__main__':
    if sys.argv[1]=='--compare':
        previous(sys.argv[2],sys.argv[3])
    else:
        animals=inputs(sys.argv[1])
        p=readouts()
        t=Path(sys.argv[2])
        dump(t/'replica.csv',scan(animals,p))
        print('PASS 1080 combinations of reading, calendar and group')
