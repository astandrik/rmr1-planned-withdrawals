"""Short certificates and a small saturated-chain illustration, replayed directly."""
import json,sys
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
from fractions import Fraction
from inputs import inputs,select,readouts,H,START,dump
def check(data,panel,open_dates,omit,low,high,dated):
    vals=[]
    for row in data:
        if row['sex']+str(row['arm'])!=panel:continue
        if row['exit']is None or (not dated and row['conflict']):
            t=open_dates[row['tag']];assert row['lower_if_open']<=t<=1296
        else:t=row['exit']
        vals.append(t)
    step=Counter(vals);off=Counter(omit)
    assert off<=step and len(vals)==50 and len(omit)==12 and max(omit)<=1167
    kept=list((step-off).elements())
    shown=[]
    for lab,_,a,b,p,q in select(readouts(),panel):
        readings=[(t,sum(v<=t for v in kept))for t in range(a,b+1)]
        matches=[(t,m)for t,m in readings if p<=Fraction(38-m,38)<=q]
        assert matches
        shown.append((lab,*matches[0]))
    left=sum(min(v,H)-START for v in vals)
    right=left+sum(max(0,H-v)for v in omit)
    assert (left,right)==(low,high)
    return dict(arm=panel,policy='dated'if dated else'loss',holes=open_dates,
                omitted=omit,mean_numerators=[low,high],readings=shown)

def short(data):
    blank={5093:1005,5094:1180,5200:1189}
    common=[860]+[864]*5+[867,966,971,976,1097]
    assert len(common)==11
    masks=[
        check(data,'F1',{},[688,688,689,700,814,815,815,822,868,876,932,932],10740,13101,True),
        check(data,'F2',blank,common+[871],15724,16893,True),
        check(data,'F2',{**blank,5077:580,5167:842},common+[580],15423,16883,False),
        check(data,'F2',{**blank,5077:697,5167:848},common+[593],15546,16993,False)]
    early=sorted(z['exit']for z in data if z['sex']=='F'and z['arm']==2 and z['exit']and not z['conflict'])
    assert sum(x<=848 for x in early)==13 and sum(x<=951 for x in early)==29
    a=early[:13]+[848]+early[20:29]
    ref=50*420-sum(1000-t for t in a)
    assert ref==16907
    save=[697-early[0],716-early[2],754-early[3],848-early[5],951-early[20]]
    assert save==[104,10,32,55,80]
    assert ref+max(save)-(H-max(x for x in early if x<=H))==16993
    return masks

def chain():
    H=10
    dates=(1,2,4,8)
    path=(4,8);target=(1,2);z=H;seq=[]
    def add(extra):
        full=list(path)+list(extra)+[H+1]*(2-len(extra))
        row=tuple(sum(i>t for i in full)for t in range(H))
        w=sum(row)
        if seq and w==seq[-1]['W']:
            assert all(seq[-1]['t'+str(t)]==v for t,v in enumerate(row))
            seq.pop()
        if seq:
            assert seq[-1]['W']==w+1
            assert all(seq[-1]['t'+str(t)]>=v for t,v in enumerate(row))
        assert all(a<=b for a,b in zip(sorted(set(dates)-set(path)),sorted(extra)))
        seq.append(dict(W=w,e=len(extra),x=path[0],y=path[1],**{'t'+str(i):v for i,v in enumerate(row)}))
    add([z])
    while path!=target:
        moves=[(x,y,tuple(sorted((set(path)-{y})|{x})))for x,y in zip(dates,dates[1:])if x not in path and y in path]
        x,y,new=max(moves);assert x<=z
        for t in range(z-1,x-1,-1):add([t])
        z=y;path=new;add([z])
    for t in range(z-1,3,-1):add([t])
    for t in (9,8):add([4,t])
    assert [x['W']for x in seq]==list(range(32,14,-1))
    return seq

if __name__=='__main__':
    t=Path(sys.argv[2])
    m=short(inputs(sys.argv[1]))
    (t/'by_hand.json').write_text(json.dumps(m,indent=2,sort_keys=True)+'\n')
    dump(t/'section.csv',chain())
    print('PASS four labelled-by-age histories, all A readings, block upper certificate and 18-profile illustration')
