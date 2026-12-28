"""Independent input derivation. All ages in integer days, all pixel bounds rational."""
from pathlib import Path
import csv, json, sqlite3, collections, hashlib, math
from datetime import date
from fractions import Fraction as Q
from functools import lru_cache
HOME=Path(__file__).resolve().parents[1]
START,H,FINAL,LOCK=580,1000,1296,1167
PANELS=('F1','F2','M1','M2','M2+')
def rows(p):
    with Path(p).open(newline='',encoding='utf8')as f:return list(csv.DictReader(f))
def dump(p,rr):
    p=Path(p); p.parent.mkdir(parents=True,exist_ok=True)
    rr=list(rr)
    with p.open('w',newline='',encoding='utf8')as f:
        w=csv.DictWriter(f,fieldnames=list(rr[0]),lineterminator='\n')
        w.writeheader();w.writerows(rr)
def inputs(raw):
    if str(raw) == "--derived":
        p = HOME / "tables" / "database.csv"
        if hashlib.sha256(p.read_bytes()).hexdigest() != "7767dd3851c57932c554b1ed7cf4663b73aee9633244a2af68217b5c2827ed01":
            raise ValueError("Changed derived ledger")
        return [
            {k: (x if k == "sex" else int(x) if x else None) for k, x in r.items()}
            for r in rows(p)
        ]
    raw=Path(raw).resolve()
    for rec in json.loads((HOME/'inputs/sources.json').read_text()):
        buf=(raw/rec['name']).read_bytes()
        assert len(buf)==rec['bytes']and hashlib.sha256(buf).hexdigest()==rec['sha256'],rec['name']
    desc=rows(raw/'group_description.csv')
    assert desc[0]['Group_Number']=='1'and desc[1]['Group_Number']=='2'and 'Rapamycin diet' in desc[1]['Label']
    c=sqlite3.connect((raw/'mouse_study.db').as_uri()+'?mode=ro&immutable=1',uri=True)
    c.execute('PRAGMA trusted_schema=OFF');c.execute('PRAGMA query_only=ON')
    assert c.execute('SELECT count(*), count(distinct EarTag),count(DOD),count(DeathDetails),count(DeathNotes),count(Necropsy) FROM MouseData').fetchone()==(1000,1000,874,0,0,0)
    tests=collections.defaultdict(lambda:collections.defaultdict(list))
    for i,t,j,z in c.execute('SELECT EarTag,Date,ValueIndex,Value FROM GripStrength'):
        tests[i][date.fromisoformat(t)].append((j,z))
    assert sum(len(g)for v in tests.values()for g in v.values())==6746
    assert len(tests)==1000 and len(set(tests)&{i for i, in c.execute('select EarTag from MouseData')})==964
    items=[]
    for i,sex,g,co,b0,e0 in c.execute('SELECT EarTag,Sex,Group_Number,Cohort_id,DOB,DOD FROM MouseData WHERE Group_Number in (1,2) ORDER BY EarTag'):
        b=date.fromisoformat(b0)
        assert (co==1 and b0=='2021-07-27')or(co==2 and b0=='2021-08-10'and sex=='M'and g==2)
        x=(date.fromisoformat(e0)-b).days if e0 else None
        full=sorted((t-b).days for t,w in tests[i].items() if sorted(j for j,_ in w)==[1,2,3]and all(math.isfinite(z)and z>0 for j,z in w))
        valid=[t for t in full if x is None or t<x]
        conflict=x is not None and any(t>x for t in full)
        last=max(valid,default=0)
        bound=max(START,last)
        if x is not None:assert START<=x<=FINAL
        if x is None:assert last>H
        if co==2:assert x is not None and x<LOCK-14
        items.append(dict(tag=i,sex=sex,arm=g,cohort=co,exit=x,latest_clean=last,
                          conflict=int(conflict),lower_if_open=bound,visits=len(valid)))
    c.close()
    assert len(items)==202 and [i['tag']for i in items if i['conflict']]==[5009,5077,5149,5167]
    assert [i['tag']for i in items if i['cohort']==2]==[5441,5452]
    return items

def calendars(animals,panel,policy='dated'):
    assert panel in PANELS and policy in ('dated','loss')
    fixed={};flex={}
    for row in animals:
        if row['sex']+str(row['arm'])!=panel[:2]or (row['cohort']!=1 and not panel.endswith('+')):continue
        k=row['tag']
        if row['exit']is None or (policy=='loss'and row['conflict']):
            flex[k]=row['lower_if_open']
        else:fixed[k]=row['exit']
    assert len(fixed)+len(flex)==(52 if panel=='M2+' else 50)
    return fixed,flex

def band(panel,label,reader,kind,tol,test,x1,x2,y1,y2):
    p=panel[0]
    # Half-pixel intercepts from labelled outer tick pairs in the source panels.
    width,right,top,height=(1243,1180,Q(197,2),783)if p=='F'else(1305,1280,Q(155,2),812)
    def xday(x):return START+(Q(x)-Q(235,2))*(right-START)/width
    def sy(y):return 1-(Q(y)-top)/height
    return (panel,reader,label,kind,tol,test,math.floor(xday(x1)),math.ceil(xday(x2)),sy(y2),sy(y1))

def readouts(dx=None,dy=None):
    data=[];ff=HOME/'inputs'
    def p(z):return z['panel']+('1'if z['legend']=='None'else '2')
    sg=rows(ff/'segments.csv')
    assert len(sg)==101 and sum(i['confidence']=='A'for i in sg)==62
    for row in sg:
        panel=row['sex']+('1'if row['series']=='None'else '2')
        x,y=Q(row['x_mid']),Q(row['y'])
        for a,b,k in [(2,3,'base'),(5,5,'wide')]if dx is None else [(Q(dx),Q(dy),'custom')]:
            data.append(band(panel,row['id'],'H01',row['confidence'],k,'horizontal',x-a,x+a,y-b,y+b))
    for row in rows(ff/'anchors.csv'):
        if row['normal']!='y'or row['role']not in ('left','right','direct','flat'):continue
        x,y=int(row['x']),int(row['y'])
        w=int(row['read_px'])
        data.append(band(p(row),row['id'],'H04',row['role'],'own','horizontal',x-2,x+2,y-w,y+w))
    for j,row in enumerate(rows(ff/'bands.csv'),2):
        lo,hi=int(row['lower_px']),int(row['upper_px'])
        val,q=int(row['target_px']),int(row['target_radius_px'])
        cross=row['fixed_axis']=='y'
        args=[lo,hi,val-q,val+q]if cross else [val-q,val+q,lo,hi]
        data.append(band(p(row),'band'+str(j),'H04',row['cut'],'own','crossing'if cross else'age_band',*args))
    return data

def select(data,panel,reader='A',tol='base',shift=0):
    for g,r,id_,category,width,test,a,b,p,q in data:
        if g!=panel[:2]:continue
        if r=='H04':
            if 'H4' not in reader:continue
        elif width!=tol or category not in reader.split('_')[0]:continue
        yield id_,test,a+shift,b+shift,p,q

def constraints(boxes,m,hit=True):
    result=[]
    for label,kind,a,b,p,q in boxes:
        # Record retained exits rather than survivors.
        low=m-math.floor(m*q);high=m-math.ceil(m*p)
        if low>high and kind!='crossing':return None,label
        result.append((label,a,b,low,high,hit and kind=='horizontal'))
    return result,None
def pixel_csv(data):
    for p,r,label,k,w,kind,a,b,l,h in data:
        yield dict(arm=p,reader=r,label=label,category=k,tolerance=w,kind=kind,
                   a=a,b=b,lower=str(l),upper=str(h))
if __name__=='__main__':
    import sys
    records=inputs(sys.argv[1]); pixels=readouts()
    dump(Path(sys.argv[2])/'database.csv',records)
    dump(Path(sys.argv[2])/'rectangles.csv',pixel_csv(pixels))
    print('Independent reconstruction',len(records),len(pixels))
    for g in PANELS:
        f,x=calendars(records,g)
        print(g,len(f),len(x),sum(t>H for t in f.values())+len(x),
              sum(min(t,H)-START for t in f.values())+len(x)*(H-START))
