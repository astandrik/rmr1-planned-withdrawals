"""Read only: audit the segment coordinates against the exact decoded source panels.
This is a color and location check, not blind redigitization or legend validation."""
from PIL import Image
from pathlib import Path
import csv,hashlib,json,sys,statistics,math
here=Path(__file__).resolve().parents[1]

def pixel(orange,rgb):
    r,g,b=rgb
    if orange:return r-b>=62 and r-g>=26 and g-b>=18
    return b-r>=68 and b-g>=40 and g-r>=14

def run(raw,dest):
    images={}
    for i in json.loads((here/'inputs/sources.json').read_text()):
        if not i['name'].endswith('.jpg'):continue
        f=Path(raw)/i['name']
        if hashlib.sha256(f.read_bytes()).hexdigest()!=i['sha256']:raise ValueError(f.name)
        images[i['name'][-5]]=Image.open(f).convert('RGB')
    assert images['F'].size==(1525,996) and images['M'].size==(1526,997)
    checks=[]
    with (here/'inputs/segments.csv').open()as h:
        for q in csv.DictReader(h):
            x=int(q['x_mid']);y=float(q['y'])
            orange=q['series']=='Rapamycin'
            rgb=images[q['sex']].getpixel
            # Use only the three center columns and the closest run containing
            # the rounded ordinate. Tails visible off the center are not inferred.
            mids=[];sizes=[]
            for j in range(x-1,x+2):
                i=math.floor(y+.5)
                if not pixel(orange,rgb((j,i))):continue
                a=b=i
                while a>0 and pixel(orange,rgb((j,a-1))):a-=1
                while b+1<images[q['sex']].height and pixel(orange,rgb((j,b+1))):b+=1
                sizes.append(b-a+1);mids.append((a+b)/2)
            mid=statistics.median(mids)if mids else None
            delta=(mid-y)if mids else None
            checks.append(dict(id=q['id'],grade=q['confidence'],x=x,y=y,matched=len(mids),median=mid,
                               median_width=statistics.median(sizes)if mids else None,delta=delta))
    with (Path(dest)/'pixel_check.csv').open('w',newline='') as g:
        w=csv.DictWriter(g,fieldnames=list(checks[0]),lineterminator='\n');w.writeheader();w.writerows(checks)
    for grade in ('A','B'):
        sample=[r for r in checks if r['grade']==grade]
        print(grade,len(sample),'all three',sum(r['matched']==3 for r in sample),'within 1.5 pixels',
              sum(r['matched']>0 and abs(r['delta'])<=1.5 for r in sample),'flagged',
              [(r['id'],r['delta'])for r in sample if not r['matched']or abs(r['delta'])>1.5])
    for i in ('FK05','FK12','FK14','FK16'):
        r=next(r for r in checks if r['id']==i)
        print(i,r['median'],r['delta'])
        assert r['matched']==3 and abs(r['delta'])<=1.5
if __name__=='__main__':run(*sys.argv[1:])
