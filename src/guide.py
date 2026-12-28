"""Build the self-contained Russian reader from the run tables. No third-party assets."""
from pathlib import Path
import csv,json
from fractions import Fraction
base=Path(__file__).resolve().parents[1]
def rows(k):
    with (base/'tables'/(k+'.csv')).open()as f:return list(csv.DictReader(f))

def order_demo():
    """Derive the small example independently of the graph constructor."""
    from itertools import combinations
    from bisect import bisect_right
    dates=(1,3,5,6,6,8,8)
    rows={x for x in combinations(dates,3)
          if any(bisect_right(x,i)==1 for i in (5,6))}
    assert len(rows)==10
    times=[sorted({x[r] for x in rows}) for r in range(3)]
    start=tuple(ts[-1] for ts in times)
    finish=tuple(ts[0] for ts in times)
    demo={}

    def visit(x,word,steps):
        if x==finish:
            demo[word]=steps
            return
        for r,ts in enumerate(times):
            j=ts.index(x[r])
            if not j:
                continue
            a,b=ts[j-1],x[r]
            y=x[:r]+(a,)+x[r+1:]
            if y not in rows:
                continue
            p=dict(row=x,rank=r+1,dest=a,src=b,next=y,test='skip')
            if a+1<b<8:
                shifted=x[:r]+x[r+1:]+(8,)
                window=[bisect_right(shifted,t) for t in (5,6)]
                slack=all(bisect_right(x,t)>bisect_right(start,t) for t in range(b,8))
                p.update(shift=shifted,window=window,
                         test='ok' if shifted in rows else ('jump' if slack else 'tight'))
                assert (p['test']=='ok')==(slack and 1 in window)
            visit(y,word+str(r+1),steps+[p])

    visit(start,'',[])
    assert set(demo)=={'11123','11213','11231','12113','12131','12311'}
    for w,seq in demo.items():
        first=next((i for i,p in enumerate(seq) if p['test'] in ('tight','jump')),None)
        if first is not None:
            demo[w]=seq[:first+1]
    assert {w for w,x in demo.items() if x[-1]['test']=='jump'}=={'12131','12311'}
    assert {w for w,x in demo.items() if x[-1]['test'] in ('skip','ok')}=={'12113'}
    return demo


def display():
    estimates={}
    for pol in ('dated','loss'):
        table=[r for r in rows('differences') if r['case'].startswith('F2.'+pol+'.')]
        for key in ('A.base.0.free','A.base.0.delayed','A.base.0.strict','A.base.0.ranks',
                    'H4.own.0.free','AB_H4.base.0.free'):
            item=next(r for r in table if r['case']=='F2.'+pol+'.'+key+'.oct.hit')
            k=pol+'-'+key
            estimates[k]=None if not item['mean_min'] else [float(Fraction(item[f]))for f in ['mean_min','mean_max']]
        bare=rows('design')
        for mode in ('free','delayed'):
            a,b=[r for r in bare if r['policy']==pol and r['rule']==mode and r['group'].startswith('F')]
            estimates[pol+'-none.'+mode]=[(int(b['low'])-int(a['high']))/50,(int(b['high'])-int(a['low']))/50]
    support={}
    for arm in ('F1','F2'):
        which=arm+'.dated.A.base.0.free.oct.hit'
        r=[i for i in rows('joint')if i['case']==which]
        support[arm]={int(item['s']):[list(map(int,q.split(':'))) for q in item['runs'].split('|')]for item in r}
    budgets={r['budget']:[int(r[k])/50 for k in ['Lminus','LminusFour','weak','weakFour']] for r in
             rows('budgets') if 7<=int(r['budget'])<=24}
    atlas={}
    for arm in ('F1','F2'):
        series=[x for x in rows('common') if x['arm']==arm]
        initial=list(map(int,series[0]['exits_before_H'].split('|')))
        days=[50-sum(t<=a for t in initial)for a in range(580,1000)]
        assert sum(days)==int(series[0]['W'])
        atlas[arm]=dict(first=days,high=int(series[0]['W']),delta=[
            int(x['day_changed'])-580 for x in series[1:]],eligible=[
            int(x['smax']) for x in series])
    body=(base/'src'/'reader.html').read_text()
    data=json.dumps(dict(estimates=estimates,support=support,budgets=budgets,atlas=atlas,demo=order_demo()),
                    ensure_ascii=False,separators=(',',':'))
    assert body.count('@@NUMBERS@@')==1 and '<'not in data
    return body.replace('@@NUMBERS@@',data)
if __name__=='__main__':
    import sys
    target=Path(sys.argv[1]) if len(sys.argv)>1 else base/'guide-ru.html'
    target.write_text(display())
