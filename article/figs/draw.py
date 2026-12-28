"""Article figures. Regenerate with the run tables in ../../tables."""
from pathlib import Path
from fractions import Fraction as F
import os,csv
os.environ['MPLBACKEND']='Agg'
os.environ['SOURCE_DATE_EPOCH']='1798464300'
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
from matplotlib.colors import ListedColormap
import orx_figstyle as st
st.use_style()
plt.rcParams.update({'svg.hashsalt':'rmr1-conditional-v1','font.size':8.4,'axes.labelsize':8.6,
                     'xtick.labelsize':8,'ytick.labelsize':8,'axes.labelpad':4})
ink='#152F42';slate='#445D70';shade='#E6EFF3';green='#006864'
blue=st.PALETTE['blue'];red=st.PALETTE['red'];orange=st.PALETTE['orange']
base=Path(__file__).resolve().parent
root=base.parents[1]
def records(stem):
    with (root/'tables'/(stem+'.csv')).open()as f:return list(csv.DictReader(f))
def export(fig,stem):
    for ax in fig.axes:
        ax.tick_params(colors=ink);ax.xaxis.label.set_color(ink);ax.yaxis.label.set_color(ink)
        for side in ['left','bottom']:ax.spines[side].set_color(slate)
    st.save(fig,str(base/stem))
def axes(box,h):
    f=plt.figure(figsize=(st.TEXT,h))
    return f,f.add_axes(box)

def comparison():
    data={r['case']:r for r in records('differences')}
    design={(r['group'],r['rule']):r for r in records('design') if r['policy']=='loss'}
    def bare(m):
        a,b=design['F1',m],design['F2',m]
        return ((int(b['low'])-int(a['high']))/50,(int(b['high'])-int(a['low']))/50)
    def line(r,m):
        a=data['F2.loss.'+r+'.0.'+m+'.oct.hit']
        return tuple(float(F(a['mean_'+k]))for k in ('min','max'))
    lines=[('No readings',bare('free')),('Sparse reading',line('H4.own','free')),
           ('Primary reading',line('A.base','free')),('All readings',line('AB_H4.base','free')),
           ('Timing only',bare('delayed')),('Primary + timing',line('A.base','delayed'))]
    fig,ax=axes([.22,.196,.746,.766],2.57)
    ax.set_xlim(-15,188);ax.set_ylim(-.61,len(lines)-.38)
    ax.grid(False);ax.xaxis.grid(True,color='#d9e3e8')
    ax.axvline(0,c=slate,lw=.8)
    ax.axhline(1.5,c='#b3c1c6',ls=(0,(2,2)),lw=.7)
    for i,(label,(a,b)) in enumerate(lines[::-1]):
        c=blue if i>1 else red
        ax.plot([a,b],[i,i],color=c,lw=2.0,solid_capstyle='round',
                marker='o' if i>1 else 's',ms=4.4)
        for x,xp,align in [(a,-4,'right'),(b,4,'left')]:
            ax.annotate(f'{x:.2f}',(x,i),xytext=(xp,0),textcoords='offset points',
                        va='center',ha=align,fontsize=8.1,color=ink,
                        bbox=dict(fc='white',ec='none',pad=.45))
    ax.set_yticks(range(len(lines)),[s for s,_ in lines[::-1]])
    ax.tick_params(axis='y',length=0)
    ax.spines['left'].set_visible(False)
    ax.set_xticks([0,30,60,90,120,150,180]);ax.set_xlabel('Difference in mean days lived, rapamycin group minus control')
    export(fig,'comparison')

def chain():
    y=records('section')
    arr=np.array([[int(r['t'+str(k)])for k in range(10)] for r in y])
    values=[int(r['W'])for r in y]
    fig,ax=axes([.101,.184,.735,.742],3.13)
    colors=['#f1f5f5','#ccdfec','#82b8d8','#307fac','#123d5b']
    ax.grid(False)
    for j,line in enumerate(arr):
        for i,v in enumerate(line):
            ax.add_patch(Rectangle((i-.495,j-.483),.99,.966,fc=colors[v],ec='none'))
            ax.text(i,j,str(v),ha='center',va='center',fontsize=7.3,color='white' if v>=3 else ink)
    ax.set_xlim(-.5,9.5);ax.set_ylim(len(y)-.5,-.5)
    ax.set_xticks(range(10));ax.set_xlabel('Day')
    ticks=[0,2,4,6,8,10,12,14,15,16,17]
    ax.set_yticks(ticks,[str(values[j])for j in ticks])
    ax.set_ylabel('Total days lived')
    ax.tick_params(axis='both',length=0)
    for sp in ax.spines.values():sp.set_visible(False)
    split=sum(int(v['e'])==1 for v in y)
    ax.axhline(split-.5,color=red,lw=1.45)
    for start,stop,text,c in [(-.4,split-.64,'0 or 1',blue),(split-.34,len(y)-.52,'0 only',red)]:
        ax.plot([9.69]*2,[start,stop],lw=1.7,c=c,clip_on=False)
        ax.text(9.9,(start+stop)/2,text,ha='left',va='center',fontsize=8.1,color=ink)
    ax.text(9.95,-1.10,'Survivors',ha='center',va='bottom',fontsize=7.9,color=ink)
    export(fig,'section')

def support():
    fig=plt.figure(figsize=(st.TEXT,3.31))
    for j,(g,c,name)in enumerate(zip(('F1','F2'),(blue,red),('Control','Rapamycin group'))):
        src=[r for r in records('joint') if r['case']==g+'.dated.A.base.0.free.oct.hit']
        top=src[-1]
        y=[int(v['s'])for v in src]
        lx=.113+.488*j
        ax=fig.add_axes([lx,.48,.368,.406])
        ax.grid(False);ax.xaxis.grid(True)
        for r in src:
            s=int(r['s']);lo=int(r['lo'])/50;hi=int(r['hi'])/50
            if r==top:
                ax.plot([lo,hi],[s,s],c=ink,lw=2.1,marker='|',ms=5)
            else:ax.plot([lo,hi],[s,s],color=c,lw=2.5,solid_capstyle='butt')
        ax.set_ylim(min(y)-.8,max(y)+.8)
        ax.set_xlim((208,268)if not j else (309,342))
        ax.set_xticks([210,225,240,255] if not j else [310,320,330,340])
        ax.set_yticks([2,5,8,11,14] if not j else [15,18,21,24,26])
        ax.set_xlabel('Mean days lived')
        ax.set_ylabel('Survivors past day 1,000')
        ax.text(0,1.065,'('+('ab'[j])+')   '+name,color=ink,weight='bold',fontsize=9,
                transform=ax.transAxes,va='bottom')
        detail=fig.add_axes([lx,.153,.368,.081]);detail.grid(False);detail.set_ylabel("s = "+top["s"],rotation=0,labelpad=12,va="center",fontsize=7.5)
        detail.set_ylim(0,1);detail.set_yticks([])
        for sp in detail.spines.values():sp.set_visible(False)
        l,u=int(top['lo']),int(top['hi']);detail.set_xlim(l-.5,u+.5)
        detail.add_patch(Rectangle((l-.5,.13),u-l+1,.74,fc=ink,ec='none'))
        for run in top['runs'].split('|'):
            a,b=map(int,run.split(':'))
            detail.add_patch(Rectangle((a-.5,.13),b-a+1,.74,fc=shade,ec='none'))
        detail.set_xticks([l,(l+u)//2,u],[f'{x:,}'for x in (l,(l+u)//2,u)])
        detail.set_xlabel('Total days at '+top['s']+' survivors')
        detail.tick_params(length=1)
        gaps=(u-l+1)-int(top['support'])
        detail.text(0,1.15,f'{gaps} missing totals',fontsize=8.3,weight='bold',color=ink,
                    va='bottom',ha='left',transform=detail.transAxes)
    export(fig,'support')

def schedules():
    fig,ax=axes([.108,.2,.85,.649],2.6)
    a=[r for r in records('budgets')if 8<=int(r['budget'])<=24]
    x=[int(r['budget'])for r in a]
    ax.grid(False);ax.yaxis.grid(True)
    ax.axhline(0,c=ink,lw=.85)
    ax.axvline(12,c=slate,lw=.75,ls=(0,(3,3)))
    for key,col,name,fmt in [('LminusFour',blue,'Four rounded readings','o-'),
                              ('Lminus',red,'No readings','s--')]:
        y=[int(r[key])/50 for r in a]
        ax.plot(x,y,fmt,lw=1.3,ms=3.3,c=col,label=name)
    ax.set_xticks(x[::2]);ax.set_xlim(7.65,24.35)
    ax.set_yticks([-40,0,40,80]);ax.set_ylim(-58,84)
    ax.set_xlabel('Upper limit on the number withdrawn, per group of 50')
    ax.set_ylabel('Lower bound (days)')
    ax.legend(ncols=2,loc='lower center',bbox_to_anchor=(.5,1.01),fontsize=8.2,handlelength=2.2)
    export(fig,'budget')
if __name__=='__main__':
    comparison();chain();support();schedules()
