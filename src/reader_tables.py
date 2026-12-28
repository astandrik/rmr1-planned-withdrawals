"""Compile the typeset numerical appendix and its direct counterexample checks."""
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter
from itertools import zip_longest,combinations
import json,csv,sys
from inputs import rows

ROOT=Path(__file__).resolve().parents[1]
def tabulate(t):
    db=rows(t/'database.csv')
    px=rows(t/'rectangles.csv')
    raw=rows(ROOT/'inputs/segments.csv')
    first=[r for r in px if r['tolerance']=='base']
    points={r['id']:r for r in raw}
    assert len(points)==len(first)==101
    s=[]
    put=s.append
    def integer(r,key,den):
        v=Q(r[key])*den
        assert v.denominator==1
        return int(v)
    def fractions(r,m):
        return [j for j in range(m+1)if Q(r['lower'])<=1-Q(j,m)<=Q(r['upper'])]
    def den(label):
        row=next(x for x in first if x['label']==label)
        return {m for m in range(38,51)if fractions(row,m)}
    assert den('FK01')=={38,39,40,41} and den('FK05')=={38,43,44,48,49}
    assert den('FR02')=={38,39,40} and den('FR07')=={38,41,43,46,49}
    for arm in ('F1','F2'):
        assert set.intersection(*(den(r['label'])for r in first if r['category']=='A'and r['arm']==arm))=={38}
    put(r'\clearpage\section{Inputs for direct replication}\label{sec:inputs}')
    put(r'All dates are integer ages in days. These are registry exits with unresolved causes. A superscript in parentheses denotes multiplicity. F1 and F2 are female control and rapamycin groups. M1 and M2 are the corresponding male groups. Each has 50 starting records. The variable entries below are additional to the fixed lists within those 50.')
    for p in ('F1','F2','M1','M2'):
        subset=[r for r in db if r['sex']+r['arm']==p and r['cohort']=='1']
        fixed=Counter(int(r['exit'])for r in subset if r['exit'] and r['conflict']=='0')
        put(r'\topic{'+p+' fixed dates in both calendars, '+str(sum(fixed.values()))+' rows}')
        put(', '.join('$'+str(k)+('^{('+str(v)+')}'if v>1 else '')+'$'for k,v in sorted(fixed.items()))+'.')
    put(r'''\topic{Other rows}
In F1 there are no others. F2 has three blanks in $[1005,1296]$ and two dates $826,897$ in D, replaced in L by $[580,1296]$ and $[842,1296]$, respectively. M1 has two blanks in $[1047,1296]$ and M2 has three in that interval. Dates 778 in M1 and 746 in M2 become $[580,1296]$ in L. Each interval permits every integer independently. For the enlarged M2 group add two fixed exits, 678 and 826.
\topic{File identities}
The \href{https://github.com/levfoundation/rmr1/tree/80de8e5edde9597857690c872bdabf52bd8c6652/data}{registry revision} and \href{https://levf.org/rmr-program/rmr1/rmr1-discussion-conclusions/}{panel source} accompany this appendix. The numerical tables that follow use the two specific panel versions identified below. Prefixes are the first 16 hexadecimal characters of SHA-256. The supplement records full checksums.''')
    meta=json.loads((ROOT/'inputs/sources.json').read_text())
    put(r'\begin{center}\small\begin{tabular}{@{}lrl@{}}\toprule Object & Bytes & Hash prefix\\\midrule')
    for r in meta:
        if r['name']=='survival_data.json':continue
        label=r['name'].replace('_',r'\_')
        put(r'\href{'+r['url'].replace('%',r'\%').replace('&',r'\&')+'}{'+label+'} & '+str(r['bytes'])+' & '+r['sha256'][:16]+r'\\')
    put(r'\bottomrule\end{tabular}\end{center}')
    for sex,title,series in [('F','Female','A'),('M','Male','A')]:
        denom=1566 if sex=='F' else 1624
        put(r'\clearpage\subsection{'+title+r' primary readings before denominator selection}\label{sec:read'+sex+'}')
        put(r'Each row gives the fragment, pixel center, inclusive age window and survival numerators over $'+str(denom)+r'$. The last column gives the required retained count for the indicated $m$.')
        groups=[sex+'1',sex+'2']
        if sex=='F':
            put(r'''\begin{center}\small\renewcommand{\arraystretch}{1.05}
\begin{tabular}{@{}lrrrrrrr@{}}
\toprule
ID & $x$ & $y$ & First & Last & $l_y$ & $u_y$ & $R$, $m=38$\\
\midrule''')
        else:
            put(r'''\begin{center}\small\renewcommand{\arraystretch}{1.05}
\begin{tabular}{@{}lrrrrrrr@{}}
\toprule
ID & $x$ & $y$ & First & Last & $l_y$ & $u_y$ & $R$\\
\midrule''')
            put(r'\multicolumn{8}{l}{\emph{Control, $m=38$}}\\')
        for p in groups:
            m=40 if p=='M2'else 38
            if p==groups[1]:
                put(r'\midrule')
                if sex=='M':put(r'\multicolumn{8}{l}{\emph{Rapamycin group, $m=40$ for the enlarged roster}}\\')
            for r in first:
                if r['arm']!=p or r['category']!=series:continue
                lab=r['label'];a=points[lab]
                assert len(fractions(r,m))==1
                vec=[lab,a['x_mid'],a['y'],r['a'],r['b'],integer(r,'lower',denom),
                     integer(r,'upper',denom),fractions(r,m)[0]]
                put(' & '.join(map(str,vec))+r'\\')
        put(r'\bottomrule\end{tabular}\end{center}')
        if sex=='F':
            put(r'''\topic{Two grid intersections}
FK and FR denote F1 and F2. For a candidate $m$ there must be an integer $j$ with $l_y m\le1566j\le u_y m$. On $38\le m\le50$, FK01 allows $\{38,39,40,41\}$ and FK05 allows $\{38,43,44,48,49\}$. FR02 permits $\{38,39,40\}$ and FR07 permits $\{38,41,43,46,49\}$. Each intersection forces 38. The date masks in Section~\ref{sec:witness} give sufficiency for the A hits. The grid alone could not do so.''')
        else:
            put(r'\noindent\small MK and MR denote M1 and M2. See Section~\ref{sec:male} for the MR12 contradiction.\normalsize')
    put(r'''\clearpage\subsection{Additional fragments and sparse reading}\label{sec:sparse}
The B fragments use the same center and pixel tolerances as A. Their codes use the same arm letters. Apply the transformations in Section~\ref{sec:read} to obtain the exact windows. Each triple is an identifier followed by the two pixel coordinates.
\begin{center}\small
\begin{tabular}{@{}lrr@{\qquad}lrr@{\qquad}lrr@{}}
\toprule
ID & $x$ & $y$ & ID & $x$ & $y$ & ID & $x$ & $y$\\\midrule''')
    extra=[points[r['label']]for r in first if r['category']=='B']
    assert len(extra)==39
    for j in range(13):
        vec=[]
        for k in (j,j+13,j+26):
            q=extra[k];vec.extend([q['id'],q['x_mid'],q['y']])
        put(' & '.join(vec)+r'\\')
    put(r'''\bottomrule\end{tabular}\end{center}
The sparse reading below uses the arm code, age window and numerator pair, over 1,566 for females and 1,624 for males. H means a horizontal hit, A an age band, C a crossing. A and C must bracket the fraction interval, so $Y_u\ge p$ and $Y_v\le q$ for ages $[u,v]$ and fractions $[p,q]$. For A additionally require $\lceil mp\rceil\le\lfloor mq\rfloor$. No such grid test applies to C.
\begin{center}\small
\begin{tabular}{@{}llrrr@{}}
\toprule
Arm & Test & First & Last & Numerators\\\midrule''')
    sparse=[r for r in px if r['reader']=='H04']
    assert len(sparse)==19
    for r in sorted(sparse,key=lambda r:(r['arm'],r['a'],r['label'])):
        denom=1566 if r['arm'][0]=='F'else 1624
        kind={'horizontal':'H','age_band':'A','crossing':'C'}[r['kind']]
        a,b=integer(r,'lower',denom),integer(r,'upper',denom)
        put(' & '.join([r['arm'],kind,r['a'],r['b'],str(a)+'--'+str(b)])+r'\\')
    put(r'\bottomrule\end{tabular}\end{center}')
    return '\n'.join(s)+'\n'
if __name__=='__main__':
    p=Path(sys.argv[1])
    Path(sys.argv[2]).write_text(tabulate(p))
    print('PASS 25 and 37 primary pre-denominator boxes, 39 extra fragments, 19 sparse constraints')
