"""Alternate arithmetic for the cross-arm support on the primary female rows.
Use direct bit shifts rather than interval-pair Minkowski sums."""
from pathlib import Path
from collections import defaultdict
import csv
import sys
a=Path(sys.argv[1])
def read(s):
    with (a/(s+'.csv')).open()as h:return list(csv.DictReader(h))
def values(s):
    return {v for w in s.split('|')for x,y in [map(int,w.split(':'))]for v in range(x,y+1)}
def bits(a):
    return sum(1<<x for x in a)
numpairs=0
for pol in ['dated','loss']:
    for timing in ['free','delayed','strict']:
        suffix='.'+pol+'.A.base.0.'+timing+'.oct.hit'
        grp={arm:{int(r['s']):values(r['runs'])for r in read('joint')if r['case']==arm+suffix}
             for arm in ['F1','F2']}
        left={i:bits(q) for i,q in grp['F2'].items()}
        expect={int(r['survivor_difference']):bits(values(r['runs']))for r in read('contrasts')if r['case']=='F2'+suffix}
        allsets=defaultdict(int)
        for a1,v in grp['F1'].items():
            for a2,w in left.items():
                numpairs+=len(v)*len(grp['F2'][a2])
                line=0
                for x in v:line|=w>>x
                allsets[a2-a1]|=line
        assert allsets==expect
        print(pol,timing,'exact paired values',sum(v.bit_count()for v in allsets.values()))
print('PASS projected',numpairs,'arm pair combinations, six primary choices')
