"""Build the two primary D event systems directly from the exported tables.

The fixed k values are independently checked by the support calculation.
Do not invoke the singleton equivalence if comparability fails.
"""
import csv
from fractions import Fraction
from math import ceil, floor
from pathlib import Path
import sys

from singletons import build


def read(path):
    with path.open(encoding="utf-8", newline="") as src:
        return list(csv.DictReader(src))


def study(tab):
    db=read(tab/"database.csv")
    boxes=read(tab/"rectangles.csv")
    for arm,k,penult,expected in [("F1",36,35,(14,14,17,14,False)),
                                  ("F2",24,24,(11,7,46,46,True))]:
        roster=[row for row in db if row["cohort"]=="1" and row["sex"]=="F"
                and row["arm"]==arm[-1]]
        assert len(roster)==50
        assert all(int(z["latest_clean"])>1000 for z in roster if not z["exit"])
        dates=tuple(sorted(int(z["exit"]) for z in roster
                           if z["exit"] and int(z["exit"])<=1000))
        fragments=[z for z in boxes if z["arm"]==arm and z["category"]=="A"
                   and z["tolerance"]=="base"]
        hits=[]
        for z in fragments:
            assert z["kind"]=="horizontal"
            lo=ceil(38*(1-Fraction(z["upper"])))
            hi=floor(38*(1-Fraction(z["lower"])))
            assert lo==hi
            a,b=int(z["a"]),int(z["b"])
            if a<=1000:
                assert b<=1000 and not any(a<t<=b for t in dates)
                hits.append((a,b,lo))
        graph=build(dates,1000,k,hits)
        measured=(len(fragments),len(hits),len(graph["ordinary"]),
                  len(graph["guarded"]),graph["separated"])
        assert measured==expected and not graph["graded"]
        i=max(i for i,t in enumerate(graph["days"]) if t<=999)
        assert graph["P"][i]==graph["C"][i]==penult
        # Every guard needs strict slack at day 999, impossible even if
        # the requirement of covering every maximal-survival total is dropped.
        assert graph["guarded"] and all(z[2]<=999 for z in graph["guarded"])
        print("D",arm,"A boxes, pre-H boxes, events, guards, L",measured,
              "empty interiors, fixed penultimate count",penult)


if __name__=="__main__":
    study(Path(sys.argv[1]))
