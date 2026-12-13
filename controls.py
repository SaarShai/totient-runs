"""Positive and negative controls for the exact integer search."""
from subprocess import check_output
from collections import Counter
from math import prod, isqrt
from pathlib import Path
import sys
prog = str(Path(sys.argv[1] if len(sys.argv)>1 else "search").resolve())
X0 = 250000
phi = list(range(X0+2))
for p in range(2, X0+2):
    if phi[p] == p:
        for n in range(p, X0+2,p):
            phi[n]-=phi[n]//p
def direct(X,A,D):
    return [m for m in range(2,X+1,2) if D*phi[m-1] < A*(m-1) and D*phi[m+1] < A*(m+1)]
def checked(X,A,D):
    out = check_output([prog,str(X),"2",str(A),str(D)],text=True)
    assert "unresolved 0" in out
    return sorted(int(line[7:]) for line in out.splitlines() if line.startswith("center "))
n=0
for X in [2,17,34,151,200,899,2048,5011,12260,32768,99999,250000]:
    for A,D in [(1,2),(11,20),(3,5),(13,20),(2,3),(67,100),(69,100),(7,10),(71,100),(3,4),(4,5),(7,8),(19,20)]:
        real = direct(X,A,D)
        trial = checked(X,A,D)
        assert real==trial,(X,A,D,len(real),len(trial),(Counter(real)-Counter(trial)).most_common(1),(Counter(trial)-Counter(real)).most_common(1))
        n+=1
    print("upper center",X,"all 13 cutoffs match, including multiplicities. Last cutoff hit count",len(real))
print(n,"whole-set checks passed")
