"""Exact checks of constants. Lean handles the universal quantifiers."""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
import subprocess,sys
if not __debug__:
    raise RuntimeError("Do not run with -O")
pairs = list(combinations(range(1,5),2))
w = {p:(1 if p==(1,2) else 2) for p in pairs}
assert sum(x*x for x in w.values()) == 21
def entry(p,q):
    return int(p==q)-F(w[tuple(sorted(p))]*w[tuple(sorted(q))],21)
assert entry((1,2),(3,4)) == -F(2,21)
assert entry((2,4),(1,3)) == -F(4,21)
trace = 100000*21+F(1,40)+F(6,200)+F(1,50)
cost = F(1,40)+F(5,200)+F(1,50)-F(2,21)
assert trace == F(84000003,40) and cost == -F(53,2100)
e=F(1,10**8)
assert cost < (1-e)*cost+e*trace < 0
print("Linear witness pairing at epsilon=10^-8:",(1-e)*cost+e*trace)
assert F(1,8)+F(1,56)==F(1,7)
assert F(1,4)**2+7*F(3,28)**2==F(1,7)
for n in range(4,25):
    D=2**n
    assert (D-1+e**2)/(D-1+e)**2 < F(1,D-1)
print("Exact checks of the three- and four-qubit constants passed.")
subprocess.run([sys.executable,'check_cuts.py'],cwd=Path(__file__).parent,check=True)
