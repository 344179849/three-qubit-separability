"""Exact verification of the witness and the constructive branch in S3. Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations, product, permutations
from math import prod

if not __debug__:
    raise RuntimeError("Do not run with -O.")
R = range(16)
sites = (8,4,2,1)
E = [i+j for i,j in combinations(sites,2)]
w = {i:(1 if i==12 else 2 if i in E else 0) for i in R}
K = {(i,j):21*(i==j)-w[i]*w[j] for i in R for j in R}
assert sum(w[i]**2 for i in R) == 21
assert sum(K[i,i] for i in R)==315
for i,j in K:
    assert sum(K[i,k]*K[k,j] for k in R)==21*K[i,j]
assert K[12,3]==-2 and K[5,10]==-4
print("K^2 = 21 K, Tr(K) = 315, K[12,3] = -2, K[5,10] = -4.")
# Construct the real symmetric matrix of the block-positive witness.
W = {(i,j):F(100000*w[i]*w[j]) for i,j in K}
def coherence(i,j,c):
    W[i,j]+=F(c,2)
    W[j,i]+=F(c,2)
for i,j in combinations(sites,2):
    coherence(i,j,-100*w[i+j])
coherence(12,3,-1)
coherence(5,10,1)
W[0,0]+=F(1,40)
W[15,15]+=F(1,50)
for i in E:
    W[i,i]+=F(1,200)
tr=sum(W[i,i] for i in R)
det=sum(W[j,i]*K[i,j] for i,j in K)/21
assert det == -F(53,2100) and tr==2100000+F(3,40)
q0=(-det/15)/(tr/16-det/15)
assert q0>F(1,10**8)
print("Tr(W) =",tr,"Tr(W K/21) =",det,"noise detection for q <",q0)
import csv
with open("Witness200.csv",encoding="ascii",newline="") as f:
    table=list(csv.reader(f))
    assert len(table)==16
    for i in R:
        assert list(map(int,table[i]))==[200*W[i,j] for j in R]
print("Checked 256 witness entries.")
# Verify all matrix entries of the positive-branch construction.
# The eighth-root average kills different weights. For equal weights, the
# exponents of sqrt(L) are even. The local two-site terms are averaged
# over phases by removing unequal excitation numbers as well.
def decomposition(t):
    a=dict(zip(sites,map(F,t)))
    p={i:a[i]**2 for i in sites}
    L=max(min(a[8],a[4]),min(a[2],a[1]))**2
    A=prod(a.values())
    u={s:prod(a[i] for i in sites if i&s) if s in E else F(0) for s in R}
    N=sum(x*x for x in u.values())
    D={(i,j):N*(i==j)-u[i]*u[j] for i,j in K}
    for signs in product((-1,1),repeat=4):
        if prod(signs)!=-1: continue
        v={s:A/L*prod(e/a[i] for i,e in zip(sites,signs) if i&s) for s in R}
        for i,j in D:
            if i.bit_count()==j.bit_count():
                D[i,j]-=v[i]*v[j]*L**i.bit_count()/8
    for i,j,k,l in permutations(sites):
        perm=[i,j,k,l]
        if sum(x<y for x,y in combinations(perm,2))%2:continue
        b,c=i+j,i+k
        D[b,b]-=u[c]**2
        D[c,c]-=u[b]**2
        D[b,c]+=u[b]*u[c]
        D[c,b]+=u[b]*u[c]
        D[i,i]-=u[b]**2
        D[i+j+k,i+j+k]-=u[c]**2
    assert all(x==0 if i!=j or i in E else x>=0 for (i,j),x in D.items())
tests=[t for t in product(range(1,8),repeat=4) if list(t)==sorted(t,reverse=True)]
tests.append((100000,99,F(1,19),F(1,12345)))
tests.extend(permutations((10000,99,F(1,19),F(1,12345))))
for t in tests: decomposition(t)
print("All 256 entries checked for",len(tests),"factorable examples.")

# S1: parameter u is the coefficient of K3 in the centered ray.
for u in [F(0),F(1,7),F(1,5),F(1,4),F(1,3)]:
    P=(1+7*u*u)/8
    x=7*u
    assert x*x == 56*P-7
    q=0 if x<=1 else 1-1/x
    assert (1+7*(1-q)**2*u*u)/8 <= F(1,7)
    if u>=F(1,7):
        assert 1-7*(1-q)*u==0
    assert 1-3*u>=0
assert (1+7*F(1,3)**2)/8==F(2,9)
# S2: Hildebrand's three signed pairings and the physical endpoint.
T=[(i==j)*(k==l)-(i==k)*(j==l)+(i==l)*(j==k)
   for i,j,k,l in product(range(3),repeat=4)]
assert sum(x*x for x in T)==21
assert F(1,16)+F(1,336)==F(11,168)
assert F(1,15)-F(11,168)==F(1,840)
# S3: test the hyperplane identity at rational parameters, including
# the two excluded endpoints. These samples supplement the symbolic proof.
for t in [F(0),F(1,2),F(1),F(399,100),F(4)]:
    for a,b,c in product(range(-3,4),repeat=3):
        e=-2*a-2*b-c
        assert 4*(t*a*b+(a+b)*(c+e)+c*e)==-(4-t)*(a+b)**2-t*(a-b)**2-(c-e)**2
print("S1, S2 and S3 constants and sample identities checked exactly.")
