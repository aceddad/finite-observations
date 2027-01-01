"""Independent arithmetic checks for pair-profile.md; standard library only.

For d=2,3 use all answer strings and all question matrices. For larger d,
the note gives analytic bounds. Nothing here assumes exact arithmetic in a
floating-point Gaussian calculation.
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import factorial


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def check_constants():
    def exp_lo(x):
        return sum(x**j / factorial(j) for j in range(14))
    require(sum(F(1, k*k) for k in range(2, 7))+F(1, 6) < F(2, 3), "union tail")
    require(exp_lo(F(9, 5)) > 6 and 72*F(9, 5)-35 < 100, "entropy vs affinity")
    require(exp_lo(F(10, 9)) > 3, "T <= 2")
    require(exp_lo(F(5, 12)) > F(3, 2), "T >= 3")
    require(F(3, 8)*(1-F(1, 64))**2 + F(9, 32) + F(1, 64) < F(2, 3), "d=2")


def names(d):
    m = 1 << d
    c = F(1, 8*m*m)
    return [[F(1,2)-c if y==x else c for y in range(m)] + [F(1,2)-(m-2)*c]
            for x in range(m)]


def parity(d):
    m = 1 << d
    q = F(1, 4*m*m)
    return [[(1-q if (x & a).bit_count()%2==b else q)/m
             for a,b in product(range(m),range(2))] for x in range(m)]


def pair_law(rows, i, j):
    # A binary experiment after grouping all outcomes with the same LR.
    out = Counter()
    for p,q in zip(rows[i],rows[j]):
        out[p/q] += q
    return out


def exhaustive(rows, n):
    # The optimal uniform-prior MAP value, with a separate check on each
    # true input when the decoder splits ties uniformly.
    m = len(rows)
    denominators = {p.denominator for r in rows for p in r}
    scale = max(denominators)
    require(all(scale%q==0 for q in denominators), "common denominator")
    weights = [[int(p*scale) for p in r] for r in rows]
    scores = [F(0) for _ in rows]
    # Ties have the same likelihood on every winning index.
    for outcomes in product(range(len(rows[0])),repeat=n):
        likelihoods = [1]*m
        for y in outcomes:
            for i,r in enumerate(weights):
                likelihoods[i] *= r[y]
        v = max(likelihoods)
        share = F(v, likelihoods.count(v))
        for i,t in enumerate(likelihoods):
            if t==v:
                scores[i] += share
    require(len(set(scores))==1, "uniform-prior value attained for each input")
    return scores[0]/scale**n


def check_case(d):
    m = 1 << d
    a,b = names(d),parity(d)
    for r in a+b:
        require(min(r)>0 and sum(r)==1,"positive normalized rows")
    for i in range(m):
        for j in range(i):
            law = pair_law(a,i,j)
            require(law==pair_law(b,i,j),("unequal binary experiment",i,j))
            win = sum(p*max(lr,1) for lr,p in law.items()) / 2
            require(win==F(3,4)-F(1,8*m*m)>F(2,3),"binary value")
    if d<=3:
        s = [exhaustive(a,1),exhaustive(a,2),exhaustive(b,d),exhaustive(b,d+1)]
        require(s[0]<F(2,3)<s[1] and s[2]<F(2,3)<s[3],s)
        print("d =",d,"MAP A(1,2), B(d,d+1):",*(str(x) for x in s))
    return m*(m-1)//2


if __name__=="__main__":
    check_constants()
    total = sum(check_case(d) for d in range(2,6))
    print("Full-support binary restrictions matched for",total,"pairs")
