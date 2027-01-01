"""Finite exact checks of ingredients in dimension.md. No third-party modules."""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial


def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


def invertible(rows):
    a = [list(row) for row in rows]
    for j in range(len(a)):
        p = next((i for i in range(j,len(a)) if a[i][j]), None)
        if p is None:
            return False
        a[j],a[p] = a[p],a[j]
        for i in range(j+1,len(a)):
            q = a[i][j] / a[j][j]
            for k in range(j,len(a)):
                a[i][k] -= q*a[j][k]
    return True


def matrices(d):
    # Origin and signed axes in the cubic image (x_1^3, ..., x_d^3).
    x = [(0,)*d]
    for j,s in product(range(d),[-1,1]):
        x.append(tuple((s if i==j else 0)**3 for i in range(d)))
    k = len(x)
    # q is the least integer with exp(q/4) >= k, certified by Taylor sums.
    for q in range(1,30):
        z = F(q,4)
        lo = sum(z**i/factorial(i) for i in range(32))
        hi = lo + z**32/factorial(32)/(1-z/33)
        require(lo >= k or hi < k, "insufficient Taylor precision")
        if lo >= k:
            break
    else:
        raise ValueError("q out of range")
    b = [[F(4-sum((z-w)**2 for z,w in zip(u,v)),4)**q for v in x] for u in x]
    for i,row in enumerate(b):
        require(row[i]==1 and sum(row)<2, ("diagonal dominance",i))
    require(invertible(b) and k<=comb(d+6*q,d), ("rank",d))


def code(d):
    # Greedy inclusion, Hamming distance >= d/4. Removed balls cover the cube.
    r = (d-1)//4
    ball = [i for i in range(1<<d) if i.bit_count()<=r]
    free = set(range(1<<d))
    selected = []
    for x in range(1<<d):
        if x in free:
            selected.append(x)
            free.difference_update(x^b for b in ball)
    require(not free and len(ball)*len(selected) >= 1<<d,"cover")
    require(all(4*(x^y).bit_count()>=d for i,x in enumerate(selected) for y in selected[:i]),
            ("distance",d))
    # e^(1/8) < 1/(1-1/8) = 8/7. Check directly for these dimensions.
    require(len(selected) >= F(8,7)**d, ("code size",d))
    return len(selected)


def scales():
    # For the three component densities the exact scalar identity is
    # H^2 / ||p-q||^2 = 1/[2(sqrt(p)+sqrt(q))^2]. Test rational square inputs.
    for s,t in product(range(6,30),repeat=2):
        p,q = F(s,16)**2,F(t,16)**2
        h = F(s-t,16)**2/2
        require((p-q)**2/27 <= h <= (p-q)**2,"density metric")
    # Affine dimension one admits arbitrarily many candidates but only
    # O(1) neighbours at each multiple of the closest spacing on a line.
    for n in range(2,35):
        for i in range(n):
            distances = sorted(abs(i-j) for j in range(n))
            require(all(k<=2*r+1 for k,r in enumerate(distances,1)),"line count")


if __name__ == "__main__":
    for d in range(1,8):
        matrices(d)
    scales()
    print("Cubic image rank checks through d=7; sign codes d=1..12:",
          *(code(d) for d in range(1,13)))
