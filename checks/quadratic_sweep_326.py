"""Exact two-sided quadratic envelopes and simultaneous second bits.

Run with Python 3.11+, without input files. Default checks m = 1,...,64.
No search for polynomials. All arithmetic on scores and gaps is integral.
"""
from math import isqrt
from sys import argv


def table(m):
    h = m - 1
    rows = [(0, 0, 0)]
    if h:
        for j in range(1, h):
            a, b, c = rows[-1]
            rows.append((a + (2*m - 2*j - 1)**2 - 4*h*h, b + 8*h, c - 4))
        rows.append((1 - 6*h, 2, 0))
    cols = [None]*m
    L = 4*h if h else 1
    for i, (a, b, c) in enumerate(rows):
        cols[(i+1) % m] = a + b*L + c*L*L, -b - 2*c*L, c
    return rows, cols


def labels(C, n):
    res = []
    for t in range(n):
        scores = [a+b*t+c*t*t for a,b,c in C]
        v = max(scores)
        assert scores.count(v) == 1
        res.append(scores.index(v))
    return res


def buckets(A, m):
    t = [[] for _ in range(m)]
    for i, a in enumerate(A):
        t[a].append(i)
    assert all(t)
    return t


def test(m):
    h = m-1
    n = 4*h+1 if h else 2
    rows, cols = table(m)
    R = isqrt(max(a*a+b*b+c*c for a,b,c in rows+cols))+1
    A, B = labels(rows,n), labels(cols,n)
    if h:
        assert A == [min(h-1,max(0,h-abs(i-h))) if i<3*h else h for i in range(n)]
        assert B == [(x+1) % m for x in reversed(A)]
    # Compute the actual restricted row and column profiles independently.
    decisions = 0
    Xs, Ys = buckets(A,m),buckets(B,m)
    for X in Xs:
        for Y in Ys:
            U = [tuple(x>=y for y in Y) for x in X]
            V = [tuple(x>=y for x in X) for y in Y]
            assert len(set(U))<=2 and len(set(V))<=2
            judge = {}
            for x, u in zip(X,U):
                for y, v in zip(Y,V):
                    assert judge.setdefault((u,v),x>=y)==(x>=y)
                    decisions += 1
    assert decisions==n*n
    return n, R, ''.join(map(str,A)), ''.join(map(str,B))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    bound = int(argv[1]) if len(argv)>1 else 64
    for m in range(1,bound+1):
        n, R, A, B = test(m)
        if m<=5:
            print(m, n, R, A, B)
    print("verified m = 1 ..", bound)
