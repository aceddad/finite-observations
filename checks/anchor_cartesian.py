"""Degree-one cross-check in ordinary Cartesian coordinates over the rationals.

This test uses actual Legendre polynomials and monomial integrals. It does not
reuse the rank formula or any finite-field arithmetic to decode the target.
"""
import runpy
from pathlib import Path
from collections import defaultdict
from fractions import Fraction as F
from math import comb, factorial
from itertools import permutations

A = runpy.run_path(str(Path(__file__).with_name('anchor_layers.py')))
check = A['check']
zero = (0,0,0)


def combine(terms):
    p=defaultdict(F)
    for f,c in terms:
        for v,w in f.items():
            p[v]+=w*c
    return {v:w for v,w in p.items() if w}


def times(p,q):
    a=defaultdict(F)
    for (i,j,k),x in p.items():
        for (u,v,w),y in q.items():
            a[i+u,j+v,k+w]+=x*y
    return dict(a)


def coord(i,k):
    return tuple(k if j==i else 0 for j in range(3))


def oddprod(n):
    p=1
    for i in range(1,n+1,2):
        p*=i
    return p


def integral(p):
    out=F(0)
    for (i,j,k),x in p.items():
        if i%2 or j%2 or k%2:
            continue
        out+=x*F(oddprod(i-1)*oddprod(j-1)*oddprod(k-1),oddprod(i+j+k+1))
    return out


def field(l, table):
    # [s^a] ((1-s^2) x + i(1+s^2) y + 2 s z)^l
    key=str(l)
    out={}
    for i in range(l+1):
        for j in range(l+1-i):
            k=l-i-j
            num=factorial(l)*2**k//(factorial(i)*factorial(j)*factorial(k))
            r=im=F(0)
            for a in range(i+1):
                for b in range(j+1):
                    s=2*a+2*b+k
                    x,y=table['coefficients'][key][s]
                    w=F(num*comb(i,a)*comb(j,b)*(-1)**a,
                        table['denominator']*table['weights'][key][s])
                    for _ in range(j):
                        x,y=-y,x
                    r+=w*x
                    im+=w*y
            check(im==0,"real Cartesian polynomial")
            if r:out[i,j,k]=r
    check(integral(out)==0,"no constant component")
    return out


def harmonic(l,v):
    # Verify Laplace(v)=0 without the null parametrization.
    out=defaultdict(F)
    for z,t in v.items():
        check(sum(z)==l,"degree")
        for i,c in enumerate(z):
            if c>1:
                p=list(z)
                p[i]-=2
                out[tuple(p)]+=c*(c-1)*t
    return not any(out.values())


def legendre_coord(l,i):
    return {coord(i,l-2*k):F((-1)**k*comb(l,k)*comb(2*l-2*k,l),2**l)
            for k in range(l//2+1)}


def det(a):
    return sum(((-1)**sum(q[i]>q[j] for i in range(3) for j in range(i+1,3)))*
               a[0][q[0]]*a[1][q[1]]*a[2][q[2]] for q in permutations(range(3)))


def run():
    # Unknown probability with atoms along all three positive coordinate axes.
    weights=[F(1,3),F(1,2),F(1,6)]
    w=A['witness'](1)
    r={j:field(j,w) for j in w['bands']}
    check(all(harmonic(j,v) for j,v in r.items()),"harmonics")
    unknown={j:combine((legendre_coord(j,i),weights[i]) for i in range(3))
             for j in [1]+w['bands']}
    rows=[]
    rhs=[]
    for j,k in A['pairs'](1,w['bands']):
        # First slot uses P_1. These columns are the three Cartesian coordinates.
        rows.append([integral(times(times(r[j],r[k]),{coord(i,1):F(1)})) for i in range(3)])
        values=[]
        for t in (F(1,4),F(1,2),F(3,4)):
            def smoothed(l):
                return combine([(unknown[l],1-t),(r.get(l,{}), t/F(2*l+1))])
            values.append(integral(times(times(smoothed(1),smoothed(j)),smoothed(k))))
        rhs.append((2*j+1)*(2*k+1)*(F(4,3)*values[0]-6*values[1]+12*values[2]))
    check(len(rows)==3 and det(rows)!=0,"independent rows")
    sol=[det([[rhs[i] if j==a else rows[i][j] for j in range(3)]
              for i in range(3)])/det(rows) for a in range(3)]
    check(sol==weights,"wrong decoded first moment")
    print("Decoded atomic first moment:",*(str(x) for x in sol))


if __name__=="__main__":
    run()
