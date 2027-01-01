"""Exact certificates for sparse spherical reference layers.

All constructions are in ordinary characteristic zero. To certify that a
Gaussian-integer determinant does not vanish we reduce it modulo 65537,
sending i to 256. A successful reduction is conclusive; failure is not.
Run with --certificate to print a self-contained degree-10 witness.
"""
import sys
import json
from pathlib import Path
from math import comb, isqrt
from itertools import combinations_with_replacement
from random import Random

P=65537
I=256


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def budget(d):
    last = d if d%2 else d-1
    return 1+isqrt(4*(2*last+1)-1)


def pairs(l, bands):
    return [(j,k) for j,k in combinations_with_replacement(bands,2)
            if abs(j-k)<=l<=j+k and (j+k+l)%2==0]


def make_table(bands, seed):
    gen=Random(seed)
    ans={}
    for j in bands:
        v=[[0,0] for _ in range(2*j+1)]
        for a in range(j):
            x,y=gen.randint(-7,7),gen.randint(-7,7)
            sign=(-1)**(j+a)
            v[a]=[x,y]
            v[2*j-a]=[sign*x,-sign*y]
        v[j]=[gen.randint(-7,7),0]
        ans[str(j)]=v
    return ans


def weights(j):
    # The squared sup bound for each null-vector coefficient is
    # 4^j * binom(2j,s) / binom(2j,j). Round its square root upward.
    d=comb(2*j,j)
    out=[]
    for s in range(2*j+1):
        w=1+isqrt((4**j*comb(2*j,s)-1)//d)
        if w%P==0:
            w+=1
        out.append(w)
    return out


def residues(table):
    raw={}
    for key,v in table.items():
        j=int(key)
        check(len(v)==2*j+1 and any(x or y for x,y in v), "size")
        for i,(x,y) in enumerate(v):
            check(isinstance(x,int) and isinstance(y,int) and max(abs(x),abs(y))<=7, "bound")
            sign=(-1)**(j+i)
            check(v[2*j-i]==[sign*x,-sign*y], "reality")
        raw[j]=[(x+I*y)*pow(w,-1,P)%P for (x,y),w in zip(v,weights(j))]
    return raw


def signed_binomial(n):
    return [(-1)**a*comb(n,a)%P for a in range(n+1)]


def row(l,j,k,values):
    # For the two high slots, contract the coefficients of
    # (z-u)^(l+j-k) (z-v)^(l+k-j) (u-v)^(j+k-l) with their coordinates.
    a,b,c=l+j-k,l+k-j,j+k-l
    ca,cb,cc=map(signed_binomial,(a,b,c))
    row=[0]*(2*l+1)
    for p,x in enumerate(ca):
        tmp=[v*values[j][p+c-r]%P for r,v in enumerate(cc)]
        for q,y in enumerate(cb):
            z=sum(v*values[k][q+r] for r,v in enumerate(tmp))
            row[2*l-p-q]+=x*y*(z%P)
    return [v%P for v in row]


def determinant(matrix):
    a=[r.copy() for r in matrix]
    det=1
    for i in range(len(a)):
        j=next((j for j in range(i,len(a)) if a[j][i]),None)
        if j is None:
            return 0
        if j!=i:
            a[i],a[j]=a[j],a[i]
            det=-det
        det=det*a[i][i]%P
        inv=pow(a[i][i],-1,P)
        for j in range(i+1,len(a)):
            scale=a[j][i]*inv%P
            a[j]=[(x-scale*y)%P for x,y in zip(a[j],a[i])]
    return det


def witness(d, seed=7, start=None):
    b=budget(d)
    if start is None:
        start=d+1
    bands=list(range(start,start+b))
    coef=make_table(bands,seed)
    values=residues(coef)
    cert=[]
    for l in range(1,d+1):
        edges=pairs(l,bands)
        s=2*l+1
        check(len(edges)>=s,("shortage",l,len(edges)))
        rows=[row(l,j,k,values) for j,k in edges[:s]]
        det=determinant(rows)
        check(det!=0, ("try another table", d,l))
        cert.append(dict(degree=l,all_pairs=len(edges),selected=edges[:s],det_mod=det))
    return dict(degree=d,bands=bands,prime=P,imaginary_unit=I,
                denominator=160*b*(1+isqrt(2*max(bands))),coefficients=coef,
                weights={str(j):weights(j) for j in bands},tests=cert)


def count_check():
    for d in range(1,2049):
        l=d if d%2 else d-1
        b=budget(d)
        check((b-1)**2//4<2*l+1<=b**2//4,"parity lower bound")
        for t in range(1,min(d,b+1)+1):
            a=sum(b-h for h in range(t%2,min(b,t+1),2))
            check(a>=2*t+1, ("pair count",d,t))
        if d>=b:
            for t in (d-1,d):
                a=sum(b-h for h in range(t%2,b,2))
                check(a>=2*t+1, ("saturated",d,t))


if __name__=="__main__":
    check(I*I%P==P-1 and all(P%k for k in range(2,isqrt(P)+1)), "prime or root")
    if "--certificate" in sys.argv:
        print(json.dumps(witness(10),indent=2))
    else:
        count_check()
        saved = Path(__file__).with_name('anchor10.json')
        if saved.is_file():
            check(json.loads(saved.read_text(encoding="utf8"))==json.loads(json.dumps(witness(10))),
                  "archived witness")
        for d in (1,2,3,4,5,6,7,8,9,10,17):
            w=witness(d)
            if d in (10,17):
                print("D =",d,"bands",w["bands"][0],"to",w["bands"][-1],
                      "determinants:", [t["det_mod"] for t in w["tests"]])
        print("Layer counts through 2048 and selected full-rank witnesses OK")
