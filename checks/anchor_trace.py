"""Certify the inverse-frame trace of the public degree-10 reference.

All bounds use rational products. Floats propose an approximate inverse, then
an exact row-sum residual gives a relative certificate by similarity to a
symmetric matrix. Requires the standard library only.
"""
from pathlib import Path
from fractions import Fraction as F
from math import comb, factorial, lcm, isqrt
import json
import runpy

ROOT = Path(__file__).parent
a = runpy.run_path(str(ROOT/'anchor_layers.py'))
check = a["check"]
pairs = a["pairs"]


def b2(j,t):
    return F(4**j*comb(2*j,t),(2*j+1)*comb(2*j,j))


def normalization(l,j,k):
    """Squared Frobenius norm of the stripped null-vector contraction."""
    s=(l+j+k)//2
    num=(2*l+1)*(2*j+1)*(2*k+1)*factorial(2*s+1)
    den=16**s
    for m in (l,j,k):
        num*=factorial(2*s-2*m)
        den*=factorial(m)**2
    return F(num,den)


def entries(l,j,k):
    abc=l+j-k,l+k-j,j+k-l
    x,y,z=([(-1)**t*comb(q,t) for t in range(q+1)] for q in abc)
    for p,xp in enumerate(x):
        for q,yq in enumerate(y):
            for r,zr in enumerate(z):
                yield 2*l-p-q, p+abc[2]-r, q+r, xp*yq*zr


def exact_row(l,j,k,c,scale):
    real,imag=[0]*(2*l+1),[0]*(2*l+1)
    for t,x,y,w in entries(l,j,k):
        a,b=c[j][x]
        e,f=c[k][y]
        real[t]+=w*(a*e-b*f)
        imag[t]+=w*(a*f+b*e)
    for i in range(l+1):
        sign=(-1)**(l+i)
        check((real[2*l-i],imag[2*l-i])==(sign*real[i],-sign*imag[i]),"row conjugacy")
    vec=real[:l]+imag[:l]+[real[l]]
    den=scale[j]*scale[k]
    coeff=F(1 if j==k else 2,den**2)/normalization(l,j,k)
    return vec,coeff


def normalized_data(l, rows):
    n=2*l+1
    gram=[[0]*n for _ in range(n)]
    common=lcm(*(c.denominator for _,c in rows))
    for v,c in rows:
        scalar=int(common*c)
        for i in range(n):
            for j in range(n):
                gram[i][j]+=v[i]*v[j]*scalar
    d=[b2(l,i)/2 for i in range(l)]*2 + [b2(l,l)]
    # Diagonal congruence with rational factors of roughly equal scale.
    scale=[max(1,isqrt(int(x))) for x in d]
    h=lcm(*scale)
    scaled=[[gram[i][j]*(h//scale[i])*(h//scale[j]) for j in range(n)] for i in range(n)]
    return scaled,common*h*h,[w/t**2 for w,t in zip(d,scale)]


def inverse_proposal(g,den):
    n=len(g)
    aug=[[x/den for x in row]+[float(i==j) for j in range(n)] for i,row in enumerate(g)]
    for i in range(n):
        pivot=max(range(i,n),key=lambda j:abs(aug[j][i]))
        aug[i],aug[pivot]=aug[pivot],aug[i]
        c=aug[i][i]
        aug[i]=[v/c for v in aug[i]]
        for j in range(n):
            if i!=j:
                c=aug[j][i]
                aug[j]=[x-c*y for x,y in zip(aug[j],aug[i])]
    return [[F((aug[i][n+j]+aug[j][n+i])/2) for j in range(n)] for i in range(n)]


def certify(l,rows):
    g,den,d=normalized_data(l,rows)
    n=len(d)
    inv=inverse_proposal(g,den)
    u=lcm(*(v.denominator for row in inv for v in row))
    r=[[int(v*u) for v in row] for row in inv]
    err=max(sum(abs(u*den*(i==j)-sum(r[i][k]*g[k][j] for k in range(n)))
                for j in range(n)) for i in range(n))
    delta=F(err,u*den)
    check(delta < F(1,10000),("inverse residual",l,float(delta)))
    tr=sum(d[i]*r[i][i] for i in range(n))/u
    energy=sum(F(n*g[i][i],den)/d[i] for i in range(n))
    return tr/(1+delta),tr/(1-delta),energy,delta


def normalization_check():
    for j in range(1,6):
        for k in range(j,6):
            for l in range(k-j,j+k+1,2):
                raw={}
                for t,x,y,w in entries(l,j,k):
                    key=t,x,y
                    raw[key]=raw.get(key,0)+w
                s=sum(F(w*w)/(b2(l,t)*b2(j,x)*b2(k,y)) for (t,x,y),w in raw.items())
                check(s==normalization(l,j,k),("basis",l,j,k))


def stats(w):
    c,scale={},{}
    energy=F(0)
    for j in w["bands"]:
        weights=w["weights"][str(j)]
        coef=w["coefficients"][str(j)]
        den=lcm(*weights)
        c[j]=[(x*(den//d),y*(den//d)) for (x,y),d in zip(coef,weights)]
        scale[j]=den*w["denominator"]
        energy+=sum(F(x*x+y*y,scale[j]**2)*b2(j,t) for t,(x,y) in enumerate(c[j]))
    results=[]
    for l in range(1,w["degree"]+1):
        rows=[exact_row(l,j,k,c,scale) for j,k in pairs(l,w["bands"])]
        # Both comparisons use the two slot orders for unequal high degrees.
        full=certify(l,rows)
        sub=certify(l,rows[:2*l+1])
        results.append((full,sub))
    check(sum(x[0][2] for x in results)<=energy**2,"projection energy")
    return energy,results



def checked_frame(w):
    bands=list(range(11,20))
    check(w['bands']==bands and w['degree']==10,"wrong frequency support")
    check(w['denominator']>0 and type(w['denominator']) is int,"denominator")
    for j in bands:
        coef=w["coefficients"][str(j)]
        check(w["weights"][str(j)]==a["weights"](j),"basis weights")
        check(len(coef)==2*j+1 and any(x or y for x,y in coef),"occupied degree")
        for s,(x,y) in enumerate(coef):
            sign=(-1)**(j+s)
            check(type(x) is int and type(y) is int,"coefficients")
            check(coef[2*j-s]==[sign*x,-sign*y],"real function")
    e,r=stats(w)
    # Evaluation norm on the direct sum, squared, is the dimension.
    check(e*sum(2*j+1 for j in bands) <= F(1,16)**2, "brightness")
    return e,r


def totals(r,k):
    return [sum(v[k][i] for v in r) for i in (0,1)]


def lower_certificate(d):
    # Round each positive square root down, then square the sum.
    def term(l):
        return (2*l+1)**3*(2-F(l*(l+1),2*(d+1)*(d+2)))
    scale=10**12
    v=sum(isqrt(int(scale**2*term(l))) for l in range(1,d+1))
    return F(v,scale)**2


def compare():
    root=Path(__file__).parent
    left=json.loads((root/"anchor10.json").read_text(encoding="utf8"))
    right=json.loads((root/"balanced10.json").read_text(encoding="utf8"))
    e0,r0=checked_frame(left)
    e1,r1=checked_frame(right)
    check(e1<=e0 and e1*10**8 >= e0*(10**8-1),"matched energy")
    u,v=totals(r0,1),totals(r0,0)
    w=totals(r1,0)
    for pair,low,high in [((u,v),64592,64593),((v,w),40398,40399),((u,w),2609413,2609414)]:
        r,s=pair
        check(F(low,1000)<r[0]/s[1]<=r[1]/s[0]<F(high,1000),"price bounds")
    check(e1**2*w[1] < F(52,10)*lower_certificate(10),"within 5.2")
    check(v[0]/w[1]/27>F(149,100),"bounded-density MSE ratio")
    check(v[0]/w[1]*F(15,17)**3>27,"uniform MSE ratio")
    print("D=10: original-square/all in (64.592,64.593); all/balanced in (40.398,40.399)")
    print("Energy did not increase. Normalized frame price < 5.2 times universal lower bound.")


if __name__=="__main__":
    normalization_check()
    compare()
