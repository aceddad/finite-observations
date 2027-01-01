"""Exact extremal top-r success gap for matching all k-label experiments.

Example: python -IB checks/top_r.py 100 2 1
Uses a rational exchange algorithm on the finite size grid. Certificates
check both feasibility and matching dual value. Standard library only.
"""
import sys
from fractions import Fraction as Q
from math import prod, comb


def need(ok, what):
    if not ok:
        raise ArithmeticError(what)


def distribution_value(mu, r):
    return sum(w * min(Q(1), Q(r,x)) for x,w in mu.items())


def dual(nodes):
    """Alternating masses annihilating degrees through len(nodes)-2."""
    return [Q(1,prod(x-y for y in nodes if y!=x)) for x in nodes]


def signed_measures(nodes,weights,orientation):
    scale=sum(abs(a) for a in weights)/2
    mass={x:orientation*w/scale for x,w in zip(nodes,weights)}
    return ({x:p for x,p in mass.items() if p>0},{x:-p for x,p in mass.items() if p<0})


def bound(M,k,r):
    if not (1<=k<M and 1<=r<=M):
        raise ValueError("require 1 <= k < M and 1 <= r <= M")
    f=lambda s:min(Q(1),Q(r,s))
    nodes=[1+((M-1)*i)//k for i in range(k+1)]
    last=Q(-1)
    for step in range(1,comb(M,k+1)+1):
        w=dual(nodes)
        val=sum(a*f(x) for a,x in zip(w,nodes))/sum(map(abs,w))
        err=abs(val)
        need(err>last,"exchange must strictly improve")
        last=err
        signs=[1 if a>0 else -1 for a in w]
        at=[f(x)-sign*val for x,sign in zip(nodes,signs)]
        need(sum(h*a for h,a in zip(at,w))==0,"interpolant degree")
        def residual(x):
            if x in nodes:
                return f(x)-at[nodes.index(x)]
            p=prod(x-y for y in nodes)*sum(h*a/(x-y) for h,a,y in zip(at,w,nodes))
            return f(x)-p
        size,point=max((abs(residual(x)),x) for x in range(1,M+1))
        if size<=err:
            pos,neg=signed_measures(nodes,w,1 if val>=0 else -1)
            need(sum(pos.values())==sum(neg.values())==1,"masses")
            for degree in range(k):
                need(sum(p*x**degree for x,p in pos.items())==
                     sum(p*x**degree for x,p in neg.items()),"moment")
            gap=distribution_value(pos,r)-distribution_value(neg,r)
            need(gap==2*err,"dual values")
            return gap,pos,neg,step
        sign=(1 if val>=0 else -1)*(1 if residual(point)>0 else -1)
        j=sum(x<point for x in nodes)
        if j==0:
            drop=0 if signs[0]==sign else -1
        elif j==len(nodes):
            drop=-1 if signs[-1]==sign else 0
        else:
            drop=j if signs[j]==sign else j-1
        nodes.pop(drop)
        nodes.append(point)
        nodes.sort()
    raise ArithmeticError("exchange did not finish")


def kernel(mu,M,b,t):
    # Probability of one specific restricted report containing the truth.
    return sum(w*Q(comb(M-b,s-t),comb(M-1,s-1))
               for s,w in mu.items() if t<=s and s-t<=M-b)


def check_case(M,k,r):
    gap,x,y,n=bound(M,k,r)
    for b in range(1,k+1):
        for t in range(1,b+1):
            need(kernel(x,M,b,t)==kernel(y,M,b,t),"restriction")
    diffs=[distribution_value(x,i)-distribution_value(y,i) for i in range(1,M+1)]
    if k>=2:
        need(sum(diffs)==0,"mean rank")
    if k==2 and r==1:
        need(gap==max(Q((s-1)*(M-s),M*s) for s in range(1,M+1)),"Pinelis envelope")
    if k==M-1:
        need(gap==Q(comb(M-2,r-1),M*2**(M-2)),"last order")
        need(all(a==(-1)**i*comb(M-2,i)*diffs[0] for i,a in enumerate(diffs[:-1])),
             "alternating profile")
    return gap,x,y,n


def regression():
    for m in range(2,11):
        for k in range(1,m):
            for r in range(1,m+1):
                check_case(m,k,r)
    gap,x,y,_=check_case(100,2,1)
    need(gap==Q(81,100) and x=={1:Q(10,11),100:Q(1,11)} and y=={10:Q(1)},
         "100 candidate example")
    gap,x,y,_=check_case(100,3,20)
    need(gap==Q(25897,100450) and x=={20:Q(261,280),100:Q(19,280)}
         and y=={1:Q(116,287),42:Q(171,287)}, "triple example")
    print("All top-r cases through 10 and both 100-candidate certificates OK")


if __name__=="__main__":
    if len(sys.argv)==1:
        regression()
    else:
        M,k,r=map(int,sys.argv[1:])
        gap,x,y,n=check_case(M,k,r)
        print("M, k, r:",M,k,r,"  exchanges:",n-1)
        print("gap:",gap,"  decimal:",float(gap))
        for name,measure in [("A",x),("B",y)]:
            print(name,"success:",distribution_value(measure,r), "  size weights:",
                  ", ".join(f"{x} -> {w}" for x,w in measure.items()))
