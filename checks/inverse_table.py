"""Exact arithmetic for binary threshold tables and Gaussian reconstruction.

    python -IB checks/inverse_table.py
    python -IB checks/inverse_table.py --cycle
    python -IB checks/inverse_table.py --table my-times.json

JSON uses a square symmetric array of positive integer times off diagonal.
Use null for infinity, including the diagonal. The squared-distance unit is
4 * Phi^{-1}(2/3)^2, so input T becomes the rational number 1/T here.
The PSD test is exact. A general negative witness is a lower bound, not an
optimizer. Code below uses only the standard library.
"""
from fractions import Fraction as Q
from math import gcd, lcm
from pathlib import Path
import argparse
import json


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def squared(times):
    need(isinstance(times, list) and len(times)>=2 and
         all(isinstance(row,list) and len(row)==len(times) for row in times),"square table")
    d=[]
    for i,row in enumerate(times):
        need(row[i] is None,"use null on diagonal")
        need(all(t is None or type(t) is int and t>0 for t in row),"positive integer or null")
        d.append([Q(0) if t is None else Q(1,t) for t in row])
    need(d==[list(row) for row in zip(*d)],"symmetric")
    return d


def centered(d):
    n=len(d)
    means=[sum(row,Q(0))/n for row in d]
    mu=sum(means)/n
    return [[(means[i]+means[j]-mu-a)/2 for j,a in enumerate(row)] for i,row in enumerate(d)]


def form(d,c):
    return sum(c[i]*a*c[j] for i,row in enumerate(d) for j,a in enumerate(row))


def factor(d):
    """Return exact Gram columns with denominators or a centered violating vector."""
    n=len(d)
    a=centered(d)
    seq=[]
    while True:
        i=next((i for i in range(n) if a[i][i]<0),None)
        if i is not None:
            v=[Q(i==j) for j in range(n)]
            break
        i=next((i for i in range(n) if a[i][i]>0),None)
        if i is None:
            pair=next(((i,j) for i in range(n) for j in range(i) if a[i][j]),None)
            if pair is None:
                for i in range(n):
                    for j in range(n):
                        need(sum((c[i]-c[j])**2/w for _,c,w in seq)==d[i][j],"factor check")
                return [(c,w) for _,c,w in seq],None
            i,j=pair
            v=[Q(0)]*n
            v[i],v[j]=Q(1),Q(-1 if a[i][j]>0 else 1)
            break
        c=a[i][:]
        w=c[i]
        seq.append((i,c,w))
        a=[[x-c[j]*c[k]/w for k,x in enumerate(row)] for j,row in enumerate(a)]

    for i,c,w in reversed(seq):
        v[i]-=sum(x*y for x,y in zip(v,c))/w
    m=sum(v)/n
    v=[t-m for t in v]
    scale=lcm(*(x.denominator for x in v))
    v=[int(x*scale) for x in v]
    f=gcd(*v)
    v=[x//f for x in v]
    need(sum(v)==0 and form(d,v)>0,"separating witness")
    return None,v


def lower(d,columns):
    """X = sum of centered vector outer products. Any nonzero dual certificate."""
    n=len(d)
    need(all(len(c)==n and sum(c)==0 for c in columns),"centered witness")
    x=[[sum(c[i]*c[j] for c in columns) for j in range(n)] for i in range(n)]
    denominator=sum(a*abs(x[i][j]) for i,row in enumerate(d) for j,a in enumerate(row))
    need(denominator>0,"degenerate witness")
    numerator=sum(form(d,c) for c in columns)
    return max(Q(0),numerator/denominator)


def upper(d,fit):
    n=len(d)
    need(len(fit)==n and all(len(r)==n for r in fit),"fit shape")
    need(all(fit[i][i]==0 and all(fit[i][j]==fit[j][i]>=0 for j in range(n))
             for i in range(n)),"fit symmetry or diagonal")
    need(factor(fit)[1] is None,"fit must be Euclidean")
    need(all(x or y==0 for r,t in zip(d,fit) for x,y in zip(r,t)),"preserve zero distances")
    return max((abs(y/x-1) for r,t in zip(d,fit) for x,y in zip(r,t) if x),default=Q(0))


def cycle():
    times=[[None,4,1,4],[4,None,4,1],[1,4,None,4],[4,1,4,None]]
    d=squared(times)
    for i in range(4):
        triangle=[[a for j,a in enumerate(r) if j!=i] for k,r in enumerate(d) if k!=i]
        need(factor(triangle)[1] is None,"each triple fits")
    need(factor(d)[1] is not None,"four labels fail")
    fit=[[Q(0) if not x else (Q(1,3) if x==Q(1,4) else Q(2,3)) for x in row] for row in d]
    lo,hi=lower(d,[[1,-1,1,-1]]),upper(d,fit)
    need(lo==hi==Q(1,3),"cycle optimum")
    return times,fit,lo


def contrast(x,y):
    # p_i=x_i^4 / total and q_i=y_i^4 / total.
    total=sum(t**4 for t in x)
    need(total>0 and total==sum(t**4 for t in y),"fourth power normalization")
    def integral(f):
        return sum(f(Q(a),Q(b)) for a,b in zip(x,y))/total
    h2=integral(lambda a,b:(a*a-b*b)**2)
    xi=integral(lambda a,b:abs(a*a-b*b)**3/(a*a+b*b) if a or b else Q(0))
    k=integral(lambda a,b:(a-b)**4)
    A=integral(lambda a,b:a*a*b*b)
    B=integral(lambda a,b:a*b**3)
    C=integral(lambda a,b:b*a**3)
    need(h2==2*(1-A) and k==8-4*(B+C)-6*(1-A),"three powers")
    need(k<=xi and xi**2<=4*h2*k and h2**3<=4*xi**2,"moment comparisons")
    return h2,xi,k


def regression():
    cycle()
    for n in range(2,16):
        simplex=[[None if i==j else n for j in range(n)] for i in range(n)]
        col,v=factor(squared(simplex))
        need(v is None and len(col)==n-1,"simplex rank")
    for m in (1,10,10**6):
        scale=(m*(m+1))**2
        labels=[0,0,1,m+1]
        times=[[None if i==j else scale//(i-j)**2 for j in labels] for i in labels]
        col,v=factor(squared(times))
        need(v is None and len(col)==1,"multiscale line with identical labels")
        h,xi,k=contrast([m+1,m],[m,m+1])
        need(k/h==Q(1,(2*m+1)**2),"weak contrast")
        h,xi,k=contrast([m,1,0],[m,0,1])
        need(k/h==xi/h==1,"rare exclusive evidence")
    contrast([0,1,2,7],[0,2,7,1])
    bad=squared([[None,None,1],[None,None,2],[1,2,None]])
    need(factor(bad)[1] is not None,"inconsistent duplicate labels")
    print("Exact Euclidean tests, four-label distortion 1/3 and fourth-root contrasts OK")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    args=parser.add_mutually_exclusive_group()
    args.add_argument("--table",type=Path,help="read a JSON time matrix")
    args.add_argument("--cycle",action="store_true",help="exhibit a matching pair of bounds")
    opt=parser.parse_args()
    if opt.cycle:
        times,fit,val=cycle()
        print("times",json.dumps(times))
        print("optimal maximum relative squared-distance error",val)
        print("fitted squares in the same units",json.dumps(fit,default=str))
    elif opt.table:
        d=squared(json.loads(opt.table.read_text(encoding="utf8")))
        columns,witness=factor(d)
        if witness is not None:
            print("Not exactly Euclidean. Centered witness",witness)
            print("relative squared-distance error at least",lower(d,[witness]))
        else:
            print("Euclidean. Dimension",len(columns))
            print("For each coordinate multiply column / sqrt(divisor) by 2*Phi^{-1}(2/3).")
            for c,w in columns:
                print("column",list(map(str,c)), "divisor",w)
    else:
        regression()


if __name__=="__main__":
    main()
