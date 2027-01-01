"""The full two-query curve, using exact integer and rational arithmetic.

Run without arguments for the regression suite or pass a total error,
for example 1/3 or 0.4. The two states are equally probable.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
import sys


def need(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def compositions(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for r in compositions(n-i,k-1):
                yield (i,)+r


def example(R):
    if not 0<=R<=1:
        raise ValueError("use a number between 0 and 1 for R")
    a=1/(1+R)
    names=((a,1-a),(1-a,a))
    tests=(((R,1-R),(1,0)),((1,0),(R,1-R)))
    M=[[sum(min(names[0][i]*x,names[1][i]*y)
            for x,y in zip(*query)) for query in tests] for i in (0,1)]
    fixed=[sum(row) for row in zip(*M)]
    by_rule={f:sum(M[i][f[i]] for i in (0,1)) for f in product((0,1),repeat=2)}
    A=2*R**2/(1+R)
    need(fixed==[R,R] and by_rule[1,0]==min(by_rule.values())==A,"attainment")
    return 1-R/2,1-A/2,(R-A)/2


def grid(count,n,second,m):
    """Any first distributions on the n-grid and every pair of follow-ups.

    Swapping either the two names or query order gives the same test.
    First answers and second answers are indexed separately.
    """
    totals=n*m
    first=list(compositions(n,count))
    laws=list(compositions(m,second))
    queries=list(product(laws,repeat=2))
    pairs=list(combinations_with_replacement(range(len(queries)),2))
    outcome={(x,y):[sum(min(x*s,y*t) for s,t in zip(*query)) for query in queries]
             for x in range(n+1) for y in range(n+1)}
    tested=tight=0
    for p,q in combinations_with_replacement(first,2):
        rows=[outcome[x,y] for x,y in zip(p,q)]
        risk=[sum(col) for col in zip(*rows)]
        for j,k in pairs:
            r=min(risk[j],risk[k])
            a=sum(min(row[j],row[k]) for row in rows)
            tested+=1
            diff=a*(totals+r)-2*r*r
            need(diff>=0 and a<=r,"curve")
            if diff==0 and 0<r<totals:
                tight+=1
                for x,y,row in zip(p,q,rows):
                    if x==y==0:
                        continue
                    need(min(x,y)*totals==r*max(x,y),"first likelihood ratio")
                    for z in (j,k):
                        if row[z]!=min(row[j],row[k]):
                            continue
                        # The less likely state has a 1-R exclusive report.
                        major,minor=queries[z] if x>y else queries[z][::-1]
                        need(all(s==0 or t*totals==r*s for s,t in zip(major,minor)),
                             "one-sided confirmation")
    print("first:",count,n,"second:",second,m,"menus:",tested,"tight:",tight)
    return tested,tight


def main():
    if len(sys.argv)>1:
        r=Q(sys.argv[1])
        F,B,G=example(r)
        print("First correct",1/(1+r),"check sensitivity",1-r)
        print("Optimal fixed",F,"optimal adaptive",B,"gain",G)
        print("Percentage points",float(100*G))
        return
    for k in range(101):
        example(Q(k,100))
    need(example(Q(1,3))==(Q(5,6),Q(11,12),Q(1,12)),"paper slip")
    checks=[grid(*arg) for arg in ((2,5,2,4),(3,4,2,3),(4,4,2,3),(3,4,3,3))]
    need(all(tight for _,tight in checks),"include interior equality")
    print(sum(tested for tested,_ in checks),"integer grid cases;",
          sum(tight for _,tight in checks),"interior equalities OK")


if __name__=="__main__":
    main()
