"""Low-degree cancellation and slack checks for equal-shell-packing.md."""
from pathlib import Path
from fractions import Fraction as F
from math import factorial
import runpy

doc=runpy.run_path(str(Path(__file__).with_name("anchor_cartesian.py")))
check=doc["check"]
poly=doc["legendre_coord"]
times=doc["times"]
avg=doc["integral"]


def counts():
    for d in range(32,4097):
        start=(d+3)//4
        start += 1-(start%2)
        count=((d//2)-start)//2+1
        p=2*count*(start+count-1)
        check(d*d<=32*p<=32*d*d,"dimension")
        check(16*(24*d)**2+p<=300000*p,"slabs")
    check(F(7)*F(22,7)/48<F(1,2),"net margin")
    check(F(1,8)-F(1,3)<-F(1,5),"chi-square margin using log 2 > 2/3")
    # log(1-x) >= -2x on [0,1/2]; e^50 >= partial sum.
    lo=sum(F(50**j,factorial(j)) for j in range(40))
    check(F(4*300000,1)/lo<F(1,10**6),"box mass")
    check(F(1,32*100)-F(1,10**6)>F(1,4000),"exponential slack")


def cancellations():
    x,z=poly(1,0),poly(1,2)
    u,v=poly(3,2),poly(4,2)
    check(avg(times(x,x))==avg(times(z,z))==F(1,3),"equal shell norm")
    for h in (x,z):
        check(avg(h)==0 and avg(times(h,times(h,h)))==0,"odd terms")
        for r in (u,v):
            check(avg(times(h,r))==0,"reference overlap")
            check(avg(times(times(h,h),r))==0,"degree separation")
    check(avg(times(times(x,u),v))==0,"first direction")
    check(avg(times(times(z,u),v))==F(4,63),"second direction")


if __name__=="__main__":
    counts()
    cancellations()
    print("Equal shell norm, mixed moments and packing margins OK")
