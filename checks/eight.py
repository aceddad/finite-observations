"""Exact enumeration and rank recursion for Y76."""
from fractions import Fraction as Q
from itertools import product

def require(hint,what):
    if not hint:
        raise ArithmeticError(what)

def ranks(d,n):
    # A uniform new row is redundant with probability 2^(rank-d).
    p=[Q(1)]+[Q(0)]*d
    for _ in range(n):
        q=[Q(0)]*(d+1)
        for r,x in enumerate(p):
            y=x*Q(2**r,2**d)
            q[r]+=y
            if r<d:q[r+1]+=x-y
        p=q
    return sum(x*Q(2**r-1,2**d-1) for r,x in enumerate(p))

def partitions():
    n=8
    def bit(x,h):return (x&h).bit_count()%2
    for i in range(n):
        for j in range(i):
            require(sum(bit(i,h)!=bit(j,h) for h in range(n))==n//2,'pair')
    for k in range(1,5):
        known=0
        for questions in product(range(n),repeat=k):
            # The true input is 0. Translation symmetry gives the same counts at every input.
            survivors=[x for x in range(n) if all(bit(x,h)==0 for h in questions)]
            b=sum(x&1 for x in survivors)
            require(2*b==len(survivors) or b==0,'unbiased fibers')
            known+=(b==0)
        require(Q(known,n**k)==ranks(3,k),'direct fibers and rank recursion')
        print('Eight worlds, questions',k,'success',(1+Q(known,n**k))/2)
    for d in range(1,41):
        k=d if d<=3 else d-1
        require(ranks(d,k-1)<Q(1,3)<=ranks(d,k),'first successful depth')
    require((1+ranks(3,2))/2==Q(85,128),'eight worlds')
    print('First successful depth passed for d=1,...,40.')

if __name__=='__main__':
    partitions()
