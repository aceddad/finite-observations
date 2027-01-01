"""Independently check the score-curve bridge. Standard library only.
Usage: python -I -B curve_comparison_326.py
The output is a deterministic JSON record, written only to stdout.
"""
from collections import Counter
import json

def check(s,tag):
    if not s:raise ValueError(tag)

def label(coeff,t):
    scores=[sum(v*t**i for i,v in enumerate(c)) for c in coeff]
    top=max(scores)
    return (scores.index(top),top-sorted(scores)[-2])

def inspect(A,B):
    """Encode each row or column by its actual restricted Boolean profile."""
    n=len(A)
    check(len(B)==n,"domain")
    judge={};blocks=[]
    for a in sorted(set(A)):
        for b in sorted(set(B)):
            X=[i for i,x in enumerate(A) if x==a]
            Y=[j for j,y in enumerate(B) if y==b]
            p=[tuple(int(i>=j) for j in Y) for i in X]
            q=[tuple(int(i>=j) for i in X) for j in Y]
            P=sorted(set(p));Q=sorted(set(q))
            check(1<=len(P)<=2 and 1<=len(Q)<=2,("profiles",a,b))
            left={i:P.index(v) for i,v in zip(X,p)}
            right={j:Q.index(v) for j,v in zip(Y,q)}
            for x in X:
                for y in Y:
                    key=a,b,left[x],right[y]
                    check(judge.setdefault(key,int(x>=y))==int(x>=y),"ambiguous transcript")
            blocks.append(dict(first=[a,b],row_second=list(left.items()),column_second=list(right.items()),
              decisions=[[u,v,w] for (aa,bb,u,v),w in judge.items() if (aa,bb)==(a,b)]))
    return dict(N=n,A=A,B=B,checked=n*n,transcripts=len(judge),blocks=blocks)

def exhaust(m=3):
    # Explore only the no-five-alternation rule. No run-count upper bounds.
    # Each side's symbols are renamed in order of first appearance.
    # The state for an opposing pair is a signed run count.
    by_length=Counter()
    def walk(depth,r,c,M):
        if depth%2==0:by_length[depth//2]+=1
        if depth==20:
            raise ValueError("found a ten-value protocol")
        for i in range(min(m,r+1)):
            fresh=list(M); sign=1 if depth%2==0 else -1
            for j in range(m):
                k=i*m+j if sign>0 else j*m+i
                if sign*M[k]<=0:
                    fresh[k]=sign*(abs(M[k])+1)
                if abs(fresh[k])>=5:break
            else:
                walk(depth+1,c,max(r,i+1),fresh)
    walk(0,0,0,[0]*(m*m))
    return dict(canonical_count={str(i):by_length[i] for i in range(11)})

def run():
    # Coefficients are ordered as constant, linear and quadratic.
    row=[[0,0,0],[-7,16,-4],[-11,2,0]]
    col=[[5,-2,0],[0,0,0],[-135,48,-4]]
    check(max(sum(v*v for v in c) for c in row+col)<160**2,"padding")
    A,am=zip(*(label(row,i) for i in range(9)))
    B,bm=zip(*(label(col,i) for i in range(9)))
    check(A==(0,1,1,1,0,0,2,2,2) and B==(0,0,0,1,1,2,2,2,1),"first messages")
    check(min(am+bm)>=1,"strict gap")
    cases=[]
    for m in range(1,33):
        # Consecutive affine score envelopes reproduce the two offset interval partitions.
        vals=[]
        for bias in (0,1):
            lines=[[sum(1-6*h+2*bias for h in range(1,j+1)),2*j] for j in range(m)]
            seq=[(i+bias)//3 for i in range(3*m-1)]
            if m>1:
                for t,j in enumerate(seq):
                    k,gap=label(lines,t)
                    check(k==j and gap>=1,"affine envelope")
            vals.append(seq)
        t=inspect(*vals)
        cases.append([m,t['N'],t['checked']])
    return dict(quadratic=inspect(A,B),integer_margin=min(am+bm),coefficients=[row,col],
      max_squared_query_norm=1+8**2+8**4,padding_norm=160,affine_m_N_pairs=cases,free=exhaust())

if __name__=="__main__":
    print(json.dumps(run(),ensure_ascii=False,indent=2))
