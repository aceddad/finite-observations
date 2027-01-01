"""Optional search for checks/balanced10.json. Requires NumPy and SciPy.
Outputs a proposed witness to stdout. Rounding may vary by BLAS and library
versions. The released certificate is checked using only the standard library.
No file in the repository is changed by this script.
"""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
from pathlib import Path
from fractions import Fraction as F
from math import isqrt, sqrt
import sys, json, runpy
import numpy as np
from scipy.optimize import minimize

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent/"checks"
api=runpy.run_path(str(ROOT/"anchor_trace.py"))
b2=api['b2']
W=api['a']['weights']
cfg=json.loads((ROOT/"anchor10.json").read_text(encoding='utf8'))
bands=cfg['bands']
low=cfg["degree"]
starts=np.cumsum([0]+[2*j+1 for j in bands])
pos=dict(zip(bands,starts))
p=starts[-1]


def transform(j):
    out=np.zeros((2*j+1,2*j+1),dtype=complex)
    for i in range(j):
        sign=(-1)**(i+j)
        norm=1/sqrt(2*b2(j,i))
        out[i,i]=norm
        out[i,2*j-i]=sign*norm
        out[j+i,i]=-1j*norm
        out[j+i,2*j-i]=sign*1j*norm
    out[-1,j]=1/sqrt(b2(j,j))
    return out


def maps():
    transforms={d:transform(d) for d in range(1,max(bands)+1)}
    result=[]
    for l in range(1,low+1):
        tuples=api['pairs'](l,bands)
        X=[];Y=[];R=[];V=[]
        for e,(j,k) in enumerate(tuples):
            w={}
            for i,a,b,v in api['entries'](l,j,k):
                w[i,a,b]=w.get((i,a,b),0)+v
            tensor=np.zeros((2*l+1,2*j+1,2*k+1))
            for q,value in w.items():
                tensor[q]=value
            t=np.einsum("ia,jb,kc,abc->ijk",transforms[l],transforms[j],transforms[k],tensor,optimize=True)
            assert np.max(abs(t.imag))<1e-9*np.max(abs(t))
            t=t.real/sqrt(float(api['normalization'](l,j,k)))
            assert abs(np.linalg.norm(t)-1)<1e-8
            idx=np.nonzero(abs(t)>1e-13)
            R.extend(idx[0]+(2*l+1)*e)
            X.extend(idx[1]+pos[j])
            Y.extend(idx[2]+pos[k])
            V.extend(t[idx]*sqrt(1 if j==k else 2))
        result.append(tuple(map(np.asarray,[X,Y,R,V]))+(len(tuples),2*l+1))
    return result


def price(x, maps, ridge=0):
    size=np.linalg.norm(x)
    x=x/size
    grad=np.zeros(p)
    cost=0
    for i,j,r,v,m,d in maps:
        uv=np.bincount(r,v*x[i]*x[j],minlength=m*d).reshape(m,d)
        inv=np.linalg.inv(uv.T@uv+ridge*np.eye(d))
        cost+=np.trace(inv)
        val=(-2*uv@inv@inv).ravel()[r]*v
        grad+=np.bincount(i,val*x[j],minlength=p)+np.bincount(j,val*x[i],minlength=p)
    return np.log(cost), (grad-x*(grad@x))/(size*cost)


def unpack(w):
    v=np.zeros(p)
    for j in bands:
        for i in range(j+1):
            x,y=w['coefficients'][str(j)][i]
            factor=sqrt((2 if i<j else 1)*b2(j,i))/(w["denominator"]*W(j)[i])
            if i==j:
                v[pos[j]+2*j]=x*factor
            else:
                v[pos[j]+i]=x*factor
                v[pos[j]+i+j]=-y*factor
    return v


def box(x):
    x=x/np.linalg.norm(x)
    coef={}
    budget=api["stats"](cfg)[0]
    energy=F(0)
    for j in bands:
        v=[[0,0] for _ in range(2*j+1)]
        for i in range(j+1):
            t=2**24*W(j)[i]/sqrt((2 if i<j else 1)*b2(j,i))
            c=int(round(t*x[pos[j]+(i if i<j else 2*j)]))
            s=int(round(-t*x[pos[j]+i+j])) if i<j else 0
            v[i]=[c,s]
            sign=(-1)**(i+j)
            v[2*j-i]=[sign*c,-sign*s]
            energy+=F((2 if i<j else 1)*(c*c+s*s),W(j)[i]**2)*b2(j,i)
        coef[str(j)]=v
    den=1+isqrt(int(energy/budget))
    return dict(degree=low,bands=bands,denominator=den,coefficients=coef,weights=cfg["weights"])


def run():
    table=maps()
    x0=unpack(cfg)
    exact,vals=api["stats"](cfg)
    initial_cost=np.exp(price(x0,table)[0])
    assert abs(initial_cost/float(exact**2*sum(x[0][0] for x in vals))-1)<1e-7
    best=float("inf")
    for seed in range(5):
        x=np.random.default_rng(seed).normal(size=p)
        x=x/np.linalg.norm(x)
        for ridge, n in [(2e-5,100),(5e-7,160),(0,280)]:
            s=minimize(price,x,jac=True,args=(table,ridge),method='L-BFGS-B',
                       options=dict(maxiter=n,gtol=1e-7,ftol=1e-13))
            x=s.x/np.linalg.norm(s.x)
        if s.fun<best:
            best=s.fun
            test=box(x)
            assert abs(float(price(unpack(test),table)[0]-s.fun))<1e-6
            en,vals=api["checked_frame"](test)
            assert en<=exact and abs(np.exp(s.fun)/float(en**2*sum(y[0][0] for y in vals))-1)<1e-6
            record=test,seed
    print("best seed:", record[1], "normalized trace:", np.exp(best),file=sys.stderr)
    print(json.dumps(record[0],indent=1))


if __name__=="__main__":run()
