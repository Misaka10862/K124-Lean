"""Exact full classical spaces needed for the Gaussian q=3 comparison.
The eta bases and full-space dimension argument are in the accompanying note.
No K-group conclusion is asserted by this script.
"""
import sys,json,time,argparse
from pathlib import Path
from math import gcd
sys.set_int_max_str_digits(0)
from classical_checks import mul,matmul,shift,eta_from_log_derivative

def eta_body(exponents,precision):
    sigma=[0]*(precision+1)
    for d in range(1,precision+1):
        for j in range(d,precision+1,d):sigma[j]+=d
    log=[0]*(precision+1)
    for delta,r in exponents.items():
        for j in range(delta,precision+1,delta):log[j]-=r*delta*sigma[j//delta]
    return eta_from_log_derivative(log,precision)

def character(D,n):
    if n%2==0:return 0
    if D==-4:return 1 if n%4==1 else -1
    if D==-8:return 1 if n%8 in [1,3] else -1
    raise ValueError(D)

def forms(N,k,D):
    if N==8:
        ds=[1,2,4,8];H=[4,-2,2,-4]
        if D==-4:r=[0,4,12-2*k,4*k-16];d=k-3
        else:r=[2,1,7-2*k,4*k-10];d=k-2
        sturm=k
    elif N==16 and D==-4:
        ds=[1,2,4,8,16];H=[2,-1,0,1,-2];r=[0,0,6,6-2*k,4*k-12];d=2*k-5;sturm=2*k
    else:raise ValueError((N,k,D))
    assert sum(r)==2*k and sum(x*y for x,y in zip(ds,r))==24*d
    initial=[x+(d-1)*y for x,y in zip(r,H)]
    n=3*sturm
    f=[0]+eta_body(dict(zip(ds,initial)),n-1)
    ratio=[0]+eta_body(dict(zip(ds,[-x for x in H])),n-1)
    basis=[]
    for j in range(d):
        assert all(x==0 for x in f[:j+1]) and f[j+1]==1
        basis.append(f)
        if j+1<d:f=mul(f,ratio,n)
    return basis,sturm,{'level':N,'weight':k,'character':D,'dimension':d,'sturm':sturm,'highest_vanishing_eta_exponents':r,'hauptmodul_eta_exponents':H,'eta_divisors':ds}

def hecke3(basis,k,D,bound):
    d=len(basis);cols=[]
    for f in basis:
        target=[0]+[f[3*n]+(character(D,3)*3**(k-1)*f[n//3] if n%3==0 else 0) for n in range(1,bound+1)]
        c=[]
        for n in range(1,d+1):c.append(target[n]-sum(c[j]*basis[j][n] for j in range(n-1)))
        for n in range(bound+1):assert target[n]==sum(c[j]*basis[j][n] for j in range(d)),(k,D,n)
        cols.append(c)
    return [list(row) for row in zip(*cols)]

def main(e,outdir):
    out=Path(outdir);out.mkdir(exist_ok=True,parents=True);meta=[];start=time.monotonic()
    for N,k,D,name in [(8,2*e+1,-4,'C4'),(8,2*e+1,-8,'C8'),(16,e+1,-4,'J')]:
        fs,st,m=forms(N,k,D);print('basis',name,m,'seconds',time.monotonic()-start,flush=True)
        T=hecke3(fs,k,D,st);T2=matmul(T,T)
        if name=='J':tests=[('Jplus',shift(T2,(3**e+1)**2)),('Jminus',shift(T2,-(3**e-1)**2))]
        else:tests=[(name,shift(T2,-(3**(2*e)+character(D,3))**2))]
        for label,A in tests:
            with open(out/(label+'.txt'),'w') as f:
                print(len(A),file=f)
                for row in A:print(*row,file=f)
        with open(out/(name+'_T3.txt'),'w') as f:
            print(len(T),file=f)
            for row in T:print(*row,file=f)
        m['all_Hecke_coefficients_through_Sturm_checked']=True;meta.append(m)
        print('stored Hecke matrix and tests',name,'seconds',time.monotonic()-start,flush=True)
    (out/'classical_meta.json').write_text(json.dumps(meta,indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--e',type=int,default=62);p.add_argument('--out',required=True);a=p.parse_args();main(a.e,a.out)
