"""Exact independent eta-product coefficients and modularity/cusp checks."""
from fractions import Fraction
from pathlib import Path
from math import gcd,comb
import json,time
import gaussian_classical as gc

def euler_eta(exps,n):
    a=[1]+[0]*n
    for delta,r in exps.items():
        for j in range(delta,n+1,delta):
            if r>=0:
                for repeat in range(r):
                    for t in range(n,j-1,-1):a[t]-=a[t-j]
            else:
                for repeat in range(-r):
                    for t in range(j,n+1):a[t]+=a[t-j]
    return a

def cusp_orders(N,ds,rs):
    return {str(c):str(sum(Fraction(N*gcd(c,d)**2*r,24*gcd(c,N//c)*c*d) for d,r in zip(ds,rs))) for c in ds}

out=[];start=time.monotonic()
for N,k,D in [(8,125,-4),(8,125,-8),(16,63,-4)]:
    basis,st,m=gc.forms(N,k,D);ds=m['eta_divisors'];r=m['highest_vanishing_eta_exponents'];h=m['hauptmodul_eta_exponents'];d=len(basis)
    assert sum(r)==2*k and sum(di*ri for di,ri in zip(ds,r))%24==0 and sum((N//di)*ri for di,ri in zip(ds,r))%24==0
    assert sum(h)==0 and sum(di*ri for di,ri in zip(ds,h))%24==0 and sum((N//di)*ri for di,ri in zip(ds,h))%24==0
    power2=sum((di.bit_length()-1)*ri for di,ri in zip(ds,r))
    assert power2%2==(1 if D==-8 else 0)
    initial=[ri+(d-1)*hi for ri,hi in zip(r,h)]
    n=3*st
    body=euler_eta(dict(zip(ds,initial)),n-1)
    ratio=euler_eta(dict(zip(ds,[-x for x in h])),n-1)
    assert [0]+body==basis[0]
    assert ratio==gc.eta_body(dict(zip(ds,[-x for x in h])),n-1)
    item={**m,'top_eta_cusp_orders':cusp_orders(N,ds,r),'hauptmodul_cusp_orders':cusp_orders(N,ds,h),'modularity_congruences_and_character_verified':True,'independent_Euler_product_coefficients_match':True}
    out.append(item);print('verified',N,k,D,'seconds',time.monotonic()-start,flush=True)
Path(__file__).with_name('gaussian_classical_audit.json').write_text(json.dumps(out,indent=2)+'\n')
print('ALL GAUSSIAN CLASSICAL AUDITS PASSED',flush=True)
