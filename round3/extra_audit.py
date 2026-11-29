"""Independent checks of orbit dimensions, neighbors, and sampled full Hecke rows.
The row checks use a split finite field and every neighbor, not conjugate pairing.
This is supplementary arithmetic validation, not a formal K-theory proof.
"""
from __future__ import annotations
import itertools,json,sys,time,importlib,math
from pathlib import Path
import numpy as np
from sympy import sqrt_mod, isprime
import unitary_setup as es
import gaussian_setup as gs
sys.set_int_max_str_digits(0)
ROOT=Path(__file__).parent

def orbit_counts(m,r):
    groups={}
    for a in range(m+1):
        for b in range(m-a+1):
            p=(a,b,m-a-b);groups.setdefault(tuple(t%r for t in p),[]).append(p)
    orbits=set()
    for group in groups.values():
        for p in group:
            for q in group:orbits.add(tuple(sorted(zip(p,q))))
    fixed=sum(tuple(sorted((b,a) for a,b in key))==key for key in orbits)
    return len(orbits),fixed

def load_rows(file,rows,mod):
    out={}
    with open(file) as f:
        n=int(next(f))
        for i,line in enumerate(f):
            if i in rows:out[i]=np.array([int(x)%mod for x in line.split()],dtype=np.int64)
    assert set(out)==set(rows)
    return n,out

def mm(A,B,mul):
    return tuple(tuple(tuple(sum(mul(A[i][k],B[k][j])[h] for k in range(3)) for h in range(2)) for j in range(3)) for i in range(3))

def full_neighbor_check(mod,data,probes,units):
    idmat=tuple(tuple((int(i==j),0) for j in range(3)) for i in range(3))
    generators=[]
    for u in units:
        A=[list(row) for row in idmat];A[0][0]=u;generators.append(tuple(tuple(row) for row in A))
    for i,j in [(0,1),(1,2)]:
        A=[list(row) for row in idmat];A[i],A[j]=A[j],A[i];generators.append(tuple(tuple(row) for row in A))
    for q in probes:
        mats=[tuple(tuple(tuple(z) for z in row) for row in M) for M in data[f'N{q}']]
        keys={mod.cm(M) for M in mats};assert len(keys)==q**4+q
        for M in mats:
            assert all(mod.ip(M[i],M[j])==((q*q,0) if i==j else (0,0)) for i in range(3) for j in range(3))
            for gen in generators:assert mod.cm(mm(M,gen,mod.zm)) in keys
        print('full neighbor group check',mod.__name__,q,len(mats),flush=True)

def check_rows(name,module,probes,r):
    path=ROOT/name;data=json.loads((path/'setup.json').read_text());d=data['dimension']
    n1,f1=orbit_counts(61,r);n0,f0=orbit_counts(60,r)
    dim=((n1-n0)-(f1-f0))//2;assert dim==d
    full_neighbor_check(module,data,probes,[(0,1),(-1,0)] if r==6 else [(0,1)])
    p=1000033;assert isprime(p) and p%12==1
    z=int(sqrt_mod(-3 if r==6 else -1,p));root=((z-1)*pow(2,-1,p))%p if r==6 else z
    conjugate=(-1-root)%p if r==6 else (-root)%p
    rows=[0,d//2,d-1];results={}
    for q in probes:
        n,saved=load_rows(path/f'B{q}.txt',rows,p);assert n==d
        results[str(q)]=[]
        mats=data[f'N{q}']
        for ri in rows:
            x,y=data['points'][ri];points=[]
            for M in mats:
                X=[sum((a+b*root)*v for (a,b),v in zip(row,x))%p for row in M]
                Y=[sum((a+b*conjugate)*v for (a,b),v in zip(row,y))%p for row in M]
                assert sum(a*b for a,b in zip(X,Y))%p==0
                points.append((X,Y))
            calculated=es.evaluate_mod(points,data,p).sum(axis=0)%p
            assert np.array_equal(calculated,saved[ri]),(name,q,ri,np.nonzero(calculated!=saved[ri])[0][:5])
            results[str(q)].append(ri)
        print('independent entire sampled rows match',name,q,rows,'all columns',d,flush=True)
    result={'orbit_counts_m61':[n1,f1],'orbit_counts_m60':[n0,f0],'negative_dimension':dim,'right_group_generators_checked':True,'sample_prime':p,'rows_checked_all_columns':results,'method':'Full-neighbor evaluation in split finite field, no conjugate pairing or GMP evaluator used'}
    (path/'extra_audit.json').write_text(json.dumps(result,indent=2)+'\n')
    return result

if __name__=='__main__':
    start=time.monotonic();a=check_rows('e62',es,[2,5],6);b=check_rows('gaussian62',gs,[3],4)
    old=json.loads((ROOT/'prior_classical_reference.json').read_text())
    new=json.loads((ROOT/'classical_e3_recomputed.json').read_text())
    # Elapsed times differ; all matrices and determinants must agree.
    for key in ['probes','matrices','gcds_2_5']:
        assert old[key]==new[key],key
    print('classical saved entries identical to full independent rerun',flush=True)
    print('ALL EXTRA AUDITS PASSED',time.monotonic()-start,flush=True)
