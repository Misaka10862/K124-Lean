#!/usr/bin/env python3
"""Exact level-three classical calculations for e=62; NOT a K124 proof.

All arithmetic is integer/rational. The Fourier bases are justified in the
accompanying note. The unitary (rank-three non-self-dual) branch is NOT computed.
No Lean execution is performed.
"""
from __future__ import annotations
import argparse
import json
from math import gcd, isqrt
from pathlib import Path
import sys
import time
sys.set_int_max_str_digits(0)


def chi3(n: int) -> int:
    return (0, 1, -1)[n % 3]


def mul(a: list[int], b: list[int], n: int) -> list[int]:
    out = [0] * (n + 1)
    for i, x in enumerate(a[:n+1]):
        if x:
            for j in range(min(n-i+1, len(b))):
                if b[j]: out[i+j] += x * b[j]
    return out


def power(a: list[int], exponent: int, n: int) -> list[int]:
    out = [1] + [0]*n
    while exponent:
        if exponent & 1: out = mul(out, a, n)
        exponent >>= 1
        if exponent: a = mul(a, a, n)
    return out


def inverse(a: list[int], n: int) -> list[int]:
    if a[0] != 1: raise ValueError('Only integral series with constant 1.')
    out = [1] + [0]*n
    for j in range(1,n+1):
        out[j] = -sum(a[i]*out[j-i] for i in range(1,j+1))
    return out


def eta_from_log_derivative(logarithmic: list[int], n: int) -> list[int]:
    """Reconstruct H with q H'/H = sum logarithmic[j] q^j, H(0)=1."""
    out = [1] + [0]*n
    for j in range(1,n+1):
        value = sum(logarithmic[i]*out[j-i] for i in range(1,j+1))
        out[j], r = divmod(value, j)
        if r: raise ArithmeticError('Nonintegral eta-product coefficient')
    return out


def generators(n: int) -> tuple[list[int],list[int],list[int]]:
    sigma = [0]*(n+1)
    a = [0]*(n+1); a[0] = 1
    for d in range(1,n+1):
        for j in range(d,n+1,d):
            sigma[j] += d
            a[j] += 6*chi3(d)
    # Independently check the theta series by direct lattice enumeration.
    theta = [0]*(n+1)
    bound = 2*isqrt(n)+2
    for x in range(-bound,bound+1):
        for y in range(-bound,bound+1):
            norm = x*x+x*y+y*y
            if norm <= n: theta[norm] += 1
    if theta != a: raise ArithmeticError('Independent theta identities disagree')
    log_b = [0]+[3*sigma[j]-(27*sigma[j//3] if j%3==0 else 0) for j in range(1,n+1)]
    log_c = [0]+[-6*sigma[j]-(18*sigma[j//3] if j%3==0 else 0) for j in range(1,n+1)]
    b = [0]+eta_from_log_derivative(log_b,n-1)
    c = [0]+eta_from_log_derivative(log_c,n-1)
    return a,b,c


def basis(k: int, max_probe: int) -> list[list[int]]:
    if k<7 or k%2!=1: raise ValueError('Odd weight at least 7 required')
    dimension = (k-6)//3+1
    sturm = k//3
    n = max_probe*sturm
    a,b,c = generators(n)
    f = mul(c, power(a,k-6,n), n)
    ratio = mul(b, inverse(power(a,3,n),n), n)
    forms = []
    for j in range(dimension):
        if f[:j+1] != [0]*(j+1) or f[j+1] != 1:
            raise ArithmeticError('Non-triangular proposed basis')
        forms.append(f)
        if j+1 < dimension: f = mul(f,ratio,n)
    return forms


def hecke(forms: list[list[int]], k: int, m: int) -> list[list[int]]:
    """T_m coefficient formula, then exact checks through the Sturm bound."""
    dim = len(forms); bound = k//3
    cols = []
    for f in forms:
        target = [0]*(bound+1)
        for n in range(1,bound+1):
            target[n] = sum(chi3(d)*d**(k-1)*f[m*n//(d*d)]
                            for d in range(1,gcd(m,n)+1) if m%d==0 and n%d==0)
        coeffs = []
        for n in range(1,dim+1):
            coeffs.append(target[n]-sum(coeffs[j]*forms[j][n] for j in range(n-1)))
        for n in range(bound+1):
            if sum(coeffs[j]*forms[j][n] for j in range(dim)) != target[n]:
                raise ArithmeticError(f'Sturm check failed at weight={k}, T_{m}, n={n}')
        cols.append(coeffs)
    return [list(row) for row in zip(*cols)]


def matmul(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    cols = list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in a]


def shift(a: list[list[int]], s: int) -> list[list[int]]:
    return [[x+(s if i==j else 0) for j,x in enumerate(row)] for i,row in enumerate(a)]


def det(a: list[list[int]]) -> int:
    """Fraction-free elimination, checking every division."""
    a = [row[:] for row in a]; n = len(a)
    if n==0: return 1
    old = 1; sign = 1
    for k in range(n-1):
        pivot = next((i for i in range(k,n) if a[i][k]),None)
        if pivot is None: return 0
        if pivot != k: a[k],a[pivot] = a[pivot],a[k]; sign=-sign
        p = a[k][k]
        for i in range(k+1,n):
            entry = a[i][k]
            for j in range(k+1,n):
                numerator = p*a[i][j]-entry*a[k][j]
                a[i][j], r = divmod(numerator,old)
                if r: raise ArithmeticError('Nonexact Bareiss division')
            a[i][k]=0
        old=p
    return sign*a[-1][-1]


def independent_det(a: list[list[int]]) -> int:
    from sympy import Matrix
    return int(Matrix(a).det(method='domain-ge'))


def classical(e: int, probes: tuple[int,...], independent: bool=False) -> dict:
    result = {'e':e,'K_degree':2*e,'probes':{},'matrices':{},'checks':[]}
    max_probe=max(4,*probes)
    for k,label in ((e+1,'J'),(2*e+1,'C')):
        print('Constructing weight',k,flush=True)
        forms = basis(k,max_probe)
        mats = {q:hecke(forms,k,q) for q in probes}
        if 2 in mats:
            t4=hecke(forms,k,4)
            if matmul(mats[2],mats[2])!=shift(t4,chi3(2)*2**(k-1)):
                raise ArithmeticError('T2-square relation failed')
            result['checks'].append(f'weight {k}: T2^2=T4+chi(2)*2^(k-1)I')
        for p in probes:
            for q in probes:
                if p<q and matmul(mats[p],mats[q]) != matmul(mats[q],mats[p]):
                    raise ArithmeticError('Hecke commutativity failed')
        result['checks'].append(f'weight {k}: Sturm coefficients and pairwise commutativity checked')
        result['matrices'][str(k)] = {str(q):[[str(x) for x in row] for row in mat] for q,mat in mats.items()}
        for q,t in mats.items():
            entry=result['probes'].setdefault(str(q),{})
            t2=matmul(t,t)
            tests=[]
            if label=='C':
                if chi3(q)==-1: tests=[shift(t2,-(q**(2*e)-1)**2)]
                else: tests=[shift(t,-(q**(2*e)+1))]
            else:
                tests=[shift(t2,-chi3(q)*(q**e+1)**2)]
                if chi3(q)==-1: tests.append(shift(t2,chi3(q)*(q**e-1)**2))
            ds=[]
            for test in tests:
                v=det(test)
                if independent and v!=independent_det(test):
                    raise ArithmeticError('Independent determinant method disagreement')
                ds.append(v)
            v=1
            for d in ds: v*=d
            entry[label]=str(abs(v)); entry[label+'_factors']=[str(x) for x in ds]
            entry[label+'_dimension']=len(forms)
            print(label,'probe',q,'dimension',len(forms),'digits',len(str(abs(v))),flush=True)
    for q,item in result['probes'].items(): item['CJ']=str(int(item['C'])*int(item['J']))
    if '2' in result['probes'] and '5' in result['probes']:
        a,b=result['probes']['2'],result['probes']['5']
        result['gcds_2_5']={label:str(gcd(int(a[label]),int(b[label]))) for label in ('C','J','CJ')}
    result['full_conjecture_proved']=False
    result['unitary_branch_computed']=False
    result['lean_executed']=False
    return result


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--e',type=int,default=62)
    p.add_argument('--probes',type=int,nargs='+',default=[2,5])
    p.add_argument('--independent',action='store_true')
    p.add_argument('--output',type=Path,default=Path(__file__).with_name('classical_results.json'))
    args=p.parse_args(); start=time.monotonic()
    if args.e<6 or args.e%2: raise ValueError('Even e>=6 required')
    if any(q < 2 or q == 3 or any(q % d == 0 for d in range(2, isqrt(q)+1)) for q in args.probes):
        raise ValueError('Each probe must be a prime other than 3')
    if len(set(args.probes)) != len(args.probes):
        raise ValueError('Duplicate probes are not supported')
    report=classical(args.e,tuple(args.probes),args.independent)
    report['independent_determinant_recheck']=args.independent
    report['elapsed_seconds']=time.monotonic()-start
    args.output.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print('Stored',args.output,'elapsed',report['elapsed_seconds'],flush=True)
    for label,value in report.get('gcds_2_5',{}).items(): print('gcd',label,'digits',len(value),flush=True)

if __name__=='__main__': main()
