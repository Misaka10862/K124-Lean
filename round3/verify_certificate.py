"""Check the exact closing arithmetic and CRT uniqueness from stored data.
This does NOT re-evaluate the matrix determinants. Use run_all.sh for that.
It does NOT verify the external Selmer/spectral comparison, or execute Lean.
"""
from __future__ import annotations
from pathlib import Path
import json,sys,math,time,hashlib
from derive_first_field import main as derive
sys.set_int_max_str_digits(0)
ROOT=Path(__file__).parent

def primes_sieve(limit):
    a=bytearray(b'\1')*(limit+1);a[:2]=b'\0\0'
    for p in range(2,math.isqrt(limit)+1):
        if a[p]:a[p*p:limit+1:p]=b'\0'*((limit-p*p)//p+1)
    return a

def check_crt(q,sieve):
    file=ROOT/f'e62/det_residues{q}.txt'
    with open(file) as f:
        h=next(f).split();n=int(h[3]);count=int(h[5]);rows=[tuple(map(int,line.split())) for line in f]
    assert n==550 and len(rows)==count+2
    assert len({p for p,r in rows})==len(rows)
    value=0;P=1
    for p,r in rows[:count]:
        assert sieve[p] and 0<=r<p and p<2**23
        value+=P*((r-value)*pow(P,-1,p)%p);P*=p
    u=q**248+(q-1)*q**122+1
    bound=(2*u+2*(q**4+q)*q**122)**550
    W=int((ROOT/f'e62/det_W{q}.txt').read_text())
    assert P>2*bound and 0<W<=bound and value==W
    for p,r in rows[count:]:assert sieve[p] and W%p==r
    return {'reconstruction_primes':count,'unused_check_primes':2,'positive_interval_and_unique_CRT_checked':True,'W_digits':len(str(W)),'bound_bits':bound.bit_length()}

def main():
    start=time.monotonic();radical=derive();H=int(radical['H'])
    sieve=primes_sieve(2**23)
    crt={str(q):check_crt(q,sieve) for q in [2,5]}
    paths={'Gaussian_E':'gaussian62/E_residue.txt','Gaussian_shifted':'gaussian62/A3_residue.txt',**{name:f'gaussian_classical62/{name}_residue.txt' for name in ['C4','C8','Jplus','Jminus']}}
    tests={};combined=1
    for label,path in paths.items():
        r=int((ROOT/path).read_text());assert 0<=r<H and math.gcd(r,H)==1
        inv=pow(r,-1,H);assert r*inv%H==1
        tests[label]={'residue':str(r),'gcd_with_H':1,'inverse_mod_H':str(inv)}
        combined=combined*r%H
    inv=pow(combined,-1,H);bezout=(1-inv*combined)//H
    assert inv*combined+bezout*H==1
    U=tests['Gaussian_shifted'];E=tests['Gaussian_E']
    unitary_residue=int(U['residue'])*int(E['inverse_mod_H'])%H
    assert math.gcd(unitary_residue,H)==1
    certificate={'degree':124,'e':62,'status':'Finite arithmetic closes; K-theory conclusion conditional on the explicitly cited pointwise and spectral comparison inputs. Not a Lean theorem.','lean_executed':False,'external_comparison_independently_formalized':False,'arithmetic_completed':True,'H':str(H),'radical_cover_file':'e62/radical_cover.json','CRT':crt,'gaussian_unit_tests':tests,'Gaussian_unitary_det_residue_mod_H':str(unitary_residue),'combined_residue':str(combined),'bezout_inverse':str(inv),'bezout_coefficient_of_H':str(bezout),'checked_bezout_identity':'inverse*combined_residue + coefficient_of_H*H = 1','all_exact_closing_arithmetic_passed':True,'verifier_seconds':time.monotonic()-start}
    (ROOT/'closing_certificate.json').write_text(json.dumps(certificate,indent=2)+'\n')
    print('CRT UNIQUENESS: PASS for both 550-dimensional determinants.')
    print('GAUSSIAN UNIT TESTS: all six gcds equal 1.')
    print('COMBINED BEZOUT IDENTITY: PASS.')
    print('FINITE ARITHMETIC COMPLETE; external mathematical comparison is a separately cited input; Lean NOT RUN.')
    print('elapsed',time.monotonic()-start)
    return certificate
if __name__=='__main__':main()
