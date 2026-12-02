"""Exact arithmetic in the Gaussian periods of the order-62 subgroup at 311."""
from math import gcd,isqrt
from sympy import Matrix,eye,zeros,Symbol
P=311
DEG=5
def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
assert prime(P) and gcd(P-1,62)==62
H={i for i in range(1,P) if pow(i,62,P)==1}
g=next(i for i in range(2,P) if all(pow(i,(P-1)//l,P)!=1 for l in (2,5,31)))
orbits=[{pow(g,j,P)*x%P for x in H} for j in range(DEG)]
assert len(H)==62 and len(set.union(*orbits))==310 and sum(map(len,orbits))==310
def product(i,j):
    c=[0]*P
    for x in orbits[i]:
        for y in orbits[j]:c[(x+y)%P]+=1
    vals=[{c[x]-c[0] for x in orbit} for orbit in orbits]
    assert all(len(s)==1 for s in vals)
    return Matrix([next(iter(s)) for s in vals])
matrices=[Matrix.hstack(*(product(i,j) for j in range(DEG))) for i in range(DEG)]
def multiplication(v):return sum((k*m for k,m in zip(v,matrices,strict=True)),zeros(DEG))
unit=Matrix([-1]*DEG)
assert multiplication(unit)==eye(DEG)
power_basis=Matrix.hstack(*[matrices[0]**i*unit for i in range(DEG)])
polynomial=matrices[0].charpoly(Symbol('x')).as_expr()
trace_form=Matrix([[int((a*b).trace()) for a in matrices] for b in matrices])
discriminant=int(trace_form.det())
assert power_basis.det()!=0 and discriminant==P**4
if __name__=='__main__':print(g,polynomial,discriminant)
