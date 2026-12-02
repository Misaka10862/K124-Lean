"""Check the Minkowski norm witnesses in the actual degree-five Gaussian-period field."""
from math import factorial
from fractions import Fraction
from pathlib import Path
import json
from periods311 import DEG,P,H,g,matrices,prime,discriminant,multiplication,polynomial
root=Path(__file__).resolve().parent
bound=Fraction(factorial(DEG)*P**2,DEG**DEG)
expected=[q for q in range(2,int(bound)+1) if prime(q) and (q==P or q%P in H)]
rows=json.loads((root/'quintic311-norms.json').read_text())
assert [r[0] for r in rows]==expected
for q,*v in rows:
    assert len(v)==DEG and all(type(x) is int for x in v)
    assert abs(multiplication(v).det())==q
print(json.dumps(dict(p=P,weight=-62,primitive_residue=g,subgroup_order=len(H),field_degree=DEG,
    period_polynomial=str(polynomial),period_basis_discriminant=discriminant,
    minkowski_bound=str(bound),minkowski_floor=int(bound),small_prime_norm_witnesses=len(rows),
    largest_witness_prime=expected[-1],all_checked=True),indent=2))
