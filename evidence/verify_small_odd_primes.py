"""Recheck which small odd primes need the cyclotomic class number input."""

import argparse
from fractions import Fraction
import json
from math import comb, gcd, isqrt
from pathlib import Path
import re


def integer_constant(source, name):
    match = re.search(rf"(?m)^def {re.escape(name)} : Nat := ([0-9]+)$", source)
    if not match:
        raise ValueError(f"missing numeral for {name}")
    digits = match.group(1)
    value = 0
    for start in range(0, len(digits), 1000):
        chunk = digits[start:start + 1000]
        value = value * 10 ** len(chunk) + int(chunk)
    return value


def bernoulli_through(bound):
    values = [Fraction(1)]
    for n in range(1, bound + 1):
        values.append(-sum(comb(n + 1, k) * b for k, b in enumerate(values)) / (n + 1))
    return values


def verify(certificate_path):
    source = certificate_path.read_text()
    obstruction2 = (integer_constant(source, "c2") * integer_constant(source, "j2")
                    * integer_constant(source, "u2"))
    obstruction5 = (integer_constant(source, "c5") * integer_constant(source, "j5")
                    * integer_constant(source, "u5"))
    common = gcd(obstruction2, obstruction5)
    assert common == integer_constant(source, "recordedGcd")

    bound = 83
    primes = [p for p in range(3, bound + 1, 2)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    bernoulli = bernoulli_through(bound - 3)
    class_number_primes = []
    rows = []
    for p in primes:
        residues = {2: obstruction2 % p, 5: obstruction5 % p}
        irregular_indices = [j for j in range(2, p - 2, 2)
                             if bernoulli[j].numerator % p == 0]
        usable_probes = [q for q, value in residues.items() if p > 5 and value != 0]
        if usable_probes:
            assert 124 % (p - 1) != 0
        else:
            class_number_primes.append(p)
            assert not irregular_indices
        rows.append({"prime": p, "obstruction_residues": residues, "gcd_residue": common % p,
                     "usable_eisenstein_probes": usable_probes, "irregular_indices": irregular_indices})

    assert class_number_primes == [3, 5, 7, 11, 13, 17, 19, 23, 29, 41, 83]
    assert {row["prime"]: row["irregular_indices"] for row in rows if row["irregular_indices"]} == {
        37: [32], 59: [44], 67: [58]
    }
    return {"bound": bound, "primes_using_class_number": class_number_primes, "rows": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.certificate), indent=2))


if __name__ == "__main__":
    main()
