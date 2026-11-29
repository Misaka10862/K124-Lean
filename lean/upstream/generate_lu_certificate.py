"""Encode one recomputed Gaussian matrix and its triangular certificate for Lean."""

import argparse
import hashlib
import json
from math import gcd
from pathlib import Path

def read_matrix(path: Path) -> list[list[int]]:
    with path.open() as f:
        n = int(next(f))
        rows = [list(map(int, line.split())) for line in f]
    if len(rows) != n or any(len(row) != n for row in rows):
        raise ValueError(f"matrix size disagrees with the header: {path}")
    return rows


def unit_pivot_lu(matrix: list[list[int]], modulus: int):
    n = len(matrix)
    perm = list(range(n))
    upper = [[a % modulus for a in row] for row in matrix]
    lower = [[0] * n for _ in range(n)]
    for i in range(n):
        k = next((k for k in range(i, n) if gcd(upper[k][i], modulus) == 1), None)
        if k is None:
            raise ValueError(f"no invertible pivot in column {i}")
        perm[i], perm[k] = perm[k], perm[i]
        upper[i], upper[k] = upper[k], upper[i]
        lower[i], lower[k] = lower[k], lower[i]
        lower[i][i] = 1
        inv = pow(upper[i][i], -1, modulus)
        for j in range(i + 1, n):
            scale = upper[j][i] * inv % modulus
            lower[j][i] = scale
            upper[j][i] = 0
            for k in range(i + 1, n):
                upper[j][k] = (upper[j][k] - scale * upper[i][k]) % modulus
    return perm, lower, upper


def lean_array(items, show=str):
    return "#[" + ", ".join(show(x) for x in items) + "]"


def raw_matrix(rows):
    return 'r#"' + "\n".join(" ".join(map(str, row)) for row in rows) + '"#'


HECKE_DATA = {
    "C4": ("C4_T3", "(3 ^ 124 - 1) ^ 2"),
    "C8": ("C8_T3", "(3 ^ 124 + 1) ^ 2"),
    "Jplus": ("J_T3", "-((3 ^ 62 + 1) ^ 2)"),
    "Jminus": ("J_T3", "(3 ^ 62 - 1) ^ 2"),
}


def generate(label: str, root: Path, directory: Path, hecke: bool = False):
    original = root / "gaussian_classical62" / f"{label}.txt"
    matrix = read_matrix(original)
    modulus = int(json.loads((root / "closing_certificate.json").read_text())["H"])
    perm, lower, upper = unit_pivot_lu(matrix, modulus)
    order = len(matrix)
    input_file = original
    input_matrix = matrix
    matrix_def = "def original : Matrix I I Int := fun i j => (originalData[i.val]!)[j.val]!"
    name = f"Gaussian{label}ModUnit"
    if hecke:
        matrix_name, shift = HECKE_DATA[label]
        input_file = root / "gaussian_classical62" / f"{matrix_name}.txt"
        input_matrix = read_matrix(input_file)
        if len(input_matrix) != order:
            raise ValueError(f"the Hecke matrix and {label} have different sizes")
        matrix_def = (
            "def heckeMatrix : Matrix I I Int := fun i j => (originalData[i.val]!)[j.val]!\n"
            f"def shift : Int := {shift}\n"
            "def original : Matrix I I Int := heckeMatrix ^ 2 - shift • 1"
        )
        name = f"Gaussian{label}HeckeCertificate"
    checksum = hashlib.sha256(input_file.read_bytes()).hexdigest()
    output = f"""import MatrixLUCertificate
import ModularDeterminantUnit
import CertificateData

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

namespace K124
namespace {name}

/- SHA-256 of {input_file.name}: {checksum} -/
private def matrixText : String := {raw_matrix(input_matrix)}
private def lowerText : String := {raw_matrix(lower)}
private def upperText : String := {raw_matrix(upper)}

private def entries (s : String) : Array (Array Int) :=
  (s.splitOn "\\n").toArray.map fun row =>
    (row.splitOn " ").toArray.map fun value => value.toInt?.getD 0

private def originalData := entries matrixText
private def lowerData := entries lowerText
private def upperData := entries upperText
private def permutation := {lean_array(perm)}
private def inversePermutation := {lean_array([perm.index(i) for i in range(order)])}

abbrev I := Fin {order}
abbrev R := ZMod candidate

{matrix_def}
def reduced : Matrix I I R := original.map fun a => (a : R)
def lower : Matrix I I R := fun i j =>
  if i = j then 1 else if j < i then ((lowerData[i.val]!)[j.val]! : R) else 0
def upper : Matrix I I R := fun i j =>
  if i ≤ j then (((upperData[i.val]!)[j.val]!).toNat : R) else 0

def p (i : I) : I := ⟨permutation[i.val]! % {order}, Nat.mod_lt _ (by decide)⟩
def pinv (i : I) : I := ⟨inversePermutation[i.val]! % {order}, Nat.mod_lt _ (by decide)⟩

private theorem invLeft : ∀ i : I, pinv (p i) = i := by decide
private theorem invRight : ∀ i : I, p (pinv i) = i := by decide
private def rowPerm : Equiv.Perm I := ⟨p, pinv, invLeft, invRight⟩

private theorem factorization :
    ∀ i j : I, reduced (p i) j = (lower * upper) i j := by native_decide

private theorem pivotsCoprime :
    ∀ i : I, (((upperData[i.val]!)[i.val]!).toNat).Coprime candidate := by native_decide

theorem reducedDeterminantIsUnit : IsUnit reduced.det := by
  apply unitDeterminantOfLU reduced lower upper rowPerm
  · ext i j
    exact factorization i j
  · intro i j hij
    change i < j at hij
    simp [lower, ne_of_lt hij, not_lt.mpr hij.le]
  · intro i j hij
    change j < i at hij
    simp [upper, not_le.mpr hij]
  · intro i
    simp [lower]
  · intro i
    simp only [upper, le_refl, if_true]
    exact (ZMod.isUnit_iff_coprime _ _).mpr (pivotsCoprime i)

theorem determinantPrimeToCandidateDivisor {{ℓ : ℕ}} [Fact ℓ.Prime] (hℓ : ℓ ∣ candidate) :
    ¬ (ℓ : ℤ) ∣ original.det :=
  determinantNotDvdOfModularUnit hℓ original reducedDeterminantIsUnit

#print axioms reducedDeterminantIsUnit
#print axioms determinantPrimeToCandidateDivisor

end {name}
end K124
"""
    (directory / f"{name}.lean").write_text(output)
    print(f"{label}: {order} pivots, input SHA-256 {checksum}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("label", choices=("C4", "C8", "Jplus", "Jminus"))
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2] / "round3")
    parser.add_argument("--output", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--hecke", action="store_true", help="form the shifted square in Lean")
    args = parser.parse_args()
    generate(args.label, args.root, args.output, args.hecke)
