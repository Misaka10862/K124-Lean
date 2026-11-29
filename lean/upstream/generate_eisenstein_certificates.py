"""Emit Lean checks of the exact level-three Type II and adjoint determinants."""

import argparse
from hashlib import file_digest
import json
from pathlib import Path
import sys

sys.set_int_max_str_digits(0)


def multiply(rows: list[list[int]], other: list[list[int]]) -> list[list[int]]:
    columns = list(zip(*other, strict=True))
    return [[sum(x * y for x, y in zip(row, col, strict=True)) for col in columns] for row in rows]


def fraction_free_lu(matrix: list[list[int]]):
    order = len(matrix)
    work = [row.copy() for row in matrix]
    lower = [[0] * order for _ in range(order)]
    upper = [[0] * order for _ in range(order)]
    perm = list(range(order))
    pivots = []
    previous = 1
    for col in range(order):
        pivot_row = next((i for i in range(col, order) if work[i][col]), None)
        if pivot_row is None:
            raise ValueError(f"singular factorization at column {col}")
        work[col], work[pivot_row] = work[pivot_row], work[col]
        lower[col], lower[pivot_row] = lower[pivot_row], lower[col]
        perm[col], perm[pivot_row] = perm[pivot_row], perm[col]
        pivot = work[col][col]
        pivots.append(pivot)
        upper[col] = work[col].copy()
        for row in range(col + 1, order):
            entry = work[row][col]
            lower[row][col] = entry
            for j in range(col + 1, order):
                work[row][j], remainder = divmod(pivot * work[row][j] - entry * work[col][j], previous)
                if remainder:
                    raise ArithmeticError(f"inexact Bareiss division at row {row}, column {j}")
            work[row][col] = 0
        previous = pivot
    return lower, upper, pivots, perm


def raw_matrix(rows: list[list[int]]) -> str:
    return 'r#"' + "\n".join(" ".join(map(str, row)) for row in rows) + '"#'


def nat_array(data: list[int]) -> str:
    return "#[" + ", ".join(map(str, data)) + "]"


def generate(
    directory: Path, checksum: str, label: str, hecke: list[list[int]],
    numeric_shift: int, shift_expr: str, expected: int,
) -> str:
    order = len(hecke)
    shifted = multiply(hecke, hecke)
    for i, row in enumerate(shifted):
        row[i] -= numeric_shift
    lower, upper, pivots, perm = fraction_free_lu(shifted)
    if abs(pivots[-1]) != expected:
        raise ArithmeticError(f"{label}: determinant disagrees with the recorded value")
    inverse = [perm.index(i) for i in range(order)]
    name = "Eisenstein" + label
    lean = f"""import DeterminantAbsLU
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124.{name}

/- Source classical_e3_recomputed.json has SHA-256 {checksum}. -/
private def heckeText : String := {raw_matrix(hecke)}
private def lowerText : String := {raw_matrix(lower)}
private def upperText : String := {raw_matrix(upper)}
private def pivotsText : String := "{' '.join(map(str, pivots))}"

private def entries (text : String) : Array (Array Int) :=
  (text.splitOn "\\n").toArray.map fun row =>
    (row.splitOn " ").toArray.map fun s => s.toInt?.getD 0

private def hData := entries heckeText
private def lData := entries lowerText
private def uData := entries upperText
private def pivots := (pivotsText.splitOn " ").toArray.map fun s => s.toInt?.getD 0
private def permData := {nat_array(perm)}
private def inverseData := {nat_array(inverse)}

abbrev I := Fin {order}
def T : Matrix I I Int := fun i j => (hData[i.val]!)[j.val]!
def shift : Int := {shift_expr}
def test : Matrix I I Int := T ^ 2 - shift • 1
def expected : Nat := {expected}

private def toRat : Matrix I I ℚ := test.map fun x => (x : ℚ)
private def lower : Matrix I I ℚ := fun i j =>
  if i = j then 1 else if j < i then
    (((lData[i.val]!)[j.val]! : Int) : ℚ) / (pivots[j.val]! : ℚ)
  else 0
private def upper : Matrix I I ℚ := fun i j =>
  if i ≤ j then
    (((uData[i.val]!)[j.val]! : Int) : ℚ) /
      (if i.val = 0 then 1 else (pivots[i.val - 1]! : ℚ))
  else 0

private def p (i : I) : I := ⟨permData[i.val]! % {order}, Nat.mod_lt _ (by decide)⟩
private def pinv (i : I) : I := ⟨inverseData[i.val]! % {order}, Nat.mod_lt _ (by decide)⟩
private theorem invLeft : ∀ i : I, pinv (p i) = i := by decide
private theorem invRight : ∀ i : I, p (pinv i) = i := by decide
private def rowPerm : Equiv.Perm I := ⟨p, pinv, invLeft, invRight⟩

private theorem factorization :
    ∀ i j : I, toRat (p i) j = (lower * upper) i j := by native_decide

private theorem diagonalAbs : |∏ i : I, upper i i| = (expected : ℚ) := by native_decide

/-- The determinant magnitude of the shifted square of the recorded Hecke matrix. -/
theorem determinantNatAbs : test.det.natAbs = expected := by
  have hl : lower.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [lower, ne_of_lt hij, not_lt.mpr hij.le]
  have hu : upper.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [upper, not_le.mpr hij]
  have hm : toRat.submatrix rowPerm id = lower * upper := by
    ext i j
    exact factorization i j
  have hLower : (∏ i : I, lower i i) = 1 := by simp [lower]
  have h := determinantAbsOfLU toRat lower upper rowPerm hm hl hu
  rw [hLower, one_mul, diagonalAbs] at h
  have hcast : (test.det : ℚ) = toRat.det := Int.cast_det test
  rw [← hcast] at h
  have hInt : |test.det| = (expected : Int) := by exact_mod_cast h
  have habs : (|test.det|).natAbs = test.det.natAbs := by
    by_cases hnonneg : 0 ≤ test.det
    · rw [abs_of_nonneg hnonneg]
    · rw [abs_of_neg (lt_of_not_ge hnonneg), Int.natAbs_neg]
  simpa only [habs, Int.natAbs_natCast] using congrArg Int.natAbs hInt

#print axioms determinantNatAbs

end K124.{name}
"""
    (directory / f"{name}.lean").write_text(lean)
    print(name, "dimension", order, "digits", len(str(expected)))
    return name


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    with args.source.open("rb") as file:
        checksum = file_digest(file, "sha256").hexdigest()
    doc = json.loads(args.source.read_text())
    if doc["e"] != 62:
        raise ValueError("the certificate must have weight parameter e=62")
    args.output.mkdir(parents=True, exist_ok=True)
    imports = []
    for q in (2, 5):
        probe = doc["probes"][str(q)]
        for tag, k, shift, expr, signed in (
            ("TypeII", 125, (q**124 - 1)**2, f"({q} ^ 124 - 1) ^ 2", probe["C_factors"][0]),
            ("AdjointPlus", 63, -(q**62 + 1)**2, f"-(({q} ^ 62 + 1) ^ 2)", probe["J_factors"][0]),
            ("AdjointMinus", 63, (q**62 - 1)**2, f"({q} ^ 62 - 1) ^ 2", probe["J_factors"][1]),
        ):
            rows = [[int(x) for x in row] for row in doc["matrices"][str(k)][str(q)]]
            order = 40 if k == 125 else 20
            if len(rows) != order or any(len(row) != order for row in rows):
                raise ValueError("wrong dimension in the stored Hecke matrix")
            name = generate(args.output, checksum, f"Probe{q}{tag}", rows, shift, expr, abs(int(signed)))
            imports.append(f"import {name}")
    lean = "\n".join(imports) + "\nimport CertificateData\n\nnamespace K124\n\n"
    for q in (2, 5):
        a = f"EisensteinProbe{q}"
        lean += f"""theorem eisensteinClassicalC{q} :
    {a}TypeII.test.det.natAbs = c{q} :=
  {a}TypeII.determinantNatAbs

theorem eisensteinClassicalJ{q} :
    ({a}AdjointPlus.test.det * {a}AdjointMinus.test.det).natAbs = j{q} := by
  rw [Int.natAbs_mul, {a}AdjointPlus.determinantNatAbs, {a}AdjointMinus.determinantNatAbs]
  decide +kernel

#print axioms eisensteinClassicalC{q}
#print axioms eisensteinClassicalJ{q}

"""
    (args.output / "EisensteinClassicalDeterminants.lean").write_text(lean + "end K124\n")


if __name__ == "__main__":
    main()
