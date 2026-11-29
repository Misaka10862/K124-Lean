"""Build the Lean inputs for the two exact Eisenstein unitary determinants."""

import argparse
from hashlib import file_digest
from math import prod
from pathlib import Path
import sys

ORDER = 550


def read_inputs(source: Path, q: int):
    operator = source / f"operator_C{q}.txt"
    residues = source / f"det_residues{q}.txt"
    with operator.open("rb") as f:
        operator_sha = file_digest(f, "sha256").hexdigest()
    with residues.open("rb") as f:
        residue_sha = file_digest(f, "sha256").hexdigest()
    with operator.open() as f:
        n = int(next(f))
        rows = [tuple(map(int, line.split())) for line in f]
    if n != ORDER or len(rows) != n or any(len(row) != n for row in rows):
        raise ValueError(f"expected a {ORDER}×{ORDER} operator in {operator}")
    with residues.open() as f:
        header = next(f).split()
        if header[:5] != ["q", str(q), "dimension", str(n), "reconstruction"]:
            raise ValueError(f"unexpected residue header in {residues}")
        count = int(header[5])
        all_records = [tuple(map(int, line.split())) for line in f]
    records = all_records[:count]
    if len(records) != count or len({p for p, _ in records}) != count:
        raise ValueError("incorrect reconstruction prime list")
    if any(not (p >= 2 and 0 <= r < p) for p, r in records):
        raise ValueError("noncanonical residue in the reconstruction list")
    shift = 2 * (q**248 + (q - 1) * q**122 + 1)
    bound = max(sum(abs((shift if i == j else 0) - rows[i][j])
                    for i in range(n)) for j in range(n))
    expected = int((source / f"det_W{q}.txt").read_text())
    if abs(expected) > bound**n or prod(p for p, _ in records) <= 2 * bound**n:
        raise ValueError("the determinant and the CRT modulus do not meet the signed bound")
    if any(expected % p != r for p, r in records):
        raise ValueError("a recorded residue disagrees with the proposed determinant")
    return rows, records, bound, operator_sha, residue_sha


def write_modules(source: Path, output: Path, q: int) -> None:
    rows, records, bound, operator_sha, residue_sha = read_inputs(source, q)
    label = f"EisensteinUnitaryCRT{q}"
    output.mkdir(parents=True, exist_ok=True)
    path = output / f"{label}.lean"
    with path.open("w") as lean:
        lean.write(f"""import CertificateData
import DeterminantCRT
import VerifiedRowDeterminant
import Mathlib.Algebra.Field.ZMod

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace K124.{label}

open scoped BigOperators

/- SHA-256 of operator_C{q}.txt: {operator_sha}
   SHA-256 of det_residues{q}.txt: {residue_sha} -/
private def operatorText : Array String := #[
""")
        for offset in range(0, ORDER, 12):
            if offset:
                lean.write(",\n")
            text = "\n".join(" ".join(map(str, row)) for row in rows[offset:offset + 12])
            lean.write('  r#"' + text + '"#')
        lean.write('\n]\n\nprivate def residueText : String := r#"')
        lean.write("\n".join(f"{p} {r}" for p, r in records))
        lean.write(f""""#

private def operatorData : Array (Array ℤ) :=
  operatorText.foldl (fun acc block => acc ++
    (block.splitOn "\\n").toArray.map fun row =>
      (row.splitOn " ").toArray.map fun value => value.toInt?.getD 0) #[]

def operator : Matrix (Fin {ORDER}) (Fin {ORDER}) ℤ :=
  fun i j => (operatorData[i.val]!)[j.val]!

def shift : ℤ := 2 * ({q} ^ 248 + ({q} - 1) * {q} ^ 122 + 1)

def shifted : Matrix (Fin {ORDER}) (Fin {ORDER}) ℤ :=
  shift • (1 : Matrix _ _ ℤ) - operator

def records : List (ℕ × ℕ) :=
  (residueText.splitOn "\\n").filterMap fun line =>
    match line.splitOn " " with
    | [a, b] => do
      let p ← a.toNat?
      let r ← b.toNat?
      pure (p, r)
    | _ => none

def moduli : Finset ℕ := (records.map Prod.fst).toFinset

def columnBound : ℤ := {bound}

def expected : ℤ := w{q}

private theorem checkedPrimes :
    (records.all fun r => decide r.1.Prime) = true := by native_decide

private theorem checkedColumnBound :
    ∀ (j : Fin {ORDER}), (∑ i, |shifted i j|) ≤ columnBound := by native_decide

private theorem checkedValueBound :
    |expected| ≤ columnBound ^ {ORDER} := by native_decide

private theorem checkedModulusSize :
    2 * columnBound ^ {ORDER} < ((∏ p ∈ moduli, p : ℕ) : ℤ) := by native_decide

private theorem checkedExpectedResidues :
    (records.all fun r => decide ((r.2 : ZMod r.1) = (expected : ZMod r.1))) = true := by
  native_decide

/-- A row-reduction result for one of the saved prime residues. -/
def verifyResidue (r : ℕ × ℕ) : Bool :=
  if h : r.1.Prime then
    letI : Fact r.1.Prime := ⟨h⟩
    decide (RowDeterminant.determinantByReduction
      (RowDeterminant.ofMatrix (shifted.map fun z => (z : ZMod r.1))) = some (r.2 : ZMod r.1))
  else false

theorem verifyResidueSound (r : ℕ × ℕ) (h : verifyResidue r = true) :
    (shifted.map fun z => (z : ZMod r.1)).det = (r.2 : ZMod r.1) := by
  by_cases hprime : r.1.Prime
  · let : Fact r.1.Prime := ⟨hprime⟩
    unfold verifyResidue at h
    rw [dif_pos hprime] at h
    have hv := RowDeterminant.determinantByReductionSound _ _ (of_decide_eq_true h)
    simpa only [RowDeterminant.asMatrixOfMatrix] using hv
  · simp [verifyResidue, hprime] at h

/-- The exact determinant follows once every listed matrix residue has been checked. -/
theorem determinantFromCheckedResidues
    (h : ∀ r ∈ records, verifyResidue r = true) : shifted.det = expected := by
  apply determinantEqOfCheckedPrimeResidues shifted moduli columnBound expected _
    checkedColumnBound checkedValueBound checkedModulusSize _
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact of_decide_eq_true (List.all_eq_true.mp checkedPrimes r hr)
  · intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact (verifyResidueSound r (h r hr)).trans
      (of_decide_eq_true (List.all_eq_true.mp checkedExpectedResidues r hr))

#print axioms determinantFromCheckedResidues

end K124.{label}
""")
    p, r = records[0]
    (output / f"EisensteinUnitaryPilot{q}.lean").write_text(f"""import {label}

namespace K124.{label}

theorem firstResidueCheck : verifyResidue ({p}, {r}) = true := by native_decide

theorem firstResidue :
    (shifted.map fun z => (z : ZMod {p})).det = ({r} : ZMod {p}) :=
  verifyResidueSound ({p}, {r}) firstResidueCheck

#print axioms firstResidue

end K124.{label}
""")
    print(f"E{q}: {ORDER} rows, {len(records)} reconstruction primes, first prime {p}")


def main() -> None:
    sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=Path("recompute/e62"))
    parser.add_argument("--output", type=Path, default=Path("theory-124"))
    args = parser.parse_args()
    for q in (2, 5):
        write_modules(args.source, args.output, q)


if __name__ == "__main__":
    main()
