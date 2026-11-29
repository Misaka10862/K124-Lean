"""Emit the Lean data and row checks for the 1240-dimensional Gaussian test."""

import argparse
from hashlib import file_digest
from pathlib import Path


ORDER = 1240
ROWS_PER_CHECK = 40


def write_matrix_module(source: Path, target: Path, name: str) -> None:
    with source.open("rb") as file:
        checksum = file_digest(file, "sha256").hexdigest()
    with source.open() as data, target.open("w") as lean:
        order = int(next(data))
        if order != ORDER:
            raise ValueError(f"wrong matrix size in {source}: {order}")
        lean.write(f"namespace K124.GaussianPair\n\n/- SHA-256 {checksum} -/\n")
        lean.write(f"def {name} : Array String := #[\n")
        for start in range(0, order, 12):
            rows = []
            for _ in range(min(12, order - start)):
                row = next(data).split()
                if len(row) != order:
                    raise ValueError(f"wrong row size in {source}")
                rows.append(" ".join(row))
            if start:
                lean.write(",\n")
            lean.write('  r#"' + "\n".join(rows) + '"#')
        if any(line.strip() for line in data):
            raise ValueError(f"extra rows in {source}")
        lean.write("\n]\n\nend K124.GaussianPair\n")
    print(f"{target.name}: SHA-256 {checksum}", flush=True)


def data_module(perm: list[int]) -> str:
    inverse = [0] * ORDER
    for i, x in enumerate(perm):
        inverse[x] = i
    show = lambda values: "#[" + ", ".join(map(str, values)) + "]"
    return f"""import CertificateData
import ModularDeterminantUnit
import GaussianPairEvaluationText
import GaussianPairActionText
import GaussianPairLowerText
import GaussianPairUpperText

namespace K124.GaussianPair

abbrev I := Fin {ORDER}
abbrev R := ZMod candidate

private def decode (blocks : Array String) : Array (Array Int) :=
  blocks.foldl (fun acc block => acc ++ (block.splitOn "\\n").toArray.map fun line =>
    (line.splitOn " ").toArray.map fun value => value.toInt?.getD 0) #[]

private def evaluationData := decode evaluationText
private def actionData := decode actionText
private def lowerData := decode lowerText
private def upperData := decode upperText
private def permutation := {show(perm)}
private def inversePermutation := {show(inverse)}

def evaluation : Matrix I I Int := fun i j => (evaluationData[i.val]!)[j.val]!
def action : Matrix I I Int := fun i j => (actionData[i.val]!)[j.val]!

def shift : Int := 3 ^ 248 + 2 * 3 ^ 122 + 1
def original : Matrix I I Int := shift • evaluation - action
def reduced : Matrix I I R := original.map fun a => (a : R)

def lower : Matrix I I R := fun i j =>
  if i = j then 1 else if j < i then ((lowerData[i.val]!)[j.val]! : R) else 0

def pivot (i j : I) : Nat := ((upperData[i.val]!)[j.val]!).toNat
def upper : Matrix I I R := fun i j =>
  if i ≤ j then (pivot i j : R) else 0

def p (i : I) : I := ⟨permutation[i.val]! % {ORDER}, Nat.mod_lt _ (by decide)⟩
def pinv (i : I) : I := ⟨inversePermutation[i.val]! % {ORDER}, Nat.mod_lt _ (by decide)⟩

abbrev RowCheck (lo hi : Nat) :=
  ∀ (i : I), lo ≤ i.val → i.val < hi → ∀ (j : I),
    reduced (p i) j = (lower * upper) i j

end K124.GaussianPair
"""


def write_checks(directory: Path) -> None:
    count = (ORDER + ROWS_PER_CHECK - 1) // ROWS_PER_CHECK
    names = [f"GaussianPairRows{i:02}" for i in range(count)]
    for i, name in enumerate(names):
        start = i * ROWS_PER_CHECK
        stop = min(start + ROWS_PER_CHECK, ORDER)
        (directory / f"{name}.lean").write_text(f"""import GaussianPairData

namespace K124.GaussianPair

theorem rows{i:02} : RowCheck {start} {stop} := by native_decide

#print axioms rows{i:02}

end K124.GaussianPair
""")
    # Nest the negative branches using the same indentation Lean uses for bullets.
    proof = []
    indent = "  "
    for i in range(count - 1):
        stop = ROWS_PER_CHECK * (i + 1)
        proof.append(f"{indent}by_cases bound{i} : i.val < {stop}")
        proof.append(f"{indent}· exact rows{i:02} i (by omega) bound{i} j")
        proof.append(f"{indent}·")
        indent += "  "
    proof.append(f"{indent}exact rows{count-1:02} i (by omega) hi j")
    imports = "\n".join(f"import {name}" for name in names)
    assembled_rows = "\n".join(proof)
    (directory / "GaussianPairCertificate.lean").write_text(f"""{imports}
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124.GaussianPair

private theorem invLeft : ∀ i : I, pinv (p i) = i := by native_decide
private theorem invRight : ∀ i : I, p (pinv i) = i := by native_decide
private def rowPerm : Equiv.Perm I := ⟨p, pinv, invLeft, invRight⟩
private theorem pivotsCoprime : ∀ i : I, (pivot i i).Coprime candidate := by native_decide

private theorem allRows : RowCheck 0 {ORDER} := by
  intro i _ hi j
{assembled_rows}

theorem reducedDeterminantIsUnit : IsUnit reduced.det := by
  apply unitDeterminantOfLU reduced lower upper rowPerm
  · ext i j
    exact allRows i (Nat.zero_le _) i.isLt j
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

end K124.GaussianPair
""")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path, default=Path("recompute"))
    parser.add_argument("--witness", type=Path, default=Path("gaussian-unitary-lu"))
    parser.add_argument("--output", type=Path, default=Path("theory-124"))
    args = parser.parse_args()
    refs = (
        (args.replay / "gaussian62/E.txt", "Evaluation", "evaluationText"),
        (args.replay / "gaussian62/B3.txt", "Action", "actionText"),
        (args.witness / "lower.txt", "Lower", "lowerText"),
        (args.witness / "upper.txt", "Upper", "upperText"),
    )
    perm = [int(row) for row in (args.witness / "permutation.txt").read_text().splitlines()]
    if sorted(perm) != list(range(ORDER)):
        raise ValueError("certificate permutation is invalid")
    args.output.mkdir(parents=True, exist_ok=True)
    for source, title, name in refs:
        write_matrix_module(source, args.output / f"GaussianPair{title}Text.lean", name)
    (args.output / "GaussianPairData.lean").write_text(data_module(perm))
    write_checks(args.output)
    print("GAUSSIAN_LEAN_SOURCES_OK")


if __name__ == "__main__":
    main()
