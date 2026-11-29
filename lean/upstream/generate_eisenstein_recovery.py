"""Expose the reconstructed Eisenstein evaluation and action matrices to Lean."""

import argparse
from hashlib import file_digest
from pathlib import Path

ORDER = 550
ROWS_PER_CHECK = 50

FILES = (
    ("Evaluation", "evaluationText", "E.txt", "d2f85e79a4bcf0d0def5393839b4a440bde773c9947f76f836642dfaa1b4eea3"),
    ("Action2", "actionTwoText", "B2.txt", "5cab226e4f67c9dacfd0d25894458b6ec4bfc294fc4401c6151a42af69206c49"),
    ("Action5", "actionFiveText", "B5.txt", "ebaf11e8f5cf627c382588f3ecfbf118f166e5d21b1f9d42859003725e89eeb7"),
)


def write_matrix_module(source: Path, target: Path, name: str, expected: str) -> None:
    with source.open("rb") as f:
        checksum = file_digest(f, "sha256").hexdigest()
    if checksum != expected:
        raise ValueError(f"wrong reconstructed input {source}")
    with source.open() as rows, target.open("w") as lean:
        n = int(next(rows))
        if n != ORDER:
            raise ValueError(f"unexpected matrix order in {source}")
        lean.write(f"namespace K124.EisensteinRecovery\n\n/- SHA-256 {checksum} -/\n")
        lean.write(f"def {name} : Array String := #[\n")
        for start in range(0, n, 12):
            block = []
            for _ in range(min(12, n - start)):
                fields = next(rows).split()
                if len(fields) != n:
                    raise ValueError(f"invalid row width in {source}")
                block.append(" ".join(fields))
            if start:
                lean.write(",\n")
            lean.write('  r#"' + "\n".join(block) + '"#')
        if any(line.strip() for line in rows):
            raise ValueError(f"extra entries in {source}")
        lean.write("\n]\n\nend K124.EisensteinRecovery\n")


def write_data(output: Path) -> None:
    (output / "EisensteinRecoveryData.lean").write_text("""import EisensteinRecoveryEvaluationText
import EisensteinRecoveryAction2Text
import EisensteinRecoveryAction5Text
import EisensteinUnitaryCRT2
import EisensteinUnitaryCRT5

namespace K124.EisensteinRecovery

abbrev I := Fin 550

private def decodeTable (blocks : Array String) : Array (Array Int) :=
  blocks.foldl (fun acc block => acc ++ (block.splitOn "\\n").toArray.map fun line =>
    (line.splitOn " ").toArray.map fun s => s.toInt?.getD 0) #[]

private def evalData := decodeTable evaluationText
private def actionTwoData := decodeTable actionTwoText
private def actionFiveData := decodeTable actionFiveText

def evaluation : Matrix I I Int := fun i j => (evalData[i.val]!)[j.val]!
def action2 : Matrix I I Int := fun i j => (actionTwoData[i.val]!)[j.val]!
def action5 : Matrix I I Int := fun i j => (actionFiveData[i.val]!)[j.val]!

abbrev RowCheck (R B : Matrix I I Int) (lo hi : Nat) :=
  ∀ (i : I), lo ≤ i.val → i.val < hi → ∀ (j : I),
    (evaluation * R) i j = ((2 : Int) • B) i j

end K124.EisensteinRecovery
""")


def write_rows(output: Path, q: int) -> list[str]:
    count = ORDER // ROWS_PER_CHECK
    if count * ROWS_PER_CHECK != ORDER:
        raise ValueError("this generator requires equal row groups")
    names = [f"EisensteinRecovery{q}Rows{i:02}" for i in range(count)]
    operator = f"EisensteinUnitaryCRT{q}.operator"
    for i, name in enumerate(names):
        lo = i * ROWS_PER_CHECK
        hi = lo + ROWS_PER_CHECK
        (output / f"{name}.lean").write_text(f"""import EisensteinRecoveryData

namespace K124.EisensteinRecovery

theorem qr{q}rows{i:02} : RowCheck {operator} action{q} {lo} {hi} := by
  native_decide

end K124.EisensteinRecovery
""")
    proof = []
    indent = "  "
    for i in range(count - 1):
        cut = ROWS_PER_CHECK * (i + 1)
        proof.append(f"{indent}by_cases h{i} : i.val < {cut}")
        proof.append(f"{indent}· exact qr{q}rows{i:02} i (by omega) h{i} j")
        proof.append(f"{indent}·")
        indent += "  "
    proof.append(f"{indent}exact qr{q}rows{count-1:02} i (by omega) i.isLt j")
    imports = "\n".join(f"import {name}" for name in names)
    assembled = "\n".join(proof)
    (output / f"EisensteinRecoveryExact{q}.lean").write_text(f"""{imports}
import Lean.Elab.Tactic.Omega

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124.EisensteinRecovery

theorem recovery{q} : evaluation * {operator} = (2 : Int) • action{q} := by
  ext i j
{assembled}

#print axioms recovery{q}

end K124.EisensteinRecovery
""")
    return names


def write_rank(output: Path) -> None:
    (output / "EisensteinRecoveryRank.lean").write_text("""import EisensteinRecoveryData
import VerifiedRowDeterminantFast
import Mathlib.Algebra.Field.ZMod

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124.EisensteinRecovery

abbrev P := ZMod 1000003
local instance : Fact (Nat.Prime 1000003) := ⟨by native_decide⟩

private def reduced : Matrix I I P := evaluation.map fun z => (z : P)

private theorem evaluationFullRankCheck :
    FastRowDeterminant.determinantByReduction (FastRowDeterminant.ofMatrix reduced) =
      some (512087 : P) := by
  native_decide

theorem evaluationDeterminantNonzero : evaluation.det ≠ 0 := by
  have he : reduced.det = (512087 : P) := by
    simpa only [FastRowDeterminant.asMatrixOfMatrix] using
      FastRowDeterminant.determinantByReductionSound _ _ evaluationFullRankCheck
  have hd : (512087 : P) ≠ 0 := by decide
  intro hz
  apply hd
  rw [← he, reduced, ← Int.cast_det, hz, Int.cast_zero]

#print axioms evaluationDeterminantNonzero

end K124.EisensteinRecovery
""")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=Path("recompute/e62"))
    parser.add_argument("--output", type=Path, default=Path("theory-124"))
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for label, name, filename, checksum in FILES:
        write_matrix_module(
            args.source / filename, args.output / f"EisensteinRecovery{label}Text.lean",
            name, checksum
        )
    write_data(args.output)
    rows = write_rows(args.output, 2) + write_rows(args.output, 5)
    write_rank(args.output)
    (args.output / "EisensteinRecoveryRows.txt").write_text("\n".join(rows) + "\n")
    print("EISENSTEIN_RECOVERY_SOURCES_OK")


if __name__ == "__main__":
    main()
