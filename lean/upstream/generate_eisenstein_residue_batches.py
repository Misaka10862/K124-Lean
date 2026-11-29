"""Generate independently checkable residue batches and their exact CRT aggregator."""

import argparse
from pathlib import Path


def reconstruction_count(source: Path, q: int) -> int:
    with (source / f"det_residues{q}.txt").open() as f:
        header = next(f).split()
    if header[:5] != ["q", str(q), "dimension", "550", "reconstruction"]:
        raise ValueError("unexpected determinant residue header")
    return int(header[5])


def generate(source: Path, output: Path, q: int, batch_size: int, fast: bool) -> list[str]:
    count = reconstruction_count(source, q)
    base = f"EisensteinUnitaryCRT{q}"
    ns = f"K124.{base}"
    if fast:
        base = f"EisensteinUnitaryFastCRT{q}"
    verify = "verifyFastResidue" if fast else "verifyResidue"
    reconstruct = "determinantFromFastResidues" if fast else "determinantFromCheckedResidues"
    starts = list(range(0, count, batch_size))
    names = [f"{base}Batch{i:03}" for i in range(len(starts))]
    for i, start in enumerate(starts):
        (output / f"{names[i]}.lean").write_text(f"""import {base}

namespace {ns}

theorem verifiedBatch{i:03} :
    (((records.drop {start}).take {batch_size}).all {verify}) = true := by
  native_decide

end {ns}
""")
    final = f"""{chr(10).join('import ' + name for name in names)}

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace {ns}

private theorem allOfTakeDrop (rs : List (ℕ × ℕ)) (k : ℕ)
    (hTake : ((rs.take k).all {verify}) = true)
    (hDrop : ((rs.drop k).all {verify}) = true) :
    (rs.all {verify}) = true := by
  rw [← List.take_append_drop k rs, List.all_append, hTake, hDrop]

private theorem checkedSuffix{len(starts):03} :
    ((records.drop {len(starts) * batch_size}).all {verify}) = true := by
  native_decide

"""
    for i in reversed(range(len(starts))):
        final += f"""private theorem checkedSuffix{i:03} :
    ((records.drop {starts[i]}).all {verify}) = true := by
  apply allOfTakeDrop _ {batch_size} verifiedBatch{i:03}
  rw [List.drop_drop]
  exact checkedSuffix{i+1:03}

"""
    final += f"""theorem exactUnitaryDeterminant : shifted.det = expected :=
  {reconstruct}
    (List.all_eq_true.mp (by simpa only [List.drop_zero] using checkedSuffix000))

#print axioms exactUnitaryDeterminant

end {ns}
"""
    (output / f"{base}Exact.lean").write_text(final)
    return names


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=Path("recompute/e62"))
    parser.add_argument("--output", type=Path, default=Path("theory-124"))
    parser.add_argument("--batch-size", type=int, required=True)
    parser.add_argument("--fast", action="store_true")
    args = parser.parse_args()
    if args.batch_size < 1:
        raise ValueError("positive batch size required")
    args.output.mkdir(parents=True, exist_ok=True)
    modules = []
    for q in (2, 5):
        modules.extend(generate(args.source, args.output, q, args.batch_size, args.fast))
    manifest = "EisensteinUnitaryFastBatches.txt" if args.fast else "EisensteinUnitaryBatches.txt"
    (args.output / manifest).write_text("\n".join(modules) + "\n")
    print(f"Generated {len(modules)} batch modules")


if __name__ == "__main__":
    main()
