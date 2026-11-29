#!/usr/bin/env python3
"""Reproduce the finite Fourier tables used to identify the certified Hecke matrices."""

import argparse
import hashlib
import importlib
import json
from pathlib import Path
import sys


def emit(output, name, coefs, k, probes):
    d = len(coefs)
    limit = max(q for q, _, _, _ in probes) * d
    if any(len(col) <= limit for col in coefs):
        raise ValueError("insufficient Fourier precision")
    rows = [" ".join(str(col[n]) for col in coefs) for n in range(limit + 1)]
    digest = hashlib.sha256(("\n".join(rows) + "\n").encode()).hexdigest()
    imports = "".join(f"import {module}\n" for _, _, module, _ in probes)
    blocks = ",\n".join(
        '  r#"' + "\n".join(rows[i:i + 12]) + '"#'
        for i in range(0, len(rows), 12)
    )
    content = f"""import FourierMatrix
import Mathlib.Data.List.FinRange
{imports}
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124.{name}

abbrev I := Fin {d}

/- Coefficient rows 0 through {limit}, SHA-256 {digest}. -/
private def coefficientBlocks : Array String := #[
{blocks}
]

private def coefficientData : Array (Array Int) :=
  coefficientBlocks.foldl (fun acc block => acc ++ (block.splitOn "\\n").toArray.map fun row =>
    (row.splitOn " ").toArray.map fun s => s.toInt?.getD 0) #[]

def basis (n : Nat) (j : I) : Int := (coefficientData[n]!)[j.val]!

private theorem below : ∀ i j : I, i < j → basis (i.val + 1) j = 0 := by
  native_decide

private theorem diag : ∀ i : I, basis (i.val + 1) i = 1 := by
  native_decide

theorem determinantOne : (firstFourierRows basis).det = 1 :=
  firstFourierRowsDetOne basis below diag

"""
    for q, χ, _, matrix in probes:
        content += f"""private theorem checkedRowsAt{q} :
    ((List.finRange {d}).all fun i => (List.finRange {d}).all fun j =>
      decide ((firstFourierRows basis * {matrix}) i j =
        heckeFourierRows {q} {k - 1} ({χ}) basis i j)) = true := by
  native_decide

theorem heckeRowsAt{q} :
    firstFourierRows basis * {matrix} = heckeFourierRows {q} {k - 1} ({χ}) basis := by
  ext i j
  have hi := (List.all_eq_true.mp checkedRowsAt{q}) i (by simp)
  exact of_decide_eq_true ((List.all_eq_true.mp hi) j (by simp))

#print axioms heckeRowsAt{q}

"""
    content += f"#print axioms determinantOne\n\nend K124.{name}\n"
    (output / f"{name}.lean").write_text(content)
    print(f"{name}: {d} columns, {limit + 1} rows, {digest}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--round3", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    args = p.parse_args()
    root = args.round3.resolve()
    out = args.output
    out.mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(root))
    classical = importlib.import_module("classical_checks")
    gaussian = importlib.import_module("gaussian_classical")

    saved = json.loads((root / "classical_e3_recomputed.json").read_text())
    if saved["e"] != 62:
        raise ValueError("expected weight parameter 62")
    for k, name, kind in [(125, "Eisenstein125Fourier", "TypeII"), (63, "Eisenstein63Fourier", "AdjointPlus")]:
        forms = classical.basis(k, 5)
        probes = []
        for q in (2, 5):
            matrix = [[int(x) for x in row] for row in saved["matrices"][str(k)][str(q)]]
            if classical.hecke(forms, k, q) != matrix:
                raise ValueError(f"Eisenstein weight {k}, prime {q} does not match the saved matrix")
            module = f"EisensteinProbe{q}{kind}"
            probes.append((q, -1, module, f"{module}.T"))
        emit(out, name, forms, k, probes)

    for level, k, discriminant, label, saved_name in [
        (8, 125, -4, "C4", "C4"),
        (8, 125, -8, "C8", "C8"),
        (16, 63, -4, "Jplus", "J"),
    ]:
        forms, bound, _ = gaussian.forms(level, k, discriminant)
        with (root / "gaussian_classical62" / f"{saved_name}_T3.txt").open() as source:
            d = int(next(source))
            matrix = [[int(x) for x in row.split()] for row in source]
        if len(forms) != d or gaussian.hecke3(forms, k, discriminant, bound) != matrix:
            raise ValueError(f"Gaussian space {label} does not match the saved matrix")
        module = f"Gaussian{label}HeckeCertificate"
        emit(out, f"Gaussian{label}Fourier", forms, k,
             [(3, gaussian.character(discriminant, 3), module, f"{module}.heckeMatrix")])


if __name__ == "__main__":
    main()
