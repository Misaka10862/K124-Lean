"""Generate Lean data from the archived unitary neighbor and pairing lists."""

import argparse
import json
from pathlib import Path

from verify_unitary_neighbors import check_input, conj, normalized_label


INPUTS = (("e62", (2, 5), 1), ("gaussian62", (3,), 0))


def flatten_matrix(matrix):
    return tuple(x for row in matrix for entry in row for x in entry)


def compile_input(data, q, linear):
    key = f"N{q}"
    numerators = data[key]
    position = {flatten_matrix(matrix): i for i, matrix in enumerate(numerators)}
    labels = {normalized_label(matrix, q, linear): i for i, matrix in enumerate(numerators)}
    paired = []
    for weight, matrix in data[f"{key}_paired"]:
        first = position[flatten_matrix(matrix)]
        opposite = [[conj(x, linear) for x in row] for row in matrix]
        second = labels[normalized_label(opposite, q, linear)]
        if weight != 1 + (first != second):
            raise ValueError(f"inconsistent conjugation weight at q={q}, position {first}")
        paired.append((first, second if weight == 2 else -1))
    return list(map(flatten_matrix, numerators)), paired


def lean_payload(rows):
    blocks = []
    for start in range(0, len(rows), 100):
        lines = [" ".join(map(str, row)) for row in rows[start:start + 100]]
        blocks.append('  r#"' + "\n".join(lines) + '"#')
    return "#[\n" + ",\n".join(blocks) + "\n]"


def write_module(output, q, linear, checked, numerators, pairs):
    n, m = len(numerators), len(pairs)
    b = f"({-linear})" if linear else "0"
    json_hash, txt_hash = (checked[f"setup_{suffix}_sha256"] for suffix in ("json", "txt"))
    target = output / f"UnitaryStoredNeighbors{q}.lean"
    target.write_text(f'''import UnitaryNeighborCertificate

/- SHA-256 setup.json {json_hash}
   SHA-256 setup.txt  {txt_hash} -/

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124.UnitaryNeighbors.Probe{q}

private def decode (blocks : Array String) : Array (Array ℤ) :=
  blocks.foldl (fun acc block => acc ++ (block.splitOn "\\n").toArray.map fun row =>
    (row.splitOn " ").toArray.map fun token => token.toInt?.getD 0) #[]

private def numerators : Array (Array ℤ) := decode {lean_payload(numerators)}

private def pairs : Array (Array ℤ) := decode {lean_payload(pairs)}

def table : NeighborTable {b} {n} {m} where
  numerator i := fun j k =>
    let row := numerators[i.val]!
    let offset := 6 * j.val + 2 * k.val
    ⟨row[offset]!, row[offset+1]!⟩
  pairs i :=
    let row := pairs[i.val]!
    let second := row[1]!
    ⟨Fin.ofNat {n} row[0]!.toNat, if second < 0 then none else some (Fin.ofNat {n} second.toNat)⟩

theorem unitaryNumerators : table.hasScaledUnitaryNumerators {q} := by native_decide
theorem distinctCosets : table.noDuplicateCosets {q} := by native_decide
theorem matchedConjugates : table.conjugationMatches {q} := by native_decide
theorem exhaustivePairing : table.pairingEnumerates := by native_decide

#print axioms unitaryNumerators
#print axioms distinctCosets
#print axioms matchedConjugates
#print axioms exhaustivePairing

end K124.UnitaryNeighbors.Probe{q}
''', encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=Path("round3"))
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for name, probes, linear in INPUTS:
        folder = args.source / name
        data = json.loads((folder / "setup.json").read_bytes())
        for q, checked in zip(probes, check_input(folder, probes, linear), strict=True):
            write_module(args.output, q, linear, checked, *compile_input(data, q, linear))
    print("UNITARY_NEIGHBOR_CERTIFICATE_SOURCES_OK")


if __name__ == "__main__":
    main()
