"""Generate exact Lean row checks for the three stored Hecke action matrices."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo
import json


PROBES = {
    2: (550, 50, "Eisenstein", "EisensteinRecovery", "EisensteinRecovery.action2"),
    3: (1240, 40, "Gaussian", "GaussianPair", "GaussianPair.action"),
    5: (550, 25, "Eisenstein", "EisensteinRecovery", "EisensteinRecovery.action5"),
}


def generate(output: Path, cached_archive: bool = False, reuse_probe_two: tuple[int, ...] = ()) -> None:
    if reuse_probe_two and not cached_archive:
        raise ValueError('reusing earlier probe-2 blocks requires the cached-archive export')
    contents = {}
    layout = {}
    for probe, (dimension, size, field, data, matrix) in PROBES.items():
        namespace = f"K124.UnitaryNeighbors.StoredActionRows{probe}"
        setup = f"{field}StoredEvaluation.setup"
        table = f"Probe{probe}.table"
        row = f"storedQuadraticRowWithPowers 62 {setup} {table}"
        fast_row = f"storedQuadraticRowFast 62 {setup} {table}"
        archive = f"actionArchive{probe}"
        blocks = []

        for offset in range(0, dimension, size):
            lo, hi = offset, min(offset + size, dimension)
            number = len(blocks)
            reuse = probe == 2 and number in reuse_probe_two
            fast = cached_archive and not reuse
            module = f"HeckeAction{probe}{'Fast' if fast else ''}Rows{number:02d}"
            statement = f"block_{number:02d}"
            block = {"module": module, "lo": lo, "hi": hi}
            if cached_archive:
                block.update({"cached_archive": fast, "reuse": reuse})
            blocks.append(block)
            calculator = ('UnitaryExactRowFastTrace\nimport HeckeArchivedActionCache'
                          if fast else 'UnitaryStoredRowPowerCache')
            comparison = (f"checkActionArchiveBlock ({fast_row}) {archive}"
                          if fast else f"checkBlock ({row}) {matrix}")
            contents[f"{module}.lean"] = f"""import {calculator}
import UnitaryStoredNeighbors{probe}
import {field}StoredEvaluationData
import {data}Data

namespace {namespace}

open UnitaryPolynomial QuadraticNeighborRowCertificate

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem {statement} :
    {comparison} ⟨{lo}, {hi}⟩ = true := by
  native_decide

#print axioms {statement}

end {namespace}
"""

        aggregate = f"HeckeAction{probe}{'Fast' if cached_archive else ''}RowsExact"
        imports = "\n".join(f"import {block['module']}" for block in blocks)
        proof = [] if cached_archive else [f"  rw [← storedQuadraticRowWithPowers_eq 62 {setup} {table} r]"]
        archive_matrix = {2: 'two', 3: 'three', 5: 'five'}[probe]
        for i, block in enumerate(blocks):
            name = f"block_{i:02d}"
            lower = "Nat.zero_le _" if i == 0 else f"le_of_not_gt hi{i - 1}"
            if i + 1 < len(blocks):
                proof.append(f"  by_cases hi{i} : r.val < {block['hi']}")
                prefix, inner, upper = "  · ", "    ", f"hi{i}"
            else:
                prefix, inner, upper = "  ", "  ", "r.isLt"
            if block.get('cached_archive'):
                proof.append(f"{prefix}rw [← storedQuadraticRowFast_eq 62 {setup} {table} r]")
                proof.append(f"{inner}simpa only [matrixOfActionArchive_{archive_matrix}] using")
                proof.append(f"{inner}  checkActionArchiveBlock_entry ({fast_row}) {archive}")
                proof.append(f"{inner}    ⟨{block['lo']}, {block['hi']}⟩ {name} r c ({lower}) {upper}")
            else:
                if cached_archive:
                    proof.append(f"{prefix}rw [← storedQuadraticRowWithPowers_eq 62 {setup} {table} r]")
                    prefix = inner
                proof.append(f"{prefix}exact ((checkBlock_sound _ _ _ {name}).2 r ({lower}) {upper}).2 c")
        tactics = "\n".join(proof)
        contents[f"{aggregate}.lean"] = f"""{imports}

namespace {namespace}

open UnitaryPolynomial QuadraticNeighborRowCertificate

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- All entries of the stored action pass the exact factor-two row comparison. -/
theorem entries (r c : Fin {dimension}) :
    readZero (storedQuadraticRow {setup} {table} r) c.val =
      2 * {matrix} r c := by
{tactics}

#print axioms entries

end {namespace}
"""
        assert blocks[0]["lo"] == 0 and blocks[-1]["hi"] == dimension
        assert all(x["hi"] == y["lo"] for x, y in zip(blocks, blocks[1:]))
        layout[str(probe)] = {"dimension": dimension, "blocks": blocks, "aggregate": aggregate}

    files = {name: source.encode() for name, source in contents.items()}
    files["row-blocks.json"] = (json.dumps(layout, indent=2) + "\n").encode()
    files["upload.sha256"] = "".join(
        f"{sha256(body).hexdigest()}  {name}\n" for name, body in files.items()
    ).encode("ascii")
    with ZipFile(output, "x") as archive:
        for name, body in files.items():
            archive.writestr(ZipInfo(name), body, compress_type=ZIP_DEFLATED)
    with ZipFile(output) as archive:
        assert archive.testzip() is None and all(archive.read(name) == body for name, body in files.items())
    print(f"{sha256(output.read_bytes()).hexdigest()}  {output}")
    for probe, info in layout.items():
        print(f"q={probe}: {info['dimension']} rows in {len(info['blocks'])} blocks")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--cached-archive", action="store_true")
    parser.add_argument("--reuse-probe-two", type=int, action="append", default=[])
    args = parser.parse_args()
    if len(set(args.reuse_probe_two)) != len(args.reuse_probe_two) or any(
        i < 0 or i >= 11 for i in args.reuse_probe_two
    ):
        parser.error('probe-2 block numbers must be unique and in 0 through 10')
    generate(args.output, args.cached_archive, tuple(args.reuse_probe_two))
