"""Generate Lean inputs from the archived Gaussian and Eisenstein evaluation setups."""

import argparse
import json
from hashlib import sha256
from itertools import chain, permutations
from pathlib import Path


SETUPS = (
    (
        "e62", "Eisenstein", 550, 1473, 6,
        "52c95f40c01bd040cc517d7950963f51616210f8e144ec29fc6bc8531619ef84",
        "30674b8d3a46c9973a7fd1109eb93db0c5255a58cc363764c135a9dfc14d9d2d",
    ),
    (
        "gaussian62", "Gaussian", 1240, 1533, 4,
        "1053f58f3916c2ff301283d5969748452e26ffd53a725ddd19d3f8bd68b7ef1a",
        "22dec0a0ffd3236d8f3c970b114146de889f79f97207842772fce74f94ac8169",
    ),
)
DEGREE = 61
PERMUTATIONS = tuple(permutations(range(3)))
ROWS_PER_BLOCK = 128


def read_checked(source: Path, digest: str) -> bytes:
    data = source.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"unexpected archived input at {source}")
    return data


def flatten(rows):
    return list(chain.from_iterable(rows))


def validate_setup(data, txt: bytes, order: int, dictionary_size: int, roots: int):
    monomials = data["monomials"]
    points = data["points"]
    seeds = data["seeds"]
    pairs = data["pairs"]
    if (data["m"], data["dimension"], len(monomials)) != (DEGREE, order, dictionary_size):
        raise ValueError("unexpected JSON setup dimensions")
    if (len(points), len(seeds), len(pairs)) != (order,) * 3:
        raise ValueError("setup lists do not have the declared order")
    point_rows = [flatten(point) for point in points]
    pair_rows = [flatten(row) for row in pairs]
    expected = flatten([[DEGREE, order, dictionary_size], *monomials, *pair_rows, *point_rows])
    archived = list(map(int, txt.split(maxsplit=len(expected))[:-1]))
    if archived != expected:
        raise ValueError("text and JSON setups disagree on the evaluation inputs")
    for x, y in points:
        if len(x) != 3 or len(y) != 3 or sum(a * b for a, b in zip(x, y)) != 0:
            raise ValueError("point lies outside the contraction null cone")
    for (a, b), row in zip(seeds, pairs):
        if (len(a), len(b), sum(a), sum(b)) != (3, 3, DEGREE, DEGREE):
            raise ValueError("seed has the wrong bidegree")
        if any((u - v) % roots for u, v in zip(a, b)):
            raise ValueError("seed is not diagonal-invariant")
        if len(row) != len(PERMUTATIONS):
            raise ValueError("seed is missing permutation terms")
        for (left, right), permutation in zip(row, PERMUTATIONS):
            if not (0 <= left < dictionary_size and 0 <= right < dictionary_size):
                raise ValueError("permutation index lies outside the dictionary")
            if monomials[left] != [a[k] for k in permutation] or monomials[right] != [b[k] for k in permutation]:
                raise ValueError("dictionary entries disagree with the permuted seed")
    return monomials, point_rows, [flatten(seed) for seed in seeds], pair_rows


def lean_blocks(rows) -> str:
    blocks = []
    for start in range(0, len(rows), ROWS_PER_BLOCK):
        body = "\n".join(" ".join(map(str, row)) for row in rows[start:start + ROWS_PER_BLOCK])
        blocks.append('  r#"' + body + '"#')
    return "#[\n" + ",\n".join(blocks) + "\n]"


def write_setup_module(target: Path, namespace: str, order: int, roots: int, digests, rows) -> None:
    monomials, points, seeds, terms = map(lean_blocks, rows)
    text_digest, json_digest = digests
    target.write_text(f'''import UnitaryEvaluationSetup

/- SHA-256 setup.txt {text_digest}
   SHA-256 setup.json {json_digest} -/

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124.UnitaryPolynomial.{namespace}StoredEvaluation

private def decode {{α : Type}} [Inhabited α] (parse : String → Option α)
    (blocks : Array String) : Array α :=
  blocks.foldl (fun acc block => acc ++ (block.splitOn "\\n").toArray.flatMap fun line =>
    (line.splitOn " ").toArray.map fun token => (parse token).getD default) #[]

private def triple {{α : Type}} [Inhabited α] (data : Array α) (start : ℕ) : Fin 3 → α :=
  ![data[start]!, data[start + 1]!, data[start + 2]!]

private def monomialData : Array ℕ := decode String.toNat? {monomials}

private def pointData : Array ℤ := decode String.toInt? {points}

private def seedData : Array ℕ := decode String.toNat? {seeds}

private def termData : Array ℕ := decode String.toNat? {terms}

def setup : OrbitEvaluationSetup {order} where
  points i := ⟨triple pointData (6 * i.val), triple pointData (6 * i.val + 3)⟩
  seeds j := ⟨triple seedData (6 * j.val), triple seedData (6 * j.val + 3)⟩
  monomials := Array.ofFn fun i : Fin {len(rows[0])} => triple monomialData (3 * i.val)
  termIndices j k :=
    let i := 12 * j.val + 2 * k.val
    (termData[i]!, termData[i + 1]!)

theorem points : setup.pointsNull := by native_decide
theorem seeds : setup.seedsAllowed {roots} {DEGREE} := by native_decide
theorem terms : setup.termsMatch := by native_decide

#print axioms points
#print axioms seeds
#print axioms terms

end K124.UnitaryPolynomial.{namespace}StoredEvaluation
''', encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=Path("round3"))
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for folder, name, order, dictionary_size, roots, text_digest, json_digest in SETUPS:
        source = args.source / folder
        txt = read_checked(source / "setup.txt", text_digest)
        data = json.loads(read_checked(source / "setup.json", json_digest))
        rows = validate_setup(data, txt, order, dictionary_size, roots)
        write_setup_module(args.output / f"{name}StoredEvaluationData.lean", name, order, roots,
                           (text_digest, json_digest), rows)
    print("UNITARY_EVALUATION_SETUP_SOURCES_OK")


if __name__ == "__main__":
    main()
