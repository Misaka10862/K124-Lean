"""Check the saved unitary neighbors against explicit isotropic-line labels."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path


ZERO = (0, 0)
ONE = (1, 0)


def mul(x, y, linear):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c - linear * b * d


def conj(x, linear):
    a, b = x
    return a - linear * b, -b


def norm(x, linear):
    a, b = x
    return a * a - linear * a * b + b * b


def trace(x, linear):
    a, b = x
    return 2 * a - linear * b


def reduce(x, modulus):
    return x[0] % modulus, x[1] % modulus


def hermitian(x, y, linear):
    terms = [mul(a, conj(b, linear), linear) for a, b in zip(x, y, strict=True)]
    return sum(a for a, _ in terms), sum(b for _, b in terms)


def normalized_label(matrix, q, linear):
    assert len(matrix) == 3 and all(len(row) == 3 for row in matrix)
    assert all(len(x) == 2 for row in matrix for x in row)
    # The saved representatives are left cosets. Inverting M/q gives
    # M*/q, which acts on the standard lattice from the left.
    columns = [tuple(conj(x, linear) for x in row) for row in matrix]
    for i, x in enumerate(columns):
        for j, y in enumerate(columns):
            assert hermitian(x, y, linear) == ((q * q, 0) if i == j else ZERO)
    v = next(c for c in columns if any(reduce(a, q) != ZERO for a in c))
    pivot = next(a for a in v if reduce(a, q) != ZERO)
    inverse = mul(conj(pivot, linear), (pow(norm(pivot, linear), -1, q * q), 0), linear)
    normalized = tuple(reduce(mul(x, inverse, linear), q * q) for x in v)
    line = tuple(reduce(x, q) for x in normalized)
    lift = tuple(((a - c) // q, (b - d) // q)
                 for (a, b), (c, d) in zip(normalized, line, strict=True))
    return line, reduce(hermitian(lift, line, linear), q)


def expected_labels(q, linear):
    assert all((a * a + linear * a + 1) % q for a in range(q))
    scalars = tuple(product(range(q), repeat=2))
    labels = set()
    for leading in range(3):
        for tail in product(scalars, repeat=2 - leading):
            line = (ZERO,) * leading + (ONE,) + tail
            norm_line = sum(norm(x, linear) for x in line)
            if norm_line % q:
                continue
            matching = [x for x in scalars if (trace(x, linear) + norm_line // q) % q == 0]
            assert len(matching) == q
            labels.update((line, x) for x in matching)
    assert len(labels) == q * (q ** 3 + 1)
    return labels


def height_counts(matrices, q, linear):
    q2 = q * q
    u = next(a for a in product(range(q2), repeat=2) if (1 + norm(a, linear)) % q2 == 0)
    counts = Counter()
    for matrix in matrices:
        # M(1,u,0) modulo q^2 gives the valuation in the inverse lattice.
        images = []
        for x, y, _ in matrix:
            a, b = mul(y, u, linear)
            images.append((x[0] + a, x[1] + b))
        if any(reduce(a, q) != ZERO for a in images):
            counts[1] += 1
        elif any(reduce(a, q2) != ZERO for a in images):
            counts[0] += 1
        else:
            counts[-1] += 1
    assert counts == Counter({-1: 1, 0: q - 1, 1: q ** 4})
    return u, dict(sorted(counts.items()))


def check_neighbors(data, q, linear):
    key = f"N{q}"
    seen = {}
    for matrix in data[key]:
        label = normalized_label(matrix, q, linear)
        assert label not in seen, (source, q, label)
        opposite = [[conj(x, linear) for x in row] for row in matrix]
        seen[label] = normalized_label(opposite, q, linear)
    assert set(seen) == expected_labels(q, linear)
    assert all(seen[image] == label for label, image in seen.items())
    orbit_sizes = Counter()
    covered = set()
    for multiplicity, matrix in data[f"{key}_paired"]:
        label = normalized_label(matrix, q, linear)
        orbit = {label, seen[label]}
        assert len(orbit) == multiplicity and covered.isdisjoint(orbit)
        covered.update(orbit)
        orbit_sizes[multiplicity] += 1
    assert covered == set(seen)
    labels_digest = sha256(json.dumps(sorted(seen), separators=(",", ":")).encode()).hexdigest()
    u, heights = height_counts(data[key], q, linear)
    return {"probe": q, "ring": "Eisenstein" if linear else "Gaussian",
            "isotropic_lines": len({line for line, _ in seen}), "neighbors": len(seen),
            "conjugation_orbit_sizes": dict(sorted(orbit_sizes.items())), "labels_sha256": labels_digest,
            "reference_line_second_coordinate_mod_q2": u, "height_counts": heights}


def check_input(folder, probes, linear):
    json_bytes = (folder / "setup.json").read_bytes()
    text_bytes = (folder / "setup.txt").read_bytes()
    data = json.loads(json_bytes)
    dimension = data["dimension"]
    m = data["m"]
    monomials = data["monomials"]
    assert m == 61 and all(sum(exponents) == m for exponents in monomials)
    assert len(data["pairs"]) == len(data["points"]) == dimension
    expected = [m, dimension, len(monomials)]
    for exponents in monomials:
        expected.extend(exponents)
    for row in data["pairs"]:
        assert len(row) == 6
        expected.extend(x for pair in row for x in pair)
    for x, y in data["points"]:
        assert sum(a * b for a, b in zip(x, y, strict=True)) == 0
        expected.extend(x + y)
    for q in probes:
        pairs = data[f"N{q}_paired"]
        expected.extend((q, len(pairs)))
        for multiplicity, matrix in pairs:
            expected.append(multiplicity)
            expected.extend(x for row in matrix for entry in row for x in entry)
    if probes == (3,):
        expected.extend((5, 0))
    assert list(map(int, text_bytes.split())) == expected

    rows = [check_neighbors(data, q, linear) for q in probes]
    for row in rows:
        row["setup_json_sha256"] = sha256(json_bytes).hexdigest()
        row["setup_txt_sha256"] = sha256(text_bytes).hexdigest()
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("round3", type=Path)
    args = parser.parse_args()
    rows = check_input(args.round3 / "e62", (2, 5), 1)
    rows.extend(check_input(args.round3 / "gaussian62", (3,), 0))
    print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
