"""Check Gaussian Fourier tables by exact eta-product identities and Hecke rows."""

import argparse
import hashlib
import json
from pathlib import Path
import re


def multiply(left, right, size):
    """Multiply integer power series modulo q^size."""
    result = [0] * size
    for i, a in enumerate(left[:size]):
        if a:
            for j, b in enumerate(right[:size - i]):
                if b:
                    result[i + j] += a * b
    return result


def power(series, n, size):
    result = [1]
    while n:
        if n % 2:
            result = multiply(result, series, size)
        n //= 2
        if n:
            series = multiply(series, series, size)
    return result


def euler_series(delta, size):
    result = [1] + [0] * (size - 1)
    for n in range(delta, size, delta):
        for k in range(size - 1, n - 1, -1):
            result[k] -= result[k - n]
    return result


def eta_quotient_parts(divisors, exponents, size):
    above = [1]
    below = [1]
    for delta, exponent in zip(divisors, exponents, strict=True):
        if exponent:
            factor = power(euler_series(delta, size), abs(exponent), size)
            if exponent > 0:
                above = multiply(above, factor, size)
            else:
                below = multiply(below, factor, size)
    assert above[0] == below[0] == 1
    return above, below


def read_fourier_rows(path, dimension):
    source = path.read_text()
    definition = source.split("private def coefficientBlocks : Array String := #[", 1)[1]
    definition = definition.split("private def coefficientData", 1)[0]
    blocks = re.findall(r'r#"([^"\r]*)"#', definition)
    rows = [line for block in blocks for line in block.split("\n")]
    assert len(rows) == 3 * dimension + 1
    digest = hashlib.sha256(("\n".join(rows) + "\n").encode()).hexdigest()
    assert f"Coefficient rows 0 through {3 * dimension}, SHA-256 {digest}." in source
    values = [[int(entry) for entry in row.split(" ")] for row in rows]
    assert all(len(row) == dimension for row in values)
    return values, digest


def verify_eta_rows(space, rows):
    dimension = space["dimension"]
    divisors = space["eta_divisors"]
    top = space["highest_vanishing_eta_exponents"]
    ratio = space["hauptmodul_eta_exponents"]
    initial = [r + (dimension - 1) * t for r, t in zip(top, ratio, strict=True)]
    step = [-t for t in ratio]
    assert sum(d * r for d, r in zip(divisors, initial, strict=True)) == 24
    assert sum(d * r for d, r in zip(divisors, step, strict=True)) == 24

    size = len(rows)
    first_above, first_below = eta_quotient_parts(divisors, initial, size)
    step_above, step_below = eta_quotient_parts(divisors, step, size)
    previous = []
    for j in range(dimension):
        col = [row[j] for row in rows]
        assert all(value == 0 for value in col[:j + 1]) and col[j + 1] == 1
        if j == 0:
            left = multiply(first_below, col, size)
            right = [0] + first_above[:size - 1]
            right += [0] * (size - len(right))
        else:
            left = multiply(step_below, col, size)
            right = [0] + multiply(step_above, previous, size - 1)
        assert left == right, (space["level"], space["character"], j)
        previous = col


def verify_hecke_rows(space, rows, matrix_path):
    dimension = space["dimension"]
    with matrix_path.open() as file:
        assert int(next(file)) == dimension
        entries = [[int(entry) for entry in line.split()] for line in file]
    assert len(entries) == dimension and all(len(row) == dimension for row in entries)
    columns = list(zip(*entries, strict=True))
    scalar = (1 if space["character"] == -8 else -1) * 3 ** (space["weight"] - 1)
    for n in range(1, dimension + 1):
        source = rows[n]
        target = rows[3 * n]
        if n % 3 == 0:
            target = [a + scalar * b for a, b in zip(target, rows[n // 3], strict=True)]
        for j, column in enumerate(columns):
            got = sum(a * b for a, b in zip(source, column, strict=True) if a and b)
            assert got == target[j], (matrix_path.name, n, j)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("classical_dir", type=Path)
    parser.add_argument("fourier_dir", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    metadata = json.loads((args.classical_dir / "classical_meta.json").read_text())
    assert [(x["level"], x["weight"], x["character"]) for x in metadata] == [
        (8, 125, -4), (8, 125, -8), (16, 63, -4)
    ]
    evidence = []
    for space, label, mat in zip(metadata, ("C4", "C8", "Jplus"), ("C4", "C8", "J"), strict=True):
        dimension = space["dimension"]
        path = args.fourier_dir / f"Gaussian{label}Fourier.lean"
        rows, digest = read_fourier_rows(path, dimension)
        matrix_path = args.classical_dir / f"{mat}_T3.txt"
        verify_eta_rows(space, rows)
        verify_hecke_rows(space, rows, matrix_path)
        item = {"level": space["level"], "weight": space["weight"], "character": space["character"],
                "dimension": dimension, "fourier_rows": len(rows), "fourier_columns": dimension,
                "fourier_entries_checked": len(rows) * dimension, "hecke_equations_checked": dimension ** 2,
                "fourier_row_sha256": digest, "lean_source_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                "hecke_matrix_sha256": hashlib.sha256(matrix_path.read_bytes()).hexdigest()}
        evidence.append(item)
        print(f"{label}: {item['fourier_entries_checked']} Fourier entries and "
              f"{item['hecke_equations_checked']} Hecke equations", flush=True)
    args.output.write_text(json.dumps(evidence, indent=2) + "\n")


if __name__ == "__main__":
    main()
