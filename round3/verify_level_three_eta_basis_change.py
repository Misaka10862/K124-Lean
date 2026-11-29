"""Compare two concrete level-three cusp bases by exact q-series arithmetic."""

import hashlib
import json
from classical_checks import basis, inverse, mul, power


def eta_euler_product(precision: int) -> list[int]:
    coefficients = [1] + [0] * precision
    for n in range(1, precision + 1):
        for i in range(precision, n - 1, -1):
            coefficients[i] -= coefficients[i - n]
    return coefficients


def alternate_columns(weight: int, precision: int, dimension: int) -> list[list[int]]:
    euler = eta_euler_product(precision)
    euler_at_cube = [euler[i // 3] if i % 3 == 0 else 0 for i in range(precision + 1)]
    b0 = mul(power(euler, 9, precision), inverse(power(euler_at_cube, 3, precision), precision), precision)
    b1_body = mul(power(euler_at_cube, 9, precision), inverse(power(euler, 3, precision), precision), precision)
    b1 = [0] + b1_body[:precision]
    number_of_eta_factors, remaining_weight = divmod(weight, 3)
    if remaining_weight == 2:
        sigma = [0] * (precision + 1)
        for divisor in range(1, precision + 1):
            for multiple in range(divisor, precision + 1, divisor):
                sigma[multiple] += divisor
        factor = [1] + [12 * sigma[n] - (36 * sigma[n // 3] if n % 3 == 0 else 0)
                        for n in range(1, precision + 1)]
    else:
        assert remaining_weight == 0
        factor = [1] + [0] * precision
    return [mul(factor, mul(power(b0, number_of_eta_factors - j - 1, precision),
                            power(b1, j + 1, precision), precision), precision)
            for j in range(dimension)]


def compare(weight: int) -> dict[str, int | str]:
    original = basis(weight, 5)
    dimension = len(original)
    precision = len(original[0]) - 1
    alternate = alternate_columns(weight, precision, dimension)
    change = []
    for column_index, column in enumerate(alternate):
        assert column[:column_index + 1] == [0] * (column_index + 1)
        assert column[column_index + 1] == 1
        scalars = []
        for row in range(dimension):
            scalars.append(column[row + 1] - sum(scalars[j] * original[j][row + 1]
                                                  for j in range(row)))
        assert scalars[:column_index] == [0] * column_index and scalars[column_index] == 1
        assert all(sum(scalars[j] * original[j][n] for j in range(dimension)) == coefficient
                   for n, coefficient in enumerate(column))
        change.append(scalars)
    return {"weight": weight, "dimension": dimension, "precision": precision,
            "matched_coefficients": (precision + 1) * dimension,
            "basis_change_sha256": hashlib.sha256(json.dumps(change).encode()).hexdigest()}


if __name__ == "__main__":
    print(json.dumps([compare(weight) for weight in (63, 125)], indent=2))
