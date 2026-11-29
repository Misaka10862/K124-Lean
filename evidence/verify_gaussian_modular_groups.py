"""Verify the exact group and cusp data for the Gaussian classical spaces."""

import argparse
from fractions import Fraction
from itertools import product
from math import gcd
import json
from pathlib import Path


IDENTITY = (1, 0, 0, 1)
S = (0, -1, 1, 0)
T = (1, 1, 0, 1)


def determinant(matrix):
    a, b, c, d = matrix
    return a * d - b * c


def multiply(left, right):
    a, b, c, d = left
    e, f, g, h = right
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def inverse(matrix):
    assert determinant(matrix) == 1
    a, b, c, d = matrix
    return d, -b, -c, a


def translation(n):
    return 1, n, 0, 1


def lower(n):
    return 1, 0, n, 1


def central_sign(matrix):
    return 1 if next(x for x in matrix if x) > 0 else -1


def signed(sign, matrix):
    return tuple(sign * x for x in matrix)


def representative(level, reps, matrix):
    matches = [i for i, rep in enumerate(reps) if multiply(matrix, inverse(rep))[2] % level == 0]
    assert len(matches) == 1, (level, matrix, matches)
    return matches[0]


def parabolic_words(generators, targets):
    moves = [(i + 1, matrix) for i, matrix in enumerate(generators)]
    moves += [(-i - 1, inverse(matrix)) for i, matrix in enumerate(generators)]
    found = {}
    for length in range(3):
        for factors in product(moves, repeat=length):
            matrix = IDENTITY
            for _, generator in factors:
                matrix = multiply(matrix, generator)
            key = signed(central_sign(matrix), matrix)
            found.setdefault(key, (matrix, tuple(label for label, _ in factors)))

    results = []
    for target in targets:
        matrix, word = found[signed(central_sign(target), target)]
        sign = central_sign(target) * central_sign(matrix)
        evaluation = IDENTITY
        for label in word:
            generator = generators[abs(label) - 1]
            evaluation = multiply(evaluation, generator if label > 0 else inverse(generator))
        assert signed(sign, evaluation) == target
        results.append({"word": word, "central_sign": sign})
    return results


def group_and_cusps(level):
    residues = range(-level // 2 + 1, level // 2 + 1)
    even = [0] + [c for c in residues if c and c % 2 == 0]
    reps = [lower(c) for c in even] + [multiply(S, translation(t)) for t in residues]
    assert reps[0] == IDENTITY and len(reps) == 3 * level // 2
    assert all(determinant(rep) == 1 for rep in reps)
    assert [representative(level, reps, rep) for rep in reps] == list(range(len(reps)))

    cusps = [("infinity", IDENTITY), ("zero", S), ("1/2", lower(2)), ("1/4", lower(4))]
    if level == 16:
        cusps.extend([("-1/4", lower(-4)), ("1/8", lower(8))])
    generators = []
    cusp_data = []
    for label, alpha in cusps:
        width = level // gcd(level, alpha[2] ** 2)
        parabolic = multiply(multiply(alpha, translation(width)), inverse(alpha))
        assert parabolic[2] % level == 0 and determinant(parabolic) == 1
        generators.append(parabolic)
        cusp_data.append({"cusp": label, "lift": alpha, "width": width, "parabolic": parabolic})

    moves = {}
    for label, matrix in [("S", S), ("T", T)]:
        images = [multiply(rep, matrix) for rep in reps]
        cycle = [representative(level, reps, image) for image in images]
        assert sorted(cycle) == list(range(len(reps)))
        adjustments = [multiply(image, inverse(reps[i])) for image, i in zip(images, cycle)]
        assert all(adjustment[2] % level == 0 for adjustment in adjustments)
        moves[label] = {"permutation": cycle, "words": parabolic_words(generators, adjustments)}

    covered = set()
    for cusp in cusp_data:
        first = representative(level, reps, cusp["lift"])
        pos = first
        orbit = []
        while pos not in orbit:
            orbit.append(pos)
            pos = moves["T"]["permutation"][pos]
        assert pos == first and len(orbit) == cusp["width"]
        assert not covered.intersection(orbit)
        covered.update(orbit)
        cusp["right_translation_orbit"] = orbit
    assert covered == set(range(len(reps)))
    return {"coset_representatives": reps, "cusps": cusp_data, "right_moves": moves}


def scaled_cusp_factor(alpha, delta, width):
    scaled_alpha = multiply((delta, 0, 0, 1), alpha)
    a, _, c, _ = scaled_alpha
    g = gcd(abs(a), abs(c))
    assert g == gcd(delta, abs(alpha[2]))
    a, c = a // g, c // g
    if c:
        d = pow(a, -1, abs(c))
        b = (a * d - 1) // c
    else:
        b, d = 0, a
    beta = (a, b, c, d)
    triangular = multiply(inverse(beta), scaled_alpha)
    assert triangular[0] == g and triangular[2] == 0 and triangular[3] == delta // g
    assert multiply(beta, triangular) == scaled_alpha
    frequency = Fraction(width * g * g, delta)
    assert frequency.denominator == 1 and frequency > 0
    return {"delta": delta, "beta": beta, "triangular": triangular, "frequency": int(frequency)}


def character(discriminant, unit):
    assert unit % 2 == 1
    if discriminant == -4:
        return 1 if unit % 4 == 1 else -1
    assert discriminant == -8
    return 1 if unit % 8 in (1, 3) else -1


def series_order(factors, exponents):
    return Fraction(sum(term["frequency"] * r for term, r in zip(factors, exponents, strict=True)), 24)


def check_space(space, group):
    level = space["level"]
    weight = space["weight"]
    discriminant = space["character"]
    dimension = space["dimension"]
    divisors = space["eta_divisors"]
    top = space["highest_vanishing_eta_exponents"]
    ratio = space["hauptmodul_eta_exponents"]
    assert sum(top) == 2 * weight and sum(ratio) == 0
    assert (-1) ** weight == character(discriminant, -1)
    reps = group["coset_representatives"]
    effective_periods = [0] * len(reps)
    data = []
    for cusp in group["cusps"]:
        factors = [scaled_cusp_factor(cusp["lift"], delta, cusp["width"]) for delta in divisors]
        order = series_order(factors, top)
        shift = series_order(factors, ratio)
        expected_sign = character(discriminant, cusp["parabolic"][3])
        assert order.denominator <= 2 and shift.denominator == 1
        assert (1 if order.denominator == 1 else -1) == expected_sign
        if cusp["cusp"] == "infinity":
            assert order == dimension and shift == -1
        else:
            assert order == (1 if expected_sign == 1 else Fraction(1, 2))
            assert shift >= 0
        assert all(order + j * shift > 0 for j in range(dimension))
        period = cusp["width"] * (1 if expected_sign == 1 else 2)
        assert level % period == 0
        for i in cusp["right_translation_orbit"]:
            assert effective_periods[i] == 0
            st = multiply(multiply(reps[i], translation(period)), inverse(reps[i]))
            assert st[2] % level == 0 and character(discriminant, st[3]) == 1
            effective_periods[i] = period
        data.append({"cusp": cusp["cusp"], "scaled_factors": factors, "top_order": str(order),
                     "ratio_order": str(shift), "parabolic_character": expected_sign})
    assert all(effective_periods)
    identity = reps.index(IDENTITY)
    assert effective_periods[identity] == 1
    scales = [level // period for period in effective_periods]
    degree = Fraction(weight * len(reps), 12)
    assert sum(Fraction(cusp["top_order"]) for cusp in data) == degree
    norm_weight = 2 * weight * len(reps)
    order_lower_bound = 2 * (sum(scales) - scales[identity] + level * (dimension + 1))
    sturm_bound = level * (norm_weight // 12)
    assert order_lower_bound == sturm_bound + 2 * level
    return {"level": level, "weight": weight, "character": discriminant,
            "dimension": dimension, "eta_divisors": divisors, "top_exponents": top,
            "ratio_exponents": ratio, "cusps": data, "valence_degree": str(degree),
            "norm_bound": {"effective_periods": effective_periods, "period": level,
                           "weight": norm_weight, "order_lower_bound": order_lower_bound,
                           "sturm_upper_bound": sturm_bound}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("metadata", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    spaces = json.loads(args.metadata.read_text())
    assert [(s["level"], s["weight"], s["character"]) for s in spaces] == [
        (8, 125, -4), (8, 125, -8), (16, 63, -4)
    ]
    groups = {level: group_and_cusps(level) for level in (8, 16)}
    checked = [check_space(space, groups[space["level"]]) for space in spaces]
    certificate = {"groups": groups, "spaces": checked}
    args.output.write_text(json.dumps(certificate, indent=2) + "\n")
    for level, group in groups.items():
        longest = max(len(word["word"]) for move in group["right_moves"].values() for word in move["words"])
        print(f"Gamma0({level}): {len(group['coset_representatives'])} cosets, "
              f"{len(group['cusps'])} cusps, maximum Schreier word length {longest}")
    for space in checked:
        orders = [cusp["top_order"] for cusp in space["cusps"]]
        bound = space["norm_bound"]
        print(f"N={space['level']} k={space['weight']} D={space['character']}: orders {orders}, "
              f"squared norm order >= {bound['order_lower_bound']} > {bound['sturm_upper_bound']}")


if __name__ == "__main__":
    main()
