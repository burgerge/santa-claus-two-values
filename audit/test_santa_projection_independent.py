"""用物品子集动态规划和有理二次型独立复核投影。"""

from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import ceil, prod
from random import Random
import unittest


@lru_cache(maxsize=8192)
def used_masks(lists, quota):
    """枚举槽匹配可实现的全部已占物品集合。"""
    used = {0}
    for menu in lists:
        for _ in range(quota):
            updated = set(used)
            for occupied in used:
                available = menu & ~occupied
                while available:
                    bit = available & -available
                    updated.add(occupied | bit)
                    available ^= bit
            used = updated
    return used


def preferred(lists, quota, order):
    return max(
        used_masks(tuple(sorted(lists)), quota),
        key=lambda occupied: (
            occupied.bit_count(),
            tuple(bool(occupied & bit) for bit in order),
        ),
    )


def row_gram(rows):
    matrix = defaultdict(Fraction)
    for scale, row in rows:
        for a, b in combinations_with_replacement(sorted(row), 2):
            matrix[a, b] += scale * row[a] * row[b]
    return matrix


def add(matrix, contribution, scale=1):
    for key, value in contribution.items():
        matrix[key] += scale * value


def without_zero(matrix):
    return {k: v for k, v in matrix.items() if v}


def difference_rows(top, keep, columns):
    return {
        face: (-1) ** pos
        for pos, i in enumerate(top)
        if i in keep and (face := tuple(j for j in top if i != j)) in columns
    }


def integer_items(menus, face, quota):
    return used_masks(tuple(sorted(menus[i] for i in face)), quota)


class ProjectionIndependentTests(unittest.TestCase):
    def test_all_small_maximum_matchings_cover_missing_extension(self):
        ground = (1, 2, 4, 8)
        missing_count = 0
        for quota in (1, 2, 3):
            choices = tuple(i for i in range(1, 16) if i.bit_count() >= quota)
            for menus in combinations_with_replacement(choices, 3):
                for size in (2, 3):
                    for top in combinations(range(3), size):
                        all_top = integer_items(menus, top, quota)
                        rank = max(t.bit_count() for t in all_top)
                        top_basis = preferred(
                            tuple(menus[i] for i in top), quota, ground
                        )
                        for i in top:
                            old = tuple(menus[j] for j in top if j != i)
                            old_basis = preferred(old, quota, ground)
                            self.assertEqual(old_basis & top_basis, old_basis)
                            if (
                                rank == size * quota
                                or old_basis.bit_count() != (size - 1) * quota
                            ):
                                continue
                            missing_count += 1
                            for maximum in all_top:
                                if maximum.bit_count() == rank:
                                    self.assertEqual(menus[i] & maximum, menus[i])
        self.assertGreater(missing_count, 1000)

    def verify_squares(self, menus, weights, quota, m, order):
        labels = set(range(len(menus)))
        parts = tuple(combinations(sorted(labels), m))
        tops = tuple(combinations(sorted(labels), m + 1))
        preferred_top = {
            top: preferred(tuple(menus[j] for j in top), quota, order) for top in tops
        }
        bases = {f: preferred(tuple(menus[j] for j in f), quota, order) for f in parts}
        bases = {f: used for f, used in bases.items() if used.bit_count() == quota * m}
        row_weight = {face: prod(weights[j] for j in face) for face in (*parts, *tops)}

        def lower(columns, keep):
            rows = defaultdict(dict)
            for f in columns:
                for pos, i in enumerate(f):
                    if i in keep:
                        lower_face = tuple(j for j in f if j != i)
                        rows[lower_face][f] = (-1) ** pos * weights[i]
            return [(prod(weights[j] for j in s), row) for s, row in rows.items()]

        actual = {t: difference_rows(t, labels, bases) for t in tops}
        missing = {
            t
            for t in tops
            if preferred_top[t].bit_count() < quota * (m + 1) and actual[t]
        }
        right = defaultdict(Fraction)
        total = sum(weights)
        loads = {}
        for bit in order:
            eligible = {i for i in labels if menus[i] & bit}
            loads[bit] = sum(weights[i] for i in eligible)
            self.assertLessEqual(loads[bit], 1)
            selected = {f for f, b in bases.items() if not b & bit}
            keep = labels - eligible
            restricted = {t: difference_rows(t, keep, selected) for t in tops}
            absent = {t for t in missing if not preferred_top[t] & bit}
            for top in absent:
                self.assertEqual(restricted[top], actual[top])
            slack = row_gram(lower(selected, keep))
            add(
                slack,
                row_gram(
                    (row_weight[t], restricted[t]) for t in tops if t not in absent
                ),
            )
            independent = defaultdict(
                Fraction,
                {(f, f): (total - loads[bit]) * row_weight[f] for f in selected},
            )
            add(independent, row_gram((row_weight[t], actual[t]) for t in absent), -1)
            self.assertEqual(without_zero(slack), without_zero(independent))
            add(right, slack)

        score = sum(
            (menu.bit_count() - quota + 1) * w
            for menu, w in zip(menus, weights, strict=True)
        )
        d = len(order) - quota * m - quota + 1
        for f, base in bases.items():
            right[f, f] += row_weight[f] * (
                quota * m - sum(v for bit, v in loads.items() if base & bit)
            )
        for top in missing:
            leftover = quota * m + quota - 1 - preferred_top[top].bit_count()
            self.assertGreaterEqual(leftover, 0)
            add(right, row_gram([(row_weight[top], actual[top])]), leftover)
        laplacian = row_gram(lower(bases, labels))
        add(
            laplacian,
            row_gram((row_weight[t], actual[t]) for t in tops if t not in missing),
        )
        left = defaultdict(
            Fraction, {(f, f): (quota * m - score) * row_weight[f] for f in bases}
        )
        add(left, laplacian, d)
        self.assertEqual(without_zero(left), without_zero(right))
        return bool(missing and score > quota * m)

    def test_projection_and_full_homology_laplacian_with_arbitrary_rationals(self):
        rng = Random(20261204)
        strict_gap_with_missing = 0
        for case in range(32):
            quota = case % 4 + 1
            m = case % 3 + 1
            ground = list(range(16))
            items = [
                sum(1 << g for g in rng.sample(ground, quota + rng.randrange(3)))
                for _ in range(5)
            ]
            items.extend((0b111 << 16, 0b11111 << 19))
            if quota == 4:
                items[-2] |= 1 << 24
            start = tuple(Fraction(rng.randrange(1, 7), 7) for _ in items)
            used = tuple(
                1 << g for g in range(25) if any((1 << g) & menu for menu in items)
            )
            cap = max(
                Fraction(1),
                *(
                    sum(w for menu, w in zip(items, start, strict=True) if mask & menu)
                    for mask in used
                ),
            )
            weights = tuple(w / cap for w in start)
            order = list(used)
            rng.shuffle(order)
            strict_gap_with_missing += self.verify_squares(
                items, weights, quota, m, tuple(order)
            )
        self.assertGreater(strict_gap_with_missing, 0)

    def test_parameter_endpoint_and_actual_large_symbol_round_trip(self):
        pairs = [
            (Fraction(2 * a, b), Fraction(c, d))
            for a, b, c, d in combinations(range(1, 16), 4)
        ]
        pairs.extend((Fraction(2), Fraction(1, d)) for d in (1, 2, 5, 12))
        pairs.extend((Fraction(2, 3), Fraction(1, d)) for d in (3, 6, 12))
        for target, epsilon in pairs:
            r = ceil(target / (2 * epsilon))
            k = 2 * r - 1
            self.assertLessEqual(k, ceil(target / epsilon))
            self.assertGreaterEqual(min(1, r * epsilon), target / 2)
            self.assertLess(k, 2 * r)
        for k in (2, 4, 6, 8):
            # Feige 的中央名单和每个伴随名单只多一个实物。
            for removed in range(k):
                central = set(range(k))
                companion = (central - {removed}) | {k + removed}
                high = k // 2 + 1
                self.assertLess(len(central | companion), 2 * high)
                self.assertTrue(
                    any(
                        len(set(a) | set(b)) == k
                        for a in combinations(central, k // 2)
                        for b in combinations(companion, k // 2)
                    )
                )


if __name__ == "__main__":
    unittest.main()
