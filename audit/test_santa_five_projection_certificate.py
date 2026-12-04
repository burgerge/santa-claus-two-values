"""独立用 Hall 割和有理 Gram 矩阵复验五取三投影证书。"""

import unittest
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product


def rank(lists, quota, stock):
    """直接枚举 Hall 割，不调用研究稿的增广路实现。"""
    count = len(lists)
    return min(
        quota * (count - len(indices))
        + len(frozenset().union(*(lists[i] for i in indices)) & stock)
        for size in range(count + 1)
        for indices in combinations(range(count), size)
    )


def basis(lists, quota, ground):
    """用前缀秩的增长恢复物品贪心基。"""
    prefix = frozenset()
    result = set()
    old = 0
    for g in sorted(ground):
        prefix = prefix | {g}
        new = rank(lists, quota, prefix)
        if new > old:
            result.add(g)
        old = new
    return frozenset(result)


def add_gram(matrix, rows, weight=1):
    for row in rows:
        for i, j in combinations_with_replacement(sorted(row), 2):
            matrix[i, j] += weight * row[i] * row[j]


def upper_row(top, columns, amplitude, allow):
    return {
        columns[facet]: (-1) ** pos * amplitude[i]
        for pos, i in enumerate(top)
        if i in allow and (facet := tuple(j for j in top if i != j)) in columns
    }


def lower_rows(columns, amplitude, allow):
    rows = defaultdict(dict)
    for f, col in columns.items():
        for pos, i in enumerate(f):
            if i in allow:
                rows[tuple(j for j in f if j != i)][col] = (-1) ** pos * amplitude[i]
    return rows.values()


class ProjectionCertificateTests(unittest.TestCase):
    def check_matrix_certificate(self, lists, quota, m, amplitude):
        labels = tuple(range(len(lists)))
        ground = frozenset().union(*lists)
        weights = tuple(value**2 for value in amplitude)
        total = sum(weights)
        load = {
            g: sum(w for row, w in zip(lists, weights, strict=True) if g in row)
            for g in ground
        }
        self.assertTrue(all(w <= 1 for w in load.values()))
        options = tuple(combinations(labels, m))
        faces = tuple(
            f
            for f in options
            if rank(tuple(lists[i] for i in f), quota, ground) == quota * m
        )
        cols = {f: i for i, f in enumerate(faces)}
        fp = {f: basis(tuple(lists[i] for i in f), quota, ground) for f in faces}
        tops = tuple(combinations(labels, m + 1))
        tp = {t: basis(tuple(lists[i] for i in t), quota, ground) for t in tops}
        actual = {
            t: row
            for t in tops
            if len(tp[t]) < quota * (m + 1)
            and (row := upper_row(t, cols, amplitude, labels))
        }
        for t in actual:
            for i in t:
                f = tuple(j for j in t if j != i)
                if f in fp:
                    self.assertLessEqual(fp[f], tp[t])
                    self.assertLessEqual(lists[i], tp[t])
        rhs = defaultdict(Fraction)
        for g in ground:
            avoid_cols = {f: i for f, i in cols.items() if g not in fp[f]}
            avoid_labels = {i for i in labels if g not in lists[i]}
            keep = {t for t in actual if g not in tp[t]}
            avoid = {t: upper_row(t, avoid_cols, amplitude, avoid_labels) for t in tops}
            for t in keep:
                self.assertEqual(avoid[t], actual[t])

            slack = defaultdict(Fraction)
            for col in avoid_cols.values():
                slack[col, col] = total - load[g]
            add_gram(slack, (actual[t] for t in keep), -1)

            independent = defaultdict(Fraction)
            add_gram(independent, (avoid[t] for t in tops if t not in keep))
            add_gram(independent, lower_rows(avoid_cols, amplitude, avoid_labels))
            self.assertEqual(nonzero_entries(slack), nonzero_entries(independent))
            for key, value in independent.items():
                rhs[key] += value

        score = sum(
            (len(row) - quota + 1) * w for row, w in zip(lists, weights, strict=True)
        )
        nslots = quota * m
        d = len(ground) - nslots - quota + 1
        lhs = defaultdict(Fraction)
        for t, row in actual.items():
            spare = nslots + quota - 1 - len(tp[t])
            self.assertGreaterEqual(spare, 0)
            add_gram(rhs, (row,), spare)
            add_gram(lhs, (row,), -d)
        for f, col in cols.items():
            residual = nslots - sum(load[g] for g in fp[f])
            self.assertGreaterEqual(residual, 0)
            rhs[col, col] += residual
            lhs[col, col] += d * total - score + nslots
        self.assertEqual(nonzero_entries(lhs), nonzero_entries(rhs))
        return len(faces), len(actual), score - nslots

    def test_rational_certificate_with_a_strict_spectral_gap(self):
        lists = tuple(
            map(
                frozenset,
                (
                    {0, 1, 2, 3, 4},
                    {0, 1, 2, 3, 5},
                    {0, 1, 2, 4, 6},
                    range(7, 12),
                    range(12, 17),
                    range(17, 22),
                ),
            )
        )
        amplitude = (Fraction(1, 2), Fraction(1, 3), Fraction(1, 2)) + (
            Fraction(1),
        ) * 3
        for m in (2, 3):
            with self.subTest(m=m):
                faces, missing, gap = self.check_matrix_certificate(
                    lists, 3, m, amplitude
                )
                self.assertGreater(faces, 0)
                self.assertGreater(missing, 0)
                self.assertGreater(gap, 0)

    def test_mixed_lengths_and_duplicate_labels(self):
        lists = tuple(
            map(
                frozenset,
                (
                    {0, 1, 2},
                    {0, 1, 2, 3},
                    {0, 1, 2, 3},
                    {2, 3, 4, 5, 6},
                    {6, 7, 8},
                    {10, 11, 12, 13, 14},
                ),
            )
        )
        amplitude = (Fraction(1, 2),) * len(lists)
        self.check_matrix_certificate(lists, 3, 2, amplitude)
        self.check_matrix_certificate(lists, 2, 3, amplitude)

    def test_exact_two_value_gap_at_half_items(self):
        pairs = ((0, 1), (2, 3), (0, 4), (1, 5), (2, 6), (3, 7))
        valuations = [
            {**{g: Fraction(1, 2) for g in pair}, 8 + i // 2: Fraction(1)}
            for i, pair in enumerate(pairs)
        ]
        load = defaultdict(Fraction)
        for i, values in enumerate(valuations):
            configurations = (pairs[i], (8 + i // 2,))
            for conf in configurations:
                self.assertEqual(sum(values[g] for g in conf), 1)
                for g in conf:
                    load[g] += Fraction(1, 2)
            tiny = [key for key in values if key < 8]
            self.assertEqual(sum(values[g] for g in tiny), 1)
        self.assertTrue(all(w <= 1 for w in load.values()))
        for no_large in product((0, 1), (2, 3), (4, 5)):
            self.assertLess(len(frozenset().union(*(pairs[i] for i in no_large))), 6)
        allocation = ((0,), (8,), (4,), (9,), (6,), (10,))
        self.assertEqual(len(frozenset().union(*allocation)), len(allocation))
        self.assertEqual(
            min(
                sum(values[g] for g in bundle)
                for values, bundle in zip(valuations, allocation, strict=True)
            ),
            Fraction(1, 2),
        )

    def test_original_lp_and_integer_item_identities(self):
        # 每组四人共享三件大物品；每人仅能领取自己的五件小件资格。
        lists = tuple(frozenset((2 * i + j) % 24 for j in range(5)) for i in range(12))
        slots_per_group = 3
        small_weight = Fraction(1, 4)
        for i in range(12):
            original_row = {tuple(sorted(lists[i])): small_weight}
            original_row.update(
                {(24 + slots_per_group * (i // 4) + k,): small_weight for k in range(3)}
            )
            self.assertEqual(sum(original_row.values()), 1)
            self.assertTrue(
                all(
                    sum(Fraction(1, 5) if g < 24 else 1 for g in menu) == 1
                    for menu in original_row
                )
            )
        for g in range(24):
            self.assertLessEqual(sum(small_weight for row in lists if g in row), 1)
        self.assertEqual(4 * small_weight, 1)
        chosen = None
        for labels in product(range(4), range(4, 8), range(8, 12)):
            for triples in product(
                *(tuple(combinations(sorted(lists[i]), 3)) for i in labels)
            ):
                if len(frozenset().union(*triples)) == 9:
                    chosen = dict(zip(labels, triples, strict=True))
                    break
            if chosen is not None:
                break
        self.assertIsNotNone(chosen)
        result = dict(chosen)
        for group in range(3):
            large = iter(range(24 + 3 * group, 27 + 3 * group))
            for i in range(4 * group, 4 * group + 4):
                if i not in result:
                    result[i] = (next(large),)
        self.assertEqual(set(result), set(range(12)))
        self.assertEqual(
            len(frozenset().union(*result.values())), sum(map(len, result.values()))
        )
        for i, bundle in result.items():
            self.assertGreaterEqual(
                sum(Fraction(1, 5) if g < 24 else 1 for g in bundle), Fraction(3, 5)
            )
            self.assertTrue(
                set(bundle)
                <= lists[i] | set(range(24 + 3 * (i // 4), 27 + 3 * (i // 4)))
            )


def nonzero_entries(entries):
    """删除零系数以比较精确稀疏矩阵。"""
    return {key: value for key, value in entries.items() if value}


if __name__ == "__main__":
    unittest.main()
