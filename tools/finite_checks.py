"""Check finite calculations from Section 7 and Appendices A and B with exact arithmetic.

This file is optional. Neither the Lean proof nor the LaTeX build calls it.
Run with Python 3.10 or newer. Only the standard library is required.
"""
from collections import Counter
from pathlib import Path
from fractions import Fraction
from itertools import combinations, permutations, product


def trim(coefficients):
    values = list(map(Fraction, coefficients))
    while values and not values[-1]:
        values.pop()
    return tuple(values)


def add(*args):
    return trim(sum(f[i] for f in args if i < len(f))
                for i in range(max(map(len, args))))


def times(k, f):
    return trim(k * x for x in f)


def mul(f, *args):
    for g in args:
        if not f or not g:
            return ()
        data = [0] * (len(f) + len(g) - 1)
        for i, u in enumerate(f):
            for j, v in enumerate(g):
                data[i+j] += u*v
        f = trim(data)
    return f


def monic_gcd(a, b):
    while b:
        while a and len(a) >= len(b):
            multiple = (0,) * (len(a) - len(b)) + times(-a[-1] / b[-1], b)
            a = add(a, multiple)
        a, b = b, a
    return times(1 / a[-1], a) if a else ()


class Bivariate(dict):
    """Integer polynomials in g, k with sparse exponent pairs."""

    def __add__(self, other):
        if isinstance(other, int):
            other = {(0, 0): other}
        out = Bivariate(self)
        for key, n in other.items():
            out[key] = out.get(key, 0) + n
            if not out[key]:
                del out[key]
        return out

    __radd__ = __add__

    def __mul__(self, other):
        if isinstance(other, int):
            other = {(0, 0): other}
        out = Bivariate()
        for (i, j), x in self.items():
            for (u, v), y in other.items():
                key = (i+u, j+v)
                out[key] = out.get(key, 0) + x*y
        return Bivariate((key, n) for key, n in out.items() if n)

    __rmul__ = __mul__

    def __neg__(self):
        return -1 * self

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def rows(self):
        """Return the coefficients in k, each a polynomial in g."""
        m, n = map(max, zip(*self))
        return [trim(self.get((i, j), 0) for i in range(m+1))
                for j in range(n, -1, -1)]


def resultant(a, b):
    """Sylvester determinant in Q[g], expanding by subsets of columns."""
    f, h = a.rows(), b.rows()
    m, n = len(f)-1, len(h)-1
    rows = []
    for vector, count in [(f, n), (h, m)]:
        rows.extend([()] * i + vector + [()] * (count-i-1) for i in range(count))
    minors = {0: trim([1])}
    for row in rows:
        next_minors = {}
        for mask, det in minors.items():
            for j, coefficient in enumerate(row):
                if not coefficient or mask & (1 << j):
                    continue
                new = mask | (1 << j)
                sign = -1 if (mask >> j).bit_count() % 2 else 1
                term = times(sign, mul(det, coefficient))
                next_minors[new] = add(next_minors.get(new, ()), term)
        minors = next_minors
    return minors[(1 << (m+n)) - 1]


def gram(q, l, h, b, c, e):
    x, y, z = q+l-b, q+h-c, l+h-e
    return 4*q*l*h + x*y*z - q*z*z - l*y*y - h*x*x


def three_hubs():
    g, k = Bivariate({(1, 0): 1}), Bivariate({(0, 1): 1})
    s = 1 + g*k
    for short in (True, False):
        t = (1-g+g*g) if short else k*k
        w = t if short else 1
        a = gram(g*g, w-g, s, w, s, t)
        b = gram(g*g, w-g, s, w, 1, 1)
        c = gram(g*g, w-g, 1, w, t, t)
        d = gram(w-g, s, 1, t, 1, k*k)
        if short:
            assert not c
        r = resultant(a, b)
        v = resultant(a, d if short else c)
        expected = [1, -4, 6, -4, 1] if short else [1]
        assert monic_gcd(r, v) == trim([0]*8 + expected)
    print('Three hubs: the two monic gcds are g^8(g-1)^4 and g^8.')


def bisectors():
    """Coefficients are ordered by increasing power of T."""
    one, T = trim([1]), trim([0, 1])
    gcds = Counter()
    for A, B, C, L, E in product([one, T], repeat=5):
        h = add(L, C, times(-1, E))
        j = add(times(2, C), times(2, B), times(-1, one), times(-1, T))
        p = add(mul(add(times(4, B), times(-1, A)), h, h),
                times(-1, mul(L, j, j)))
        k = add(T, times(-1, one))
        q = add(mul(A, add(times(4, mul(L, C)), times(-1, mul(h, h)))),
                times(-1, mul(L, k, k)))
        gcds[monic_gcd(p, q)] += 1
    assert gcds == {one: 22, T: 10}
    print("Bisectors: 22 gcds equal to 1, 10 equal to T.")


def upper_sets(k):
    """Interval [i,j] is labelled 1 exactly when j >= first[i].

    A tuple encodes an upward closed subset of nondegenerate intervals.
    The value k+1 is the sentinel for a row with no interval labelled 1.
    """
    def extend(first):
        i = len(first)
        if i == k:
            yield first
            return
        lo = max(i+1, first[-1] if i else 0)
        for z in range(lo, k+2):
            yield from extend(first + (z,))
    yield from extend(())


def rank_matrix(first):
    n = len(first) + 1
    r = [[0] * n for _ in range(n)]
    for i, j in combinations(range(n), 2):
        r[i][j] = r[j][i] = j-i + int(j >= first[i])
    return r


def congruent(r):
    """Five chord ranks and a relative side determine the sixth rank."""
    predicted = {}
    for a, b, c, d in permutations(range(len(r)), 4):
        def side(i):
            return min(a, b) < i < max(a, b)
        key = (r[a][b], r[a][c], r[b][c], r[a][d], r[b][d], side(c) == side(d))
        if predicted.setdefault(key, r[c][d]) != r[c][d]:
            return False
    return True


def rows():
    counts = Counter()
    for first in upper_sets(7):
        counts['total'] += 1
        r = rank_matrix(first)
        if not congruent(r):
            continue
        one = [r[i][i+1] for i in range(7)]
        two = [r[i][i+2] for i in range(6)]
        if len(set(one)) == 1 and set(two) == {3}:
            counts['constant-' + str(one[0])] += 1
        else:
            assert any(a == b == 2 for a, b in zip(two, two[1:]))
            assert set(zip(one, one[1:], two)) <= {(1, 1, 2), (1, 2, 3), (2, 1, 3)}
            counts['turn'] += 1
    assert counts == {'total': 1430, 'constant-2': 1, 'constant-1': 1, 'turn': 17}
    print("Seven-step chains:", dict(counts))


def rigid(r):
    n = len(r)
    for i in range(n-3):
        if [r[i+j][i+j+1] for j in range(3)] == [1, 1, 1] and (
            r[i][i+2], r[i+1][i+3], r[i][i+3]) == (2, 2, 3):
            return True
    for indices in combinations(range(n), 5):
        for i, j, k, l, t in (indices, indices[::-1]):
            if (r[i][j], r[j][k], r[k][l], r[l][t], r[i][k],
                r[j][l], r[k][t], r[i][l], r[j][t]) == (1, 1, 2, 1, 2, 3, 3, 4, 4):
                return True
    return False


def shorter_rows(k):
    counts = Counter()
    for first in upper_sets(k):
        r = rank_matrix(first)
        if r[0][k] != k+1:
            continue
        counts['initial'] += 1
        if not congruent(r):
            continue
        one = [r[i][i+1] for i in range(k)]
        two = [r[i][i+2] for i in range(k-1)]
        if len(set(one)) == len(set(two)) == 1:
            counts['flat'] += 1
        elif rigid(r) and set(zip(one, one[1:], two)) <= {(1, 1, 2), (1, 2, 3), (2, 1, 3)}:
            counts['rigid'] += 1
        else:
            word = ' '.join(''.join(str(r[i][i+j]) for i in range(k+1-j))
                            for j in range(1, k))
            assert word in {
                '12121 3333 444 55', '21212 3333 444 55',
                '11111 3223 434 55', '21112 3223 444 55'
            }
            counts['exceptional'] += 1
    expected = {5: dict(initial=131, flat=5, exceptional=4, rigid=8),
                6: dict(initial=428, flat=6, rigid=10)}
    assert counts == expected[k]
    print(f"{k}-step chains:", dict(counts))


def chord_bands():
    """Read the rows as printed, including the decimal lower bounds."""
    source = Path(__file__).resolve().parents[1] / 'paper/sections/16-odd.tex'
    table = source.read_text(encoding='utf-8').split('tabular}{@{}rrrrrrrrr@{}}')[1]
    body = table.split(r'\midrule', 1)[1].split(r'\bottomrule', 1)[0].strip()
    intervals = {}
    for row in body.splitlines():
        k, b, i, j, p, q, f, G, e = map(Fraction, row.strip().rstrip('\\').split('&'))
        assert 0 <= i < j <= Fraction('0.36') and 0 < b < 1
        assert p > 0 and q > 0 and G > 0 and e > 0 and f > 0
        assert p**2 + j**2 / 4 <= 1 and q**2 + j**2 / 4 <= b**2
        assert 1 - b**2 <= f * (p + q)
        assert (4 + k) * f <= Fraction(1, 2) and 2 * j * G <= p + q
        assert 4 * e**2 + (1 + (4 + k) * f - i)**2 <= 4
        assert 4 + k < 2 * e * G and f < b
        assert k + 1 < (1 - f/b) * (q * G - j)
        assert intervals.get((k, b), 0) == i
        intervals[k, b] = j
    assert len(body.splitlines()) == 7
    assert intervals == {(k, Fraction(b)): Fraction(h) for k, b, h in (
        (0, '.879', '.36'), (1, '.918', '.286'), (1, '.96', '.315'), (2, '.96', '.225'))}
    print('Chord separation: 7 rational intervals verified.')


if __name__ == "__main__":
    bisectors()
    three_hubs()
    rows()
    shorter_rows(5)
    shorter_rows(6)
    chord_bands()
