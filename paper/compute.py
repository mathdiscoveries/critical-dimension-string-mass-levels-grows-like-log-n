"""Exact checks for the critical dimensions of string mass levels.

A level is the polynomial Q^k, where Q has the roots (N - 2j)/N for
j = r, ..., N - r. `Level.signs` gives the sign of every allowed
Gegenbauer coefficient in dimension D. It uses integers and an error
bound, and returns 0 when the bound does not decide the sign.
`exact_signs` uses fractions, so there 0 means that a coefficient vanishes.

figures/levels.json holds 356 rows [k, r, N, D, spins], where the listed
spins have negative coefficients at D. figures/draw.py plots a subset.
"""
# Standard Library
from fractions import Fraction
import json
from math import comb, factorial, log
from pathlib import Path

# First Party
from ouropen_emit import Emitter

GAMMA = 0.5772156649015329
ZETA = {2: 1.6449340668482264, 3: 1.2020569031595942,
        4: 1.0823232337111382, 5: 1.0369277551433699}
# k, r, N, D_N to three decimals, spin that is negative just above D_N
ROWS = [(2, 1, 300, '51.560', 206), (2, 1, 1000, '60.877', 462),
        (2, 2, 300, '103.281', 276), (2, 2, 1000, '121.792', 634),
        (1, 1, 300, '15.825', 1), (1, 1, 1000, '17.976', 1),
        (1, 2, 300, '31.576', 1), (1, 2, 1000, '35.331', 1)]


def law(k, r, n, terms):
    """The asymptotic law with 0, 1 or 2 correction terms."""
    lam = log(n) + GAMMA
    z2, z3, z4, z5 = (ZETA[s] for s in (2, 3, 4, 5))
    if k == 2:
        c = [8 * r * lam, 4 * z2 * r / lam,
             (4 * z3 * r - 5 * z4 * r**2) / lam**2]
    else:
        c = [2 * r * lam + 2, 2 * (z2 * r + z3 * r**2) / lam,
             (4 * z3 * r + 5 * z4 * r**2
              + 2 * (3 * z5 - z2 * z3) * r**3) / lam**2]
    return sum(c[:terms + 1])


class Level:
    """The polynomial Q^k of one level in fixed-point integers."""

    def __init__(self, k, r, n):
        self.bits = 29 * n // 20 + 300
        low, p = self.power(k, r, n)
        self.start = low, p, n
        self.top = low + 2 * (len(p) - 1)
        self.coef = {
            low + 2 * i: (c << self.bits) // n**(self.top - low - 2 * i)
            for i, c in enumerate(p)}

    def power(self, k, r, n):
        """For d = deg Q, (N^d Q(y/N))^k = y^low * sum p_i y^(2i)."""
        p = [1]
        for j in range(r, (n + 1) // 2):
            root = (n - 2 * j)**2
            shifted = [0] + p
            for i, a in enumerate(p):
                shifted[i] -= root * a
            p = shifted
        if k == 2:
            p = self.square(p)
        return (0 if n % 2 else k), p

    def square(self, p):
        """Square an integer polynomial through one large integer."""
        width = 64 * (sum(abs(c) for c in p).bit_length() // 32 + 2)
        packed = sum(c << (width * i) for i, c in enumerate(p))**2
        half, mask, out = 1 << (width - 1), (1 << width) - 1, []
        for _ in range(2 * len(p) - 1):
            c = packed & mask
            if c >= half:
                c -= 1 << width
            out.append(c)
            packed = (packed - c) >> width
        return out

    def signs(self, dim, spins=None):
        """Sign of the coefficient of each spin, 0 if undecided."""
        lam, out = (Fraction(dim) - 3) / 2, {}
        a, q = lam.numerator, lam.denominator
        if spins is None:
            spins = range(self.top % 2, self.top + 1, 2)
        for l in spins:
            f, slack = 1 << self.bits, 0
            total = err = 0
            for j in range((self.top - l) // 2 + 1):
                if j:
                    up = (l + 2 * j) * (l + 2 * j - 1) * q
                    down = 4 * j * (a + q * (l + j))
                    f = f * up // down
                    slack = slack * up // down + 2
                c = self.coef.get(l + 2 * j, 0)
                total += c * f
                err += (abs(c) + 1) * slack + f
            out[l] = (total > err) - (total < -err)
        return out

    def exact(self, dim):
        """The coefficient of each allowed spin l, as a fraction.

        It is divided by the positive factor l! / (2^l (lam)_l), which is 1
        for l = 0.
        """
        (low, p, n), lam, out = self.start, (Fraction(dim) - 3) / 2, {}
        coef = [Fraction(c, n**(self.top - low - 2 * i))
                for i, c in enumerate(p)]
        for l in range(self.top % 2, self.top + 1, 2):
            f, total = Fraction(1), Fraction(0)
            for m in range(l, self.top + 1, 2):
                if m > l:
                    f *= m * (m - 1) / (2 * (m - l) * (lam + (m + l) // 2))
                if m >= low:
                    total += coef[(m - low) // 2] * f
            out[l] = total
        return out

    def exact_signs(self, dim):
        """Sign of the coefficient of each allowed spin, without rounding."""
        return {l: (c > 0) - (c < 0) for l, c in self.exact(dim).items()}


def ends_at(level, dim, spin):
    """The critical dimension is exactly dim.

    At dim the coefficient of `spin` vanishes. All other allowed
    coefficients are positive.
    In a larger dimension some coefficient is then negative. Otherwise the
    connection formula, whose weights are positive, would write the vanishing
    coefficient as a sum of nonnegative terms, and the term of the top spin
    is positive.
    """
    signs = level.exact_signs(dim)
    return (spin < level.top and signs.pop(spin) == 0
            and set(signs.values()) == {1})


def one_spin_holds():
    """The proposition on spin 0 at level 5 of the open superstring.

    Times 625 (D^2 - 1) the coefficient is a polynomial in D of degree at
    most 2, since the means of 1, x^2 and x^4 are 1, 1/(D - 1) and
    3/((D - 1)(D + 1)). So the formula holds for all D > 3 if it holds at
    three points. The quadratic is convex. A convex function that is
    positive at u and negative at v > u is positive on all of D <= u, and
    likewise to the right. Between two points where it is negative it is
    negative. So its signs at four points give the signs on the intervals.
    """
    level = Level(1, 1, 5)

    def quadratic(d):
        return 9 * d**2 - 250 * d + 1616

    formula = all(level.exact(d)[0] * 625 * (d**2 - 1) == quadratic(d)
                  for d in (4, 5, 6))
    u, v, w, x = (Fraction(s) for s in ('10.23', '10.24', '17.54', '17.55'))
    return (formula and quadratic(u) > 0 > quadratic(v)
            and quadratic(w) < 0 < quadratic(x))


def drawn_levels_hold(rows):
    """The critical dimension is at least D - 0.002 and less than D.

    The listed spins are exactly those with a negative coefficient at D.
    """
    for k, r, n, dim, spins in rows:
        level, d = Level(k, r, n), Fraction(str(dim))
        below, at = level.signs(d - Fraction(1, 500)), level.signs(d)
        if (set(below.values()) != {1} or not spins or 0 in at.values()
                or [l for l, s in at.items() if s < 0] != spins):
            return False
    return True


def moments(kappa, count, cut):
    """Moments of given cumulants, as polynomials in e up to e^cut."""
    out = [[Fraction(1)] + [Fraction(0)] * cut]
    for n in range(1, count + 1):
        row = [Fraction(0)] * (cut + 1)
        for i in range(1, n + 1):
            for a, x in enumerate(kappa[i]):
                for b, y in enumerate(out[n - i][:cut + 1 - a]):
                    row[a + b] += comb(n - 1, i - 1) * x * y
        out.append(row)
    return out


def expansion(k, r, t, delta, z):
    """Coefficients of e^k, e^(k+1), e^(k+2) in the local expansion.

    t and delta are polynomials in e. For k = 1 the variable t is X.
    The numbers z stand for the zeta values.
    """
    cut = k + 2
    count = 3 * cut // 2 if k == 2 else 2 * cut
    kappa = [None]
    for i in range(1, count + 1):
        row = [Fraction(0)] * (cut + 1)
        a, b = factorial(i - 1), factorial(i)
        lead = a * 2 * r - b * r if k == 2 else a * r
        terms = [lead]
        for x, y in zip(t, delta):
            terms.append(-a * y + b * (y + x) if k == 2 else a * y - b * x)
        for s, v in enumerate(terms):
            if i - 1 + s <= cut:
                row[i - 1 + s] += v
        if i == 1:
            row[0] -= r
        kappa.append(row)
    m = moments(kappa, count, cut)
    ex = [Fraction(1)]
    for n in range(1, count + 1):
        ex.append(sum((-k * z[i] * ex[n - i] for i in range(2, n + 1)),
                      Fraction(0)) / n)
    return [sum((-1)**k * ex[n - k] * m[n][k + s]
                for n in range(k, count + 1)) for s in range(3)]


def critical_data_hold(k, r, z):
    """The stated critical data cancel the expansion through e^2.

    These are the printed formulas, which use z_2^2 = 5 z_4 / 2. The numbers
    z are rational, satisfy this relation and stand for the zeta values. This
    tests the formulas for the given r. It does not prove them. The paper
    does.

    For k = 2 equal values at t - 1 and t + 1 show that t is critical,
    since the first two coefficients are at most quadratic in t.
    """
    z2, z3, z4, z5 = z[2], z[3], z[4], z[5]
    if k == 2:
        delta = [1, -4 * r * z2,
                 -8 * r * z3 + 10 * r**2 * z4]
        t = [-1, -4 * r * z2, 0]
        sides = [expansion(k, r, [h - 1, -4 * r * z2, 0], delta, z)
                 for h in (-1, 1)]
        return (expansion(k, r, t, delta, z) == [0, 0, 0]
                and sides[0][:2] == sides[1][:2])
    delta = [0, r * z2 + r**2 * z3,
             2 * r * z3 + Fraction(5, 2) * r**2 * z4
             + r**3 * (3 * z5 - z2 * z3)]
    return expansion(k, r, [0, 0, 0], delta, z) == [0, 0, 0]


def main():
    out = Emitter()
    tol = Fraction(1, 2000)
    for k, r, n, dim, spin in ROWS:
        level, d = Level(k, r, n), Fraction(dim)
        below, above = level.signs(d - tol), level.signs(d + tol, [spin])
        name = f'k{k}_r{r}_N{n}'
        out.check(f'{name}_positive_below', set(below.values()) == {1})
        out.check(f'{name}_negative_above', above[spin] == -1)
        out.emit(f'D.{name}', dim)
        out.emit(f'law.{name}', f'{law(k, r, n, 2):.3f}')
    for r, n, l, dim in ((1, 3, 2, 24), (1, 4, 4, 23), (2, 8, 8, 57)):
        out.check(f'closed_r{r}_N{n}_ends_at_{dim}',
                  ends_at(Level(2, r, n), dim, l))
    drawn = Path(__file__).parent / 'figures' / 'levels.json'
    out.check('drawn_levels', drawn_levels_hold(json.loads(drawn.read_text())))
    out.check('one_spin_not_monotone', one_spin_holds())
    for k in (1, 2):
        for r in (1, 2, 3):
            tests = [{s: Fraction(s * s + i, 2 * s + r) for s in range(2, 9)}
                     for i in (1, 3, 4)]
            for z in tests:
                z[4] = 2 * z[2]**2 / 5
            out.check(f'critical_data_k{k}_r{r}',
                      all(critical_data_hold(k, r, z) for z in tests))
    out.save()


if __name__ == '__main__':
    main()
