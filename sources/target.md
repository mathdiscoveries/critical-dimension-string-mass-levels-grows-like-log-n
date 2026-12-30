# The critical dimension of normalized four-point tree residues

## Definitions

Fix an integer `r >= 1` and `k in {1,2}`. For integers `N >= 2r+1` put

    Q_{N,r}(x) = prod_{j=r}^{N-r} ( x - (N-2j)/N ),        d = N-2r+1 = deg Q_{N,r} >= 2 .

For **real** `D > 3` let `lambda = (D-3)/2` and let `C_l^{(lambda)}` be the Gegenbauer polynomials, `(1-2xt+t^2)^{-lambda} = sum_l C_l^{(lambda)}(x) t^l`. Define real numbers `c_{N,l}(D) = c^{(k,r)}_{N,l}(D)` by

    Q_{N,r}(x)^k = sum_{l=0}^{kd} c_{N,l}(D) C_l^{((D-3)/2)}(x).

The **allowed spins** at level `N` are the integers `0 <= l <= kd` with `l = kd (mod 2)`: all even `l <= 2d` for `k=2`, and `l <= d` with the parity of `d` for `k=1`. Within the expansion all other coefficients vanish by parity. Coefficients above degree `kd` vanish by degree.

Level `N` is *positive in dimension D* if `c_{N,l}(D) >= 0` for all allowed `l`; it is *not positive in dimension D* if some allowed spin has a negative coefficient. The **critical dimension of level N** is

    D_N^{(k,r)} = inf { D > 3 : some allowed spin l has c_{N,l}(D) < 0 }.

The condition "some allowed spin has a negative coefficient" is monotone in `D` (part 1 of the Theorem). The sign of **one fixed spin is not monotone in `D`**: for `k=1`, `r=1`, `N=5` the coefficient `c_{5,0}(D)` is a positive multiple of `9D^2-250D+1616`, which is positive for `D < 10.23`, negative for `10.24 < D < 17.54` and positive again for `D > 17.55`. So bisection in `D` at an arbitrary fixed spin can fail to find `D_N`.

*Note added on 2026-12-26.* The sign of a fixed spin is not in general a monotone predicate for locating `D_N`, so bisection at an arbitrary spin can fail. Bisection at a spin known to decide the level works. For `k=2`, `r=1`, `N=3` the spin 2 coefficient has the sign of `24 - D` and the other allowed coefficients stay positive.

*Excluded levels.* For `N = 2r-1` and `N = 2r` (`d = 0, 1`) `Q^k` is `1`, `x` or `x^2`, no coefficient is negative for any `D > 3`, and one may set `D_N = +infinity`. These levels are excluded throughout by `N >= 2r+1`.

Up to positive constants and an overall sign convention, `Q_{N,r}^k`, with `t = N(x-1)/2`, is the residue at a massive pole of the following four-point tree amplitudes:

| k | r | amplitude | pole |
|---|---|---|---|
| 1 | 1 | open superstring, `Gamma(-s)Gamma(-t)/Gamma(1-s-t)`, `s+t+u=0` | `s=N` |
| 1 | 2 | open bosonic string (Veneziano), `Gamma(-1-s)Gamma(-1-t)/Gamma(-2-s-t)`, `s+t+u=-4` | `s=N-4` |
| 2 | 1 | Type II, `prod_{z=s,t,u} Gamma(-z)/Gamma(1+z)`, `s+t+u=0` | `s=N` |
| 2 | 2 | bosonic closed string (Virasoro-Shapiro), `prod_{z=s,t,u} Gamma(-1-z)/Gamma(2+z)`, `s+t+u=-4` | `s=N-4` |

The open amplitudes use a single ordering. The superstring entries are the scalar factors with the momentum and polarization factors removed. The bosonic entries have four external tachyons. The pole multipliers `s-N` and `N-4-s`, respectively for superstrings and bosonic strings, give positive leading coefficients in `x`. For higher `r` we study only the polynomials. `log` is the natural logarithm, `gamma = 0.5772...` is Euler's constant, `zeta` is the Riemann zeta function, and

    Lam = Lam(N) = log N + gamma .

## Theorem

Let `k in {1,2}` and let `r >= 1` be a fixed integer.

**1. (All levels.)** For every `N >= 2r+1`, `D_N^{(k,r)}` is finite. Level `N` is not positive in any dimension `D > D_N^{(k,r)}`, and it is positive in every dimension `3 < D <= D_N^{(k,r)}`.

**2. (Asymptotic law.)** As `N -> infinity` with `r` fixed,

    closed strings (k=2):   D_N^{(2,r)} = 8 r Lam      + 4 zeta(2) r / Lam                      + ( 4 zeta(3) r - 5 zeta(4) r^2 ) / Lam^2                                   + O(1/Lam^3),

    open strings   (k=1):   D_N^{(1,r)} = 2 r Lam + 2  + 2 ( zeta(2) r + zeta(3) r^2 ) / Lam    + ( 4 zeta(3) r + 5 zeta(4) r^2 + 2(3 zeta(5) - zeta(2)zeta(3)) r^3 ) / Lam^2   + O(1/Lam^3).

**3. (Full expansion.)** There are polynomials `A_j^{(k)}(r)`, `j = 1, 2, ...`, with coefficients in the ring `Q[zeta(2), zeta(3), zeta(4), ...]`, such that for every fixed integer `J >= 0`

    D_N^{(k,r)} = 8 r Lam + sum_{j=1}^{J} A_j^{(2)}(r) Lam^{-j} + O(Lam^{-J-1})        (k=2),
    D_N^{(k,r)} = 2 r Lam + 2 + sum_{j=1}^{J} A_j^{(1)}(r) Lam^{-j} + O(Lam^{-J-1})    (k=1).

The implied constants depend on `r` (and on `J`); they are not explicit, and no uniformity in `r` is claimed.

In particular, for every fixed `r`, `D_N^{(2,r)} = 8r(log N+gamma) + O(1/log N)` and `D_N^{(1,r)} = 2r(log N+gamma) + 2 + O(1/log N)`, the error `1/log N` is of the true order, and `D_N^{(2,r)}/D_N^{(1,r)} -> 4`. The critical dimension of level `N` is asymptotic to `8 log N` for Type II, `16 log N` for the bosonic closed string, `2 log N` for the open superstring and `4 log N` for the open bosonic string.

## Consequences

1. **Finitely many violating levels in every dimension.** For each `k in {1,2}`, `r >= 1` and each real `D > 3`, only finitely many pairs `(N,l)` have `c_{N,l}(D) < 0`. Hence `inf_N D_N^{(k,r)}` is attained at some level.

2. **Counting violating levels.** Let `V(D)` be the number of levels `N >= 2r+1` that are not positive in dimension `D`, and, when `V(D) > 0`, let `N_max(D)` be the largest such level. If `V(D) = 0` there is no such level and `N_max(D)` is not defined; for all sufficiently large `D` one has `V(D) > 0`. As `D -> infinity` with `r` fixed, both equal

       exp( D/(8r) - gamma - 4 zeta(2) r/D + O(1/D^2) )                              (k=2),
       exp( (D-2)/(2r) - gamma - 2r( zeta(2) + zeta(3) r )/D + O(1/D^2) )            (k=1).

3. **Location of the critical spin, k=2.** For all large `N`, at `D = D_N^{(2,r)}` at least one allowed coefficient vanishes, and every allowed coefficient that vanishes there has spin

       l = 2 sqrt(rN) Lam ( 1 + zeta(2)/Lam^2 + O(1/Lam^3) ).

## Scope

* The theorem is asymptotic in `N` at fixed `r`; no explicit `N` from which it holds with a stated constant is claimed.
* **It does not prove the exact thresholds 23 and 57.** It is known that the Type II residues fail positivity for `D > 23` (level `N=4`, spin 4) and the bosonic closed-string residues for `D > 57` (`N=8`, spin 8). Whether all levels are positive at `D = 23` and `D = 57` is not decided here: the theorem gives only that in these dimensions (as in any fixed dimension) negative coefficients can occur at finitely many levels, and it does not say which. It does not determine `inf_N D_N^{(k,r)}`.
* `D` is a formal real parameter of the expansion.

## Relation to published asymptotics

For the open string at **fixed** spin and **fixed** dimension, Arkani-Hamed, Eberhardt, Huang and Mizera (arXiv:2201.11575, Section 4.3.1) derived an expansion of the partial-wave coefficients at large level in powers of `1/log n`, whose leading term is positive. From its first two terms they estimate that these couplings are positive "for `n >~ e^{gamma(D-2)/2}` for all dimensions", and state that they could not turn this into a rigorous bound. The open-string law above is of the same origin at low spin. What it adds is a dimension that grows with the level, all spins at once, and the resulting rate: for the open superstring the largest violating level is `exp((D-2)/2 - gamma + O(1/D))`, so the exponent per unit of `D` is `1/2` and not `gamma/2 = 0.289`. The closed-string law, whose critical spin grows like `sqrt(N) log N`, is outside the reach of fixed-spin asymptotics.

## Data for a direct check

`D_N` is rounded to three decimals. The last three columns are the law with 0, 1 and 2 correction terms in `1/Lam`.

* **Method A (all spins).** `D_N` is enclosed within `0.0005` of the printed value: all allowed coefficients are positive at the printed value minus `0.0005` and one is negative at the printed value plus `0.0005`. Integer arithmetic with rigorous rounding bounds; by part 1 this is a proof for that level.
* **Method W (quadrature over a spin window).** We sample allowed spins through `l_w`, refining around the smallest sampled value of the scaled quadrature. Ties favor the smaller spin. At an endpoint only one side can be refined. A smaller value can be missed even inside the window. The spin and window columns for W are estimates near the threshold and can vary with D. For example, for `k=2, r=1, N=10^10` the upper test point gives spin 4735038.

*Note added on 2026-12-27.* The quadrature error here includes two truncations. The integral is cut at a finite point and the hypergeometric series after finitely many terms, both chosen without a proved error bound. Very close to a zero of a coefficient the computed sign can be wrong. So these rows are numerical estimates of `D_N`, and no bound for `D_N` is proved by them.

| k | r | N | `D_N` | method | witness (A) or estimated spin (W) | `l_w` (W) | 0 terms | 1 term | 2 terms |
|---|---|---|---|---|---|---|---|---|---|
| 2 | 1 | 300 | 51.560 | A | 206 | | 50.248 | 51.296 | 51.280 |
| 2 | 1 | 10^3 | 60.877 | A | 462 | | 59.880 | 60.759 | 60.748 |
| 2 | 1 | 10^6 | 115.605 | W | 28974 | 35610 | 115.142 | 115.599 | 115.596 |
| 2 | 1 | 10^10 | 189.104 | W | 4735022 | 5835324 | 188.825 | 189.103 | 189.102 |
| 2 | 2 | 300 | 103.281 | A | 276 | | 100.496 | 102.591 | 102.286 |
| 2 | 2 | 10^3 | 121.792 | A | 634 | | 119.760 | 121.518 | 121.303 |
| 2 | 2 | 10^6 | 231.175 | W | 40936 | 50232 | 230.284 | 231.198 | 231.140 |
| 2 | 3 | 300 | 155.063 | A | 324 | | 150.744 | 153.887 | 153.018 |
| 1 | 1 | 10^3 | 17.976 | A | 1 | | 16.970 | 17.731 | 17.954 |
| 1 | 1 | 10^6 | 31.245 | W | 1 | 5515 | 30.785 | 31.181 | 31.241 |
| 1 | 1 | 10^12 | 58.635 | W | 1 | 7185251 | 58.416 | 58.618 | 58.634 |
| 1 | 2 | 10^3 | 35.331 | A | 1 | | 31.940 | 34.104 | 34.985 |
| 1 | 2 | 10^6 | 60.977 | W | 1 | 7157 | 59.571 | 60.696 | 60.935 |
| 1 | 2 | 10^12 | 115.475 | W | 1 | 9681505 | 114.833 | 115.407 | 115.469 |

For the entry `k=2, r=1, N=10^6` Method W estimates the zero of the spin 28974 coefficient at `D ≈ 115.6047`. The interpolated value is about 115.604744.
