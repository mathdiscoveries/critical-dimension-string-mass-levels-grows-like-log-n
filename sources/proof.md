# Proof

The proof is analytic; no step depends on a computation. `verify.py` tests the identities, repeats the coefficient calculation of Section 4.4 by computer algebra, and checks the numerical table of the statement. For Lemmas 3.2 and 3.3 it takes `r=1`, `N=10^8` and `N=10^16`, and six pairs `(b,l)` inside the range (3.1), all with `|b-b*| <= 0.18` and `l <= 5 sqrt(N) L`. There it compares the integral `J_l` of (3.3), cut off at `a=12` and divided by `e^{k gamma}` times the main term of Lemma 3.1 at `zeta = k Lam`, with the sum in (3.7) for `J=15` and with the three terms of (3.8). This illustrates the two lemmas numerically; it proves nothing about them, and no step uses it.

**Conventions.** `r >= 1` and `k in {1,2}` are fixed; no uniformity in `r` is claimed. `L = log N`, `gamma` is Euler's constant, `Lam = L + gamma`, `z_s = zeta(s)` for `s >= 2` (Riemann zeta values; `zeta` without argument is a variable introduced in Section 3). `N' = N-r+1`. `D > 3` is real, `lambda = (D-3)/2 > 0` and `b = lambda + 1/2`, so `D = 2b+2`. `x_i = 1-2i/N = cos psi_i`, `psi_i in [0,pi]`, so the roots of `Q = Q_{N,r}` are the `x_i` with `r <= i <= N-r`; this set is symmetric under `x -> -x`. `d = N-2r+1`, `c_l = c_{N,l}`. The **allowed spins** are the integers `0 <= l <= kd` with `l = kd (mod 2)`; the other `c_l` vanish identically. `p = (kd-l)/2`. "Positive multiple" means by a factor that may depend on everything except the sign question. Constants `C, c, C_1, ...` are positive and depend only on `k, r`, on the order `I` below and on constants fixed earlier; "for large `N`" has the same meaning. The orders `I` and `J` at which expansions are truncated are always integers.

For every integer `I >= 0`, Section 4 defines a polynomial `delta_I(e)` of degree `<= I`, whose coefficients are polynomials in `r` with coefficients in `Q[z_2,z_3,...]`, such that `delta_{I+1}(e) = delta_I(e) + const*e^{I+1}`, and

    b_I = 4r Lam - delta_I(1/(2 Lam))   (k=2),        b_I = r Lam + delta_I(1/Lam)   (k=1).        (0.1)

> **Main claim.** For every `I >= 0` there is `C*` such that for large `N`: (+) if `b = b_I - C*/L^{I+1}`, all allowed `c_l > 0`; (-) if `b = b_I + C*/L^{I+1}`, some allowed `c_l < 0`.

Section 4.4 computes `delta_2`:

    k=2:  delta_2(e) = 1 - 4r z_2 e - (8r z_3 - 10 r^2 z_4) e^2,
    k=1:  delta_2(e) = (r z_2 + r^2 z_3) e + (2r z_3 + (5/2) r^2 z_4 + r^3 (3 z_5 - z_2 z_3)) e^2.       (0.2)

With `D = 2b+2` this is the Theorem (Section 1 converts the Main claim into a statement on `D_N`).

## 1. Monotonicity in D, finiteness

For `lambda' > lambda > 0`,

    C_l^{(lambda')} = sum_{0<=i<=l/2} [(lambda+l-2i)/lambda] (lambda')_{l-i} (lambda'-lambda)_i / ( i! (lambda+1)_{l-i} ) C_{l-2i}^{(lambda)}     (1.1)

(the classical connection formula, NIST DLMF 18.18.16), with all coefficients positive. Consequently:

**(M)** If `c_l(lambda') > 0` for all allowed `l >= l_0`, then `c_l(lambda) > 0` for all allowed `l >= l_0`; the same with `>= 0` in both places.

Indeed `c_l(lambda) = sum_{l' >= l} (nonnegative factor) c_{l'}(lambda')`, and the factor for `l'=l` is positive. With `l_0 = 0`: **the condition "some allowed spin has a negative coefficient" is monotone in `D`**: if it holds at `D`, it holds at every `D' > D`. The set of `D` in which level `N` is positive is therefore an interval starting at 3 (or empty). It is closed on the right, since the finitely many `c_l` are continuous in `D`. So if it is nonempty it equals `(3, D_N]`, provided `D_N` is finite.

**One fixed spin is not monotone.** (M) uses all spins `l' >= l` at once. For `k=1, r=1, N=5` one has `Q = (x^2-9/25)(x^2-1/25)`, and from `E x^2 = 1/(D-1)`, `E x^4 = 3/((D-1)(D+1))` for the weight `(1-x^2)^{lambda-1/2}`, `c_{5,0}(D)` is a positive multiple of `9D^2-250D+1616`. This is negative exactly for `D` between `(125-sqrt(1081))/9 ≈ 10.236` and `(125+sqrt(1081))/9 ≈ 17.542`, and positive again above. So bisection in `D` at an arbitrary fixed spin can mislead about the threshold of a level. Bisection at a spin known to decide the level suffices. When no such spin is known, any test that is equivalent at each trial `D` to "some allowed `c_l(D)` is negative" can be used, since by (M) this condition is monotone in `D`. The sign of the minimum over all allowed spins is one such test, but the minimum need not be computed. In the example, `c_{5,2}(D)` is a positive multiple of `12-D` and `c_{5,4}(D) > 0` for all `D > 3`. The signs at spins `0, 2, 4` are `(-,+,+)` at `D=11` and `(+,-,+)` at `D=18`, so no single spin decides this level on all of `D > 3`. But level 5 is not positive exactly when `D > 12` or `9D^2-250D+1616 < 0`. As 12 lies between the two roots, this means `D > (125-sqrt(1081))/9`, so bisection with this test finds `D_5 = (125-sqrt(1081))/9` without any minimum.

*Note added on 2026-12-27.* The endpoints are exactly `(125-sqrt(1081))/9` and `(125+sqrt(1081))/9`. The decimals above are only rounded values, and the endpoints are approximately 10.2357 and 17.5421. The sign of a fixed spin is not in general a monotone test for the threshold, so bisection at an arbitrary spin can fail. Bisection at a spin known to decide the level works. For `k=2`, `r=1`, `N=3` the spin 2 coefficient has the sign of `24 - D` and the coefficients of spins 0 and 4 stay positive.

`D_N` is finite for `d >= 2`: `Q^k = x^m - (k/2) S x^{m-2} + ...` with `m = kd`, `S = sum x_i^2 > 0`, and from `x^m = sum_i m!(lambda+m-2i)/(2^m i! (lambda)_{m-i+1}) C_{m-2i}^{(lambda)}` the coefficient `c_{m-2}` is a positive multiple of `m(m-1)/(4(lambda+m-1)) - (k/2) S`, which is negative for large `lambda`. (For `d <= 1`, that is `N <= 2r`, `Q^k` is `1`, `x` or `x^2` and no coefficient is ever negative; these levels are excluded.)

By (M), the Main claim gives `2b_I+2-2C*/L^{I+1} <= D_N <= 2b_I+2+2C*/L^{I+1}`. Since `L` and `Lam` differ by a constant, this is `D_N = 2b_I + 2 + O(Lam^{-I-1})`. For an integer `J >= 0`, the choice `I = J` gives part 3 of the Theorem. Indeed `delta_J(0) = 1` for `k=2` and `delta_J(0) = 0` for `k=1`, so by (0.1) the polynomials there are `A_j^{(2)}(r) = -2^{1-j} [e^j] delta_j` and `A_j^{(1)}(r) = 2 [e^j] delta_j`.

## 2. High spins

**Proposition H.** For every `C >= 1` there are `M >= 1` and `N_1` such that for `N >= N_1`, every real `0 < lambda <= CL` and every `l = kd (mod 2)` with `M sqrt(N) L <= l <= kd`, one has `c_l > 0`.

By (M) with `l_0 = M sqrt(N) L`, applied from `ceil(lambda)` to `lambda`, it suffices to treat **integers** `1 <= lambda <= CL` (replace `C` by `C+1`).

### 2.1 Reduction to coefficients of `(1-z)^j A(z)`

Let `A(z) = prod_{i=r}^{N-r} (1 - 2z cos 2psi_i + z^2)^{k/2}`. This is a polynomial of degree `kd`: for `k=1` the factors for `i` and `N-i` coincide, and a central root (`psi = pi/2`) contributes `1+z`. Since `x^2 - cos^2 psi = (cosh 2w - cos 2psi)/2` for `x = cosh w`,

    Q(cosh w)^k = 2^{-kd} z^{-kd/2} A(z),     z = e^{-2w}.                                 (2.1)

*Note added on 2026-12-27.* Here `z^{-kd/2}` stands for `e^{kdw}`. For odd `kd` it is not a function of `z` alone, and for `w = it` it has to be continued along the path.

**Lemma 2.1.** For integer `lambda >= 1`, `c_l` is a positive multiple of `[z^p] (1-z) F(1-lambda, l+1; l+lambda+1; z) A(z)`.

*Proof.* `c_l` is a positive multiple of `int_0^pi Q(cos t)^k C_l^{(lambda)}(cos t) sin^{2lambda} t dt`. By Szego, *Orthogonal Polynomials*, (4.9.22), `sin^{2lambda-1}t C_l^{(lambda)}(cos t)` is a positive multiple of `sum_{i=0}^{lambda-1} a_i sin((l+2i+1)t)`, `a_i = (1-lambda)_i (l+1)_i/(i!(l+lambda+1)_i)`. Multiply by `sin t` and use `2 sin(nt) sin t = cos((n-1)t) - cos((n+1)t)`. By (2.1) with `w = it`, and since `A` is palindromic, `int_0^pi Q(cos t)^k cos(mt) dt = pi 2^{-kd} [z^{(kd-m)/2}] A` for integers `m = kd (mod 2)`, `m >= 0`. The `i`-th term thus gives `a_i [z^p](z^i - z^{i+1})A`. QED

**Lemma 2.2.** If `I_j(p) := [z^p](1-z)^j A(z) > 0` for all `1 <= j <= lambda`, then `c_l > 0`.

*Proof.* `F(1-lambda,l+1;l+lambda+1;z)` is a positive multiple of `int_0^1 t^l (1-t)^{lambda-1} (1-tz)^{lambda-1} dt`. Expand `(1-tz)^{lambda-1} = ((1-t)+t(1-z))^{lambda-1}` binomially: `(1-z)F` is a combination of `(1-z)^j`, `1 <= j <= lambda`, with positive coefficients. QED

It remains to prove `I_j(p) > 0` for `1 <= j <= lambda <= CL`.

### 2.2 The range `0 <= p <= kN/160`

Let `F(z) = (1-z)^j A(z) = sum F_q z^q`, `F_0 = 1`, and

    S_h = - sum_{i=r}^{N-r} cos(2h psi_i).

From `log(1-2z cos 2psi+z^2) = -2 sum_h cos(2h psi) z^h/h` we get `z F'/F = sum_h (k S_h - j) z^h`, i.e. `q F_q = sum_{h=1}^q (kS_h - j) F_{q-h}`. Here `S_1 = d - 2d(d^2-1)/(3N^2) = N/3 + O(1)` and `|S_h| <= N`. For large `N`: `kS_1 - j >= kN/4` and `kS_h - j >= -2kN`.

*Claim: `F_q > 0` and `F_{q-1} <= F_q/20` for `1 <= q <= kN/160`.* For `q=1`, `F_1 >= kN/4`. Inductively `F_{q-h} <= 20^{-(h-1)}F_{q-1}`, so `q F_q >= F_{q-1} kN (1/4 - 2/19) >= F_{q-1} kN/8`, and `F_q/F_{q-1} >= kN/(8q) >= 20`. So `I_j(p) > 0` for `p <= kN/160`.

### 2.3 Saddle point set-up for `p > kN/160`

For `Re w > 0` let `g(w) = (k/2) sum_{i=r}^{N-r} log(cosh 2w - cos 2psi_i)`, real for real `w`. It is analytic, because `cosh 2w - cos 2psi = 2 sinh(w+i psi) sinh(w-i psi)` has no zero there. By (2.1), `e^{g(w)}` is a positive multiple of `z^{-kd/2}A(z)`; also `1-z = 2e^{-w} sinh w`. Cauchy's formula on `|z| = e^{-2u}`, `w = u+i theta`, gives

    I_j(p) = const int_{-pi/2}^{pi/2} e^{Psi(u+i theta)} d theta,   Psi(w) = g(w) + j log sinh w - (l+j)w,   const > 0.

So `I_j(p)` is a positive multiple of `int_0^{pi/2} Re G(theta) d theta`, `G = exp(Psi(u+i theta) - Psi(u))`. We choose `u` with `Psi'(u) = 0`, i.e.

    l = l_j(u) := g'(u) + j(coth u - 1),    g'(u) = k sum_{i=r}^{N-r} sinh u cosh u/(sinh^2 u + sin^2 psi_i).       (2.2)

**Notation.** `s = sinh u`, `h_u = cosh u`, `Th = log coth(u/2) = artanh(1/h_u)`, `n = N s^2`, `sigma = n Th`, `tau = sin(theta)/s`. Let `P >= 1` be a constant to be chosen (depending on `C,k,r`), and let `u_H` solve `N s^2 Th = P L`. This is unique since `d(s^2 Th)/du = s(2 h_u Th - 1) > 0` (`h_u Th = artanh(y)/y >= 1` at `y = 1/h_u`). As `N -> infinity`: `u_H -> 0`, `s^2 = N^{-1+o(1)}`, so `Th = (1/2+o(1))L` and `n -> 2P` at `u_H`. Hence for large `N`

    u_H <= u <= 3   implies   n >= P  and  sigma >= P L.                              (2.3)

**Coverage.** At `u = 3`: `g'(3) >= kd tanh 3 >= kd(1-2e^{-6})`, so `l_j(3) >= kd - 2kd e^{-6}`, i.e. every `l` with `p >= kd e^{-6}` satisfies `l <= l_j(3)`; and `kd e^{-6} < kN/160`. At `u = u_H`: since `sin^2 psi_i = 4(i/N)(1-i/N) >= 2i/N` for `i <= N/2`,

    sum_i 1/(s^2+sin^2 psi_i) <= 2 int_0^{N/2} dt/(s^2+2t/N) = N log(1+s^{-2}),

so `l_j(u_H) <= k h_u s N log(1+s^{-2}) + CL h_u/s <= M sqrt(N) L` for a constant `M = M(P,C,k,r)`. As `l_j` is continuous, every `l >= M sqrt(N)L` with `p >= kN/160` equals `l_j(u)` for some `u in [u_H,3]`, for each `j`. So Proposition H follows from

**Proposition 2.3.** `P` can be chosen so that for large `N`, all `u in [u_H,3]` and `1 <= j <= CL`: `int_0^{pi/2} Re G d theta > 0`.

### 2.4 Exact formula for the modulus

Since `|cosh 2w - cos 2psi|^2 = (cosh 2u - cos 2(theta+psi))(cosh 2u - cos 2(theta-psi))` and

    (1/2) log(cosh 2u - cos 2phi) = const(u) - sum_{h>=1} e^{-2hu} cos(2h phi)/h,           (2.4)

we get

    Dl(theta) := Re g(u+i theta) - g(u) = -k sum_{h>=1} (e^{-2hu}/h) S_h (1 - cos 2h theta).

*Evaluation of `S_h`.* Let `f(t) = T_{2h}(1-2t/N)`, so `f(i) = cos 2h psi_i`. The trapezoidal sum over `0 <= i <= N` equals `int_0^N f + e_h`, `int_0^N f = -N/(4h^2-1)`, and `|e_h| <= (1/8) int_0^N |f''| = (1/(4N)) int_{-1}^1 |T_{2h}''(x)| dx`. With `x = cos phi`, `m = 2h`: `|T_m''| <= m^4/3` handles the two end intervals `sin phi <= 1/m`, of `x`-length `O(1/m^2)`; elsewhere `|T_m''| sin phi <= m^2/sin phi + m/sin^2 phi`, whose `phi`-integral is `O(m^2(1+log m))`. So `|e_h| <= C h^2(1+log h)/N`. Removing the end terms and the terms `i<r`, `i>N-r`,

    S_h = N/(4h^2-1) + 1 + 2 sum_{1<=i<r} cos(2h psi_i) - e_h .

Therefore, using (2.4) twice,

    Dl(theta) = -k M(theta) - (k/2) log(1+tau^2) - k B(theta) + k E(theta),             (2.5)

    M(theta) = N sum_h e^{-2hu}(1-cos 2h theta)/(h(4h^2-1)),
    B(theta) = (1/2) sum_{1<=i<r} log [ (s^2+sin^2(psi_i+theta))(s^2+sin^2(psi_i-theta)) / (s^2+sin^2 psi_i)^2 ],
    E(theta) = sum_h (e^{-2hu}/h) e_h (1-cos 2h theta).

**Bounds for `0 < u <= 3`, `0 <= theta <= pi/2`.**

* (B) `sin^2 psi_i <= 4r/N` for `i<r`, so `B >= -(r-1) log(1+4r/n) >= -1` if `n >= 4r^2`. If `tau <= 1`, `sin^2(psi±theta) <= 2 sin^2 psi + 2 sin^2 theta` gives `B <= (r-1) log 4`.
* (E) `|E| <= C_2 (Th/n) min(1,tau^2)`. Use `1-cos 2h theta <= min(2, 2h^2 theta^2)`, `sum_h h^a(1+log h)e^{-2hu} <= C Th u^{-a-1}` for `a = 1,3` (as `log(1/u) <= Th` for `u <= 1` and `Th` is bounded below on `(0,3]`), `theta <= (pi/2) s tau`, and that `u/s` is bounded above and below.
* (M') Differentiate `M` and sum with `sum_h X^{2h}/(4h^2-1) = (1/2)[1-(1/X-X) artanh X]`, `X = e^{-(u-i theta)}`. As `coth((u-i theta)/2) = (h_u+cos theta)/(s-i sin theta)`,

      M'(theta) = N [ h_u sin(theta) artanh(cos(theta)/h_u) - s cos(theta) arctan(tau) ].          (2.6)

  Since `artanh y >= y` and `arctan tau <= tau`, with strict inequality for positive arguments, `M' > 0` on `(0,pi/2)`: `M` is increasing.
* (M1) `M' <= N h_u Th sin theta`, so `M <= N h_u Th (1-cos theta) <= C_3 sigma tau^2`.
* (M2) *There is an absolute `u_1' > 0` such that for `u <= u_1'`: `M >= sigma tau^2/8` if `tau <= s^{-1/2}`, and `M >= sigma/(8s)` if `tau >= s^{-1/2}`.* For `tau <= s^{-1/2}`: `h_u - cos theta <= s^2/2 + sin^2 theta = s^2(1/2+tau^2) <= 2s` (as `s <= 1`) and `h_u+cos theta >= 1`, so `artanh(cos theta/h_u) = (1/2)log((h_u+cos theta)/(h_u-cos theta)) >= (1/2)log(1/(2s)) >= Th/3` for small `u`, because `Th = log((1+h_u)/s)`. Hence `dM/d tau = M' s/cos theta >= n(tau Th/3 - tau) >= n tau Th/4` when `Th >= 12`. Integrate; for larger `tau` use monotonicity.
* (M3) *For each `u_1 in (0,3)` there is `c_4 > 0` with `M >= c_4 N sin^2 theta` for `u in [u_1,3]`.* `M/(N sin^2 theta)` does not depend on `N`, extends continuously to `theta=0` with value `(h_u Th-1)/2 > 0`, and is positive on the compact set `[u_1,3] x [0,pi/2]`.

### 2.5 Proof of Proposition 2.3

`|sinh w/sinh u|^2 = 1+tau^2`, so `|G| = e^{Dl(theta)}(1+tau^2)^{j/2}` with `j <= CL <= (C/P) sigma`.

**Choice of constants.** Take `P >= 4r^2` with `C_2/P^2 <= 1/32` and `C/(2P) <= k/32`. Then take `u_1 <= u_1'` so small that for `u <= u_1`: `kP/(32 s) >= 2C Th + 11` and `(1/2)log(1+s^{-2}) <= 2 Th`, `s <= 1`.

**Upper bounds.** By (2.5), dropping `-(k/2)log(1+tau^2)`:

* `u_H <= u <= u_1`, `tau <= s^{-1/2}`: `log|G| <= -k sigma tau^2/8 + k + k C_2 Th tau^2/n + (CL/2)tau^2 <= k - k sigma tau^2/16`, since `Th/n = sigma/n^2 <= sigma/P^2`.
* `u_H <= u <= u_1`, `tau >= s^{-1/2}` (and `tau <= 1/s`): `log|G| <= -k sigma/(8s) + k + kC_2 sigma/P^2 + (CL/2)log(1+s^{-2}) <= k - k sigma/(32 s) + 2CL Th <= k - 11L`.
* `u_1 <= u <= 3`: here `n >= cN`, and `log|G| <= -kc_4 N sin^2 theta + k + C(1+L)tau^2 <= k - c N sin^2 theta` for large `N`; note `N sin^2 theta = sigma tau^2/Th`.

So, with some `c_6 > 0`, at each `theta` either `|G| <= e^k e^{-c_6 sigma tau^2}` or `|G| <= e^k N^{-11}`.

**Phase for `tau <= tau_1 := sigma^{-2/5}`** (`<= 1/2`, as `sigma >= PL`). `phi(theta) = Im(Psi(u+i theta)-Psi(u))` satisfies `phi(0)=phi'(0)=phi''(0)=0` (`Psi` is real on the real axis and `Psi'(u)=0`), so `|phi| <= (theta^3/6) max|Psi'''|`. Now

    Psi'''(w) = k sum_i sum_{±} (cosh/sinh^3)(w ± i psi_i) + 2j cosh w/sinh^3 w,   |sinh(w ± i psi)|^2 = s^2+sin^2(theta ± psi).

As `|sin psi| <= |sin(theta±psi)|+|sin theta|` and `sin theta <= s/2`, `s^2+sin^2 psi <= 2(s^2+sin^2(theta±psi))`. Also `sum_i (s^2+sin^2 psi_i)^{-3/2} <= 2 int_0^infinity (s^2+2t/N)^{-3/2} dt = 2N/s`. So `|Psi'''| <= C_7(N/s + L/s^3)` and, with `theta <= (pi/2)s tau`,

    |phi| <= C (n + L) tau^3 <= C_8 sigma tau^3 <= C_8 sigma^{-1/5} <= 1     for large N.

Hence `Re G >= |G|/2 >= 0` for `tau <= tau_1`.

**Lower bound for `tau <= sigma^{-1/2}`.** By (2.5), (M1), (B), (E): `log|G| >= -kC_3 - k/2 - k(r-1)log 4 - kC_2/P^2`. Since `d theta >= s d tau`, the part `tau <= tau_1` contributes at least `c s sigma^{-1/2} = c (N Th)^{-1/2}`.

**Conclusion.** For `tau >= tau_1`, as `theta >= sin theta = s tau >= (2/pi) theta`,

    int |G| d theta <= e^k int_{s tau_1}^infinity e^{-c sigma theta^2/s^2} d theta + 2 e^k N^{-11} <= C s sigma^{-1/2} e^{-c sigma^{1/5}} + C N^{-11},

which for large `N` is smaller than the lower bound `c(N Th)^{-1/2} >= N^{-1}` just found. QED (Propositions 2.3 and H)

## 3. Low spins: an asymptotic formula

Put `b* = 4r Lam - 1` for `k=2` and `b* = r Lam` for `k=1`; by (0.1) and `delta_I(0) = 1` resp. `0`, `b_I = b* + O(1/L)` for every `I`. Fix `C = 4r+2` and let `M` be the constant of Proposition H for this `C`; enlarge it so that `M >= 4 sqrt r + 1`. Assume from now on

    |b - b*| <= 1,    0 <= l <= M sqrt(N) L,   l = kd (mod 2).                        (3.1)

So `b` lies between two positive constant multiples of `L`, and `lambda <= CL` for large `N`. Put `nu = l+lambda <= 2M sqrt(N) L`, `Y = nu^2/N <= 4M^2L^2`.

Let `mu` be the probability measure on `[-1,1]` proportional to `(1-x^2)^{lambda-1/2}dx`, and `Cb_l = C_l^{(lambda)}/C_l^{(lambda)}(1)`, so `|Cb_l| <= 1`. Use the variable `a = N(1-x)/2 in [0,N]`. Then

    d mu = Kc (1-a/N)^{lambda-1/2} a^{b-1} da,    Kc = Gamma(lambda+1) 4^lambda pi^{-1/2} Gamma(b)^{-1} N^{-b}.          (3.2)

Since `Q(x)/Q(1) = prod_{i=r}^{N-r}(1-a/i)`, and `Q^k Cb_l` is even, `c_l` is a positive multiple of

    J_l := int_{0<=a<=N/2} R(a) Cb_l d mu,    R(a) = [Gamma(N'-a)/(Gamma(N')Gamma(r-a))]^k.          (3.3)

### 3.1 The Gaussian integral

**Lemma 3.1.** For complex `zeta` with `|zeta-kL| <= kL/2` let `Phi(zeta) = int_{-1}^1 e^{-zeta a} Cb_l d mu`. Uniformly under (3.1),

    Phi(zeta) = Kc Gamma(b) zeta^{-b} e^{-Y/zeta} (1+O(N^{-1/3})).

*Proof.* With `z = zeta N/2`, the expansion `e^{zx} = Gamma(lambda)(z/2)^{-lambda} sum_l (l+lambda) I_{l+lambda}(z) C_l^{(lambda)}(x)` gives `Phi = Gamma(lambda+1)(2/z)^lambda e^{-z}I_nu(z)`. By (3.2) it suffices to show

    e^{-z}I_nu(z) = (2 pi z)^{-1/2} e^{-nu^2/(2z)} (1+O(N^{-1/3})).                               (3.4)

Here `|arg z| <= pi/6`, `|z| >= kNL/4`. Schlafli's integral is

    e^{-z}I_nu(z) = (1/2pi) int_{-pi}^{pi} e^{-z(1-cos phi)+i nu phi} d phi - (sin nu pi/pi) int_0^infinity e^{-z(1+cosh t)-nu t} dt .

The last term is `O(e^{-2 Re z})`. In the first, replace the path by the segments from `-pi` to `-pi+i beta` to `pi+i beta` to `pi`, `beta = nu/z`, `|beta| <= C N^{-1/2}`. On the two short segments `Re z(1-cos phi) >= (3/2)Re z` and `|e^{i nu phi}| <= e^{O(L)}`. Since `|e^{-nu^2/(2z)}| >= N^{-C}` and `Re z >= cNL`, all these terms are negligible. On `phi = t+i beta` the exponent is, using `z beta = nu`,

    -nu^2/(2z) - z(1-cos t) + rho(t),
    rho(t) = [z(cosh beta-1) - nu^2/(2z)] - (1-cos t) z(cosh beta-1) - i(z sinh beta - nu) sin t + i nu (t-sin t).

The four terms are `O(L/N)`, `O(L t^2)`, `O(L N^{-1/2}|t|)`, `O(N^{1/2}L|t|^3)`, and the last is purely imaginary. For `|t| <= N^{-2/5}`, `rho = O(N^{-1/3})`. For `N^{-2/5} <= |t| <= pi`, `Re z(1-cos t) >= cNLt^2` dominates `Re rho`, and this part is `O(e^{-cN^{1/5}})`. The Gaussian integral over `|t| <= N^{-2/5}` gives (3.4). QED

### 3.2 Cumulants

Let

    g(a) = e^{k gamma (a-r)} Gamma(r-a)^{-k},

an entire function, real on the real axis. (From here on `g`, `M_n`, `S_I` have the meaning given in Sections 3 and 4; the function `g(w)`, the integral `M(theta)` and the sums `S_h` of Section 2 are not used again.) Since `log Gamma(1-y) = gamma y + sum_{s>=2} z_s y^s/s` for `|y|<1` and `Gamma(-y) = -Gamma(1-y)/y`,

    g(r+y) = (-y)^k E(y)^k,    E(y) = exp( - sum_{s>=2} z_s y^s/s ),   |y| < 1.                       (3.5)

For `zeta` real with `|zeta-kL| <= 2`, let

    kap_i = (i-1)! b/zeta^i - i! Y/zeta^{i+1}  (i>=1),     ab := kap_1 = b/zeta - Y/zeta^2 .

(`(-1)^i kap_i` is the `i`-th derivative of `-b log zeta - Y/zeta`.) Then `ab in [-R_0,R_0]` for a constant `R_0`, `kap_i = O(L^{1-i})` for each `i`, and eliminating `Y`,

    kap_2 = (2 zeta ab - b)/zeta^2,    kap_3 = (6 zeta ab - 4 b)/zeta^3.                              (3.6)

Let `W(h) = exp( sum_{i>=2} kap_i (-h)^i/i! )` and `m_j = (-1)^j j! [h^j] W(h)`; these are the central moments belonging to the cumulants `kap_i`: `m_0=1`, `m_1=0`, `m_2=kap_2`, `m_3=kap_3`, `m_4=kap_4+3kap_2^2`, `m_5=kap_5+10kap_2 kap_3`, and in general `m_j` is a sum of products `const*kap_{i_1}...kap_{i_n}` with all `i_s >= 2` and `sum i_s = j`.

Let `C_1 >= 1` be a constant, `deg_T = ceil(C_1 L)`, and `pt(a)` the Taylor polynomial of `g` at 0 of degree `deg_T`.

**Lemma 3.2.** `int_{-1}^1 pt(a)e^{-zeta a}Cb_l d mu = Phi(zeta) H(zeta)`, where for every fixed integer `J >= 1`, uniformly under (3.1) and for real `|zeta-kL| <= 2`,

    H = sum_{j=0}^{J} g^{(j)}(ab) m_j/j!  +  O(L^{-(J+1)/2}).                                         (3.7)

In particular (`J=5`)

    H = g(ab) + (1/2)kap_2 g''(ab) + (1/6)kap_3 g'''(ab) + O(kap_2^2 + L^{-3}).                       (3.8)

*Proof.* Fix `zeta`, and with it the number `ab = ab(zeta)`; this centre stays the same while `h` varies. Write `pt(a) = sum_{j<=deg_T} p_j (a-ab)^j`. For complex `h` with `|h| <= kL/4` the definition of `Phi` gives

    e^{ab h} Phi(zeta+h) = int_{-1}^1 e^{-h(a-ab)} e^{-zeta a} Cb_l d mu.

Here `a` ranges over the bounded interval `[0,N]`, so the exponential series in `h` may be integrated term by term. Comparing the coefficients of `h^j`,

    int_{-1}^1 (a-ab)^j e^{-zeta a} Cb_l d mu = (-1)^j j! [h^j] e^{ab h} Phi(zeta+h)     (j >= 0).

(In terms of derivatives, the right side is `(-d/dw - ab(zeta))^j Phi(w)` at `w = zeta`: the derivative acts on `Phi` only and not on the centre `ab(zeta)`.) Multiply by `p_j`, sum over `j <= deg_T` and divide by `Phi(zeta)`, which is not zero by Lemma 3.1:

    H = sum_{j<=deg_T} p_j mt_j,    mt_j = (-1)^j j! [h^j] Wt(h),   Wt(h) = e^{ab h}Phi(zeta+h)/Phi(zeta).

By Lemma 3.1, for `|h| <= kL/4`, `Wt = W(1+O(N^{-1/3}))` and `|log W| <= C|h|^2/L` (the second derivative of `b log + Y/zeta` is `O(1/L)` there).

*Bound for `mt_j`.* Cauchy's estimate on `|h| = eta sqrt(jL)`, with `eta` a small constant, for `j <= L`, and on `|h| = eta L` for `L <= j <= deg_T`, together with `j! <= j^j`, gives

    |mt_j| <= K^j (j/L)^{j/2},    1 <= j <= deg_T,   K = K(C_1).

*Small `j`.* Cauchy's estimate on `|h|=1` gives `mt_j = m_j + O(N^{-1/3})` for each `j <= J`.

*Coefficients.* `g` is entire, so its Taylor coefficients at 0 are `<= C_rho rho^{-m}` in modulus for every `rho`. Hence `|pt|` is bounded on each fixed disc uniformly in `N`, so `|p_j| <= C(rho')rho'^{-j}` for every fixed `rho'`; and `j! p_j = g^{(j)}(ab)+O(N^{-1})` for `j <= J`. Choose `rho' = 4K C_1^{1/2}`. Since `J` is an integer, the terms of `H` that (3.7) leaves out are exactly those with `j >= J+1`. For `J+1 <= j <= deg_T <= 2C_1L`,

    (j/L)^{j/2} <= L^{-(J+1)/2} j^{(J+1)/2} (2C_1)^{(j-J-1)/2},

so `sum_{j>J}|p_j mt_j| = O(L^{-(J+1)/2})`. This is (3.7). For `J=5`: `m_4 = kap_4+3kap_2^2` and `m_5 = kap_5+10kap_2kap_3` are `O(kap_2^2+L^{-3})`. QED

### 3.3 Reduction of `J_l`

Let `V` be the product of `k` independent Gamma(`N'`) variables; `E[V^{-a}] = [Gamma(N'-a)/Gamma(N')]^k` for `a < N'`. So `R(a) = E[V^{-a}] Gamma(r-a)^{-k}` for `0 <= a <= N/2`. Put

    zeta = log V + k gamma ;      then   V^{-a} Gamma(r-a)^{-k} = e^{k gamma r} e^{-zeta a} g(a).

Let `Om` be the event `|log V - kL| <= N^{-1/4}`, that is `|zeta - k Lam| <= N^{-1/4}`. By Chernoff's bound `P(not Om) <= C e^{-c N^{1/2}}`.

**Lemma 3.3.** `C_1` can be chosen so that uniformly under (3.1)

    e^{-k gamma r} J_l = E[ 1_Om Phi(zeta) ( H(zeta) + O(N^{-1}) ) ].

*Proof.* By Lemma 3.1 and Stirling, `Phi(zeta) >= Kc N^{-C_3}` on `Om`, because `(b/(e zeta))^{b}` and `e^{-Y/zeta}` are at least `N^{-C}`. Choose `C_1 = 4M^2+3`, and then a constant `A >= r+2`, large in terms of `C, C_1, C_3`. We show that every error is at most `N^{-1}Phi(zeta)` or `Kc N^{-C_3-2}`, up to constant factors.

(i) *`[A, N/2]`.* By reflection `|R(a)| <= Be(a)^k`, `Be(a) = Gamma(N'-a)Gamma(a-r+1)/Gamma(N')`. Up to a constant factor `Be` is the Beta function `B(N'-a, a-r+1)`; it is log-convex and symmetric about `N/2`, hence decreasing on `[A,N/2]`. For `A <= a <= sqrt N`, `Gamma(N')/Gamma(N'-a) >= (N/2)^a` (as the digamma function satisfies `psi(y) >= log(y-1)`) and `Gamma(a-r+1) <= a^a`, so `Be(a) <= (2a/N)^a <= N^{-a/3}`. With weight `a^{b-1}`, `b <= CL+1`, the integral over `[A,sqrt N]` is `<= Kc int_A^infinity exp(L[(C+1) log a - a/3]) da <= Kc N^{-A/7}` for `A` large. On `[sqrt N,N/2]`, `Be(a) <= N^{-sqrt N/3}` while the weight is at most `N^{CL+1}`.

(ii) *`[0,A]` off `Om`.* At most `Kc C N^{C} E[(1+V^{-A})1_{not Om}] <= Kc N^{C'} P(not Om)^{1/2}` by Cauchy-Schwarz.

(iii) *`[0,A]` on `Om`.*

    int_0^A e^{-zeta a} g Cb_l d mu = Phi(zeta)H - int_A^N e^{-zeta a} pt Cb_l d mu + int_0^A e^{-zeta a}(g-pt) Cb_l d mu.

With `rho = eA`, `|g-pt| <= C_rho sum_{m>deg_T}e^{-m} <= C N^{-C_1}` on `[0,A]`, so the last integral is `<= C N^{-C_1} Kc Gamma(b) zeta^{-b} <= 2C N^{-C_1} e^{Y/zeta} Phi(zeta) <= C N^{-1}Phi(zeta)`, because `Y/zeta <= 4M^2 L^2/L`. On `[A,N]`, `|pt(a)| <= C(deg_T+1)(1+(a/eA)^{deg_T})`, and `deg_T log^+(a/eA) <= 2C_1 L a/(eA) <= aL/8`, `(C+1)L log a <= aL/8` for `A` large; as `zeta >= L`, this integral is `<= Kc C L int_A^infinity e^{-aL/2}da <= Kc N^{-A/3}`. QED

Since `Phi(zeta) > 0` for real `zeta` near `kL`, Lemma 3.3 gives:

**Corollary 3.4.** For large `N`, under (3.1): if `H(zeta) >= N^{-1/2}` for all real `|zeta-k Lam| <= N^{-1/4}`, then `c_l > 0`; if `H(zeta) <= -N^{-1/2}` for all such `zeta`, then `c_l < 0`. Consequently, if `c_l = 0`, then `|H(zeta)| < N^{-1/2}` for some such `zeta` (`H` is continuous in `zeta`).

## 4. Sign analysis

Below `zeta` is real with `|zeta-k Lam| <= N^{-1/4}`, and `e = 1/zeta`. The zeros of `g` are the integers `a >= r`; they are simple for `k=1` and double for `k=2`.

### 4.1 Closed strings, `k = 2`: the expansion near `a = r`

Here `g >= 0` on the real axis. Use the variables

    Del = 2r zeta - b,      t = zeta(ab-r),      so    b = 2r zeta - Del,   Y = zeta(r zeta - Del - t),

and assume `|Del| <= C`. Then

    kap_1 - r = t e,     kap_i = e^{i-1} [ (i-1)! (2r - Del e) - i! (r - (Del+t) e) ]  (i >= 2).          (4.1)

In particular `kap_2 = (2t+Del) e^2`, `kap_3 = -2r e^2 + O((1+|t|)e^3)`, `kap_4 = -12 r e^3 + O((1+|t|)e^4)`.

**Coarse form.** Let `|t| <= rho0 zeta` with a small constant `rho0`. By (3.5), with `y = ab-r = te`: `g = y^2+O(y^4)`, `g'' = 2+O(y^2)`, `g''' = O(y)`. Insert this in (3.8) and multiply by `zeta^2`: `zeta^2 g = t^2 + O(t^4e^2)`, `zeta^2 kap_2 g''/2 = 2t+Del+O((1+|t|)t^2e^2)`, `zeta^2 kap_3 g''' = O((1+|t|)^2 e)`, and `zeta^2(kap_2^2+L^{-3}) = O((1+|t|)^2 e^2 + e)`. As `|t|e <= rho0 <= 1`,

    zeta^2 H = (t+1)^2 + Del - 1 + O((1+|t|)^3 e),                                                     (4.2)

with a constant that does not depend on `rho0`.

**Fine form.** Let `|t| <= 4`. By (4.1), `kap_2 = O(e^2)` and `kap_i = O(e^{i-1})` for `i >= 3`, so `m_j = O(e^{2j/3})`. Write `g(r+y) = sum_n g_n y^n` and let

    M_n = sum_{j<=n} binom(n,j) (ab-r)^{n-j} m_j

be the moments about `r`, which are polynomials in `t, Del, e, r` with `M_n = O(e^{2n/3})`. Take `J = 2I+5` in (3.7), so that the error there is `O(e^{I+3})`, and expand each `g^{(j)}(ab)` at `r`. The terms with `n <= J` give `sum_{n<=J} g_n M_n`; those with `n > J` contain `(te)^{n-j}m_j`, `j <= J`, and sum to `O(e^{2(J+1)/3}) = O(e^{I+3})`. So

    H = sum_{n=2}^{J} g_n M_n + O(e^{I+3}).

Each `M_n` is a polynomial in `e`, and the powers `e^0, e^1` do not occur for `n >= 2`. Dropping powers above `e^{I+2}`,

    zeta^2 H = S_I(t,Del,e) + O(e^{I+1}),     |t| <= 4, |Del| <= C,                                    (4.3)

where `S_I` is a polynomial in `t, Del, e, r, z_2, z_3, ...` with rational coefficients, of degree `<= I` in `e`, and `S_{I+1}-S_I = const(t,Del)*e^{I+1}`. By (4.2), `S_0 = (t+1)^2+Del-1`.

**Definition of `delta_I`.** Near `(t,Del,e) = (-1,1,0)` the equation `d/dt S_I = 0` has a unique solution `t = t*(Del,e)`, analytic, because the second `t`-derivative is `2+O(e)`. Put `mu_I(Del,e) = S_I(t*(Del,e),Del,e)`. For small `e`, `S_I` is strictly convex in `t` on `[-4,4]`, so `mu_I` is its minimum there. As `mu_I(Del,0) = Del-1` and `d mu_I/d Del = 1+O(e)`, the equation `mu_I = 0` has a unique solution near `Del=1`, analytic in `e`. Let `delta_I(e)` be its Taylor polynomial of degree `I`. The coefficients are found order by order in `e`. Write `t*(Del,e) = -1 + sum_{i>=1} t_i(Del) e^i`. The coefficient of `e^i` in `d/dt S_I = 0` is `2t_i` plus a polynomial in `Del, t_1, ..., t_{i-1}, r, z_2, z_3, ...` over `Q`, so each `t_i` is a polynomial in `Del, r, z_2, z_3, ...` over `Q`. In general it does depend on `Del`: for `I >= 2`, `t_1 = -4r z_2` and `t_2 = 8(Del-1) z_2 - 20 r z_3`. Hence `mu_I(Del,e) = Del - 1 + sum_{i>=1} n_i(Del) e^i`, where the `n_i` are polynomials in `Del, r, z_2, z_3, ...` over `Q`. Insert `Del = 1 + sum_{i>=1} d_i e^i` in `mu_I = 0`. The coefficient of `e^i` is `d_i` plus a polynomial in `d_1, ..., d_{i-1}, r, z_2, z_3, ...` over `Q`. So the `d_i`, and with them the coefficients of `delta_I`, are polynomials in `r, z_2, z_3, ...` over `Q`, without `Del`; the same holds for the coefficients of `t*(Del,e)` taken at this solution `Del = Del(e)` of `mu_I = 0`. For `i <= I` the coefficients of `e^i` in all these series depend only on `S_i`. So `delta_{I+1}-delta_I = const*e^{I+1}`, `delta_I(0)=1`, and `mu_I(delta_I(e),e) = O(e^{I+1})`.

### 4.2 Closed strings: proof of the Main claim

Let `b = b_I - eps C*/L^{I+1}`, `eps = ±1`, `C* <= L^{I+1}`. As `|zeta-2Lam| <= N^{-1/4}`,

    Del = 2r zeta - b = delta_I(e) + eps C*/L^{I+1} + O(N^{-1/4}),       so Del = 1 + O(1/L) + eps C*/L^{I+1}.       (4.4)

**(+), `eps = 1`.** By Proposition H, all allowed `c_l` with `l >= M sqrt(N)L` are positive. For smaller `l` we check the hypothesis of Corollary 3.4. We have `ab <= b/zeta <= 2r+1/2` for large `N`.

* *(a)* `|t| <= 4`: by (4.3) and (4.4), `zeta^2 H >= mu_I(Del,e) - C e^{I+1} >= (C*/2 - C_9)/L^{I+1}`, where `C_9` does not depend on `C*`. Take `C* >= 2C_9+4`, which (-) below needs as well; then `zeta^2 H >= L^{-I-1}`.
* *(b)* `4 <= |t| <= rho0 zeta`: the error in (4.2) is at most `C(rho0+e)(1+|t|)^2 <= (1+|t|)^2/16` for `rho0` small, so `zeta^2H >= (|t|-1)^2 - (1+|t|)^2/16 - O(1/L) >= 1`.
* *(c)* `|ab - j| <= rho0` for an integer `j > r`: `kap_2 = (2 zeta(ab-j) + 2 zeta(j-r) + Del)/zeta^2 >= 1/zeta`; also `g(ab) >= 0`, `g''(ab) >= c > 0` for `rho0` small, `kap_3 = O(L^{-2})`. By (3.8) `H >= c/L - C/L^2`.
* *(d)* Otherwise `ab` lies in the compact set `[-R_0,2r+1/2]` at distance at least `rho0` from all zeros of `g`, so `g(ab) >= c` and `H >= c - C/L`.

(`rho0` is chosen first, then `C*`.) In all cases `H >= N^{-1/2}`, so all allowed `c_l > 0`.

**(-), `eps = -1`.** Let `zeta_0 = 2Lam`, `e_0 = 1/zeta_0`, `Del_0 = 2r zeta_0 - b`, `t_0 = t*(Del_0,e_0)` and `Y_0 = zeta_0(r zeta_0 - Del_0 - t_0) = 4rL^2+O(L)`. Let `l` be the even integer nearest to `(N Y_0)^{1/2} - lambda`; then `0 <= l <= M sqrt(N)L` and `Y = Y_0 + O(L N^{-1/2})`. For all `|zeta-zeta_0| <= N^{-1/4}`, `t = b - Y/zeta - r zeta = t_0 + O(N^{-1/5})`, and by (4.3), (4.4)

    zeta^2 H <= mu_I(Del_0,e_0) + C e^{I+1} + O(N^{-1/5}) <= (-C*/2+C_9+1)/L^{I+1} <= -L^{-I-1}

if `C* >= 2C_9+4`. By Corollary 3.4, `c_l < 0`.

### 4.3 Open strings, `k = 1`

Here `g > 0` on `(-infinity,r)`. Use the variables

    Del = b - r zeta,     X = Y/zeta >= 0,     so    kap_1 - r = (Del-X)e,    kap_i = e^{i-1}[ (i-1)!(r+Del e) - i! X e ] (i>=2),     (4.5)

and assume `|Del| <= 1`.

**Coarse form.** Let `X <= 2 rho0 zeta`, `y = ab-r = (Del-X)e`. By (3.5) `g = -y+O(y^3)`, `g'' = O(y)`, `g''' = O(1)`, and `kap_2 = O(e)`, `kap_3 = O(e^2)`. By (3.8)

    zeta H = X - Del + O((1+X)^2 e),                                                                   (4.6)

with a constant that does not depend on `rho0`.

**Fine form.** Let `0 <= X <= 1`. Now `kap_i = O(e^{i-1})` for `i >= 2`, so `m_j` and `M_n` are `O(e^{j/2})`, `O(e^{n/2})`. With `J = 2I+3` in (3.7), the argument for (4.3) gives

    zeta H = S_I(X,Del,e) + O(e^{I+1}),    0 <= X <= 1, |Del| <= 1,                                    (4.7)

with a polynomial `S_I` of degree `<= I` in `e`, `S_{I+1}-S_I = const(X,Del)*e^{I+1}`, `S_0 = X-Del`. For small `e`, `d S_I/dX = 1+O(e) > 0`, so the minimum over `0<=X<=1` is at `X=0`; and `d/dDel S_I(0,Del,e) = -1+O(e)`. Let `delta_I(e)` be the Taylor polynomial of degree `I` of the unique small solution `Del` of `S_I(0,Del,e)=0`. As before, its coefficients are polynomials in `r, z_2, z_3, ...` over `Q`, `delta_{I+1}-delta_I = const*e^{I+1}`, and `delta_I(0)=0`.

Let `b = b_I - eps C*/L^{I+1}`, `C* <= L^{I+1}/2`. Then `Del = b - r zeta = delta_I(e) - eps C*/L^{I+1} + O(N^{-1/4})`.

**(+), `eps = 1`.** Spins `l >= M sqrt(N) L` are covered by Proposition H. For the others:

* *(a)* `0 <= X <= 1`: `zeta H >= S_I(0,Del,e) - Ce^{I+1} >= (C*/2-C_9)/L^{I+1} >= L^{-I-1}` with `C* >= 2C_9+4`, which (-) below needs as well.
* *(b)* `1 <= X <= 2 rho0 zeta`: `|Del| <= 1/8` for large `N`; the error in (4.6) is at most `8C rho0 X + 4CeX <= X/4` for `rho0` small, so `zeta H >= 1/2`.
* *(c)* `X >= 2 rho0 zeta`: `ab <= r - rho0`, and `g >= c > 0` on `[-R_0,r-rho0]`, so `H >= c - C/L`.

By Corollary 3.4 all allowed `c_l > 0`.

**(-), `eps = -1`.** Take `l in {0,1}`, `l = d (mod 2)`. Then `Y = O(L^2/N)`, so `X = O(L/N)` and (4.7) gives `zeta H <= (-C*/2+C_9)/L^{I+1} + O(L/N) <= -L^{-I-1}` if `C* >= 2C_9+4`. So `c_l < 0`.

This proves the Main claim.

### 4.4 The coefficients through `e^2`

Write `E[y^n] := M_n` for the moments about `r`, `k_1 = kap_1-r`, `k_i = kap_i`. Recall

    M_2 = k_2+k_1^2,   M_3 = k_3+3k_1k_2+k_1^3,   M_4 = k_4+4k_3k_1+3k_2^2+6k_2k_1^2+k_1^4,
    M_5 = k_5+5k_4k_1+10k_3k_2+10k_3k_1^2+15k_2^2k_1+10k_2k_1^3+k_1^5,
    M_6 = k_6+6k_5k_1+15k_4k_2+10k_3^2+15k_4k_1^2+60k_3k_2k_1+15k_2^3+20k_3k_1^3+45k_2^2k_1^2+15k_2k_1^4+k_1^6.

By (3.5), with `z_2^2 = (5/2) z_4` used only at the end,

    E(y)^2 = 1 - z_2 y^2 - (2/3)z_3 y^3 + ((z_2^2-z_4)/2) y^4 + O(y^5),
    E(y)   = 1 - (z_2/2) y^2 - (z_3/3) y^3 + (z_2^2/8 - z_4/4) y^4 + (z_2z_3/6 - z_5/5) y^5 + O(y^6).

**`k=2`.** Here `M_n = O(e^{2n/3})`, so `M_n = O(e^5)` for `n >= 7`, and `H = M_2 - z_2M_4 - (2/3)z_3M_5 + ((z_2^2-z_4)/2)M_6 + O(e^5)`. `M_2 = (t^2+2t+Del)e^2` exactly. From (4.1), `M_4 = (-12r-8rt)e^3+O(e^4)`. Hence

    S_1 = (t+1)^2 + Del - 1 + (8t+12) r z_2 e.

To obtain the minimum through `e^2` we need the `e^2` term `q_2` of `S_2` only at `t=-1, Del=1`; the shift of the minimiser contributes `-(8rz_2)^2/4 = -16r^2z_2^2`. At `t=-1, Del=1`, (4.1) reads `k_1=-e`, `k_i = (i-1)! e^{i-1}((2-i)r - e)` for `i >= 2`: `k_2=-e^2`, `k_3=-2re^2-2e^3`, `k_4=-12re^3-6e^4`, `k_5=-72re^4+O(e^5)`. So

    M_4 = -12re^3-6e^4 + 8re^3+8e^4 + 3e^4 - 6e^4 + e^4 = -4re^3 + 0*e^4 + O(e^5),
    M_5 = (-72r + 60r + 20r - 20r) e^4 + O(e^5) = -12 r e^4 + O(e^5),
    M_6 = 10k_3^2 + O(e^5) = 40r^2e^4 + O(e^5),

and `q_2 = 8r z_3 + 20r^2(z_2^2-z_4)`. (The `e^1` term does not depend on `Del`, so no other second-order term arises.) Therefore

    mu_2(Del,e) = Del - 1 + 4r z_2 e + ( 8r z_3 + 4r^2 z_2^2 - 20r^2 z_4 ) e^2 + O(e^3 + |Del-1|e^2),

and `4z_2^2-20z_4 = -10z_4`. Setting this to zero gives the first line of (0.2). The minimiser is `t* = -1 - 4r z_2 e + O(e^2)`. With `e = 1/(2Lam)`,

    D = 2b_2+2 = 8r Lam + 2 - 2 delta_2 = 8r Lam + 4 z_2 r/Lam + (4 z_3 r - 5 z_4 r^2)/Lam^2.

**`k=1`, `X=0`.** Put `Del = d_1 e + d_2 e^2+...`. Then `k_1 = Del e`, `k_i = (i-1)! e^{i-1}(r+Del e)`, `M_n = O(e^{n/2})`, and

    H = -M_1 + (z_2/2)M_3 + (z_3/3)M_4 - (z_2^2/8-z_4/4)M_5 - (z_2z_3/6-z_5/5)M_6 + O(e^{7/2}),
    M_1 = d_1e^2+d_2e^3,  M_3 = 2re^2+3rd_1e^3,  M_4 = 3r^2e^2+6re^3,  M_5 = 20r^2e^3,  M_6 = 15r^3e^3     (each + O(e^4)).

(Take `J=7` in (3.7) and truncate `Del` through order two. The finite moment terms are polynomials in `e`, with `M_7 = O(e^4)`, and the remaining error in `H` is `O(e^4)`.) The coefficient of `e^2` gives `d_1 = r z_2+r^2z_3`. The coefficient of `e^3` gives

    d_2 = (3/2)r z_2 d_1 + 2r z_3 - (5/2)r^2z_2^2 + 5r^2z_4 - (5/2)r^3z_2z_3 + 3r^3z_5
        = 2r z_3 + r^2(5z_4 - z_2^2) + r^3(3z_5 - z_2z_3),

and `5z_4-z_2^2 = (5/2)z_4`. This is the second line of (0.2). With `e = 1/Lam`,

    D = 2b_2+2 = 2r Lam + 2 + 2(z_2 r+z_3 r^2)/Lam + ( 4z_3 r + 5z_4 r^2 + 2(3z_5-z_2z_3) r^3 )/Lam^2.

With Section 1 this proves the Theorem. QED

### 4.5 Where uniformity in the spin comes from

The lower bound for `D_N` needs all allowed spins at one and the same `b = b_I - C*/L^{I+1}`. The ranges below are exhaustive: either `l >= M sqrt(N)L` (rows 1, 2), or (3.1) holds and `ab` is in `[-R_0, 2r+1/2]` (rows 3-6, `k=2`) or `X >= 0` (rows 7-9, `k=1`). `ab`, `t`, `X` depend on `l` only through `Y = (l+lambda)^2/N`.

| # | k | range of spins | estimate | size of main term against error | why uniform in `l` |
|---|---|---|---|---|---|
| 1 | 1,2 | `l >= M sqrt(N)L`, `p <= kN/160` | recurrence, 2.2 | ratio of successive terms `>= 20` | induction over all `q <= kN/160`, all `1<=j<=lambda` |
| 2 | 1,2 | `l >= M sqrt(N)L`, `p > kN/160` | saddle point, Prop. 2.3 | `c(N Th)^{-1/2}` against `C(N Th)^{-1/2}e^{-c sigma^{1/5}} + CN^{-11}` | constants uniform in `u in [u_H,3]`, `1<=j<=CL`; every such `l` is `l_j(u)` |
| 3 | 2 | `abs(t) <= 4` | (4.3) | main term at least `(C*/2)L^{-I-1}` against `C_9L^{-I-1}`, so `zeta^2H >= (C*/2-C_9)L^{-I-1}` | Lemma 3.2 is uniform under (3.1); minimum over `t` is taken |
| 4 | 2 | `4 <= abs(t) <= rho0 zeta` | (4.2) | `(abs(t)-1)^2` against `(1+abs(t))^2/16` | error constant independent of `t` |
| 5 | 2 | `abs(ab-j) <= rho0`, integer `j > r` | (3.8), `g >= 0`, `kap_2 >= 1/zeta` | `c/L` against `C/L^2` | finitely many `j <= 2r` |
| 6 | 2 | all other `ab in [-R_0,2r+1/2]` | (3.8), `g(ab) >= c` | `c` against `C/L` | compactness |
| 7 | 1 | `0 <= X <= 1` | (4.7) | `(C*/2)L^{-I-1}` against `C_9L^{-I-1}` | as row 3; minimum at `X=0` |
| 8 | 1 | `1 <= X <= 2 rho0 zeta` | (4.6) | `X - 1/8` against `X/4` | error constant independent of `X` |
| 9 | 1 | `X >= 2 rho0 zeta` | (3.8), `g(ab) >= c` | `c` against `C/L` | compactness of `[-R_0,r-rho0]` |

In rows 3-9 the passage from the sign of `H` to the sign of `c_l` is Corollary 3.4, whose error `O(N^{-1})` is uniform under (3.1).

## 5. Consequences

**1.** `D_N -> infinity`, so for given `D` only finitely many levels have `D_N < D`, and each level has finitely many spins. A sequence of finite numbers tending to infinity attains its infimum.

**2.** By Section 1, level `N` is not positive in dimension `D` exactly when `D_N < D`. So `V(D)`, which is finite by part 1, is positive exactly when `D > min_N D_N`, and in particular for every `D > D_{2r+1}`. The largest violating level `N_max(D)` is defined only when `V(D) > 0`; if `V(D) = 0` there is no such level. The claim concerns `D -> infinity`, so we take `D > D_{2r+1}` from now on.

Let `F(N) = 8r Lam + 4z_2r/Lam` for `k=2` and `F(N) = 2r Lam + 2 + 2(z_2r+z_3r^2)/Lam` for `k=1`, `Lam = log N+gamma`. By the Theorem there are `N_0, C` with `|D_N-F(N)| <= C/Lam^2` for `N >= N_0`, and we may take `N_0` so large that `F` is increasing for real `N >= N_0`. Let `D` be larger than `max{D_N : 2r+1 <= N < N_0}`, a maximum of finitely many finite numbers, and large enough for what follows. A level `N` is not positive in dimension `D` exactly when `D_N < D` (Section 1). So:

* every level `2r+1 <= N < N_0` is counted by `V(D)`;
* if `N >= N_0` and `F(N) < D - C/Lam^2`, it is counted; if `F(N) >= D + C/Lam^2`, it is not.

For levels with `|F(N)-D| <= 1`, `Lam` lies between two positive multiples of `D`, so there is `C'` such that all levels with `F(N) <= D - C'/D^2` are counted and none with `F(N) >= D + C'/D^2`. Let `N_± >= N_0` be the real solutions of `F(N_±) = D ± C'/D^2` on the branch `N >= N_0`, where `F` is increasing and tends to infinity; for large `D` they exist and are unique. Then `floor(N_-) - 2r <= V(D) <= N_max(D) <= N_+`. For `k=2`, `F(N_±) = D+O(D^{-2})` gives `Lam_± = D/(8r) - z_2/(2 Lam_±) + O(D^{-2}) = D/(8r) - 4r z_2/D + O(D^{-2})`. For `k=1`, `Lam_± = (D-2)/(2r) - (z_2+z_3r)/Lam_± + O(D^{-2}) = (D-2)/(2r) - 2r(z_2+z_3r)/D + O(D^{-2})`. Exponentiate `log N_± = Lam_± - gamma`. The rounding and the subtraction of `2r` change `log N_-` by `O(1/N_-)`, which is exponentially small in `D`. QED

This argument uses only the Theorem; no count of levels at finite `D` enters.

**3.** Let `k = 2`, `D = D_N`, `N` large, and let `I >= 2` be arbitrary. By the Theorem `|b-b_I| <= C L^{-I-1}`. All `c_l >= 0` at `D_N`, and for `D > D_N` arbitrarily close to `D_N` one of the finitely many `c_l` is negative; by continuity one of the allowed `c_l` vanishes at `D_N`. Let `c_l = 0`. Then `l < M sqrt(N)L` by Proposition H, and by Corollary 3.4 `|H| < N^{-1/2}` for some admissible `zeta`. Cases (b), (c), (d) of 4.2 hold for every `b` with `|b-b_I| <= C L^{-I-1}` and exclude all but `|t| <= 4`. There (4.3) gives `S_I(t,Del,e) = O(e^{I+1})`, while `mu_I(Del,e) = O(e^{I+1})` and `S_I(t,Del,e)-mu_I(Del,e) >= (t-t*)^2/2`. So `t = t* + O(e^{(I+1)/2})`; with `I=3`, `t = -1-4rz_2e+O(e^2)`. Also `Del = 1-4rz_2e+O(e^2)`, so

    Y = zeta(r zeta - Del - t) = r zeta^2 + 8r z_2 + O(e),      l+lambda = (NY)^{1/2} = sqrt(rN) zeta (1 + 4z_2/zeta^2 + O(zeta^{-3})).

Since `zeta = 2Lam+O(N^{-1/4})`, `l + lambda = 2 sqrt(rN) Lam (1 + z_2/Lam^2 + O(Lam^{-3}))`; and `lambda = O(L)` is smaller than `sqrt N` times any power of `1/L`. QED

## 6. Remarks (not used in the proof)

* *Mechanism.* Near `x=1` put `a = N(1-x)/2`. For bounded `a`, the rescaled residue `R(a)` of (3.3) is `e^{-k a log N}/Gamma(r-a)^k` times `1+O(1/N)`. Its first zero is at `a=r`. In dimension of order `L` the partial-wave integral behaves like an expectation at mean `ab = b/zeta - y` with "variance" `kap_2 = (b/zeta-2y)/zeta`, where `zeta = k Lam` and `y = (l+lambda)^2/(N zeta^2)`. Neither number need be positive. For open strings the zero is simple and the sign changes when the mean reaches `r`, first at the formal endpoint `y=0`, so `b` is about `r Lam`. For `D > 3` even the smallest allowed spin has `y > 0`; for `b = O(L)` this `y` tends to zero as `N -> infinity`. For closed strings the zero is double, so the leading term never becomes negative; to leading order a negative coefficient needs `kap_2 < 0` while the mean is close to a zero `j >= r` of `g`. The mean equals `j` at `y = b/zeta - j`, and there `kap_2 = (2j - b/zeta)/zeta`, which is negative only if `b/zeta > 2j`. So when `b` increases from small values, positivity is first lost at the smallest zero `j = r`, when `b/zeta` reaches `2r` up to `O(1/L)`, and then `y` is close to `r`. This describes the first loss only, that is `D = D_N`; there the minimisation over `t` in Sections 4.1 and 4.2 and part 3 of Section 5 prove `b/zeta = 2r + O(1/L)`, and `y = r + O(1/L^2)` for every allowed coefficient that vanishes. Away from the first threshold the following extrapolation is heuristic. The low-spin estimates assume (3.1) and give no sign conclusion for these larger values of `b`. For instance, for `r=1` and `b = 3 zeta` the mean is 1 at `y=2`, with `kap_2 = -1/zeta`, and at a higher integer zero `j > r` the same formula predicts negative variance for `b/zeta > 2j`. The first loss gives `D` about `8r Lam` and `l` about `2 sqrt(rN) Lam`. This is the origin of the factor 4 between the two laws and of the large critical spin of closed strings.
* *Known results.* For open strings, fixed spin and fixed dimension, Arkani-Hamed, Eberhardt, Huang and Mizera (arXiv:2201.11575, Section 4.3.1) give the expansion of the coefficients in powers of `1/log n`. Formally, (3.7) at `Y=0` and fixed `b` is a series of the same type. This is only a formal comparison: for large `N` a fixed `b` lies outside (3.1), and `Y=0` is not attained for `D > 3`. What is added here is uniformity in the dimension (which grows with the level) and in the spin, the lower bound on `D_N` for all spins, and the closed-string case, where the critical spin is not fixed but grows like `sqrt(N) log N`.
* *Thresholds 23 and 57.* The Theorem does not prove that Type II residues are positive at `D=23` or bosonic closed-string residues at `D=57`. The constants are not explicit, so it only gives that negativity in these dimensions is confined to finitely many levels.
* *Quoted facts:* Szego (4.9.22); the connection formula (1.1); Schlafli's integral for `I_nu`; the Gegenbauer expansion of `e^{zx}`; Chernoff and Stirling bounds.
