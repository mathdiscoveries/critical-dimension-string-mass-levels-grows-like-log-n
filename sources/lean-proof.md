# How the Lean proof follows `proof.md`

The statements are those of `target.md`, with the additions described in the section "The largest positive dimension" below. All 17 compared theorems are proved without a cited hypothesis. This file says where the Lean proof takes another route, and names for each step of `proof.md` the theorem that proves it or replaces it.

Conventions here: `k ∈ {1, 2}`, `r ≥ 1`, `λ = (D - 3)/2`, `b = λ + 1/2`, so `D = 2b + 2`. `Λ_N = log N + γ`, `z = k Λ_N`, `e = 1/z`, `Y = (l + λ)²/N` and `d = N + 1 - 2r`. A spin is "allowed" as in `target.md`. "For large `N`" means: for all `N` from some number on that may depend on `k`, `r` and the constants fixed before. Theorem names are in the namespace `ClosedStringFourPointPositivity23`; the file is given in brackets.

## The main differences

1. **Quoted facts.** `proof.md` quotes Szegő's formula (4.9.22), the connection formula (1.1), Schläfli's integral, the Gegenbauer expansion of `e^{zx}`, and bounds of Chernoff and Stirling. The Lean proof assumes none of them. It proves (1.1) and does without the others.
2. **Index raising (Section 2.1).** Lemmas 2.1 and 2.2 are replaced by a recursion in the index. The coefficients for the index `λ + 1` are differences of those for `λ`, with weights. An integer index `λ` is reached from index 1 in `λ - 1` steps, and the weights are still nonnegative, because they come from completely monotone sequences.
3. **Saddle point (Sections 2.3 to 2.5).** `proof.md` writes the modulus through the sums `S_h`. The Lean proof compares the logarithm of `Q_{N,r}(cosh w)` with `N (Ξ(w) - 1)`, where `Ξ` is an explicit function, by the trapezoid rule. The contour passes through the saddle point of the explicit part of the exponent.
4. **Low spins (Section 3).** `proof.md` averages over Gamma variables and evaluates a Bessel function. The Lean proof keeps `z = k Λ_N` fixed. It replaces the residue polynomial by an entire function `Flevel` and uses the Laplace transform of the kernel `a^{b-1} cbar(a)`, which for `λ ≥ 1` and `Re z > 0` is `Γ(b) z^{-b}` times a finite sum, `Sser` at `1/z`. A differential equation shows that this sum is close to an exponential.
5. **Critical data (Section 4).** `proof.md` uses the implicit function theorem. The Lean proof finds the approximate critical point and critical value by iterating a map that contracts in powers of `e`, over the ring of polynomials in `r` with coefficients in `ℚ[ζ(2), ζ(3), …]`.

## Step by step

"Proved" means that the named theorems state the step. "Replaced" means that the Lean proof takes another route; the row then says what the named theorems prove.

### The setting and Section 1

| Step of `proof.md` or `target.md` | In Lean |
|---|---|
| Expansion of `Q^k` in Gegenbauer polynomials for `D > 3`; vanishing by parity | Proved: `partial_wave_expansion`, from the basis `gegBasis` and `waveCoeff_eq_zero` (`Expansion`) |
| Residues of the four amplitudes (`target.md`) | Proved: `amplitude_residues`, from `tendsto_mul_Gamma`, `tendsto_pole`, `Gamma_ratio_down`, `Gamma_ratio_up` and `aeval_Q` (`Amplitudes`). `proof.md` has no proof of it |
| Connection formula (1.1) with positive coefficients | Replaced: `repr_geg` proves the formula for every index `λ > 0` and every real `λ'`, by induction on the degree with `X_mul_geg` and `repr_X_mul`. For `λ' ≥ λ`, `conn_nonneg` says that its coefficients are nonnegative and `conn_diag_pos` that the one of `C_l` itself is positive (`Monotone`). That the others are positive for `λ' > λ` is not stated |
| (M), strict form: positivity of all allowed spins `l ≥ l_0` passes to lower `D > 3` | Proved: `waveCoeff_pos_descend` (`Monotone`) |
| (M), the form with `≥ 0` | Replaced: `levelPos_descend` proves it for all allowed spins together (`l_0 = 0`), the only case used |
| The positive dimensions form an interval, closed on the right | Proved: `levelPos_descend`, `continuousOn_waveCoeff` and `critical_dimension` (`Monotone`) |
| One fixed spin is not monotone | Proved: `one_spin_not_monotone` (`Expansion`), from an explicit expansion of `Q_{5,1}` instead of the moments `E x²` and `E x⁴`. It gives the signs for `D < 10.23`, `10.24 < D < 17.54` and `D > 17.55`, as in `target.md`, not the exact roots |
| `D_N` is finite for `N ≥ 2r + 1` | Replaced: `exists_not_levelPos` compares the two highest coefficients that are not zero by parity in the powers of `x`, with `geg_second_coeff`, `top_coeffs` and `Q_pow_second_coeff` (`Monotone`). The expansion of `x^m` is not used |
| Levels `N = 2r - 1` and `N = 2r` | Proved: `excluded_levels` (`Expansion`) states that no coefficient is negative for `D > 3`. That `Q` is `1` or `x` there is a step inside its proof, not part of its statement |
| From the Main claim to `D_N` | Proved inside `closed_threshold` (`SignClosed`) and `open_threshold` (`SignOpen`) |

### Section 2: high spins

| Step of `proof.md` | In Lean |
|---|---|
| Proposition H | Proved: `high_spin` (`HighSpin`), with `Λ_N` in place of `log N` in both bounds: for `K ≥ 1` there is `M ≥ 1` such that for large `N`, every real `0 < λ ≤ K Λ_N` and every allowed `l ≥ M √N Λ_N` the coefficient is positive. Real `λ` is reduced to `⌈λ⌉` by `waveCoeff_pos_descend` |
| (2.1) | Replaced: `aeval_Q_cosh` writes `Q(cosh w) = (e^w / 2)^d P(v)` with a polynomial `P` in `v = e^{-w}`, not in `e^{-2w}`. For `l ≤ kd`, `contour_eq_coeff` then says that the contour integral is `2π / 2^{kd+j}` times the coefficient of `v^{kd-l}` in `P(v)^k (1 - v²)^j` (`HighRecurrence`) |
| Lemmas 2.1 and 2.2 | Replaced: `geg_raise`, `repr_raise` and `exists_weights` (`HighWeights`), `circleInt_succ`, `circleInt_one` and `circleInt_eq` (`HighIndex`), `waveCoeff_pos_of_contour` (`HighContour`). The last one says for integers `λ ≥ 1` and allowed `l`: if for each `1 ≤ j ≤ λ` the contour integral with the factor `(sinh w)^j` is positive on some contour `Re w = u > 0`, then the coefficient is positive |
| 2.2, the recurrence `q F_q = ∑ (k S_h - j) F_{q-h}` | Proved: `isLogDer_quadratic`, `isLogDer_one_sub_sq`, `IsLogDer.recurrence`, `sum_T_odd` and `topPoly_recurrence` (`HighRecurrence`) |
| 2.2, bounds for `k S_h - j` | Replaced: `topLog_one_ge` gives `k S_1 - j ≥ kN/4` if `k ≥ 1`, `r ≥ 1`, `N ≥ 2r` and `j + 2r + 3 ≤ N/12`; `topLog_ge` gives `k S_h - j ≥ -(kN + j)` for `r ≥ 1`, `N ≥ 2r` (`HighRecurrence`). The exact value of `S_1` is not stated |
| 2.2, `F_q > 0` for `q ≤ kN/160` | Replaced: `growth_of_recurrence` (`HighRecurrence`) proves `F_q > 0` with the induction hypothesis `F_0 + … + F_{q-1} ≤ F_q / 19` instead of `F_{q-1} ≤ F_q / 20`. `contour_pos_small` (`HighContour`) applies it for `1 ≤ j ≤ K Λ_N`, allowed `l` with `k d - l ≤ kN/80`, and large `N` |
| 2.3, reduction to `0 ≤ θ ≤ π/2` | Proved: `contour_eq` with `integral_four` (`SaddleSymmetry`), for allowed `l` |
| 2.3, saddle point equation (2.2), (2.3) and coverage | Replaced: the equation is `saddleF (kN) j u = l + j` for the explicit part of the exponent. `exists_saddle` (`SaddleChoice`) solves it for large `N`, `1 ≤ j ≤ K Λ_N` and spins `l ≥ M √N Λ_N` at least `kN/80` below the top spin, by the intermediate value theorem with `saddleF_low` and `le_saddleF_three`. It also gives lower bounds for `N sinh² u` and `N sinh² u · log((cosh u + 1)/sinh u)`, with `sigma_ge` |
| 2.4, formulas (2.4) to (2.6), `S_h`, `B`, `E` | Replaced: for `N > 0`, `u > 0` and `0 ≤ θ ≤ π/2`, `trapezoid_all` compares the sum of the logarithms over all zeros `(N - 2i)/N`, `0 ≤ i ≤ N`, with half weight for `i = 0` and `i = N`, with `N (Ξ - 1)`; `aeval_Q_exp` writes `Q(cosh w)` as an exponential; for `N ≥ 2r`, `expErr_eq` bounds the error in the exponent, normalised to vanish at `θ = 0`, after adding back the contributions, normalised in the same way, of the zeros omitted from `Q_{N,r}`, with half weight at the endpoints `±1` (`SaddleComparison`). If also `cosh u ≤ 11` and `N ≥ 4r`, `expErr_re_le` bounds the real part of the error from above for `N (cosh u - 1) ≥ 4r`, and `norm_expErr_le` bounds its modulus for `288 sin θ ≤ sinh u` (`SaddleError`) |
| (M'), (M1), (M2), (M3) | Replaced: `mth_monotoneOn` proves that `Re (Ξ(u) - Ξ(u + iθ))` increases for `0 ≤ θ ≤ π/2`. For the same `θ`, `mth_ge` bounds it below by `sin² θ / (12 cosh² u)` for every `u > 0`. For `u > 0` with `sinh u ≤ e^{-12}`, `mth_ge_small` and `mth_ge_small'` together give the lower bound `log((cosh u + 1)/sinh u) · min(sin² θ, sinh u) / 8` (`SaddleModulus`). An upper bound as in (M1) is replaced by `curv_le`, a bound for the curvature (`SaddleIntegral`) |
| 2.5, phase near the saddle point | Replaced: `Psi_taylor` (`SaddleExponent`) is a complex Taylor estimate. `central_error` (`SaddleIntegral`) keeps the exponent, under the size conditions that `exists_saddle` provides for large `N`, within 1/4 of its quadratic part for `θ ≤ sinh u / (60 σ^{1/3})`, `σ = N sinh² u · log((cosh u + 1)/sinh u)`. The range `τ ≤ σ^{-2/5}` is not used |
| 2.5, bounds away from the saddle point | Replaced: `outer_exponent` (`SaddleOuter`) and `outer_bound` (`SaddleIntegral`) |
| 2.5, comparison of the two parts | Replaced: `integral_pos_of_bounds` (`SaddleOuter`) and `integral_expoG_pos` (`SaddleIntegral`) |
| Proposition 2.3 | Replaced: `contour_pos_saddle` (`HighSaddle`) proves for large `N`, `1 ≤ j ≤ K Λ_N` and allowed `l ≥ M √N Λ_N` at least `kN/80` below the top spin that the contour integral is positive on one contour `Re w = u > 0`, not on all contours with `u_H ≤ u ≤ 3` |

### Section 3: low spins

| Step of `proof.md` | In Lean |
|---|---|
| (3.2), (3.3) and orthogonality | Replaced: `waveCoeff_eq_integral` (`IntegralFormula`) writes the coefficient of an allowed spin, for real `λ ≥ 1` and `N ≥ 2r + 1`, as a positive multiple of an integral over `0 ≤ a ≤ N/2`. It uses `geg_eval_eq`, `jacP_ode` and `jacP_orthogonal` (`JacobiSeries`), `integral_expansion` and `integral_half` (`IntegralFormula`). The constant `Kc` is not computed |
| The bound 1 for the normalised Gegenbauer polynomial | Replaced: `abs_cbar_le` (`IntegralFormula`) gives `e^{2 √(Y a)}` for `λ ≥ 1` and `a ≥ 0` |
| Lemma 3.1 | Replaced: `laplace_cbar` (`IntegralFormula`), for `λ ≥ 1` and `Re z > 0`, writes the Laplace transform of `a^{λ-1/2} cbar(a)` over all `a > 0` as `Γ(b) z^{-b}` times the finite sum `Sser` at `1/z`. `Sser_approx` (`SeriesBound`) says that `Sser` at `u`, times `e^{Y u}`, is within `1/√N` of 1 for complex `u` of modulus at most `ρ/Λ_N`, `0 ≤ λ ≤ K Λ_N`, `l ≤ M √N Λ_N` and large `N`. Its proof iterates a differential equation (`serT_ode`, `serT_step`, `serT_refine`, `serT_iterate`) |
| (3.5) and the function `g` | Replaced: the limit function `Gfun k` is `(-y E(y))^k` with `E(y) = e^{γy}/Γ(1 - y)`, for all complex `y`, entire by `differentiable_Gfun`. The coefficients of `E` at 0 follow from the recursion `Efun_recursion` (`LimitCoefficients`), those of `Gfun` from `gc_one_recursion` and `gc_succ` (`LimitFunction`). The exponential formula for `E` is not stated |
| The Gamma variables `V`, the event `Om`, Chernoff's bound | Replaced: `levelProd_eq_Flevel` (`LimitProduct`) says that `e^{-k Λ_N a}` times `Flevel` at `a - r` is a positive multiple of the product `∏ (1 - a/i)^k`, for large `N` and all real `a`. `Flevel_approx` says that `Flevel` is within `O(1/N)` of `Gfun`, uniformly on discs. They use `norm_Efun_sub_weier_le` and `abs_Lam_sub_harmonic_le` |
| Cumulants and (3.6) | Replaced: `cumul` is the cumulant, and `cumul_closed` and `cumul_open` (`SignReal`) write it in the variables of the closed and the open case. The moments are defined by the recursion `momPoly`; `mom_cumul` (`MomentAlgebra`) gives those of order at most 6 in terms of the cumulants |
| Lemma 3.2, bound for the coefficients `p_j` | Replaced: `taylor_Fhat` and `pcoef_approx` (`KeyTaylor`), for the Taylor coefficients at the point `α` itself, not re-expanded from 0 |
| Lemma 3.2, bound for the moments | Replaced: `iteratedDeriv_momInt`, `norm_pureF_le` and `moment_estimates` (`KeyMoments`), `moment_size` and `moment_fixed` (`KeySum`) |
| Lemma 3.2, (3.7), (3.8) | Replaced: `discarded_terms` (`KeySum`) bounds the norm of the sum over `2q ≤ n < T` in the Taylor polynomial of order `T - 1`, and `kept_terms` (`KeySum`), used with the cutoff `2q`, compares the sum over `n < 2q` with the sum of the explicit main terms |
| Lemma 3.3 (i) | Replaced: `abs_levelProd_le` (`LimitProduct`) and `level_tail` (`KeyTails`), without the Beta function |
| Lemma 3.3 (ii) | Not needed: no random variable occurs |
| Lemma 3.3 (iii) and its conclusion | Replaced: `near_bound`, `far_poly_bound`, `polynomial_tail` and `tail_estimate` (`KeyTails`). The error is at most a constant times `e^{-Λ_N}` times the main term `Γ(b) z^{-b} e^{-Y/z}` |
| Corollary 3.4 | Replaced: `key_expansion` (`KeyExpansion`). For large `N`, `b` within 3 of `k² r Λ_N` and allowed `l ≤ M √N Λ_N`, a positive multiple of the coefficient is within `O(1/Λ_N^q)` of the sum over `n < 2q` of the coefficient `gc k n (α - r)` times the moment about `α`, for every `α` within `1/√Λ_N` of the mean `b/z - Y/z²` |

### Section 4: sign analysis

| Step of `proof.md` | In Lean |
|---|---|
| 4.1, moments about `r` as polynomials in `t`, `Δ`, `e`, and their orders | Replaced: `mom_eq_closedMom` and `X_pow_dvd_closedMom` (`FormalMoments`): the `n`-th moment polynomial is divisible by `e^m` if `3m < 2n + 3`. `closedSum_eq` gives the sum of at least five terms when the coefficients begin with 0, 0, 1, 0 |
| (4.1) | Proved: `cumul_closed` (`SignReal`), for all orders, in the variables `Δ = 2rz - b` and `y = b/z - Y/z² - r` |
| (4.2), coarse form | Replaced: `closed_far_sum` (`SignReal`) shows directly that the first six terms of the expansion about the mean have a sum above any given multiple of `z^{-3}`, for large `z`, `0 ≤ Δ ≤ 2`, `abs(t) ≥ 4` and `abs(y) ≤ R` |
| (4.3), fine form | Replaced: `closed_near` and `closed_quad` (`SignClosed`), with `eval_taylor` (`SignTools`), for large `N`, allowed `l ≤ M √N Λ_N`, `0 ≤ Δ ≤ 2` and `abs(t) ≤ 4`: a positive multiple of the coefficient differs from `(t - T)² + (Δ - δ)` by at most `(t - T)²/2 + abs(Δ - δ)/4` plus a constant times `e^{I+1}`, where `T`, `δ` are the approximate critical data |
| 4.1, definition of `t*`, `mu_I`, `delta_I` | Replaced: `closed_iterate` and `closed_formal` (`FormalExpansion`) solve the two critical equations together modulo `e^{I+1}` by polynomial iteration. This bypasses the expansion of `t*(Del,e)` with `Del` free, including the formulas for `t_1` and `t_2`. The resulting polynomials for different `I` need not agree in all degrees, but the coefficients of the expansion of `D_N` do, by `HasExp.unique` and `diagonal` (`Laws`) |
| 4.2 (+), cases (a) to (d) | Replaced: `closed_alternative` (`SignClosed`), for `0 ≤ Δ ≤ 2` and large `N`: an allowed coefficient is positive, or `l ≤ M √N Λ_N` and `abs(t) ≤ 4`. Cases (b), (c) and (d) are inside `closed_far_real` (`SignReal`), with `gc_two_near`, `gc_two_right` and `gc_zero_left` (`LimitFunction`). Case (a) is `closed_near` |
| 4.2 (−) | Proved inside `closed_threshold`, with a spin from `exists_even_spin` (`SignClosed`) |
| 4.3, (4.5) | Proved: `cumul_open` (`SignReal`), in the variables `Δ = b - rz` and `y = b/z - Y/z² - r` |
| 4.3, (4.6) and (4.7) | Replaced: `open_far_sum` (`SignReal`) for large `z`, `abs(Δ) ≤ 1/8`, `X = Y/z ≥ 1` and `abs(y) ≤ R`, with four terms and any given multiple of `z^{-2}`; `open_near` (`SignOpen`) for large `N`, `λ ≥ 0`, allowed `l ≤ M √N Λ_N`, `abs(Δ) ≤ 1` and `X ≤ 1`, with `openSum_eq`, `mom_eq_openMom` and `X_pow_dvd_openMom` (`FormalMoments`) and `open_quad` (`SignOpen`) |
| 4.3, `delta_I` for `k = 1` | Replaced: `open_iterate` and `open_formal` (`FormalExpansion`) |
| 4.3 (+) and (−) | Replaced: `open_alternative` (`SignOpen`), for `abs(Δ) ≤ 1/8` and large `N`: an allowed coefficient is positive, or `l ≤ M √N Λ_N` and `X ≤ 1`. For the lower bound on `D_N`, `open_threshold` uses it for all allowed spins, with `open_near` for those it leaves. For the upper bound it uses `open_near` with the allowed spin 0 or 1 |
| Main claim | Replaced: `closed_threshold` and `open_threshold` bound the distance of `D_N` from `2 (2rz - δ) + 2` (closed, `z = 2Λ_N`) and `2 (rz + δ) + 2` (open, `z = Λ_N`) by a constant times `e^{I+1}`, for large `N` |
| 4.4, formulas for `M_2` to `M_6` | Proved: `mom_cumul` (`MomentAlgebra`) |
| 4.4, coefficients of `E` and `E²` | Proved: `gc_one_values` and `gc_two_values` (`LimitFunction`), as Taylor coefficients of `-y E` and `y² E²` at 0 |
| 4.4, `z_2² = (5/2) z_4` | Proved: `zetaVal_four` (`SecondOrder`), in the form `ζ(4) = (2/5) ζ(2)²` |
| 4.4, `delta_2` | Replaced: `closed_crit_two` and `open_crit_two` (`SecondOrder`) verify `ClosedCrit 2` for the explicit data `closedT` and `closedD`, and `OpenCrit 2` for `openD`. The value residuals are `O(e³)`, and so is the square of the derivative residual for closed strings. They are not derived as a minimum |
| Part 2 of the Theorem | Proved: `asymptotic_law` (`Laws`) |
| Part 3 of the Theorem | Proved: `full_expansion` (`Laws`) for every integer `J ≥ 0`, from `closed_expansion`, `open_expansion` and `diagonal`. The proof selects each coefficient of index `j` from the expansion at order `j` |
| The leading law (`target.md`) | Proved: `leading_law` (`Laws`), from `asymptotic_law`, `theta_of_expansion`, `Lam_equivalent`, `zetaVal_two_pos` and `zetaVal_three_nonneg` |
| 4.5, the table of ranges | Replaced: rows 1 and 2 by `contour_pos_small` and `contour_pos_saddle`, row 3 by `closed_near`, rows 4 to 6 by `closed_far_sum`, row 7 by `open_near`, rows 8 and 9 by `open_far_sum` |

### Section 5: consequences

| Step of `proof.md` | In Lean |
|---|---|
| 1, finitely many violations | Proved: `finitely_many_violations`, from `tendsto_Dcrit`, `not_levelPos_iff` and `finite_violatingLevels` (`Consequences`) |
| 2, existence of the largest violating level | Replaced: the argument using the minimum of `D_N` is unnecessary for the asymptotics. For all sufficiently large `D`, the proof of `counting` (`Counting`) puts an interval of integers in the set being counted and uses `Nat.sSup_mem` for the finite nonempty set. In `counting_violating_levels` both counts are eventually positive by the count equalities and `Real.exp_pos` |
| 2, counting | Proved: `counting_violating_levels` (`Consequences`), from the general statement `counting` (`Counting`). Real solutions of `F(N) = D ± C'/D²` are not used: `level_compare` gives an explicit lower and an explicit upper bound for `Λ` |
| 3, an allowed coefficient vanishes at `D_N` | Proved: `exists_vanishing` (`Consequences`), for `N ≥ 2r + 1` with `D_N > 3`; for large `N` the second condition holds by `tendsto_Dcrit` |
| 3, the spin of a vanishing coefficient | Proved: `critical_spin` (`Consequences`), from `closed_zero` (`SignClosed`) at order `I = 3`, `crit_first_order`, `spin_of_bigY` and `critical_spin_of` |
| Type II and open superstring together | Proved: `per_level_critical_dimension` (`Consequences`), the case `r = 1`, from the laws, `finite_violatingLevels` and `excluded_levels` |

### The largest positive dimension

`proof.md` has no such section. It defines `D_N` as the infimum of the `D > 3` in which level `N` is not positive. This section shows that the supremum of the `D > 3` in which level `N` is positive is the same number, for `k ∈ {1, 2}`, `r ≥ 1` and every `N ≥ 2r + 1`. By `critical_dimension` it is enough that every such level is positive in some `D > 3`. The proof takes `D = 5`.

1. *A recurrence.* Let `N ≥ 1` and `d = N + 1 - 2r ≥ 0`, and put `γ_n = n (d - n) / N²`. The polynomials `q_0 = 1`, `q_1 = x`, `q_{n+1} = x q_n - γ_n q_{n-1}` satisfy `q_d = Q_{N,r}`. For the proof put `t = N x` and `a_n(d, t) = N^n q_n(x)`. By induction on `n`, `a_{n+1}(d + 1, t + 1) = a_{n+1}(d, t) + (n + 1) a_n(d, t)`. Since `a_{d+1}(d, t) = t a_d(d, t)`, this gives `a_{d+1}(d + 1, t + 1) = (t + d + 1) a_d(d, t)`, and so `a_d(d, t) = ∏_{i=0}^{d-1} (t - (d - 1 - 2i))`.
2. *Coefficients.* For `D = 5` the Gegenbauer polynomials have index 1. They are the Chebyshev polynomials `U_m`, with `x U_m = (U_{m+1} + U_{m-1})/2` and `U_{-1} = 0`. Let `p` be a polynomial with nonnegative coefficients in this basis, and let `c_n(m)` be the coefficient of `U_m` in `q_n p`. If `γ_n ≤ 1/4` for all `n`, then `c_n(m) ≥ 0` and `c_n(m) ≤ 2 c_{n+1}(m + 1)` for all `n` and `m`, by induction on `n`.
3. *Conclusion.* For `r ≥ 1` one has `d ≤ N`, so `γ_n ≤ d²/(4N²) ≤ 1/4`. With `p = Q_{N,r}^{k-1}` and induction on `k`, `Q_{N,r}^k` has nonnegative coefficients in dimension 5. Positivity passes to `3 < D < 5` by the connection formula.

| Step | In Lean |
|---|---|
| 1, the shift | Proved: `krawVal_shift` (`LowDimension`), for real `d` |
| 1, the product | Proved: `krawVal_last`, `eval_recPoly` and `Q_eq_recPoly` (`LowDimension`), the last one for `N ≥ 1` |
| 2, multiplication by `x` | Proved: `repr_X_mul_one` (`LowDimension`), from `repr_X_mul` |
| 2, the two inequalities | Proved: `repr_recPoly_mul_nonneg` (`LowDimension`) |
| 3, powers of `Q_{N,r}` | Proved: `repr_Q_pow_nonneg` (`LowDimension`), for `r ≥ 1`, `N ≥ 1` and every `k` |
| 3, the dimensions `3 < D ≤ 5` | Proved: `positive_up_to_five` (`LowDimension`), with `levelPos_descend` |
| The supremum is attained, equals `D_N` and is at least 5 | Proved: `largest_dimension` (`LargestDimension`) |
| The laws for the supremum | Proved: `largest_dimension_superstrings`, `largest_dimension_asymptotic_law` and `largest_dimension_full_expansion` (`LargestDimension`), from the laws for `D_N` with `isBigO_Dsup` |

Section 6 of `proof.md` contains remarks that the proof does not use. They are not formalized.
