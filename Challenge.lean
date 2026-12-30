/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The critical dimension of the mass levels of four-point string amplitudes: the statements

For `r ∈ {1, 2}`, `N ≥ 2r + 1` and complex `t` that is not an integer, the residue at mass level `N`
of a four-point string tree amplitude is, up to a constant factor, the value of the polynomial
`Q_{N,r}^k` at `1 + 2t/N`: `k = 1` for open strings, with one ordering of the external states, and
`k = 2` for closed strings, `r = 1` for superstrings and `r = 2` for bosonic strings. For superstrings
this holds for the scalar factor of the amplitude, without the factor of momenta and polarizations.
For bosonic strings the external states are tachyons. The level is positive in dimension `D > 3` if
the coefficients of this polynomial in the Gegenbauer polynomials `C_l^{((D-3)/2)}` are nonnegative.
This file defines the objects and states how the critical dimension `D_N` of level `N` grows as
`N → ∞`. The proofs here are placeholders.

`D_N` is defined as the infimum of the real `D > 3` in which level `N` is not positive. For
`k ∈ {1, 2}`, `r ≥ 1` and `N ≥ 2r + 1` it is also the largest `D > 3` in which level `N` is
positive, if there is such a `D` (`critical_dimension`).
For `r ≥ 1` every level `N ≥ 2r + 1` is positive in the dimensions `3 < D ≤ 5`
(`positive_up_to_five`). So for `k ∈ {1, 2}` and `r ≥ 1` there is one for every level `N ≥ 2r + 1`, and
`D_N` equals `Dsup`, the supremum of the `D > 3` in which level `N` is positive (`largest_dimension`).
The asymptotic law and the full expansion are stated for both.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics

/-! ## 1. The residue polynomial of a mass level and its partial waves -/

/-- The Gegenbauer polynomial `C_l^{(lam)}(x)`, by its three-term recurrence
`(n + 2) C_{n+2} = 2 (n + 1 + lam) x C_{n+1} - (n + 2 lam) C_n`, with `C_0 = 1`, `C_1 = 2 lam x`. -/
def geg (lam : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => C (2 * lam) * X
  | (n + 2) => C (2 * ((n : ℝ) + 1 + lam) / ((n : ℝ) + 2)) * X * geg lam (n + 1)
      - C (((n : ℝ) + 2 * lam) / ((n : ℝ) + 2)) * geg lam n

/-- The polynomial `Q_{N,r}(x) = ∏_{j=r}^{N-r} (x - (N - 2j)/N)`. For `N ≥ 2r - 1` and `r ≥ 1` its
degree is `d = N + 1 - 2r`. The levels in `critical_dimension` have `N ≥ 2r + 1`, so `d ≥ 2`. -/
def Q (N r : ℕ) : Polynomial ℝ :=
  ∏ j ∈ Finset.Icc r (N - r), (X - C (((N : ℝ) - 2 * (j : ℝ)) / (N : ℝ)))

/-- Level `N` is positive in dimension `D`: `Q_{N,r}^k` is a sum of the Gegenbauer polynomials
`C_l^{((D-3)/2)}`, `0 ≤ l ≤ k d` with `d = N + 1 - 2r`, with nonnegative coefficients. For `D > 3` the
coefficients are unique, by the theorem `partial_wave_expansion`. -/
def LevelPos (k r N : ℕ) (D : ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (Q N r) ^ k =
      ∑ l ∈ Finset.range (k * (N + 1 - 2 * r) + 1), C (c l) * geg ((D - 3) / 2) l ∧
    ∀ l ≤ k * (N + 1 - 2 * r), 0 ≤ c l

/-- The partial-wave coefficient `c_{N,l}(D)`: the coefficient of `C_l^{((D-3)/2)}` in the expansion
of `Q_{N,r}^k` as a finite sum of Gegenbauer polynomials. It is used only for `D > 3`. There exactly
one finitely supported family of coefficients gives such an expansion, by the library theorem
`eq_sum_geg_iff` (`Expansion`), so the choice made here has only one possible outcome. By the theorem
`partial_wave_expansion` the coefficients with `l > k d`, `d = N + 1 - 2r`, vanish. -/
def waveCoeff (k r N : ℕ) (D : ℝ) (l : ℕ) : ℝ :=
  (Classical.epsilon fun c : ℕ →₀ ℝ =>
    (Q N r) ^ k = c.sum fun i a => C a * geg ((D - 3) / 2) i) l

/-- The allowed spins at level `N`: `0 ≤ l ≤ k d` and `l ≡ k d (mod 2)`, where `d = N + 1 - 2r`. -/
def Allowed (k r N l : ℕ) : Prop :=
  l ≤ k * (N + 1 - 2 * r) ∧ l % 2 = k * (N + 1 - 2 * r) % 2

/-- The critical dimension `D_N^{(k,r)}` of level `N`: the infimum of the real `D > 3` in which
level `N` is not positive. By the theorem `critical_dimension` it is also the largest `D > 3` in which
level `N` is positive, for `k ∈ {1, 2}`, `r ≥ 1` and `N ≥ 2r + 1`, as soon as there is such a `D`. -/
def Dcrit (k r N : ℕ) : ℝ := sInf {D : ℝ | 3 < D ∧ ¬ LevelPos k r N D}

/-- The largest dimension of level `N`: the supremum of the real `D > 3` in which level `N` is positive.
By the theorem `largest_dimension` it is attained and equal to `Dcrit k r N`, for `k ∈ {1, 2}`, `r ≥ 1`
and every `N ≥ 2r + 1`. -/
def Dsup (k r N : ℕ) : ℝ := sSup {D : ℝ | 3 < D ∧ LevelPos k r N D}

/-- The levels `N ≥ 2r + 1` that are not positive in dimension `D`. -/
def violatingLevels (k r : ℕ) (D : ℝ) : Set ℕ := {N : ℕ | 2 * r + 1 ≤ N ∧ ¬ LevelPos k r N D}

/-- `Λ_N = log N + γ`, with Euler's constant `γ`. -/
def Lam (N : ℕ) : ℝ := Real.log (N : ℝ) + Real.eulerMascheroniConstant

/-- The real number `ζ(s)` for a natural number `s`. It is used only for `s ≥ 2`. -/
def zetaVal (s : ℕ) : ℝ := (riemannZeta (s : ℂ)).re

/-! ## 2. The four string amplitudes

`s` and `t` are complex, and `u` is fixed by `s + t + u = 0` (superstrings) or `s + t + u = -4`
(bosonic strings). The open amplitudes use a single ordering.
The superstring entries are the scalar factors with the momentum and polarization factors removed. -/

/-- The scalar factor `Γ(-s) Γ(-t) / Γ(1 - s - t)` of the ordered open superstring amplitude. -/
def openSuperstring (s t : ℂ) : ℂ :=
  Complex.Gamma (-s) * Complex.Gamma (-t) / Complex.Gamma (1 - s - t)

/-- The open bosonic string amplitude (Veneziano) `Γ(-1-s) Γ(-1-t) / Γ(-2 - s - t)`. -/
def openBosonic (s t : ℂ) : ℂ :=
  Complex.Gamma (-1 - s) * Complex.Gamma (-1 - t) / Complex.Gamma (-2 - s - t)

/-- The scalar factor `∏_{z = s, t, u} Γ(-z) / Γ(1 + z)` of the Type II closed string amplitude,
with `u = -s - t`. -/
def closedTypeII (s t : ℂ) : ℂ :=
  Complex.Gamma (-s) / Complex.Gamma (1 + s) * (Complex.Gamma (-t) / Complex.Gamma (1 + t)) *
    (Complex.Gamma (-(-s - t)) / Complex.Gamma (1 + (-s - t)))

/-- The bosonic closed string amplitude (Virasoro-Shapiro) `∏_{z = s, t, u} Γ(-1-z) / Γ(2 + z)` with
`u = -4 - s - t`. -/
def closedBosonic (s t : ℂ) : ℂ :=
  Complex.Gamma (-1 - s) / Complex.Gamma (2 + s) *
    (Complex.Gamma (-1 - t) / Complex.Gamma (2 + t)) *
    (Complex.Gamma (-1 - (-4 - s - t)) / Complex.Gamma (2 + (-4 - s - t)))

/-! ## 3. The setting -/

/-- **Residues.** Up to a positive constant and a sign, `Q_{N,r}^k` with `t = N (x - 1)/2` is the
residue at a massive pole of the string amplitudes: `r = 1` for the superstrings, with pole `s = N`
for `N ≥ 3`, and `r = 2` for the bosonic strings, with pole `s = N - 4` for `N ≥ 5`; `k = 1` for open
and `k = 2` for closed strings. Here `t` is any complex number that is not an integer, and the
constant `κ` does not depend on `t`. For the superstrings the limit is that of `(s - N) A(s, t)`, for
the bosonic strings that of `(N - 4 - s) A(s, t)`. -/
theorem amplitude_residues :
    (∀ N : ℕ, 3 ≤ N → ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℂ, (∀ m : ℤ, t ≠ m) →
      Tendsto (fun s : ℂ => (s - N) * openSuperstring s t) (𝓝[≠] (N : ℂ))
        (𝓝 (κ * aeval (1 + 2 * t / N) (Q N 1)))) ∧
    (∀ N : ℕ, 5 ≤ N → ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℂ, (∀ m : ℤ, t ≠ m) →
      Tendsto (fun s : ℂ => ((N : ℂ) - 4 - s) * openBosonic s t) (𝓝[≠] ((N : ℂ) - 4))
        (𝓝 (κ * aeval (1 + 2 * t / N) (Q N 2)))) ∧
    (∀ N : ℕ, 3 ≤ N → ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℂ, (∀ m : ℤ, t ≠ m) →
      Tendsto (fun s : ℂ => (s - N) * closedTypeII s t) (𝓝[≠] (N : ℂ))
        (𝓝 (κ * aeval (1 + 2 * t / N) ((Q N 1) ^ 2)))) ∧
    (∀ N : ℕ, 5 ≤ N → ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℂ, (∀ m : ℤ, t ≠ m) →
      Tendsto (fun s : ℂ => ((N : ℂ) - 4 - s) * closedBosonic s t) (𝓝[≠] ((N : ℂ) - 4))
        (𝓝 (κ * aeval (1 + 2 * t / N) ((Q N 2) ^ 2)))) := by
  sorry

/-- **Partial waves.** For real `D > 3`, `Q_{N,r}^k` is the sum of `waveCoeff k r N D l` times
`C_l^{((D-3)/2)}` over `0 ≤ l ≤ k d`, `d = N + 1 - 2r`, and no other coefficients give such an
expansion. The coefficients of the spins that are not allowed vanish. So level `N` is positive exactly
if the coefficients of all allowed spins are nonnegative. -/
theorem partial_wave_expansion (k r N : ℕ) (D : ℝ) (hD : 3 < D) :
    (Q N r) ^ k = ∑ l ∈ Finset.range (k * (N + 1 - 2 * r) + 1),
        C (waveCoeff k r N D l) * geg ((D - 3) / 2) l ∧
    (∀ c : ℕ → ℝ, (Q N r) ^ k = ∑ l ∈ Finset.range (k * (N + 1 - 2 * r) + 1),
        C (c l) * geg ((D - 3) / 2) l →
      ∀ l ≤ k * (N + 1 - 2 * r), c l = waveCoeff k r N D l) ∧
    (∀ l : ℕ, ¬ Allowed k r N l → waveCoeff k r N D l = 0) ∧
    (LevelPos k r N D ↔ ∀ l : ℕ, Allowed k r N l → 0 ≤ waveCoeff k r N D l) := by
  sorry

/-- **One fixed spin is not monotone in `D`.** For `k = 1`, `r = 1`, `N = 5` and `D > 3` the
coefficient of spin 0 is a positive multiple of `9 D² - 250 D + 1616`. It is positive for `D < 10.23`,
negative for `10.24 < D < 17.54` and positive again for `D > 17.55`. -/
theorem one_spin_not_monotone (D : ℝ) (hD : 3 < D) :
    waveCoeff 1 1 5 D 0 = (9 * D ^ 2 - 250 * D + 1616) / (625 * (D ^ 2 - 1)) ∧
    (D < 10.23 → 0 < waveCoeff 1 1 5 D 0) ∧
    (10.24 < D → D < 17.54 → waveCoeff 1 1 5 D 0 < 0) ∧
    (17.55 < D → 0 < waveCoeff 1 1 5 D 0) := by
  sorry

/-- **Excluded levels.** For `N = 2r - 1` and `N = 2r` level `N` is positive in every dimension
`D > 3`. -/
theorem excluded_levels (k r N : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r)
    (hN : N = 2 * r - 1 ∨ N = 2 * r) (D : ℝ) (hD : 3 < D) : LevelPos k r N D := by
  sorry

/-! ## 4. The theorem -/

/-- **Part 1, all levels.** For `k ∈ {1, 2}`, `r ≥ 1` and every `N ≥ 2r + 1`:
some `D > 3` is not positive, so `D_N` is the infimum of a nonempty set; level `N` is positive in no
dimension `D > D_N` and in every dimension `3 < D ≤ D_N`; positivity in `D'` implies positivity in
every `3 < D ≤ D'`; and `D_N` is the largest `D > 3` in which level `N` is positive, if there is such
a `D`. -/
theorem critical_dimension (k r N : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r) (hN : 2 * r + 1 ≤ N) :
    (∃ D : ℝ, 3 < D ∧ ¬ LevelPos k r N D) ∧
    (∀ D : ℝ, Dcrit k r N < D → ¬ LevelPos k r N D) ∧
    (∀ D : ℝ, 3 < D → D ≤ Dcrit k r N → LevelPos k r N D) ∧
    (∀ D D' : ℝ, 3 < D → D ≤ D' → LevelPos k r N D' → LevelPos k r N D) ∧
    ((∃ D : ℝ, 3 < D ∧ LevelPos k r N D) →
      IsGreatest {D : ℝ | 3 < D ∧ LevelPos k r N D} (Dcrit k r N)) := by
  sorry

/-- **Part 2, asymptotic law.** For fixed `r ≥ 1`, as `N → ∞`, the critical dimension of level `N`
through the order `1 / Λ_N²`, with error `O(1 / Λ_N³)`: first for closed strings (`k = 2`), then for
open strings (`k = 1`). -/
theorem asymptotic_law (r : ℕ) (hr : 1 ≤ r) :
    ((fun N : ℕ => Dcrit 2 r N -
        (8 * r * Lam N + 4 * zetaVal 2 * r / Lam N +
          (4 * zetaVal 3 * r - 5 * zetaVal 4 * r ^ 2) / Lam N ^ 2))
      =O[atTop] fun N : ℕ => 1 / Lam N ^ 3) ∧
    ((fun N : ℕ => Dcrit 1 r N -
        (2 * r * Lam N + 2 + 2 * (zetaVal 2 * r + zetaVal 3 * r ^ 2) / Lam N +
          (4 * zetaVal 3 * r + 5 * zetaVal 4 * r ^ 2 +
            2 * (3 * zetaVal 5 - zetaVal 2 * zetaVal 3) * r ^ 3) / Lam N ^ 2))
      =O[atTop] fun N : ℕ => 1 / Lam N ^ 3) := by
  sorry

/-- **Part 3, full expansion.** There are polynomials `A_j` (closed strings) and `B_j` (open strings)
in `r`, with coefficients in the ring generated over `ℚ` by the zeta values `ζ(2), ζ(3), …`, such that
for fixed integers `r ≥ 1` and `J ≥ 0` the critical dimension of level `N` is, as `N → ∞`,
`8 r Λ_N + ∑_{j=1}^{J} A_j(r) / Λ_N^j` (closed) and `2 r Λ_N + 2 + ∑_{j=1}^{J} B_j(r) / Λ_N^j` (open),
up to `O(1 / Λ_N^{J+1})`. -/
theorem full_expansion :
    ∃ A B : ℕ → Polynomial ℝ,
      (∀ j i : ℕ, (A j).coeff i ∈ Algebra.adjoin ℚ {z : ℝ | ∃ s : ℕ, 2 ≤ s ∧ z = zetaVal s}) ∧
      (∀ j i : ℕ, (B j).coeff i ∈ Algebra.adjoin ℚ {z : ℝ | ∃ s : ℕ, 2 ≤ s ∧ z = zetaVal s}) ∧
      ∀ r : ℕ, 1 ≤ r → ∀ J : ℕ,
        ((fun N : ℕ => Dcrit 2 r N -
            (8 * r * Lam N + ∑ j ∈ Finset.Icc 1 J, (A j).eval (r : ℝ) / Lam N ^ j))
          =O[atTop] fun N : ℕ => 1 / Lam N ^ (J + 1)) ∧
        ((fun N : ℕ => Dcrit 1 r N -
            (2 * r * Lam N + 2 + ∑ j ∈ Finset.Icc 1 J, (B j).eval (r : ℝ) / Lam N ^ j))
          =O[atTop] fun N : ℕ => 1 / Lam N ^ (J + 1)) := by
  sorry

/-- **The leading law.** For fixed `r ≥ 1`, as `N → ∞`: `D_N - 8 r (log N + γ)` (closed strings) and
`D_N - 2 r (log N + γ) - 2` (open strings) are of the exact order `1 / log N`; the ratio of the closed
to the open critical dimension tends to 4; and the two are asymptotic to `8 r log N` and
`2 r log N`. -/
theorem leading_law (r : ℕ) (hr : 1 ≤ r) :
    ((fun N : ℕ => Dcrit 2 r N - 8 * r * (Real.log N + Real.eulerMascheroniConstant))
      =Θ[atTop] fun N : ℕ => 1 / Real.log N) ∧
    ((fun N : ℕ => Dcrit 1 r N - (2 * r * (Real.log N + Real.eulerMascheroniConstant) + 2))
      =Θ[atTop] fun N : ℕ => 1 / Real.log N) ∧
    Tendsto (fun N : ℕ => Dcrit 2 r N / Dcrit 1 r N) atTop (𝓝 4) ∧
    (fun N : ℕ => Dcrit 2 r N) ~[atTop] (fun N : ℕ => 8 * r * Real.log N) ∧
    (fun N : ℕ => Dcrit 1 r N) ~[atTop] (fun N : ℕ => 2 * r * Real.log N) := by
  sorry

/-- **Type II closed strings and open superstrings (`r = 1`).** The critical dimension of level `N`
is `8 (log N + γ) + O(1/log N)` for Type II closed strings (`k = 2`) and
`2 (log N + γ) + 2 + O(1/log N)` for open superstrings (`k = 1`). Both have a full expansion in
inverse powers of `Λ_N = log N + γ`. In each fixed dimension `D > 3` only finitely many levels
`N ≥ 1` are not positive. -/
theorem per_level_critical_dimension :
    (fun N : ℕ => Dcrit 2 1 N - 8 * Lam N) =O[atTop] (fun N : ℕ => 1 / Real.log (N : ℝ)) ∧
    (fun N : ℕ => Dcrit 1 1 N - (2 * Lam N + 2)) =O[atTop] (fun N : ℕ => 1 / Real.log (N : ℝ)) ∧
    (∃ a : ℕ → ℝ, ∀ J : ℕ,
      (fun N : ℕ => Dcrit 2 1 N - (8 * Lam N + ∑ j ∈ Finset.range (J + 1), a j / Lam N ^ j))
        =O[atTop] (fun N : ℕ => 1 / Lam N ^ (J + 1))) ∧
    (∃ b : ℕ → ℝ, ∀ J : ℕ,
      (fun N : ℕ => Dcrit 1 1 N - (2 * Lam N + ∑ j ∈ Finset.range (J + 1), b j / Lam N ^ j))
        =O[atTop] (fun N : ℕ => 1 / Lam N ^ (J + 1))) ∧
    (∀ k : ℕ, k = 1 ∨ k = 2 → ∀ D : ℝ, 3 < D → {N : ℕ | 1 ≤ N ∧ ¬ LevelPos k 1 N D}.Finite) := by
  sorry

/-! ## 5. The consequences -/

/-- **Consequence 1.** For `k ∈ {1, 2}` and `r ≥ 1`: in every fixed dimension `D > 3` only finitely
many pairs of a level `N ≥ 2r + 1` and an allowed spin have a negative coefficient, and only finitely
many levels are not positive. The infimum of the critical dimensions over all levels `N ≥ 2r + 1` is
attained at some level. -/
theorem finitely_many_violations (k r : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r) :
    (∀ D : ℝ, 3 < D →
      {p : ℕ × ℕ | 2 * r + 1 ≤ p.1 ∧ Allowed k r p.1 p.2 ∧ waveCoeff k r p.1 D p.2 < 0}.Finite ∧
      (violatingLevels k r D).Finite) ∧
    ∃ N₀ : ℕ, 2 * r + 1 ≤ N₀ ∧ ∀ N : ℕ, 2 * r + 1 ≤ N → Dcrit k r N₀ ≤ Dcrit k r N := by
  sorry

/-- **Consequence 2.** For fixed `r ≥ 1` and `k ∈ {1, 2}`, let `V(D)` count the levels
`N ≥ 2r + 1` that are not positive in real dimension `D > 3`. The largest such level is defined
only when `V(D) > 0`, which holds for all sufficiently large `D`. As `D → ∞`, the count and
the largest such level are both equal to
`exp (D/(8r) - γ - 4 ζ(2) r / D + O(1/D²))` for closed strings (`k = 2`) and to
`exp ((D-2)/(2r) - γ - 2 r (ζ(2) + ζ(3) r) / D + O(1/D²))` for open strings (`k = 1`). The four error
terms are `E 0`, `E 1`, `E 2` and `E 3`. -/
theorem counting_violating_levels (r : ℕ) (hr : 1 ≤ r) :
    ∃ E : Fin 4 → ℝ → ℝ, (∀ i, E i =O[atTop] fun D : ℝ => 1 / D ^ 2) ∧
      ∀ᶠ D : ℝ in atTop,
        ((violatingLevels 2 r D).ncard : ℝ) = Real.exp (D / (8 * r) -
          Real.eulerMascheroniConstant - 4 * zetaVal 2 * r / D + E 0 D) ∧
        ((sSup (violatingLevels 2 r D) : ℕ) : ℝ) = Real.exp (D / (8 * r) -
          Real.eulerMascheroniConstant - 4 * zetaVal 2 * r / D + E 1 D) ∧
        ((violatingLevels 1 r D).ncard : ℝ) = Real.exp ((D - 2) / (2 * r) -
          Real.eulerMascheroniConstant - 2 * r * (zetaVal 2 + zetaVal 3 * r) / D + E 2 D) ∧
        ((sSup (violatingLevels 1 r D) : ℕ) : ℝ) = Real.exp ((D - 2) / (2 * r) -
          Real.eulerMascheroniConstant - 2 * r * (zetaVal 2 + zetaVal 3 * r) / D + E 3 D) := by
  sorry

/-- **Consequence 3, the critical spin of closed strings (`k = 2`).** For fixed `r ≥ 1` there is a
constant `K` such that for all large `N`, in dimension `D_N`, at least one allowed coefficient
vanishes, and every allowed coefficient that vanishes there has spin
`l = 2 √(r N) Λ_N (1 + ζ(2)/Λ_N² + ε)` with `|ε| ≤ K / Λ_N³`. -/
theorem critical_spin (r : ℕ) (hr : 1 ≤ r) :
    ∃ K : ℝ, ∀ᶠ N : ℕ in atTop,
      (∃ l : ℕ, Allowed 2 r N l ∧ waveCoeff 2 r N (Dcrit 2 r N) l = 0) ∧
      ∀ l : ℕ, Allowed 2 r N l → waveCoeff 2 r N (Dcrit 2 r N) l = 0 →
        ∃ ε : ℝ, |ε| ≤ K / Lam N ^ 3 ∧
          (l : ℝ) = 2 * √((r : ℝ) * N) * Lam N * (1 + zetaVal 2 / Lam N ^ 2 + ε) := by
  sorry

/-! ## 6. The largest positive dimension

The same results for `Dsup k r N`, the supremum of the `D > 3` in which level `N` is positive. -/

/-- **Low dimensions.** For every `r ≥ 1`, every `N ≥ 2r + 1` and every power `k`, level `N` is
positive in every dimension `3 < D ≤ 5`. So every such level has a positive dimension. -/
theorem positive_up_to_five (k r N : ℕ) (hr : 1 ≤ r) (hN : 2 * r + 1 ≤ N) (D : ℝ) (hD : 3 < D)
    (hD5 : D ≤ 5) : LevelPos k r N D := by
  sorry

/-- **The largest positive dimension, all levels.** For `k ∈ {1, 2}`, `r ≥ 1` and every `N ≥ 2r + 1`
the supremum of the `D > 3` in which level `N` is positive is itself such a `D`, so it is the largest
one. It equals the critical dimension `D_N`, which is defined as an infimum, and it is at least 5. -/
theorem largest_dimension (k r N : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r) (hN : 2 * r + 1 ≤ N) :
    IsGreatest {D : ℝ | 3 < D ∧ LevelPos k r N D} (Dsup k r N) ∧
    Dsup k r N = Dcrit k r N ∧ 5 ≤ Dsup k r N := by
  sorry

/-- **The largest positive dimension for Type II closed strings and open superstrings (`r = 1`).** The
largest `D > 3` in which level `N` is positive is `8 (log N + γ) + O(1/log N)` for Type II closed
strings (`k = 2`) and `2 (log N + γ) + 2 + O(1/log N)` for open superstrings (`k = 1`). Both have a full
expansion in inverse powers of `Λ_N = log N + γ`. In each fixed dimension `D > 3` only finitely many
levels `N ≥ 1` are not positive. -/
theorem largest_dimension_superstrings :
    (fun N : ℕ => Dsup 2 1 N - 8 * Lam N) =O[atTop] (fun N : ℕ => 1 / Real.log (N : ℝ)) ∧
    (fun N : ℕ => Dsup 1 1 N - (2 * Lam N + 2)) =O[atTop] (fun N : ℕ => 1 / Real.log (N : ℝ)) ∧
    (∃ a : ℕ → ℝ, ∀ J : ℕ,
      (fun N : ℕ => Dsup 2 1 N - (8 * Lam N + ∑ j ∈ Finset.range (J + 1), a j / Lam N ^ j))
        =O[atTop] (fun N : ℕ => 1 / Lam N ^ (J + 1))) ∧
    (∃ b : ℕ → ℝ, ∀ J : ℕ,
      (fun N : ℕ => Dsup 1 1 N - (2 * Lam N + ∑ j ∈ Finset.range (J + 1), b j / Lam N ^ j))
        =O[atTop] (fun N : ℕ => 1 / Lam N ^ (J + 1))) ∧
    (∀ k : ℕ, k = 1 ∨ k = 2 → ∀ D : ℝ, 3 < D → {N : ℕ | 1 ≤ N ∧ ¬ LevelPos k 1 N D}.Finite) := by
  sorry

/-- **The asymptotic law for the largest positive dimension.** For fixed `r ≥ 1`, as `N → ∞`, the
largest `D > 3` in which level `N` is positive, through the order `1 / Λ_N²`, with error
`O(1 / Λ_N³)`: first for closed strings (`k = 2`), then for open strings (`k = 1`). -/
theorem largest_dimension_asymptotic_law (r : ℕ) (hr : 1 ≤ r) :
    ((fun N : ℕ => Dsup 2 r N -
        (8 * r * Lam N + 4 * zetaVal 2 * r / Lam N +
          (4 * zetaVal 3 * r - 5 * zetaVal 4 * r ^ 2) / Lam N ^ 2))
      =O[atTop] fun N : ℕ => 1 / Lam N ^ 3) ∧
    ((fun N : ℕ => Dsup 1 r N -
        (2 * r * Lam N + 2 + 2 * (zetaVal 2 * r + zetaVal 3 * r ^ 2) / Lam N +
          (4 * zetaVal 3 * r + 5 * zetaVal 4 * r ^ 2 +
            2 * (3 * zetaVal 5 - zetaVal 2 * zetaVal 3) * r ^ 3) / Lam N ^ 2))
      =O[atTop] fun N : ℕ => 1 / Lam N ^ 3) := by
  sorry

/-- **The full expansion of the largest positive dimension.** There are polynomials `A_j` (closed
strings) and `B_j` (open strings) in `r`, with coefficients in the ring generated over `ℚ` by the zeta
values `ζ(2), ζ(3), …`, such that for fixed integers `r ≥ 1` and `J ≥ 0` the largest `D > 3` in which
level `N` is positive is, as `N → ∞`, `8 r Λ_N + ∑_{j=1}^{J} A_j(r) / Λ_N^j` (closed) and
`2 r Λ_N + 2 + ∑_{j=1}^{J} B_j(r) / Λ_N^j` (open), up to `O(1 / Λ_N^{J+1})`. -/
theorem largest_dimension_full_expansion :
    ∃ A B : ℕ → Polynomial ℝ,
      (∀ j i : ℕ, (A j).coeff i ∈ Algebra.adjoin ℚ {z : ℝ | ∃ s : ℕ, 2 ≤ s ∧ z = zetaVal s}) ∧
      (∀ j i : ℕ, (B j).coeff i ∈ Algebra.adjoin ℚ {z : ℝ | ∃ s : ℕ, 2 ≤ s ∧ z = zetaVal s}) ∧
      ∀ r : ℕ, 1 ≤ r → ∀ J : ℕ,
        ((fun N : ℕ => Dsup 2 r N -
            (8 * r * Lam N + ∑ j ∈ Finset.Icc 1 J, (A j).eval (r : ℝ) / Lam N ^ j))
          =O[atTop] fun N : ℕ => 1 / Lam N ^ (J + 1)) ∧
        ((fun N : ℕ => Dsup 1 r N -
            (2 * r * Lam N + 2 + ∑ j ∈ Finset.Icc 1 J, (B j).eval (r : ℝ) / Lam N ^ j))
          =O[atTop] fun N : ℕ => 1 / Lam N ^ (J + 1)) := by
  sorry

end ClosedStringFourPointPositivity23
