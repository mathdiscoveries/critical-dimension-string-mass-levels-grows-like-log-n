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
# The critical dimension of the mass levels of four-point string amplitudes: the definitions

The definitions of `Challenge.lean`, repeated word for word.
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

end ClosedStringFourPointPositivity23
