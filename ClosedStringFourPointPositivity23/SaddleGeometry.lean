/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# High spins: the ellipse `cosh (u + iθ)`

Elementary facts about `cosh w` and `sinh w` on the segment `w = u + iθ`, `0 ≤ θ ≤ π/2`, with `u > 0`,
and about the exponent `Ξ`. For `N ≥ 1` the sum of `log (cosh w - (N - 2i)/N)` over `0 ≤ i ≤ N`, with
half weight for `i = 0` and `i = N`, differs from `N (Ξ(w) - 1)` by at most `π / (N (cosh u - 1))`, by
`trapezoid_all` (`SaddleComparison`).
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Complex

/-- `cosh (u + iθ)`. -/
def ec (u θ : ℝ) : ℂ := cosh (u + θ * I)

/-- `sinh (u + iθ)`. -/
def es (u θ : ℝ) : ℂ := sinh (u + θ * I)

/-- Half the logarithm of `(cosh w + 1) / (cosh w - 1)`. -/
def LC (u θ : ℝ) : ℂ := (log (ec u θ + 1) - log (ec u θ - 1)) / 2

/-- The exponent `Ξ(w) = ((c + 1) log (c + 1) - (c - 1) log (c - 1)) / 2` with `c = cosh w`. -/
def Xi (u θ : ℝ) : ℂ :=
  ((ec u θ + 1) * log (ec u θ + 1) - (ec u θ - 1) * log (ec u θ - 1)) / 2

theorem ec_eq (u θ : ℝ) :
    ec u θ = ((Real.cosh u * Real.cos θ : ℝ) : ℂ) + ((Real.sinh u * Real.sin θ : ℝ) : ℂ) * I := by
  rw [ec, cosh_add, cosh_mul_I, sinh_mul_I]; push_cast; ring

theorem es_eq (u θ : ℝ) :
    es u θ = ((Real.sinh u * Real.cos θ : ℝ) : ℂ) + ((Real.cosh u * Real.sin θ : ℝ) : ℂ) * I := by
  rw [es, sinh_add, cosh_mul_I, sinh_mul_I]; push_cast; ring

theorem ec_re (u θ : ℝ) : (ec u θ).re = Real.cosh u * Real.cos θ := by rw [ec_eq]; simp [-ofReal_mul]
theorem ec_im (u θ : ℝ) : (ec u θ).im = Real.sinh u * Real.sin θ := by rw [ec_eq]; simp [-ofReal_mul]
theorem es_re (u θ : ℝ) : (es u θ).re = Real.sinh u * Real.cos θ := by rw [es_eq]; simp [-ofReal_mul]
theorem es_im (u θ : ℝ) : (es u θ).im = Real.cosh u * Real.sin θ := by rw [es_eq]; simp [-ofReal_mul]

theorem ec_zero (u : ℝ) : ec u 0 = (Real.cosh u : ℂ) := by simp [ec_eq]
theorem es_zero (u : ℝ) : es u 0 = (Real.sinh u : ℂ) := by simp [es_eq]

theorem one_lt_cosh_of_pos {u : ℝ} (hu : 0 < u) : 1 < Real.cosh u := Real.one_lt_cosh.2 hu.ne'

theorem norm_es_sq (u θ : ℝ) : ‖es u θ‖ ^ 2 = Real.sinh u ^ 2 + Real.sin θ ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply, es_re, es_im]
  have h1 := Real.cosh_sq u
  have h2 := Real.sin_sq_add_cos_sq θ
  linear_combination (Real.sin θ ^ 2) * h1 + (Real.sinh u ^ 2) * h2

theorem norm_ec_sq (u θ : ℝ) : ‖ec u θ‖ ^ 2 = Real.cosh u ^ 2 - Real.sin θ ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply, ec_re, ec_im]
  have h1 := Real.cosh_sq u
  have h2 := Real.sin_sq_add_cos_sq θ
  linear_combination (-Real.sin θ ^ 2) * h1 + (Real.cosh u ^ 2) * h2

theorem norm_ec_sub_one (u θ : ℝ) : ‖ec u θ - 1‖ = Real.cosh u - Real.cos θ := by
  have h0 : 0 ≤ Real.cosh u - Real.cos θ := by
    linarith [Real.one_le_cosh u, Real.cos_le_one θ]
  rw [← abs_of_nonneg h0, ← abs_of_nonneg (norm_nonneg (ec u θ - 1))]
  apply (sq_eq_sq_iff_abs_eq_abs _ _).1
  rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im, ec_re, ec_im]
  have h1 := Real.cosh_sq u
  have h2 := Real.sin_sq_add_cos_sq θ
  linear_combination (-Real.sin θ ^ 2) * h1 + (Real.cosh u ^ 2 - 1) * h2

theorem norm_ec_add_one (u θ : ℝ) : ‖ec u θ + 1‖ = Real.cosh u + Real.cos θ := by
  have h0 : 0 ≤ Real.cosh u + Real.cos θ := by
    linarith [Real.one_le_cosh u, Real.neg_one_le_cos θ]
  rw [← abs_of_nonneg h0, ← abs_of_nonneg (norm_nonneg (ec u θ + 1))]
  apply (sq_eq_sq_iff_abs_eq_abs _ _).1
  rw [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, one_re, one_im, ec_re, ec_im]
  have h1 := Real.cosh_sq u
  have h2 := Real.sin_sq_add_cos_sq θ
  linear_combination (-Real.sin θ ^ 2) * h1 + (Real.cosh u ^ 2 - 1) * h2

theorem cos_sin_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    0 ≤ Real.cos θ ∧ 0 ≤ Real.sin θ :=
  ⟨Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h1,
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])⟩

/-- The ellipse keeps the distance `cosh u - 1` from the segment of the zeros. -/
theorem le_norm_ec_sub {u θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) {x : ℝ}
    (hx : x ≤ 1) : Real.cosh u - 1 ≤ ‖ec u θ - x‖ := by
  obtain ⟨hc, hs⟩ := cos_sin_nonneg h0 h1
  have hh := Real.one_le_cosh u
  have hs1 := Real.sin_le_one θ
  have hc1 := Real.cos_le_one θ
  have e1 := Real.cosh_sq u
  have e2 := Real.sin_sq_add_cos_sq θ
  have key : (Real.cosh u - 1) ^ 2 ≤ ‖ec u θ - x‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, ec_re, ec_im,
      sub_zero]
    set h := Real.cosh u
    set c := Real.cos θ
    set s := Real.sin θ
    set S := Real.sinh u
    have e3 : S * s * (S * s) = (h ^ 2 - 1) * (1 - c ^ 2) := by
      have : S ^ 2 = h ^ 2 - 1 := by linarith
      rw [← this, show 1 - c ^ 2 = s ^ 2 by linarith]; ring
    rw [e3]
    by_cases hcase : 1 ≤ h * c
    · have : (h * c - 1) ^ 2 ≤ (h * c - x) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [mul_nonneg (sub_nonneg.2 hc1) (by linarith : 0 ≤ h)]
    · push Not at hcase
      nlinarith [sq_nonneg (h * c - x), mul_nonneg hc (sub_nonneg.2 hh),
        mul_nonneg (mul_nonneg hc (sub_nonneg.2 hh)) (by linarith : 0 ≤ h), mul_nonneg hc hc]
  exact (pow_le_pow_iff_left₀ (by linarith) (norm_nonneg _) two_ne_zero).1 key

theorem ec_sub_mem_slitPlane {u θ : ℝ} (hu : 0 < u) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) {x : ℝ}
    (hx : x ≤ 1) : ec u θ - x ∈ slitPlane := by
  rcases h0.eq_or_lt with rfl | hpos
  · left
    rw [sub_re, ec_re, Real.cos_zero, ofReal_re]
    linarith [one_lt_cosh_of_pos hu]
  · right
    rw [sub_im, ec_im, ofReal_im, sub_zero]
    exact (mul_pos (Real.sinh_pos_iff.2 hu)
      (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos]))).ne'

theorem es_mem_slitPlane {u θ : ℝ} (hu : 0 < u) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    es u θ ∈ slitPlane := by
  rcases h0.eq_or_lt with rfl | hpos
  · left
    rw [es_re, Real.cos_zero, mul_one]
    exact Real.sinh_pos_iff.2 hu
  · right
    rw [es_im]
    exact (mul_pos (Real.cosh_pos u)
      (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos]))).ne'

theorem es_ne_zero {u : ℝ} (hu : 0 < u) (θ : ℝ) : es u θ ≠ 0 := by
  intro h
  have := norm_es_sq u θ
  rw [h, norm_zero] at this
  have := Real.sinh_pos_iff.2 hu
  nlinarith [sq_nonneg (Real.sin θ)]

/-! ## Derivatives in `θ` -/

theorem hasDerivAt_ec (u θ : ℝ) : HasDerivAt (ec u) (I * es u θ) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => (u : ℂ) + θ * I) I θ := by
    simpa using ((hasDerivAt_id θ).ofReal_comp.mul_const I).const_add (u : ℂ)
  have h2 := (hasDerivAt_cosh ((u : ℂ) + θ * I)).comp θ h1
  exact h2.congr_deriv (mul_comm _ _)

theorem hasDerivAt_es (u θ : ℝ) : HasDerivAt (es u) (I * ec u θ) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => (u : ℂ) + θ * I) I θ := by
    simpa using ((hasDerivAt_id θ).ofReal_comp.mul_const I).const_add (u : ℂ)
  have h2 := (hasDerivAt_sinh ((u : ℂ) + θ * I)).comp θ h1
  exact h2.congr_deriv (mul_comm _ _)

theorem ec_sq_sub_one (u θ : ℝ) : (ec u θ + 1) * (ec u θ - 1) = es u θ ^ 2 := by
  have := cosh_sq ((u : ℂ) + θ * I)
  rw [ec, es]; linear_combination this

theorem ec_slit {u θ : ℝ} (hu : 0 < u) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    ec u θ - 1 ∈ slitPlane ∧ ec u θ + 1 ∈ slitPlane := by
  constructor
  · simpa using ec_sub_mem_slitPlane hu h0 h1 (x := 1) le_rfl
  · simpa using ec_sub_mem_slitPlane hu h0 h1 (x := -1) (by norm_num)

theorem hasDerivAt_LC {u θ : ℝ} (hu : 0 < u) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    HasDerivAt (LC u) (-I / es u θ) θ := by
  obtain ⟨a1, a2⟩ := ec_slit hu h0 h1
  have b1 := slitPlane_ne_zero a1
  have b2 := slitPlane_ne_zero a2
  have b3 := es_ne_zero hu θ
  have h2 := (((hasDerivAt_ec u θ).add_const 1).clog_real a2).sub
    (((hasDerivAt_ec u θ).sub_const 1).clog_real a1) |>.div_const 2
  refine h2.congr_deriv ?_
  have := ec_sq_sub_one u θ
  field_simp
  linear_combination (2 : ℂ) * this

theorem hasDerivAt_Xi {u θ : ℝ} (hu : 0 < u) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    HasDerivAt (Xi u) (I * es u θ * LC u θ) θ := by
  obtain ⟨a1, a2⟩ := ec_slit hu h0 h1
  have b1 := slitPlane_ne_zero a1
  have b2 := slitPlane_ne_zero a2
  have c2 := (hasDerivAt_ec u θ).add_const 1
  have c1 := (hasDerivAt_ec u θ).sub_const 1
  have h2 := ((c2.mul (c2.clog_real a2)).sub (c1.mul (c1.clog_real a1))).div_const 2
  refine h2.congr_deriv ?_
  rw [LC]
  field_simp
  ring

end ClosedStringFourPointPositivity23
