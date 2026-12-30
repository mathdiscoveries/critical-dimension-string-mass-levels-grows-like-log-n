/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import ClosedStringFourPointPositivity23.SaddleExponent
public import ClosedStringFourPointPositivity23.SaddleError
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# High spins: the integrand away from the saddle point, and near it

Pointwise bounds for the exponent of the normalised integrand, and the comparison of the central
part of the integral with the rest.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Complex MeasureTheory

/-- The exponent of the normalised integrand on `[0, π/2]`. -/
def expoG (k N r : ℕ) (b m u θ : ℝ) : ℂ :=
  Psi (k * N) b m u θ - Psi (k * N) b m u 0 + k * expErr N r u θ

theorem Psi_re_sub {a b m u θ : ℝ} (hu : 0 < u) :
    (Psi a b m u θ - Psi a b m u 0).re =
      -(a * mth u θ) + b * (Real.log ‖es u θ‖ - Real.log (Real.sinh u)) := by
  have hs := Real.sinh_pos_iff.2 hu
  have e : Psi a b m u θ - Psi a b m u 0 = -((a : ℂ) * (Xi u 0 - Xi u θ)) +
      (b : ℂ) * (log (es u θ) - log (es u 0)) + ((-(m * θ) : ℝ) : ℂ) * I := by
    rw [Psi, Psi]; push_cast; ring
  rw [e, add_re, add_re, neg_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul, I_re, sub_re (log _),
    log_re, log_re, es_zero, norm_real, Real.norm_of_nonneg hs.le, mth]
  ring

theorem log_norm_es_sub {u θ : ℝ} (hu : 0 < u) :
    Real.log ‖es u θ‖ - Real.log (Real.sinh u) =
      Real.log (1 + Real.sin θ ^ 2 / Real.sinh u ^ 2) / 2 := by
  have hs := Real.sinh_pos_iff.2 hu
  have e : (1 + Real.sin θ ^ 2 / Real.sinh u ^ 2) = ‖es u θ‖ ^ 2 / Real.sinh u ^ 2 := by
    rw [norm_es_sq]; field_simp
  rw [e, Real.log_div (pow_ne_zero 2 (norm_ne_zero_iff.2 (es_ne_zero hu θ)))
    (pow_ne_zero 2 hs.ne'), Real.log_pow, Real.log_pow]
  push_cast; ring

/-- The two alternatives in the outer part. -/
theorem outer_exponent {a n b u θ : ℝ} (hn : 0 ≤ n) (ha : n ≤ a) (hb : 0 ≤ b) (hu : 0 < u)
    (hh : Real.cosh u ≤ 11) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2)
    (hb1 : 22000 * b ≤ n * Real.sinh u ^ 2 * Tu u) (hb2 : 16 * b ≤ n * Real.sinh u) :
    -(a * mth u θ) + b * (Real.log ‖es u θ‖ - Real.log (Real.sinh u)) ≤
        -(n * Tu u * Real.sin θ ^ 2 / 43560) ∨
      -(a * mth u θ) + b * (Real.log ‖es u θ‖ - Real.log (Real.sinh u)) ≤
        -(n * Real.sinh u * Tu u / 16) := by
  have hs := Real.sinh_pos_iff.2 hu
  have hc1 := one_lt_cosh_of_pos hu
  have hT := (one_div_pos.2 (Real.cosh_pos u)).trans_le (Tu_pos hu)
  have hm0 : 0 ≤ mth u θ := le_trans (by positivity) (mth_ge hu h0 h1)
  have hm1 : n * mth u θ ≤ a * mth u θ := by gcongr
  rw [log_norm_es_sub hu]
  have hl : Real.log (1 + Real.sin θ ^ 2 / Real.sinh u ^ 2) ≤ Real.sin θ ^ 2 / Real.sinh u ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.sin θ ^ 2 / Real.sinh u ^ 2 by positivity)
    linarith
  have hbl : b * (Real.log (1 + Real.sin θ ^ 2 / Real.sinh u ^ 2) / 2) ≤
      n * Tu u * Real.sin θ ^ 2 / 44000 := by
    calc _ ≤ b * (Real.sin θ ^ 2 / Real.sinh u ^ 2 / 2) := by gcongr
      _ = 22000 * b * (Real.sin θ ^ 2 / Real.sinh u ^ 2 / 44000) := by ring
      _ ≤ n * Real.sinh u ^ 2 * Tu u * (Real.sin θ ^ 2 / Real.sinh u ^ 2 / 44000) := by gcongr
      _ = _ := by field_simp
  have hpos : 0 ≤ n * Tu u * Real.sin θ ^ 2 := by positivity
  rcases le_or_gt (Real.sinh u) (Real.exp (-12)) with hsm | hla
  · rcases le_total (Real.sin θ ^ 2) (Real.sinh u) with hθ | hθ
    · left
      have := mul_le_mul_of_nonneg_left (mth_ge_small hu hsm h0 h1 hθ) hn
      linarith
    · right
      have h3 := mul_le_mul_of_nonneg_left (mth_ge_small' hu hsm h0 h1 hθ) hn
      have hs1 : Real.sinh u ≤ 1 := hsm.trans (Real.exp_le_one_iff.2 (by norm_num))
      have h4 : Real.log (1 + Real.sin θ ^ 2 / Real.sinh u ^ 2) ≤ 2 * Tu u := by
        have e : 2 * Tu u = Real.log (((Real.cosh u + 1) / Real.sinh u) ^ 2) := by
          rw [Real.log_pow, Real.log_div (by positivity) hs.ne', Tu]; push_cast; ring
        rw [e]
        refine Real.log_le_log (by positivity) ?_
        rw [div_pow, le_div_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
        nlinarith [Real.sin_sq_le_one θ]
      have h5 : b * (Real.log (1 + Real.sin θ ^ 2 / Real.sinh u ^ 2) / 2) ≤ b * Tu u := by
        gcongr; linarith
      have h6 := mul_le_mul_of_nonneg_right hb2 hT.le
      linarith
  · left
    have hT15 : Tu u ≤ 15 := by
      have e1 : Real.log (Real.cosh u + 1) ≤ 3 := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
        norm_num at this ⊢; linarith
      have e2 := (Real.lt_log_iff_exp_lt hs).2 hla
      rw [Tu]; linarith
    have h3 := mul_le_mul_of_nonneg_left (mth_ge hu h0 h1) hn
    have h4 : Real.sin θ ^ 2 / 1452 ≤ Real.sin θ ^ 2 / (12 * Real.cosh u ^ 2) := by
      gcongr; nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 hn
    have h6 : n * Tu u * Real.sin θ ^ 2 ≤ 15 * (n * Real.sin θ ^ 2) := by
      have : 0 ≤ n * Real.sin θ ^ 2 := by positivity
      nlinarith
    linarith

theorem re_exp_ge {q : ℝ} {E : ℂ} (hE : ‖E‖ ≤ 1 / 4) :
    Real.exp (-q) / 2 ≤ (exp (((-q : ℝ) : ℂ) + E)).re := by
  rw [exp_add, ← ofReal_exp, re_ofReal_mul]
  have h1 := norm_exp_sub_one_le (hE.trans (by norm_num))
  have h2 := (abs_re_le_norm (exp E - 1)).trans h1
  rw [sub_re, one_re, abs_le] at h2
  have := Real.exp_pos (-q)
  nlinarith

/-- Comparison of the central part of the integral with the outer part. -/
theorem integral_pos_of_bounds {g : ℝ → ℝ} (hg : Continuous g) {t1 t2 T B β E1 E2 : ℝ}
    (h0 : 0 ≤ t2) (h2 : t2 ≤ t1) (h1 : t1 ≤ T) (hT : T ≤ 2) (hβ : 0 < β) (hB : 0 ≤ B)
    (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2)
    (hc : ∀ θ ∈ Set.Icc 0 t1, 0 ≤ g θ) (hc2 : ∀ θ ∈ Set.Icc 0 t2, 1 / 4 ≤ g θ)
    (ho : ∀ θ ∈ Set.Icc t1 T, -g θ ≤ B * (E1 * Real.exp (-β * θ ^ 2) + E2))
    (hfin : B * (E1 * √(Real.pi / β) + 2 * E2) < t2 / 4) : 0 < ∫ θ in (0 : ℝ)..T, g θ := by
  have hi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable a b
  have hcg : Continuous fun θ : ℝ => Real.exp (-β * θ ^ 2) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 t2) (hi t2 T),
    ← intervalIntegral.integral_add_adjacent_intervals (hi t2 t1) (hi t1 T)]
  have a1 : t2 / 4 ≤ ∫ θ in (0 : ℝ)..t2, g θ := by
    have := intervalIntegral.integral_mono_on h0 (intervalIntegrable_const (c := (1 / 4 : ℝ)))
      (hi 0 t2) hc2
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have a2 : 0 ≤ ∫ θ in t2..t1, g θ :=
    intervalIntegral.integral_nonneg h2 fun θ hθ => hc θ ⟨h0.trans hθ.1, hθ.2⟩
  have a3 : -(∫ θ in t1..T, g θ) ≤ B * (E1 * √(Real.pi / β) + 2 * E2) := by
    rw [← intervalIntegral.integral_neg]
    refine (intervalIntegral.integral_mono_on h1 (hi _ _).neg
      (Continuous.intervalIntegrable (by fun_prop) _ _) ho).trans ?_
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hB
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (intervalIntegrable_const), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hE1) (by nlinarith)
    rw [← integral_gaussian, intervalIntegral.integral_of_le h1]
    exact setIntegral_le_integral (integrable_exp_neg_mul_sq hβ)
      (Filter.Eventually.of_forall fun θ => (Real.exp_pos _).le)
  linarith

end ClosedStringFourPointPositivity23
