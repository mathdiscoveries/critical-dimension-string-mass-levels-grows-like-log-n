/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# High spins: the trapezoid rule for the logarithm

The sum of `log (z + i δ)` over an arithmetic progression is compared with the integral, with an error
that is summable along the whole progression.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Complex

/-- The error of the trapezoid rule for `log` on the segment from `z` to `z + t`. -/
def trapErr (z : ℂ) (t : ℝ) : ℂ :=
  t / 2 * (log z + log (z + t)) - (((z + t) * log (z + t) - (z + t)) - (z * log z - z))

/-- First of the two integrations in the trapezoid estimate. -/
theorem trapErr_deriv_bound (z : ℂ) (δ : ℝ) (b b' : ℝ → ℝ)
    (hz : ∀ t ∈ Set.Icc 0 δ, z + (t : ℝ) ∈ slitPlane)
    (hb : ∀ t, HasDerivAt b (b' t) t) (hb0 : ∀ t, 0 ≤ b' t)
    (hbz : ∀ t ∈ Set.Icc 0 δ, 1 / ‖z + (t : ℝ)‖ ^ 2 ≤ b' t) :
    ∀ t ∈ Set.Icc 0 δ, ‖(log z - log (z + (t : ℝ)) + t / (z + (t : ℝ))) / 2‖ ≤
      t / 2 * (b t - b 0) := by
  have hmono : Monotone b := monotone_of_deriv_nonneg (fun x => (hb x).differentiableAt)
    fun x => by rw [(hb x).deriv]; exact hb0 x
  have hne : ∀ t ∈ Set.Icc 0 δ, z + (t : ℝ) ≠ 0 := fun t ht => slitPlane_ne_zero (hz t ht)
  have hd : ∀ t ∈ Set.Icc 0 δ, HasDerivAt
      (fun t : ℝ => (log z - log (z + (t : ℝ)) + t / (z + (t : ℝ))) / 2)
      (-(t : ℂ) / (2 * (z + (t : ℝ)) ^ 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_add z
    have h2 := hne t ht
    have h3 := ((h1.clog_real (hz t ht)).const_sub (log z)).add
      ((hasDerivAt_id t).ofReal_comp.div h1 h2) |>.div_const 2
    refine h3.congr_deriv ?_
    simp only [id, ofReal_one]
    field_simp
    ring
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := δ)
    (B' := fun t => 1 / 2 * (b t - b 0) + t / 2 * b' t)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt) (by simp) ?_ ?_
  · intro x
    exact ((hasDerivAt_id x).div_const 2).mul ((hb x).sub_const (b 0))
  · intro x hx
    have h1 := hbz x ⟨hx.1, hx.2.le⟩
    have h2 := hmono hx.1
    have h3 : ‖-(x : ℂ) / (2 * (z + (x : ℝ)) ^ 2)‖ = x / 2 * (1 / ‖z + (x : ℝ)‖ ^ 2) := by
      rw [norm_div, norm_neg, norm_real, Real.norm_of_nonneg hx.1, norm_mul, norm_pow]
      norm_num
      ring
    rw [h3]
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ x / 2 by linarith [hx.1])
    linarith

/-- The second integration. -/
theorem norm_trapErr_le (z : ℂ) (δ : ℝ) (hδ : 0 ≤ δ) (b b' : ℝ → ℝ)
    (hz : ∀ t ∈ Set.Icc 0 δ, z + (t : ℝ) ∈ slitPlane)
    (hb : ∀ t, HasDerivAt b (b' t) t) (hb0 : ∀ t, 0 ≤ b' t)
    (hbz : ∀ t ∈ Set.Icc 0 δ, 1 / ‖z + (t : ℝ)‖ ^ 2 ≤ b' t) :
    ‖trapErr z δ‖ ≤ δ ^ 2 / 4 * (b δ - b 0) := by
  have hmono : Monotone b := monotone_of_deriv_nonneg (fun x => (hb x).differentiableAt)
    fun x => by rw [(hb x).deriv]; exact hb0 x
  have hne : ∀ t ∈ Set.Icc 0 δ, z + (t : ℝ) ≠ 0 := fun t ht => slitPlane_ne_zero (hz t ht)
  have hd : ∀ t ∈ Set.Icc 0 δ, HasDerivAt (trapErr z)
      ((log z - log (z + (t : ℝ)) + t / (z + (t : ℝ))) / 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_add z
    have h2 := hne t ht
    have h4 := h1.clog_real (hz t ht)
    have h3 := (((hasDerivAt_id t).ofReal_comp.div_const 2).mul (h4.const_add (log z))).sub
      (((h1.mul h4).sub h1).sub_const (z * log z - z))
    refine h3.congr_deriv ?_
    simp only [id, ofReal_one]
    field_simp
    ring
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := δ)
    (B := fun t => t ^ 2 / 4 * (b t - b 0))
    (B' := fun t => 2 * t / 4 * (b t - b 0) + t ^ 2 / 4 * b' t)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt) ?_ ?_ ?_ ⟨hδ, le_rfl⟩
  · simp [trapErr]
  · intro x
    refine HasDerivAt.mul (HasDerivAt.div_const ?_ 4) ((hb x).sub_const (b 0))
    simpa using hasDerivAt_pow 2 x
  · intro x hx
    refine (trapErr_deriv_bound z δ b b' hz hb hb0 hbz x ⟨hx.1, hx.2.le⟩).trans ?_
    have := mul_nonneg (sq_nonneg x) (hb0 x)
    linarith

/-- The trapezoid rule along a whole progression that stays at distance at least `ε` from the origin. -/
theorem norm_sum_trapErr_le (z : ℂ) (δ ε : ℝ) (hδ : 0 ≤ δ) (hε : 0 < ε) (n : ℕ)
    (hz : ∀ t ∈ Set.Icc 0 (n * δ), z + (t : ℝ) ∈ slitPlane)
    (hzε : ∀ t ∈ Set.Icc 0 (n * δ), ε ≤ ‖z + (t : ℝ)‖) :
    ‖∑ i ∈ Finset.range n, trapErr (z + ((i * δ : ℝ) : ℂ)) δ‖ ≤ δ ^ 2 / 4 * (2 * Real.pi / ε) := by
  set B : ℝ → ℝ := fun t => 2 / ε * Real.arctan ((z.re + t) / ε) with hB
  have hBd : ∀ t, HasDerivAt B (2 / (ε ^ 2 + (z.re + t) ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (z.re + t) / ε) (1 / ε) t :=
      ((hasDerivAt_id t).const_add z.re).div_const ε
    refine (h1.arctan.const_mul (2 / ε)).congr_deriv ?_
    have : ε ^ 2 + (z.re + t) ^ 2 ≠ 0 := by positivity
    field_simp
  have key : ∀ t ∈ Set.Icc 0 (n * δ), 1 / ‖z + (t : ℝ)‖ ^ 2 ≤ 2 / (ε ^ 2 + (z.re + t) ^ 2) := by
    intro t ht
    have h1 := hzε t ht
    have h2 : |z.re + t| ≤ ‖z + (t : ℝ)‖ := by
      simpa using abs_re_le_norm (z + (t : ℝ))
    have h3 : 0 < ‖z + (t : ℝ)‖ := hε.trans_le h1
    have h4 : (z.re + t) ^ 2 ≤ ‖z + (t : ℝ)‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h5 : ε ^ 2 ≤ ‖z + (t : ℝ)‖ ^ 2 := pow_le_pow_left₀ hε.le h1 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have step : ∀ i ∈ Finset.range n, ‖trapErr (z + ((i * δ : ℝ) : ℂ)) δ‖ ≤
      δ ^ 2 / 4 * (B ((i + 1 : ℕ) * δ) - B (i * δ)) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
    have hmem : ∀ t ∈ Set.Icc 0 δ, (i * δ + t) ∈ Set.Icc 0 (n * δ) := fun t ht =>
      ⟨by have := ht.1; positivity, by nlinarith [ht.2]⟩
    have hcast : ∀ t : ℝ, z + ((i * δ : ℝ) : ℂ) + (t : ℂ) = z + ((i * δ + t : ℝ) : ℂ) := by
      intro t; push_cast; ring
    have h := norm_trapErr_le (z + ((i * δ : ℝ) : ℂ)) δ hδ (fun t => B (i * δ + t))
      (fun t => 2 / (ε ^ 2 + (z.re + (i * δ + t)) ^ 2))
      (fun t ht => by rw [hcast]; exact hz _ (hmem t ht))
      (fun t => by simpa using (hBd (i * δ + t)).comp_const_add (i * δ) t)
      (fun t => by positivity)
      (fun t ht => by rw [hcast]; exact key _ (hmem t ht))
    refine h.trans (le_of_eq ?_)
    push_cast
    rw [add_zero, add_mul, one_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum step).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun i : ℕ => B (i * δ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 := Real.arctan_lt_pi_div_two ((z.re + n * δ) / ε)
  have h2 := Real.neg_pi_div_two_lt_arctan ((z.re + (0 : ℕ) * δ) / ε)
  simp only [hB]
  rw [← mul_sub, show 2 * Real.pi / ε = 2 / ε * Real.pi by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end ClosedStringFourPointPositivity23
