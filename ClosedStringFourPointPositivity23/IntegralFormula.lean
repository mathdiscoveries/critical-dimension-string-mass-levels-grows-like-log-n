/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.Setup
public import ClosedStringFourPointPositivity23.JacobiSeries
public import ClosedStringFourPointPositivity23.LaplaceKernel

/-!
# Low spins: the coefficients as integrals

For `r ≥ 1`, `N ≥ 2r + 1`, a real index `λ ≥ 1` and an allowed spin, the coefficient is a positive
multiple of an integral over `0 ≤ a ≤ N/2`. The last two theorems restate the bound for the kernel
and its Laplace transform.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics MeasureTheory

/-! ## 1. The coefficient as an integral over the whole interval -/

theorem integral_expansion (k r N : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (l : ℕ)
    (hl : l ≤ k * (N + 1 - 2 * r)) :
    ∫ s in (0 : ℝ)..1, (Q N r).eval (1 - 2 * s) ^ k * (jacP lam l).eval s * wgt lam s =
      waveCoeff k r N (2 * lam + 3) l * gegOne lam l *
        ∫ s in (0 : ℝ)..1, (jacP lam l).eval s * (jacP lam l).eval s * wgt lam s := by
  have h0 : 0 < lam := by linarith
  have hx := expansion_waveCoeff k r N (D := 2 * lam + 3) (by linarith)
  rw [show (2 * lam + 3 - 3) / 2 = lam by ring] at hx
  have h1 : ∀ s : ℝ, (Q N r).eval (1 - 2 * s) ^ k * (jacP lam l).eval s * wgt lam s =
      ∑ m ∈ Finset.range (k * (N + 1 - 2 * r) + 1), waveCoeff k r N (2 * lam + 3) m * gegOne lam m *
        ((jacP lam m).eval s * (jacP lam l).eval s * wgt lam s) := by
    intro s
    rw [← eval_pow, hx, eval_finsetSum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [eval_mul, eval_C, geg_eval_eq h0]
    ring
  simp only [h1]
  have hc : ∀ m, Continuous fun s => (jacP lam m).eval s * (jacP lam l).eval s * wgt lam s :=
    fun m => ((jacP lam m).continuous.mul (jacP lam l).continuous).mul (continuous_wgt hlam)
  rw [intervalIntegral.integral_finsetSum fun m _ =>
    ((hc m).const_mul (waveCoeff k r N (2 * lam + 3) m * gegOne lam m)).intervalIntegrable 0 1]
  simp only [intervalIntegral.integral_const_mul]
  refine Finset.sum_eq_single l (fun m _ hm => ?_) fun h => ?_
  · rw [jacP_orthogonal hlam m l hm, mul_zero]
  · exact absurd (Finset.mem_range.2 (by omega)) h

/-! ## 2. The symmetry under `s ↦ 1 - s` -/

theorem jacP_reflect {lam : ℝ} (h : 0 < lam) (l : ℕ) (s : ℝ) :
    (jacP lam l).eval (1 - s) = (-1) ^ l * (jacP lam l).eval s := by
  have h1 := congrArg (eval (1 - 2 * s)) (geg_comp_neg lam l)
  rw [eval_comp, eval_neg, eval_X, eval_mul, eval_C, geg_eval_eq h l s,
    show -(1 - 2 * s) = 1 - 2 * (1 - s) by ring, geg_eval_eq h l (1 - s)] at h1
  apply mul_left_cancel₀ (gegOne_pos h l).ne'
  linear_combination h1

theorem integral_half (k r N : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (l : ℕ) (hl : Allowed k r N l) :
    ∫ s in (0 : ℝ)..1, (Q N r).eval (1 - 2 * s) ^ k * (jacP lam l).eval s * wgt lam s =
      2 * ∫ s in (0 : ℝ)..(1 / 2),
        (Q N r).eval (1 - 2 * s) ^ k * (jacP lam l).eval s * wgt lam s := by
  set f : ℝ → ℝ := fun s => (Q N r).eval (1 - 2 * s) ^ k * (jacP lam l).eval s * wgt lam s with hf
  have hc : Continuous f :=
    ((((Q N r).continuous.comp (by fun_prop)).pow k).mul (jacP lam l).continuous).mul
      (continuous_wgt hlam)
  have hsign : ((-1 : ℝ) ^ (N + 1 - 2 * r)) ^ k * (-1) ^ l = 1 := by
    rw [← pow_mul, ← pow_add]
    refine Even.neg_one_pow (Nat.even_iff.2 ?_)
    have := hl.2
    rw [mul_comm] at this
    omega
  have hsym : ∀ s, f (1 - s) = f s := by
    intro s
    have h1 := congrArg (eval (1 - 2 * s)) (Q_comp_neg N r)
    rw [eval_comp, eval_neg, eval_X, eval_mul, eval_C] at h1
    simp only [hf]
    rw [show 1 - 2 * (1 - s) = -(1 - 2 * s) by ring, h1, jacP_reflect (by linarith) l s, mul_pow,
      show wgt lam (1 - s) = wgt lam s by rw [wgt, wgt]; congr 1; ring]
    linear_combination (eval (1 - 2 * s) (Q N r) ^ k * eval s (jacP lam l) * wgt lam s) * hsign
  have h2 : ∫ s in (1 / 2 : ℝ)..1, f s = ∫ s in (0 : ℝ)..(1 / 2), f s := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 / 2) f 1
    simp only [hsym] at this
    rw [this]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 2))
    (hc.intervalIntegrable (1 / 2) 1), h2, two_mul]

/-! ## 3. The variable `a = N s` -/

theorem jacP_eval_div (N : ℕ) (lam : ℝ) (l : ℕ) (a : ℝ) :
    (jacP lam l).eval (a / N) = cbar N lam l a := by
  rw [jacP, eval_finsetSum, cbar]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, jac, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    ← Finset.prod_range_add_one_eq_factorial, div_pow]
  have h1 : ∏ m ∈ Finset.range i, -(bigY N lam l - (lam + m) ^ 2 / N) =
      (∏ m ∈ Finset.range i, -(((l : ℝ) - m) * (l + 2 * lam + m))) / (N : ℝ) ^ i := by
    have hp : (N : ℝ) ^ i = ∏ _m ∈ Finset.range i, (N : ℝ) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hp, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [bigY]
    ring
  rw [h1]
  push_cast
  ring

theorem Q_eval_div (r N : ℕ) (hr : 1 ≤ r) (hN : N ≠ 0) (a : ℝ) :
    (Q N r).eval (1 - 2 * (a / N)) =
      (∏ j ∈ Finset.Icc r (N - r), 2 * (j : ℝ) / N) * levelProd r N a := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [Q, eval_prod, levelProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' : (j : ℝ) ≠ 0 := by
    have := (Finset.mem_Icc.1 hj).1
    exact_mod_cast (by omega : j ≠ 0)
  rw [eval_sub, eval_X, eval_C]
  field_simp
  ring

theorem waveCoeff_eq_integral (k r N : ℕ) (hr : 1 ≤ r) (hN : 2 * r + 1 ≤ N) (lam : ℝ)
    (hlam : 1 ≤ lam) (l : ℕ) (hl : Allowed k r N l) :
    ∃ κ : ℝ, 0 < κ ∧ waveCoeff k r N (2 * lam + 3) l = κ * ∫ a in (0 : ℝ)..(N / 2 : ℝ),
      levelProd r N a ^ k * (1 - a / N) ^ (lam - 1 / 2) * a ^ (lam - 1 / 2) * cbar N lam l a := by
  have h0 : 0 < lam := by linarith
  have hNn : N ≠ 0 := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hNn
  set K : ℝ := (∏ j ∈ Finset.Icc r (N - r), 2 * (j : ℝ) / N) ^ k * ((N : ℝ) ^ (lam - 1 / 2))⁻¹
    with hK
  have hK0 : 0 < K := by
    refine mul_pos (pow_pos (Finset.prod_pos fun j hj => ?_) k) (inv_pos.2 (Real.rpow_pos_of_pos hN0 _))
    have : (0 : ℝ) < j := by
      have := (Finset.mem_Icc.1 hj).1
      exact_mod_cast (by omega : 0 < j)
    positivity
  have h1 := integral_expansion k r N hlam l hl.1
  rw [integral_half k r N hlam l hl] at h1
  have h2 := intervalIntegral.integral_comp_div (a := 0) (b := (N / 2 : ℝ))
    (fun s => (Q N r).eval (1 - 2 * s) ^ k * (jacP lam l).eval s * wgt lam s) hN0.ne'
  rw [zero_div, show (N / 2 : ℝ) / N = 1 / 2 by field_simp, smul_eq_mul] at h2
  have h3 : ∫ a in (0 : ℝ)..(N / 2 : ℝ), (Q N r).eval (1 - 2 * (a / N)) ^ k *
      (jacP lam l).eval (a / N) * wgt lam (a / N) = K * ∫ a in (0 : ℝ)..(N / 2 : ℝ),
        levelProd r N a ^ k * (1 - a / N) ^ (lam - 1 / 2) * a ^ (lam - 1 / 2) * cbar N lam l a := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun a ha => ?_
    rw [Set.uIcc_of_le (by positivity)] at ha
    have ha1 : 0 ≤ 1 - a / N := by
      rw [sub_nonneg, div_le_one hN0]
      linarith [ha.2]
    rw [Q_eval_div r N hr hNn, jacP_eval_div, wgt, Real.mul_rpow (div_nonneg ha.1 hN0.le) ha1,
      Real.div_rpow ha.1 hN0.le, hK, mul_pow]
    ring
  have hG := gegOne_pos h0 l
  have hS := jacP_norm_pos hlam l
  set S := ∫ s in (0 : ℝ)..1, (jacP lam l).eval s * (jacP lam l).eval s * wgt lam s
  rw [h3] at h2
  refine ⟨2 / N * K / (gegOne lam l * S), by positivity, ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff (mul_pos hG hS).ne', ← mul_assoc, ← h1, mul_assoc (2 / (N : ℝ)),
    h2]
  field_simp

theorem abs_cbar_le (N : ℕ) (lam : ℝ) (hlam : 1 ≤ lam) (l : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    |cbar N lam l a| ≤ Real.exp (2 * √(bigY N lam l * a)) :=
  abs_cbar_le_exp N lam hlam l a ha

theorem laplace_cbar (N : ℕ) (lam : ℝ) (hlam : 1 ≤ lam) (l : ℕ) (z : ℂ) (hz : 0 < z.re) :
    ∫ a in Set.Ioi (0 : ℝ), Complex.exp (-z * a) * ((a ^ (lam - 1 / 2) * cbar N lam l a : ℝ) : ℂ) =
      Complex.Gamma ((lam + 1 / 2 : ℝ) : ℂ) * z ^ (-((lam + 1 / 2 : ℝ) : ℂ)) * Sser N lam l (1 / z) :=
  laplace_cbar_eq N lam hlam l z hz

end ClosedStringFourPointPositivity23
