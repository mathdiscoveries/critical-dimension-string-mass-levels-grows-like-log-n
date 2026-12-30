/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.Setup
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.LinearCombination

/-!
# The Gegenbauer polynomials as hypergeometric sums

Let `λ > 0`. In the variable `s = (1 - x) / 2` the Gegenbauer polynomial `C_l^{(λ)}(x)`, divided by
its value at `x = 1`, is the terminating hypergeometric series with parameters `-l`, `l + 2λ`, `λ +
1/2`. This gives its differential equation, and from that, for `λ ≥ 1`, the orthogonality for the
weight `(s (1 - s))^{λ - 1/2}`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology MeasureTheory

/-! ## 1. The series and its recurrence -/

/-- The coefficient of `s^i` in the hypergeometric series. -/
def jac (lam : ℝ) (l i : ℕ) : ℝ :=
  ∏ m ∈ Finset.range i, -(((l : ℝ) - m) * (l + 2 * lam + m)) / ((lam + 1 / 2 + m) * (m + 1))

/-- The hypergeometric series as a polynomial in `s`. -/
def jacP (lam : ℝ) (l : ℕ) : ℝ[X] := ∑ i ∈ Finset.range (l + 1), C (jac lam l i) * X ^ i

theorem jac_zero (lam : ℝ) (l : ℕ) : jac lam l 0 = 1 := by simp [jac]

theorem jac_succ {lam : ℝ} (h : 0 < lam) (l i : ℕ) :
    jac lam l (i + 1) * ((lam + 1 / 2 + i) * (i + 1)) =
      -(((l : ℝ) - i) * (l + 2 * lam + i)) * jac lam l i := by
  have h1 : lam + 1 / 2 + (i : ℝ) ≠ 0 := by positivity
  have h2 : (i : ℝ) + 1 ≠ 0 := by positivity
  rw [jac, Finset.prod_range_succ, ← jac]
  field_simp

theorem jac_eq_zero (lam : ℝ) (l i : ℕ) (h : l < i) : jac lam l i = 0 := by
  rw [jac, Finset.prod_eq_zero (Finset.mem_range.2 h)]
  rw [sub_self, zero_mul, neg_zero, zero_div]

theorem jacP_coeff (lam : ℝ) (l i : ℕ) : (jacP lam l).coeff i = jac lam l i := by
  rw [jacP, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [jac_eq_zero lam l i (by omega)]

/-- Neighbouring degrees; needed for the three-term recurrence. -/
theorem jac_shift {lam : ℝ} (h : 0 < lam) (n j : ℕ) :
    jac lam n j * ((n + 1) * (n + 2 * lam + j)) =
      ((n : ℝ) + 1 - j) * (n + 2 * lam) * jac lam (n + 1) j := by
  induction j with
  | zero => simp only [jac_zero, Nat.cast_zero]; ring
  | succ j ih =>
    have hb : ((lam + 1 / 2 + j) * ((j : ℝ) + 1)) ≠ 0 := by positivity
    apply mul_right_cancel₀ hb
    have h1 := jac_succ h n j
    have h2 := jac_succ h (n + 1) j
    push_cast at h1 h2 ih ⊢
    linear_combination ((n : ℝ) + 1) * (n + 2 * lam + (j + 1)) * h1
      - ((n : ℝ) + 1 - (j + 1)) * (n + 2 * lam) * h2
      - ((n : ℝ) - j) * (n + 2 * lam + j + 1) * ih

theorem jac_recurrence {lam : ℝ} (h : 0 < lam) (n j : ℕ) :
    (n + 1 + 2 * lam) * jac lam (n + 2) (j + 1) =
      2 * (n + 1 + lam) * (jac lam (n + 1) (j + 1) - 2 * jac lam (n + 1) j) -
        (n + 1) * jac lam n (j + 1) := by
  have hb : ((lam + 1 / 2 + j) * ((j : ℝ) + 1)) ≠ 0 := by positivity
  apply mul_right_cancel₀ hb
  have h0 := jac_succ h n j
  have h1 := jac_succ h (n + 1) j
  have h2 := jac_succ h (n + 2) j
  have s0 := jac_shift h n j
  have s1 := jac_shift h (n + 1) j
  push_cast at h0 h1 h2 s0 s1 ⊢
  linear_combination ((n : ℝ) + 1 + 2 * lam) * h2 - 2 * ((n : ℝ) + 1 + lam) * h1
    + ((n : ℝ) + 1) * h0 + ((n : ℝ) + 2 + 2 * lam + j) * s1 - ((n : ℝ) - j) * s0

theorem jacP_recurrence {lam : ℝ} (h : 0 < lam) (n : ℕ) :
    C ((n : ℝ) + 1 + 2 * lam) * jacP lam (n + 2) =
      C (2 * ((n : ℝ) + 1 + lam)) * (jacP lam (n + 1) - C 2 * (X * jacP lam (n + 1))) -
        C ((n : ℝ) + 1) * jacP lam n := by
  ext i
  simp only [coeff_sub, coeff_C_mul, jacP_coeff]
  rcases i with _ | j
  · rw [coeff_X_mul_zero, jac_zero, jac_zero, jac_zero]; ring
  · rw [coeff_X_mul, jacP_coeff]
    exact jac_recurrence h n j

/-- The value `C_l^{(λ)}(1)`. -/
def gegOne (lam : ℝ) (l : ℕ) : ℝ := ∏ m ∈ Finset.range l, (2 * lam + m) / (m + 1)

theorem gegOne_pos {lam : ℝ} (h : 0 < lam) (l : ℕ) : 0 < gegOne lam l :=
  Finset.prod_pos fun _ _ => by positivity

theorem gegOne_succ (lam : ℝ) (l : ℕ) :
    gegOne lam (l + 1) * (l + 1) = gegOne lam l * (2 * lam + l) := by
  have : (l : ℝ) + 1 ≠ 0 := by positivity
  rw [gegOne, Finset.prod_range_succ, ← gegOne]
  field_simp

theorem geg_eval_eq {lam : ℝ} (h : 0 < lam) (l : ℕ) (s : ℝ) :
    (geg lam l).eval (1 - 2 * s) = gegOne lam l * (jacP lam l).eval s := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    match l with
    | 0 => simp [geg, gegOne, jacP, jac]
    | 1 =>
      have h1 : lam + 1 / 2 ≠ 0 := by positivity
      have h2 : jac lam 1 1 = -2 := by
        rw [jac, Finset.prod_range_one]
        push_cast
        field_simp
        ring
      have h3 : (jacP lam 1).eval s = 1 - 2 * s := by
        simp only [jacP, Finset.sum_range_succ, Finset.sum_range_zero, jac_zero, h2, eval_add,
          eval_mul, eval_C, eval_pow, eval_X, eval_zero]
        ring
      have h4 : gegOne lam 1 = 2 * lam := by simp [gegOne]
      rw [geg, h3, h4]
      simp only [eval_mul, eval_C, eval_X]
    | n + 2 =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have g1 := gegOne_succ lam n
      have g2 := gegOne_succ lam (n + 1)
      have hr := congrArg (eval s) (jacP_recurrence h n)
      simp only [eval_sub, eval_mul, eval_C, eval_X] at hr
      rw [geg]
      simp only [eval_sub, eval_mul, eval_C, eval_X, h1, h0]
      have hn : (n : ℝ) + 2 ≠ 0 := by positivity
      push_cast at g2
      field_simp
      linear_combination (jacP lam n).eval s * g1 - (jacP lam (n + 2)).eval s * g2
        - gegOne lam (n + 1) * hr

/-! ## 2. The differential equation and orthogonality -/

theorem jacP_ode {lam : ℝ} (h : 0 < lam) (l : ℕ) :
    X * derivative (derivative (jacP lam l)) - X * (X * derivative (derivative (jacP lam l))) +
      (C (lam + 1 / 2) * derivative (jacP lam l) -
        C (2 * lam + 1) * (X * derivative (jacP lam l))) +
      C ((l : ℝ) * (l + 2 * lam)) * jacP lam l = 0 := by
  ext i
  have hs := jac_succ h l i
  rcases i with _ | _ | i <;>
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_mul_zero, coeff_derivative,
      jacP_coeff, coeff_zero] <;> push_cast at hs ⊢ <;> linear_combination hs

/-- The weight in the variable `s`. -/
def wgt (lam s : ℝ) : ℝ := (s * (1 - s)) ^ (lam - 1 / 2)

theorem continuous_wgt {lam : ℝ} (h : 1 ≤ lam) : Continuous (wgt lam) :=
  (by fun_prop : Continuous fun s : ℝ => s * (1 - s)).rpow_const fun _ => Or.inr (by linarith)

/-- The derivative in the self-adjoint form of the equation. -/
theorem hasDerivAt_wronskian {lam : ℝ} (h : 1 ≤ lam) (l m : ℕ) {s : ℝ} (hs : 0 ≤ s * (1 - s)) :
    HasDerivAt (fun s => (s * (1 - s)) ^ (lam + 1 / 2) *
      ((derivative (jacP lam l)).eval s * (jacP lam m).eval s -
        (jacP lam l).eval s * (derivative (jacP lam m)).eval s))
      (((m : ℝ) * (m + 2 * lam) - l * (l + 2 * lam)) *
        ((jacP lam l).eval s * (jacP lam m).eval s * wgt lam s)) s := by
  have h0 : 0 < lam := by linarith
  have d1 : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * s) s := by
    refine ((hasDerivAt_id s).mul ((hasDerivAt_id s).const_sub 1)).congr_deriv ?_
    simp only [id_eq]; ring
  have d2 := d1.rpow_const (p := lam + 1 / 2) (Or.inr (by linarith))
  have d3 := (((derivative (jacP lam l)).hasDerivAt s).mul ((jacP lam m).hasDerivAt s)).sub
    (((jacP lam l).hasDerivAt s).mul ((derivative (jacP lam m)).hasDerivAt s))
  refine (d2.mul d3).congr_deriv ?_
  have e1 : (s * (1 - s)) ^ (lam + 1 / 2 - 1) = wgt lam s := by rw [wgt]; congr 1; ring
  have e2 : (s * (1 - s)) ^ (lam + 1 / 2) = wgt lam s * (s * (1 - s)) := by
    rw [wgt, ← Real.rpow_add_one' hs (by linarith)]; congr 1; ring
  have o1 := congrArg (eval s) (jacP_ode h0 l)
  have o2 := congrArg (eval s) (jacP_ode h0 m)
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at o1 o2
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [e1, e2]
  linear_combination wgt lam s * (jacP lam m).eval s * o1 - wgt lam s * (jacP lam l).eval s * o2

theorem jacP_orthogonal {lam : ℝ} (h : 1 ≤ lam) (l m : ℕ) (hlm : l ≠ m) :
    ∫ s in (0 : ℝ)..1, (jacP lam l).eval s * (jacP lam m).eval s * wgt lam s = 0 := by
  have hc : Continuous fun s => (jacP lam l).eval s * (jacP lam m).eval s * wgt lam s :=
    ((jacP lam l).continuous.mul (jacP lam m).continuous).mul (continuous_wgt h)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hasDerivAt_wronskian h l m (s := s) (by
      rw [Set.uIcc_of_le zero_le_one] at hs
      exact mul_nonneg hs.1 (sub_nonneg.2 hs.2)))
    ((hc.const_mul ((m : ℝ) * (m + 2 * lam) - l * (l + 2 * lam))).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 : (0 : ℝ) ^ (lam + 1 / 2) = 0 := Real.zero_rpow (by linarith)
  simp only [sub_self, mul_zero, zero_mul, h2] at h1
  refine (mul_eq_zero.1 h1).resolve_left fun h3 => hlm ?_
  have h4 : ((m : ℝ) - l) * (m + l + 2 * lam) = 0 := by linear_combination h3
  have h5 : (m : ℝ) + l + 2 * lam ≠ 0 := by positivity
  have h6 := (mul_eq_zero.1 h4).resolve_right h5
  exact_mod_cast (sub_eq_zero.1 h6).symm

theorem jacP_norm_pos {lam : ℝ} (h : 1 ≤ lam) (l : ℕ) :
    0 < ∫ s in (0 : ℝ)..1, (jacP lam l).eval s * (jacP lam l).eval s * wgt lam s := by
  have hc : Continuous fun s => (jacP lam l).eval s * (jacP lam l).eval s * wgt lam s :=
    ((jacP lam l).continuous.mul (jacP lam l).continuous).mul (continuous_wgt h)
  have hne : jacP lam l ≠ 0 := fun h0 => by
    have := jacP_coeff lam l 0
    rw [h0, jac_zero, coeff_zero] at this
    exact zero_ne_one this
  obtain ⟨s, hs, hr⟩ : ∃ s ∈ Set.Ioo (0 : ℝ) 1, (jacP lam l).eval s ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite zero_lt_one).mono hcon))
  refine intervalIntegral.integral_pos zero_lt_one hc.continuousOn (fun x hx => ?_)
    ⟨s, ⟨hs.1.le, hs.2.le⟩, ?_⟩
  · exact mul_nonneg (mul_self_nonneg _)
      (Real.rpow_nonneg (mul_nonneg hx.1.le (sub_nonneg.2 hx.2)) _)
  · exact mul_pos (mul_self_pos.2 hr) (Real.rpow_pos_of_pos (mul_pos hs.1 (sub_pos.2 hs.2)) _)

end ClosedStringFourPointPositivity23
