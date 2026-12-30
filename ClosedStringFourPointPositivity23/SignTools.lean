/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.KeyTaylor
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FinCases

/-!
# Two tools for the sign analysis

A first-order Taylor estimate for a polynomial in three variables on a box, and the growth of
`Λ_N = log N + γ` against powers of `N`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics


theorem eval_taylor (R : ℝ) (hR : 1 ≤ R) (s : MvPolynomial (Fin 3) ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t t' Δ Δ' e : ℝ, |t| ≤ R → |t'| ≤ R → |Δ| ≤ R → |Δ'| ≤ R → |e| ≤ R →
      |MvPolynomial.eval ![t', Δ', e] s| ≤ K ∧
      |MvPolynomial.eval ![t', Δ', e] (MvPolynomial.pderiv 0 s)| ≤ K ∧
      |MvPolynomial.eval ![t, Δ, e] s - MvPolynomial.eval ![t', Δ', e] s -
        MvPolynomial.eval ![t', Δ', e] (MvPolynomial.pderiv 0 s) * (t - t')| ≤
          K * ((t - t') ^ 2 + |Δ - Δ'|) := by
  have mk : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → |a * b| ≤ A * B := fun {a b A B} ha hb => by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  induction s using MvPolynomial.induction_on with
  | C a =>
    refine ⟨|a| + 1, by positivity, fun t t' Δ Δ' e _ _ _ _ _ => ?_⟩
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, sub_self, zero_mul, abs_zero]
    exact ⟨by linarith, by positivity, by positivity⟩
  | add p q hp hq =>
    obtain ⟨K₁, h₁, H₁⟩ := hp
    obtain ⟨K₂, h₂, H₂⟩ := hq
    refine ⟨K₁ + K₂, by positivity, fun t t' Δ Δ' e a1 a2 a3 a4 a5 => ?_⟩
    obtain ⟨b1, b2, b3⟩ := H₁ t t' Δ Δ' e a1 a2 a3 a4 a5
    obtain ⟨c1, c2, c3⟩ := H₂ t t' Δ Δ' e a1 a2 a3 a4 a5
    simp only [map_add]
    refine ⟨(abs_add_le _ _).trans (by linarith), (abs_add_le _ _).trans (by linarith), ?_⟩
    rw [abs_le] at b3 c3 ⊢
    constructor <;> linarith [b3.1, b3.2, c3.1, c3.2]
  | mul_X p i hp =>
    obtain ⟨K, h, H⟩ := hp
    have R0 : 0 < R := by linarith
    refine ⟨K * (4 * R), by positivity, fun t t' Δ Δ' e a1 a2 a3 a4 a5 => ?_⟩
    obtain ⟨b1, b2, b3⟩ := H t t' Δ Δ' e a1 a2 a3 a4 a5
    simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul, MvPolynomial.eval_X,
      MvPolynomial.pderiv_X]
    generalize MvPolynomial.eval ![t, Δ, e] p = f at *
    generalize MvPolynomial.eval ![t', Δ', e] p = f' at *
    generalize MvPolynomial.eval ![t', Δ', e] (MvPolynomial.pderiv 0 p) = g at *
    have Q0 : 0 ≤ (t - t') ^ 2 + |Δ - Δ'| := by positivity
    have hx : ∀ x, |x| ≤ R → |f' * x| ≤ K * (4 * R) := fun x hx => (mk b1 hx).trans (by nlinarith)
    have hg : ∀ x, |x| ≤ R → |g * x| ≤ K * R := fun x hx => mk b2 hx
    have hm : ∀ x, |x| ≤ R → |(f - f' - g * (t - t')) * x| ≤ K * R * ((t - t') ^ 2 + |Δ - Δ'|) :=
      fun x hx => (mk b3 hx).trans (by nlinarith)
    have KR : K ≤ K * R := by nlinarith
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.single_eq_same, map_one, mul_one]
      refine ⟨hx _ a2, ?_, ?_⟩
      · refine (abs_add_le _ _).trans ?_
        have := hg _ a2
        rw [mul_comm] at this
        nlinarith
      · have e1 : f * t - f' * t' - (f' + t' * g) * (t - t') =
            (f - f' - g * (t - t')) * t + g * (t - t') ^ 2 := by ring
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        have h1 := hm _ a1
        have h2 : |g * (t - t') ^ 2| ≤ K * (t - t') ^ 2 := mk b2 (abs_of_nonneg (sq_nonneg _)).le
        have h3 : K * (t - t') ^ 2 ≤ K * R * ((t - t') ^ 2 + |Δ - Δ'|) := by
          gcongr; linarith [abs_nonneg (Δ - Δ')]
        nlinarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Pi.single_eq_of_ne (by decide)]
      simp only [map_zero, mul_zero, zero_add]
      refine ⟨hx _ a4, ?_, ?_⟩
      · have := hg _ a4
        rw [mul_comm] at this
        nlinarith
      · have e1 : f * Δ - f' * Δ' - Δ' * g * (t - t') =
            (f - f' - g * (t - t')) * Δ + (g * (t - t') + f') * (Δ - Δ') := by ring
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        have h1 := hm _ a3
        have h4 : |t - t'| ≤ 2 * R := (abs_sub _ _).trans (by linarith)
        have h5 : |g * (t - t') + f'| ≤ K * (2 * R) + K :=
          (abs_add_le _ _).trans (add_le_add (mk b2 h4) b1)
        have h2 := mk h5 (le_refl |Δ - Δ'|)
        have h3 : (K * (2 * R) + K) * |Δ - Δ'| ≤ K * R * 3 * ((t - t') ^ 2 + |Δ - Δ'|) := by
          gcongr
          · linarith
          · linarith [sq_nonneg (t - t')]
        linarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      rw [Pi.single_eq_of_ne (by decide)]
      simp only [map_zero, mul_zero, zero_add]
      refine ⟨hx _ a5, ?_, ?_⟩
      · have := hg _ a5
        rw [mul_comm] at this
        nlinarith
      · have e1 : f * e - f' * e - e * g * (t - t') = (f - f' - g * (t - t')) * e := by ring
        rw [e1]
        have h1 := hm _ a5
        nlinarith [mul_nonneg (mul_pos h R0).le Q0]

/-- Every power of `Λ` is small against `N`. -/
theorem tendsto_Lam_pow_div (n : ℕ) : Tendsto (fun N : ℕ => Lam N ^ n / (N : ℝ)) atTop (𝓝 0) := by
  have h0 := Real.isLittleO_pow_log_id_atTop (n := n)
  have h1 := (h0.comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero
  have h2 := h1.const_mul ((2 : ℝ) ^ n)
  rw [mul_zero] at h2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [tendsto_Lam.eventually_ge_atTop 0] with N hN using by positivity
  · filter_upwards [tendsto_Lam.eventually_ge_atTop 0,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with N hN h3
    have h4 : (1 : ℝ) ≤ Real.log N := h3
    have h5 : Lam N ≤ 2 * Real.log N := by
      have := Real.eulerMascheroniConstant_lt_two_thirds
      rw [Lam]; linarith
    simp only [Function.comp, id]
    rw [← mul_div_assoc, ← mul_pow]
    gcongr

theorem eventually_Lam_pow_le (n : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, C * Lam N ^ n ≤ N := by
  filter_upwards [(tendsto_Lam_pow_div n).eventually_le_const (by positivity : 0 < 1 / C),
    eventually_gt_atTop 0] with N h h0
  have : (0 : ℝ) < N := by exact_mod_cast h0
  rw [div_le_div_iff₀ this hC] at h
  linarith

theorem eventually_mul_Lam_le (C : ℝ) (hC : 0 < C) : ∀ᶠ N : ℕ in atTop, C * Lam N ≤ √(N : ℝ) := by
  filter_upwards [eventually_Lam_pow_le 2 (C ^ 2) (by positivity)] with N h
  exact Real.le_sqrt_of_sq_le (by rw [mul_pow]; exact h)

/-- The size of `Y` for the spins of the low range. -/
theorem eventually_bigY_le (c M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ (lam : ℝ) (l : ℕ), 0 ≤ lam → lam ≤ c * Lam N → (l : ℝ) ≤ M * √(N : ℝ) * Lam N →
      0 ≤ bigY N lam l ∧ bigY N lam l ≤ (M + 1) ^ 2 * Lam N ^ 2 := by
  filter_upwards [eventually_ge_atTop 1, tendsto_Lam.eventually_ge_atTop 1,
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c] with N h1 h2 h3 lam l l0 l1 l2
  have N0 : (0 : ℝ) < N := by exact_mod_cast h1
  have h3 : c ≤ √(N : ℝ) := h3
  refine ⟨by rw [bigY]; positivity, ?_⟩
  rw [bigY, div_le_iff₀ N0]
  have h4 : (l : ℝ) + lam ≤ (M + 1) * Lam N * √(N : ℝ) := by nlinarith
  calc ((l : ℝ) + lam) ^ 2 ≤ ((M + 1) * Lam N * √(N : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, Real.sq_sqrt N0.le]; ring

end ClosedStringFourPointPositivity23
