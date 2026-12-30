/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.Setup
public import ClosedStringFourPointPositivity23.HighWeights
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# High spins: contour integrals as coefficients

The contour integral with the factor `(sinh w)^{j+1}` is `π / 2^j` times the `j`-th iterated difference
of the Gegenbauer coefficients for index 1.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial MeasureTheory

theorem integral_exp_circle (c : ℤ) (u : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (c * (u + θ * Complex.I)) =
      if c = 0 then 2 * (Real.pi : ℂ) else 0 := by
  split_ifs with hc
  · subst hc
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, Complex.real_smul]
    push_cast
    ring
  · have hc' : (c : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hc) Complex.I_ne_zero
    have e : ∀ θ : ℝ, Complex.exp (c * (u + θ * Complex.I)) =
        Complex.exp (c * u) * Complex.exp ((c * Complex.I) * θ) := fun θ => by
      rw [← Complex.exp_add]; congr 1; ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc']
    have h2 : Complex.exp (c * Complex.I * (Real.pi : ℝ)) =
        Complex.exp (c * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨c, by push_cast; ring⟩
    rw [h2, sub_self, zero_div, mul_zero]

/-- The contour integral of `contour` for an arbitrary polynomial, before the real part is taken. -/
def circleInt (P : ℝ[X]) (j l : ℕ) (u : ℝ) : ℂ :=
  ∫ θ in (-Real.pi)..Real.pi, aeval (Complex.cosh (u + θ * Complex.I)) P *
      Complex.sinh (u + θ * Complex.I) ^ j * Complex.exp (-((l + j : ℕ) : ℂ) * (u + θ * Complex.I))

theorem contour_eq_circleInt (k r N j l : ℕ) (u : ℝ) :
    contour k r N j l u = (circleInt (Q N r ^ k) j l u).re := by
  simp only [contour, circleInt, map_pow]

theorem continuous_circleInt (P : ℝ[X]) (j l : ℕ) (u : ℝ) :
    Continuous fun θ : ℝ => aeval (Complex.cosh (u + θ * Complex.I)) P *
      Complex.sinh (u + θ * Complex.I) ^ j *
      Complex.exp (-((l + j : ℕ) : ℂ) * (u + θ * Complex.I)) := by
  have hP : Continuous fun z : ℂ => aeval z P := Polynomial.continuous_aeval P
  have hw : Continuous fun θ : ℝ => (u : ℂ) + θ * Complex.I := by fun_prop
  exact ((hP.comp (Complex.continuous_cosh.comp hw)).mul
    ((Complex.continuous_sinh.comp hw).pow j)).mul
      (Complex.continuous_exp.comp (continuous_const.mul hw))

theorem circleInt_succ (P : ℝ[X]) (j l : ℕ) (u : ℝ) :
    circleInt P (j + 1) l u = (circleInt P j l u - circleInt P j (l + 2) u) / 2 := by
  have hi := fun l => (continuous_circleInt P j l u).intervalIntegrable (μ := volume) (-Real.pi) Real.pi
  rw [circleInt, circleInt, circleInt, ← intervalIntegral.integral_sub (hi _) (hi _),
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  generalize (u : ℂ) + θ * Complex.I = w
  have e1 : Complex.exp (-((l + (j + 1) : ℕ) : ℂ) * w) =
      Complex.exp (-((l + j : ℕ) : ℂ) * w) * Complex.exp (-w) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp (-((l + 2 + j : ℕ) : ℂ) * w) =
      Complex.exp (-((l + j : ℕ) : ℂ) * w) * (Complex.exp (-w) * Complex.exp (-w)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have e3 : Complex.exp w * Complex.exp (-w) = 1 := by rw [← Complex.exp_add]; simp
  rw [e1, e2, pow_succ]
  generalize Complex.sinh w ^ j = S
  rw [Complex.sinh]
  linear_combination (aeval (Complex.cosh w) P * S * Complex.exp (-((l + j : ℕ) : ℂ) * w)) / 2 * e3

theorem aeval_geg_one_mul_sinh (w : ℂ) (m : ℕ) :
    aeval (Complex.cosh w) (geg 1 m) * Complex.sinh w = Complex.sinh (((m : ℂ) + 1) * w) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp [geg]
    | 1 =>
      have : ((1 : ℕ) : ℂ) + 1 = 2 := by norm_num
      rw [this, Complex.sinh_two_mul]
      simp [geg]
      ring
    | n + 2 =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have hn : (n : ℝ) + 2 ≠ 0 := by positivity
      have e : geg 1 (n + 2) = 2 * X * geg 1 (n + 1) - geg 1 n := by
        have a1 : 2 * ((n : ℝ) + 1 + 1) / ((n : ℝ) + 2) = 2 := by field_simp; ring
        have a2 : ((n : ℝ) + 2 * 1) / ((n : ℝ) + 2) = 1 := by field_simp
        rw [geg, a1, a2, C_1, one_mul]
        congr 1
      have e2 : Complex.sinh ((((n + 2 : ℕ) : ℂ) + 1) * w) =
          2 * Complex.cosh w * Complex.sinh ((((n + 1 : ℕ) : ℂ) + 1) * w) -
            Complex.sinh (((n : ℂ) + 1) * w) := by
        have b1 : (((n + 2 : ℕ) : ℂ) + 1) * w = ((n : ℂ) + 2) * w + w := by push_cast; ring
        have b2 : ((n : ℂ) + 1) * w = ((n : ℂ) + 2) * w - w := by ring
        have b3 : (((n + 1 : ℕ) : ℂ) + 1) * w = ((n : ℂ) + 2) * w := by push_cast; ring
        rw [b1, b2, b3, Complex.sinh_add, Complex.sinh_sub]
        ring
      rw [e2, ← h1, ← h0, e]
      simp only [map_sub, map_mul, aeval_X, map_ofNat]
      ring

theorem circleInt_one (P : ℝ[X]) (l : ℕ) (u : ℝ) :
    circleInt P 1 l u = ((Real.pi * (gegBasis 1 one_pos).repr P l : ℝ) : ℂ) := by
  obtain ⟨c, rfl⟩ := (gegBasis 1 one_pos).repr.symm.surjective P
  induction c using Finsupp.induction_linear with
  | zero => simp [circleInt]
  | add p q hp hq =>
    have hi := fun P => (continuous_circleInt P 1 l u).intervalIntegrable (μ := volume) (-Real.pi) Real.pi
    have e : circleInt ((gegBasis 1 one_pos).repr.symm (p + q)) 1 l u =
        circleInt ((gegBasis 1 one_pos).repr.symm p) 1 l u +
          circleInt ((gegBasis 1 one_pos).repr.symm q) 1 l u := by
      rw [circleInt, circleInt, circleInt, ← intervalIntegral.integral_add (hi _) (hi _)]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [map_add]
      ring
    rw [e, hp, hq]
    simp only [LinearEquiv.apply_symm_apply, Finsupp.add_apply]
    push_cast
    ring
  | single m a =>
    have h : ∀ θ : ℝ, aeval (Complex.cosh (u + θ * Complex.I))
        ((gegBasis 1 one_pos).repr.symm (Finsupp.single m a)) *
        Complex.sinh (u + θ * Complex.I) ^ 1 *
        Complex.exp (-((l + 1 : ℕ) : ℂ) * (u + θ * Complex.I)) =
        (a / 2) * Complex.exp (((m : ℤ) - l : ℤ) * (u + θ * Complex.I)) -
        (a / 2) * Complex.exp ((-(m : ℤ) - l - 2 : ℤ) * (u + θ * Complex.I)) := by
      intro θ
      generalize (u : ℂ) + θ * Complex.I = w
      rw [Module.Basis.repr_symm_single, gegBasis_apply, map_smul, pow_one, smul_mul_assoc,
        aeval_geg_one_mul_sinh, Complex.sinh, Algebra.smul_def, Complex.coe_algebraMap]
      have a1 : Complex.exp (((m : ℤ) - l : ℤ) * w) =
          Complex.exp (((m : ℂ) + 1) * w) * Complex.exp (-((l + 1 : ℕ) : ℂ) * w) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have a2 : Complex.exp ((-(m : ℤ) - l - 2 : ℤ) * w) =
          Complex.exp (-(((m : ℂ) + 1) * w)) * Complex.exp (-((l + 1 : ℕ) : ℂ) * w) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [a1, a2]
      ring
    have hc : ∀ c : ℤ, IntervalIntegrable (fun θ : ℝ => (a / 2 : ℂ) *
        Complex.exp (c * (u + θ * Complex.I))) volume (-Real.pi) Real.pi := fun c =>
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [circleInt, intervalIntegral.integral_congr fun θ _ => h θ,
      intervalIntegral.integral_sub (hc _) (hc _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_exp_circle, integral_exp_circle,
      LinearEquiv.apply_symm_apply, Finsupp.single_apply]
    have h2 : ¬ (-(m : ℤ) - l - 2 = 0) := by omega
    rw [ite_eq_right h2]
    by_cases hm : m = l
    · subst hm
      rw [ite_eq_left (by omega), ite_eq_left rfl]
      push_cast
      ring
    · rw [ite_eq_right (by omega), ite_eq_right hm]
      simp

theorem circleInt_eq (P : ℝ[X]) (j l : ℕ) (u : ℝ) :
    circleInt P (j + 1) l u =
      ((Real.pi / 2 ^ j * stepDiff^[j] (fun i => (gegBasis 1 one_pos).repr P i) l : ℝ) : ℂ) := by
  induction j generalizing l with
  | zero => rw [circleInt_one]; simp
  | succ j ih =>
    rw [circleInt_succ, ih, ih, Function.iterate_succ_apply', stepDiff, pow_succ]
    push_cast
    ring

end ClosedStringFourPointPositivity23
