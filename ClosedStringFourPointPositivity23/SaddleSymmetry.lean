/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import ClosedStringFourPointPositivity23.Setup

/-!
# High spins: the symmetries of the contour integral

The integrand is conjugated by `θ ↦ -θ` and, for an allowed spin, has period `π`, so the contour
integral is four times the integral of its real part over `[0, π/2]`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial MeasureTheory

/-- The integrand of `contour`. -/
def ctrF (k r N j l : ℕ) (u θ : ℝ) : ℂ :=
  (aeval (Complex.cosh (u + θ * Complex.I)) (Q N r)) ^ k *
    Complex.sinh (u + θ * Complex.I) ^ j *
    Complex.exp (-((l + j : ℕ) : ℂ) * (u + θ * Complex.I))

theorem continuous_ctrF (k r N j l : ℕ) (u : ℝ) : Continuous (ctrF k r N j l u) := by
  have h := (Q N r).continuous_aeval (A := ℂ)
  unfold ctrF
  fun_prop

theorem ctrF_neg (k r N j l : ℕ) (u θ : ℝ) :
    ctrF k r N j l u (-θ) = (starRingEnd ℂ) (ctrF k r N j l u θ) := by
  have e : ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) =
      (starRingEnd ℂ) ((u : ℂ) + (θ : ℂ) * Complex.I) := by
    simp
  have hq : ∀ z : ℂ, aeval ((starRingEnd ℂ) z) (Q N r) = (starRingEnd ℂ) (aeval z (Q N r)) :=
    fun z => aeval_algHom_apply Complex.conjAe.toAlgHom z (Q N r)
  rw [ctrF, ctrF, e, Complex.cosh_conj, Complex.sinh_conj, hq, map_mul, map_mul, map_pow, map_pow,
    ← Complex.exp_conj, map_mul, map_neg, Complex.conj_natCast]

theorem ctrF_add_pi {k r N j l : ℕ} (hl : Allowed k r N l) (u θ : ℝ) :
    ctrF k r N j l u (θ + Real.pi) = ctrF k r N j l u θ := by
  have e : ((u : ℂ) + ((θ + Real.pi : ℝ) : ℂ) * Complex.I) =
      ((u : ℂ) + (θ : ℂ) * Complex.I) + Real.pi * Complex.I := by push_cast; ring
  set w := (u : ℂ) + (θ : ℂ) * Complex.I
  have hc : Complex.cosh (w + Real.pi * Complex.I) = -Complex.cosh w := by
    rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]; simp
  have hs : Complex.sinh (w + Real.pi * Complex.I) = -Complex.sinh w := by
    rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]; simp
  have hq : aeval (-Complex.cosh w) (Q N r) =
      (-1) ^ (N + 1 - 2 * r) * aeval (Complex.cosh w) (Q N r) := by
    have := congrArg (aeval (Complex.cosh w)) (Q_comp_neg N r)
    rw [aeval_comp, map_neg, aeval_X, map_mul, aeval_C] at this
    rw [this]; simp
  have he : Complex.exp (-((l + j : ℕ) : ℂ) * (w + Real.pi * Complex.I)) =
      (-1) ^ (l + j) * Complex.exp (-((l + j : ℕ) : ℂ) * w) := by
    have : -((l + j : ℕ) : ℂ) * (w + Real.pi * Complex.I) =
        ((l + j : ℕ) : ℂ) * -(Real.pi * Complex.I) + -((l + j : ℕ) : ℂ) * w := by ring
    rw [this, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hsign : ((-1 : ℂ) ^ (N + 1 - 2 * r)) ^ k * (-1) ^ j * (-1) ^ (l + j) = 1 := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    refine Even.neg_one_pow ?_
    have := hl.2
    rw [mul_comm] at this
    rw [Nat.even_iff]; omega
  rw [ctrF, ctrF, e, hc, hs, hq, he, neg_pow (Complex.sinh w), mul_pow]
  linear_combination (aeval (Complex.cosh w) (Q N r) ^ k * Complex.sinh w ^ j *
    Complex.exp (-((l + j : ℕ) : ℂ) * w)) * hsign

theorem integral_four {f : ℝ → ℝ} (hf : Continuous f) (h1 : ∀ x, f (-x) = f x)
    (h2 : ∀ x, f (x + Real.pi) = f x) :
    ∫ x in (-Real.pi)..Real.pi, f x = 4 * ∫ x in (0 : ℝ)..(Real.pi / 2), f x := by
  have hi : ∀ a b, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  have a1 : ∫ x in (-Real.pi)..0, f x = ∫ x in (0 : ℝ)..Real.pi, f x := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) f
    simp only [h1, neg_zero] at this
    exact this.symm
  have a2 : ∫ x in (Real.pi / 2)..Real.pi, f x = ∫ x in (0 : ℝ)..(Real.pi / 2), f x := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2) f Real.pi
    have e : ∀ x, f (Real.pi - x) = f x := fun x => by
      rw [← h1 x, ← h2 (-x)]; congr 1; ring
    simp only [e, sub_zero] at this
    rw [this]; congr 1; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) 0) (hi 0 Real.pi), a1,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (Real.pi / 2)) (hi _ Real.pi), a2]
  ring

theorem contour_eq {k r N j l : ℕ} (hl : Allowed k r N l) (u : ℝ) :
    contour k r N j l u = 4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (ctrF k r N j l u θ).re := by
  have hc := continuous_ctrF k r N j l u
  rw [← integral_four (f := fun θ => (ctrF k r N j l u θ).re) (Complex.continuous_re.comp hc)
    (fun x => ?_) (fun x => ?_)]
  · exact (Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)).symm
  · rw [ctrF_neg, Complex.conj_re]
  · rw [ctrF_add_pi hl]

end ClosedStringFourPointPositivity23
