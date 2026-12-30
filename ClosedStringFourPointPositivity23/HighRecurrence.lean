/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.HighIndex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# High spins: spins close to the top

With `v = e^{-w}` the contour integral for a spin `l` up to the top spin `L = k (N + 1 - 2r)` is a
positive multiple of the coefficient of `v^{L - l}` in the polynomial
`∏_i (1 - 2 x_i v + v²)^k (1 - v²)^j`, `x_i = (N - 2i)/N`. The logarithmic derivative of this polynomial
gives a recurrence for the coefficients of the even powers. If `k ≥ 1`, `r ≥ 1`, `N ≥ 2r` and
`j + 2r + 3 ≤ N / 12`, the terms of the recurrence satisfy the two bounds under which
`growth_of_recurrence` makes the coefficients of `v^{2q}` positive for `q ≤ k N / 160`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology MeasureTheory

/-! ## 1. The generating polynomial -/

/-- The polynomial `∏_i (1 - 2 x_i v + v²)^k (1 - v²)^j` with `x_i = (N - 2i)/N`, `r ≤ i ≤ N - r`. -/
def topPoly (k r N j : ℕ) : ℝ[X] :=
  (∏ i ∈ Finset.Icc r (N - r), (1 - C (2 * (((N : ℝ) - 2 * (i : ℝ)) / (N : ℝ))) * X + X ^ 2)) ^ k *
    (1 - X ^ 2) ^ j

theorem aeval_Q_cosh (r N : ℕ) (w : ℂ) :
    aeval (Complex.cosh w) (Q N r) = (Complex.exp w / 2) ^ (N + 1 - 2 * r) *
      aeval (Complex.exp (-w))
        (∏ i ∈ Finset.Icc r (N - r),
          (1 - C (2 * (((N : ℝ) - 2 * (i : ℝ)) / (N : ℝ))) * X + X ^ 2) : ℝ[X]) := by
  have hcard : (Finset.Icc r (N - r)).card = N + 1 - 2 * r := by rw [Nat.card_Icc]; omega
  rw [← hcard, ← Finset.prod_const, Q, map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e3 : Complex.exp w * Complex.exp (-w) = 1 := by rw [← Complex.exp_add]; simp
  simp only [map_sub, map_add, map_mul, map_one, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap,
    Complex.cosh]
  generalize ((N : ℝ) - 2 * (i : ℝ)) / (N : ℝ) = x
  push_cast
  linear_combination ((x : ℂ) - Complex.exp (-w) / 2) * e3

theorem contour_eq_coeff (k r N j l : ℕ) (hl : l ≤ k * (N + 1 - 2 * r)) (u : ℝ) :
    contour k r N j l u = 2 * Real.pi / 2 ^ (k * (N + 1 - 2 * r) + j) *
      (topPoly k r N j).coeff (k * (N + 1 - 2 * r) - l) := by
  set D := k * (N + 1 - 2 * r) with hDdef
  set F := topPoly k r N j with hF
  have hpt : ∀ θ : ℝ, aeval (Complex.cosh (u + θ * Complex.I)) (Q N r ^ k) *
      Complex.sinh (u + θ * Complex.I) ^ j *
      Complex.exp (-((l + j : ℕ) : ℂ) * (u + θ * Complex.I)) =
      ∑ n ∈ Finset.range (F.natDegree + 1), ((F.coeff n / 2 ^ (D + j) : ℝ) : ℂ) *
        Complex.exp (((D : ℤ) - l - n : ℤ) * (u + θ * Complex.I)) := by
    intro θ
    generalize (u : ℂ) + θ * Complex.I = w
    have e3 : Complex.exp w * Complex.exp (-w) = 1 := by rw [← Complex.exp_add]; simp
    have hs : Complex.sinh w = Complex.exp w / 2 * (1 - Complex.exp (-w) ^ 2) := by
      rw [Complex.sinh]; linear_combination (Complex.exp (-w) / 2) * e3
    have hFv : aeval (Complex.exp (-w)) F = ∑ n ∈ Finset.range (F.natDegree + 1),
        (F.coeff n : ℂ) * Complex.exp (-w) ^ n := by
      rw [aeval_eq_sum_range]
      exact Finset.sum_congr rfl fun n _ => by rw [Algebra.smul_def, Complex.coe_algebraMap]
    have h1 : aeval (Complex.cosh w) (Q N r ^ k) * Complex.sinh w ^ j =
        (Complex.exp w / 2) ^ (D + j) * aeval (Complex.exp (-w)) F := by
      rw [map_pow, aeval_Q_cosh, hs, hF, topPoly, map_mul, map_pow, map_pow, map_sub, map_one,
        map_pow, aeval_X, hDdef]
      generalize aeval (Complex.exp (-w)) (∏ i ∈ Finset.Icc r (N - r),
        (1 - C (2 * (((N : ℝ) - 2 * (i : ℝ)) / (N : ℝ))) * X + X ^ 2) : ℝ[X]) = P
      rw [mul_pow, mul_pow]
      ring
    rw [h1, hFv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h2 : Complex.exp (((D : ℤ) - l - n : ℤ) * w) = Complex.exp w ^ (D + j) *
        Complex.exp (-w) ^ n * Complex.exp (-((l + j : ℕ) : ℂ) * w) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [h2, div_pow]
    push_cast
    ring
  have hc : ∀ (a : ℝ) (c : ℤ), IntervalIntegrable (fun θ : ℝ => (a : ℂ) *
      Complex.exp (c * (u + θ * Complex.I))) volume (-Real.pi) Real.pi := fun a c =>
    Continuous.intervalIntegrable (by fun_prop) _ _
  have key : circleInt (Q N r ^ k) j l u =
      ((2 * Real.pi / 2 ^ (D + j) * F.coeff (D - l) : ℝ) : ℂ) := by
    rw [circleInt, intervalIntegral.integral_congr fun θ _ => hpt θ,
      intervalIntegral.integral_finsetSum fun n _ => hc _ _]
    simp only [intervalIntegral.integral_const_mul, integral_exp_circle]
    rw [Finset.sum_eq_single (D - l)]
    · rw [ite_eq_left (by omega)]
      push_cast
      ring
    · intro n _ hn
      rw [ite_eq_right (by omega), mul_zero]
    · intro hn
      rw [Finset.mem_range, not_lt] at hn
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  rw [contour_eq_circleInt, key, Complex.ofReal_re]

/-! ## 2. The recurrence from the logarithmic derivative -/

/-- The identity `v F'(v) = F(v) A(v)`. If `F` is a unit, it says that `A` is the logarithmic
derivative `v F'(v) / F(v)`. -/
def IsLogDer (F A : PowerSeries ℝ) : Prop := PowerSeries.X * PowerSeries.derivative F = F * A

theorem IsLogDer.mul {F G A B : PowerSeries ℝ} (hF : IsLogDer F A) (hG : IsLogDer G B) :
    IsLogDer (F * G) (A + B) := by
  unfold IsLogDer at *
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination G * hF + F * hG

theorem isLogDer_one : IsLogDer 1 0 := by
  simp [IsLogDer]

theorem IsLogDer.pow {F A : PowerSeries ℝ} (hF : IsLogDer F A) (n : ℕ) :
    IsLogDer (F ^ n) (n • A) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact isLogDer_one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact ih.mul hF

theorem IsLogDer.prod {ι : Type} (s : Finset ι) (F A : ι → PowerSeries ℝ)
    (h : ∀ i ∈ s, IsLogDer (F i) (A i)) : IsLogDer (∏ i ∈ s, F i) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isLogDer_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsLogDer.recurrence {F A : PowerSeries ℝ} (h : IsLogDer F A)
    (h0 : PowerSeries.coeff 0 A = 0) (n : ℕ) :
    (n : ℝ) * PowerSeries.coeff n F =
      ∑ m ∈ Finset.range n, PowerSeries.coeff (m + 1) A * PowerSeries.coeff (n - 1 - m) F := by
  have h1 := congrArg (PowerSeries.coeff n) h
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm F A,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ'] at h1
    simp only [h0, zero_mul, add_zero] at h1
    push_cast
    rw [mul_comm, h1]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 2
    congr 1
    omega

theorem isLogDer_quadratic (x : ℝ) :
    IsLogDer ((1 - C (2 * x) * X + X ^ 2 : ℝ[X]) : PowerSeries ℝ)
      (PowerSeries.mk fun h => if h = 0 then 0 else -2 * (Chebyshev.T ℝ (h : ℤ)).eval x) := by
  set A : PowerSeries ℝ :=
    PowerSeries.mk fun h => if h = 0 then 0 else -2 * (Chebyshev.T ℝ (h : ℤ)).eval x with hA
  have hA0 : PowerSeries.coeff 0 A = 0 := by simp [hA]
  have hAs : ∀ n : ℕ, PowerSeries.coeff (n + 1) A = -2 * (Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ)).eval x := by
    intro n; rw [hA, PowerSeries.coeff_mk, ite_eq_right (by omega)]
  have hL : PowerSeries.X * PowerSeries.derivative
      ((1 - C (2 * x) * X + X ^ 2 : ℝ[X]) : PowerSeries ℝ) =
      PowerSeries.X * (PowerSeries.C (-2 * x) + PowerSeries.X * PowerSeries.C 2) := by
    rw [PowerSeries.derivative_coe]
    congr 1
    have : derivative (1 - C (2 * x) * X + X ^ 2 : ℝ[X]) = C (-2 * x) + X * C 2 := by
      refine Polynomial.funext fun y => ?_
      simp only [derivative_add, derivative_sub, derivative_one, derivative_mul, derivative_C,
        derivative_X, derivative_X_pow, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow,
        eval_zero, eval_one]
      push_cast
      ring
    rw [this]
    simp
    exact mul_comm _ _
  have hR : ((1 - C (2 * x) * X + X ^ 2 : ℝ[X]) : PowerSeries ℝ) * A =
      A + PowerSeries.X * (PowerSeries.C (-2 * x) * A) + PowerSeries.X * (PowerSeries.X * A) := by
    have : ((1 - C (2 * x) * X + X ^ 2 : ℝ[X]) : PowerSeries ℝ) =
        1 + PowerSeries.X * PowerSeries.C (-2 * x) + PowerSeries.X * PowerSeries.X := by
      have e : (1 - C (2 * x) * X + X ^ 2 : ℝ[X]) = 1 + X * C (-2 * x) + X * X := by
        refine Polynomial.funext fun y => ?_
        simp
        ring
      rw [e]
      simp
    rw [this]
    ring
  unfold IsLogDer
  rw [hL, hR]
  ext n
  match n with
  | 0 =>
    have hA0' : PowerSeries.constantCoeff A = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hA0
    simp [hA0']
  | 1 =>
    rw [map_add, map_add]
    simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, hA0, hAs 0, map_add,
      PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_C]
    simp
  | n + 2 =>
    rw [map_add, map_add]
    simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, hAs, map_add]
    cases n with
    | zero =>
      have : (Chebyshev.T ℝ ((0 + 1 + 1 : ℕ) : ℤ)).eval x = 2 * x ^ 2 - 1 := by
        have e : ((0 + 1 + 1 : ℕ) : ℤ) = 2 := by norm_num
        rw [e, Chebyshev.T_two]; simp
      rw [this, hA0]
      simp [PowerSeries.coeff_C]
      ring
    | succ n =>
      have e : ((n + 1 + 1 + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 2 := by push_cast; ring
      have e' : ((n + 1 + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [hAs, e, Chebyshev.T_add_two, e']
      simp
      ring

theorem isLogDer_one_sub_sq :
    IsLogDer ((1 - X ^ 2 : ℝ[X]) : PowerSeries ℝ)
      (PowerSeries.mk fun h => if h = 0 ∨ h % 2 = 1 then 0 else -2) := by
  set A : PowerSeries ℝ := PowerSeries.mk fun h => if h = 0 ∨ h % 2 = 1 then 0 else -2 with hA
  have hL : PowerSeries.X * PowerSeries.derivative ((1 - X ^ 2 : ℝ[X]) : PowerSeries ℝ) =
      PowerSeries.X * (PowerSeries.X * PowerSeries.C (-2)) := by
    rw [PowerSeries.derivative_coe]
    congr 1
    have : derivative (1 - X ^ 2 : ℝ[X]) = X * C (-2) := by
      refine Polynomial.funext fun y => ?_
      simp only [derivative_sub, derivative_one, derivative_X_pow, eval_sub, eval_mul, eval_C,
        eval_X, eval_pow, eval_zero]
      push_cast
      ring
    rw [this]
    simp
    exact mul_comm _ _
  have hR : ((1 - X ^ 2 : ℝ[X]) : PowerSeries ℝ) * A =
      A - PowerSeries.X * (PowerSeries.X * A) := by
    have : ((1 - X ^ 2 : ℝ[X]) : PowerSeries ℝ) = 1 - PowerSeries.X * PowerSeries.X := by
      rw [pow_two]; simp
    rw [this]
    ring
  unfold IsLogDer
  rw [hL, hR]
  ext n
  match n with
  | 0 => simp [hA]
  | 1 => simp [hA, PowerSeries.coeff_succ_X_mul]
  | n + 2 =>
    rw [map_sub]
    simp only [PowerSeries.coeff_succ_X_mul, hA, PowerSeries.coeff_mk, PowerSeries.coeff_C]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 : ¬ n = 0 := by omega
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · simp [h1, h]
      · have h2 : (n + 2) % 2 = 1 := by omega
        simp [h1, h, h2]

/-- For `h ≥ 1`, half the coefficient of `v^{2h}` in the logarithmic derivative `v F'(v) / F(v)`
of the generating polynomial `F = topPoly k r N j`. In the written proof this is `k S_h - j`. -/
def topLog (k r N j h : ℕ) : ℝ :=
  -(k * ∑ i ∈ Finset.Icc r (N - r),
    (Chebyshev.T ℝ ((2 * h : ℕ) : ℤ)).eval (((N : ℝ) - 2 * (i : ℝ)) / (N : ℝ))) - j

theorem sum_T_odd (r N h : ℕ) (hh : h % 2 = 1) :
    ∑ i ∈ Finset.Icc r (N - r),
      (Chebyshev.T ℝ (h : ℤ)).eval (((N : ℝ) - 2 * (i : ℝ)) / (N : ℝ)) = 0 := by
  have hs : ∑ i ∈ Finset.Icc r (N - r),
      (Chebyshev.T ℝ (h : ℤ)).eval (((N : ℝ) - 2 * (i : ℝ)) / (N : ℝ)) =
      ∑ i ∈ Finset.Icc r (N - r),
        -(Chebyshev.T ℝ (h : ℤ)).eval (((N : ℝ) - 2 * (i : ℝ)) / (N : ℝ)) := by
    refine Finset.sum_nbij' (N - ·) (N - ·) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have e : ((N : ℝ) - 2 * ((N - j : ℕ) : ℝ)) / (N : ℝ) = -(((N : ℝ) - 2 * (j : ℝ)) / (N : ℝ)) := by
        rw [Nat.cast_sub (by omega)]; ring
      rw [e, Chebyshev.T_eval_neg]
      have : Odd (h : ℤ) := by exact_mod_cast Nat.odd_iff.2 hh
      rw [Int.negOnePow_odd _ this]
      simp
  rw [Finset.sum_neg_distrib] at hs
  linarith

theorem sum_range_two_mul (f : ℕ → ℝ) (q : ℕ) :
    ∑ h ∈ Finset.range (2 * q), f h = ∑ h ∈ Finset.range q, (f (2 * h) + f (2 * h + 1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem topPoly_recurrence (k r N j q : ℕ) :
    (q : ℝ) * (topPoly k r N j).coeff (2 * q) =
      ∑ h ∈ Finset.range q, topLog k r N j (h + 1) * (topPoly k r N j).coeff (2 * (q - 1 - h)) := by
  have h1 := ((IsLogDer.prod (Finset.Icc r (N - r))
    (fun i => ((1 - C (2 * (((N : ℝ) - 2 * (i : ℝ)) / (N : ℝ))) * X + X ^ 2 : ℝ[X]) : PowerSeries ℝ))
    _ fun i _ => isLogDer_quadratic _).pow k).mul (isLogDer_one_sub_sq.pow j)
  obtain ⟨A, hA⟩ : ∃ A : PowerSeries ℝ, A = (k • ∑ i ∈ Finset.Icc r (N - r),
      PowerSeries.mk fun h => if h = 0 then 0 else
        -2 * (Chebyshev.T ℝ (h : ℤ)).eval (((N : ℝ) - 2 * (i : ℝ)) / (N : ℝ))) +
      j • PowerSeries.mk fun h => if h = 0 ∨ h % 2 = 1 then 0 else -2 := ⟨_, rfl⟩
  rw [← hA] at h1
  have hF : (∏ i ∈ Finset.Icc r (N - r),
      ((1 - C (2 * (((N : ℝ) - 2 * (i : ℝ)) / (N : ℝ))) * X + X ^ 2 : ℝ[X]) : PowerSeries ℝ)) ^ k *
      ((1 - X ^ 2 : ℝ[X]) : PowerSeries ℝ) ^ j = (topPoly k r N j : PowerSeries ℝ) := by
    rw [topPoly, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_pow]
    congr 2
    exact (map_prod Polynomial.coeToPowerSeries.ringHom _ _).symm
  rw [hF] at h1
  have hAc : ∀ h : ℕ, PowerSeries.coeff h A = (k : ℝ) * ∑ i ∈ Finset.Icc r (N - r),
      (if h = 0 then 0 else -2 * (Chebyshev.T ℝ (h : ℤ)).eval (((N : ℝ) - 2 * (i : ℝ)) / (N : ℝ))) +
      (j : ℝ) * (if h = 0 ∨ h % 2 = 1 then 0 else -2) := by
    intro h
    rw [hA, map_add, map_nsmul, map_nsmul, map_sum, nsmul_eq_mul, nsmul_eq_mul]
    simp only [PowerSeries.coeff_mk]
  have hodd : ∀ h : ℕ, PowerSeries.coeff (2 * h + 1) A = 0 := by
    intro h
    have e1 : ¬ (2 * h + 1 = 0) := by omega
    have e2 : (2 * h + 1) % 2 = 1 := by omega
    rw [hAc]
    simp only [e1, e2, ite_false, or_true, ite_true, mul_zero, add_zero]
    rw [← Finset.mul_sum, sum_T_odd r N _ e2, mul_zero, mul_zero]
  have heven : ∀ h : ℕ, PowerSeries.coeff (2 * h + 1 + 1) A = 2 * topLog k r N j (h + 1) := by
    intro h
    have e1 : ¬ (2 * h + 1 + 1 = 0 ∨ (2 * h + 1 + 1) % 2 = 1) := by omega
    have e2 : ¬ (2 * h + 1 + 1 = 0) := by omega
    rw [hAc]
    rw [ite_eq_right e1]
    simp only [e2, ite_false]
    rw [← Finset.mul_sum, topLog, show 2 * (h + 1) = 2 * h + 1 + 1 by ring]
    generalize ∑ i ∈ Finset.Icc r (N - r), (Chebyshev.T ℝ ((2 * h + 1 + 1 : ℕ) : ℤ)).eval
      (((N : ℝ) - 2 * (i : ℝ)) / (N : ℝ)) = S
    ring
  have h2 := h1.recurrence (by rw [hAc]; simp) (2 * q)
  rw [sum_range_two_mul] at h2
  simp only [hodd, heven, zero_mul, zero_add, Polynomial.coeff_coe] at h2
  have h3 : ∀ h : ℕ, 2 * q - 1 - (2 * h + 1) = 2 * (q - 1 - h) := fun h => by omega
  simp only [h3, mul_assoc] at h2
  rw [← Finset.mul_sum] at h2
  push_cast at h2
  linarith

/-! ## 3. Growth -/

/-- The induction of Section 2.2 of the written proof, for an abstract recurrence. It carries a bound
on the sum of the earlier terms instead of the ratio of successive terms. -/
theorem growth_of_recurrence (G A : ℕ → ℝ) (B : ℝ) (hG : G 0 = 1)
    (hA1 : B / 4 ≤ A 1) (hA : ∀ h, 1 ≤ h → -(2 * B) ≤ A h)
    (hrec : ∀ q : ℕ, (q : ℝ) * G q = ∑ h ∈ Finset.range q, A (h + 1) * G (q - 1 - h)) (hB : 0 ≤ B) :
    ∀ q : ℕ, (q : ℝ) ≤ B / 160 →
      0 < G q ∧ ∑ m ∈ Finset.range q, G m ≤ G q / 19 ∧ ∀ m < q, 0 < G m := by
  intro q
  induction q with
  | zero => intro _; rw [hG]; simp
  | succ q ih =>
    intro hq
    push_cast at hq
    obtain ⟨h1, h2, h3⟩ := ih (by linarith)
    have hr := hrec (q + 1)
    rw [Finset.sum_range_succ'] at hr
    have hq0 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have e : ∑ h ∈ Finset.range q, G (q + 1 - 1 - (h + 1)) = ∑ m ∈ Finset.range q, G m := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [Finset.mem_range] at hh
      congr 1; omega
    have h4 : -(2 * B) * (G q / 19) ≤
        ∑ h ∈ Finset.range q, A (h + 1 + 1) * G (q + 1 - 1 - (h + 1)) := by
      have h5 : -(2 * B) * ∑ m ∈ Finset.range q, G m ≤
          ∑ h ∈ Finset.range q, A (h + 1 + 1) * G (q + 1 - 1 - (h + 1)) := by
        rw [← e, Finset.mul_sum]
        refine Finset.sum_le_sum fun h hh => ?_
        rw [Finset.mem_range] at hh
        exact mul_le_mul_of_nonneg_right (hA _ (by omega)) (h3 _ (by omega)).le
      nlinarith
    have h6 : B / 4 * G q ≤ A (0 + 1) * G (q + 1 - 1 - 0) := by
      rw [zero_add, Nat.add_sub_cancel, Nat.sub_zero]
      exact mul_le_mul_of_nonneg_right hA1 h1.le
    push_cast at hr
    simp only [Nat.add_sub_cancel, zero_add, Nat.sub_zero] at hr h4 h6
    have h7 : 20 * ((q : ℝ) + 1) * G q ≤ ((q : ℝ) + 1) * G (q + 1) := by
      rw [hr]
      have : 20 * ((q : ℝ) + 1) * G q ≤ B / 8 * G q :=
        mul_le_mul_of_nonneg_right (by linarith) h1.le
      nlinarith [mul_nonneg hB h1.le]
    have h8 : 20 * G q ≤ G (q + 1) := by
      refine le_of_mul_le_mul_left ?_ hq0
      linarith
    refine ⟨by linarith, ?_, fun m hm => ?_⟩
    · rw [Finset.sum_range_succ]; linarith
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | rfl
      · exact h3 m h
      · exact h1

theorem sum_sq_nodes (N : ℝ) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (N - 2 * (i : ℝ)) ^ 2 =
    (n + 1) * N ^ 2 - 2 * N * n * (n + 1) + 2 / 3 * n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem abs_node_le {N i : ℕ} (hN : 1 ≤ N) (hi : i ≤ N) :
    |((N : ℝ) - 2 * (i : ℝ)) / (N : ℝ)| ≤ 1 := by
  have h1 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (i : ℝ) ≤ N := by exact_mod_cast hi
  have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [abs_div, abs_of_pos h1, div_le_one h1, abs_le]
  constructor <;> linarith

theorem topLog_ge (k r N j h : ℕ) (hr : 1 ≤ r) (hN : 2 * r ≤ N) :
    -((k : ℝ) * N + j) ≤ topLog k r N j h := by
  have h1 : ∑ i ∈ Finset.Icc r (N - r),
      (Chebyshev.T ℝ ((2 * h : ℕ) : ℤ)).eval (((N : ℝ) - 2 * (i : ℝ)) / (N : ℝ)) ≤ N := by
    calc _ ≤ ∑ _i ∈ Finset.Icc r (N - r), (1 : ℝ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_Icc] at hi
          exact (abs_le.1 (Chebyshev.abs_eval_T_real_le_one _
            (abs_node_le (by omega) (by omega)))).2
      _ ≤ N := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          exact_mod_cast (by omega : N - r + 1 - r ≤ N)
  have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k)
  rw [topLog]
  linarith

theorem topLog_one_ge (k r N j : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) (hN : 2 * r ≤ N)
    (hj : (j : ℝ) + 2 * r + 3 ≤ N / 12) : (k : ℝ) * N / 4 ≤ topLog k r N j 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e : ∀ i : ℕ, (Chebyshev.T ℝ ((2 * 1 : ℕ) : ℤ)).eval (((N : ℝ) - 2 * (i : ℝ)) / (N : ℝ)) =
      2 / (N : ℝ) ^ 2 * ((N : ℝ) - 2 * (i : ℝ)) ^ 2 - 1 := by
    intro i
    have : ((2 * 1 : ℕ) : ℤ) = 2 := by norm_num
    rw [this, Chebyshev.T_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one, div_pow]
    ring
  have h1 : ∑ i ∈ Finset.Icc r (N - r), ((N : ℝ) - 2 * (i : ℝ)) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), ((N : ℝ) - 2 * (i : ℝ)) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => sq_nonneg _
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]
    omega
  rw [sum_sq_nodes] at h1
  have hcard : (((Finset.Icc r (N - r)).card : ℕ) : ℝ) = N + 1 - 2 * r := by
    rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)]
    push_cast; ring
  have h2 : ∑ i ∈ Finset.Icc r (N - r),
      (Chebyshev.T ℝ ((2 * 1 : ℕ) : ℤ)).eval (((N : ℝ) - 2 * (i : ℝ)) / (N : ℝ)) ≤
      -((N : ℝ) / 4 + j) := by
    simp only [e]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / (N : ℝ) ^ 2)
    have h4 : 2 / (N : ℝ) ^ 2 * (((N : ℝ) + 1) * N ^ 2 - 2 * N * N * (N + 1) +
        2 / 3 * N * (N + 1) * (2 * N + 1)) = 2 / 3 * N + 2 + 4 / 3 * (1 / N) := by
      field_simp; ring
    have h5 : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one hN0]; exact hN1
    rw [h4] at h3
    linarith
  have h6 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) k)
  have h7 : (j : ℝ) ≤ k * j := le_mul_of_one_le_left (Nat.cast_nonneg j) hk1
  rw [topLog]
  linarith

theorem topPoly_coeff_zero (k r N j : ℕ) : (topPoly k r N j).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, topPoly, eval_mul, eval_pow, eval_pow, eval_prod]
  simp

end ClosedStringFourPointPositivity23
