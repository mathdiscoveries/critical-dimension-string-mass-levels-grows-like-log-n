/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.Setup
public import ClosedStringFourPointPositivity23.SaddleStirling
public import ClosedStringFourPointPositivity23.SaddleGeometry
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# High spins: the residue polynomial against its exponent

On the segment `w = u + iθ`, `0 ≤ θ ≤ π/2`, `u > 0`, the value `Q_{N,r}(cosh w)` is written as `exp
(N Ξ(w) + error)`. The error, normalised to vanish at `θ = 0`, is compared with a few explicit
terms from the ends of the sum over the zeros.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Complex

/-- The logarithm of the factor `cosh w - (N - 2i)/N`. -/
def lg (N : ℕ) (u θ : ℝ) (i : ℕ) : ℂ := log (ec u θ - (((N : ℝ) - 2 * i) / N : ℝ))

/-- The error in the exponent of `Q_{N,r}(cosh w)`, before normalisation. -/
def rawErr (N r : ℕ) (u θ : ℝ) : ℂ := ∑ i ∈ Finset.Icc r (N - r), lg N u θ i - N * Xi u θ

/-- The trapezoid sum over all zeros `(N - 2i)/N`, `0 ≤ i ≤ N`. -/
theorem trapezoid_all {N : ℕ} (hN : 0 < N) {u θ : ℝ} (hu : 0 < u) (h0 : 0 ≤ θ)
    (h1 : θ ≤ Real.pi / 2) :
    ‖∑ i ∈ Finset.range (N + 1), lg N u θ i - (lg N u θ 0 + lg N u θ N) / 2 - N * Xi u θ + N‖ ≤
      Real.pi / (N * (Real.cosh u - 1)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hε : 0 < Real.cosh u - 1 := by linarith [one_lt_cosh_of_pos hu]
  have e0 : ∀ t : ℝ, ec u θ - 1 + (t : ℂ) = ec u θ - ((1 - t : ℝ) : ℂ) := by
    intro t; push_cast; ring
  have h := norm_sum_trapErr_le (ec u θ - 1) (2 / N) (Real.cosh u - 1) (by positivity) hε N
    (fun t ht => by rw [e0]; exact ec_sub_mem_slitPlane hu h0 h1 (by linarith [ht.1]))
    (fun t ht => by rw [e0]; exact le_norm_ec_sub h0 h1 (by linarith [ht.1]))
  have e1 : ∀ i : ℕ, ec u θ - 1 + ((i * (2 / N) : ℝ) : ℂ) =
      ec u θ - (((N : ℝ) - 2 * i) / N : ℝ) := by
    intro i; rw [e0]; congr 2; field_simp
  set A : ℕ → ℂ := fun i =>
    (ec u θ - (((N : ℝ) - 2 * i) / N : ℝ)) * lg N u θ i - (ec u θ - (((N : ℝ) - 2 * i) / N : ℝ))
    with hA
  have e2 : ∀ i : ℕ, trapErr (ec u θ - 1 + ((i * (2 / N) : ℝ) : ℂ)) (2 / N) =
      1 / N * (lg N u θ i + lg N u θ (i + 1)) - (A (i + 1) - A i) := by
    intro i
    have e3 : ec u θ - 1 + ((i * (2 / N) : ℝ) : ℂ) + ((2 / N : ℝ) : ℂ) =
        ec u θ - (((N : ℝ) - 2 * (i + 1 : ℕ)) / N : ℝ) := by
      rw [← e1 (i + 1)]; push_cast; ring
    rw [trapErr, e3, e1, hA]
    simp only [lg]
    push_cast
    ring
  have e4 : ∑ i ∈ Finset.range N, trapErr (ec u θ - 1 + ((i * (2 / N) : ℝ) : ℂ)) (2 / N) =
      2 / N * (∑ i ∈ Finset.range (N + 1), lg N u θ i - (lg N u θ 0 + lg N u θ N) / 2
        - N * Xi u θ + N) := by
    rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_sub_distrib, Finset.sum_range_sub,
      ← Finset.mul_sum, Finset.sum_add_distrib]
    have s1 := Finset.sum_range_succ (lg N u θ) N
    have s2 := Finset.sum_range_succ' (lg N u θ) N
    have a0 : A 0 = (ec u θ - 1) * log (ec u θ - 1) - (ec u θ - 1) := by
      have : (((N : ℝ) - 2 * (0 : ℕ)) / N : ℝ) = 1 := by push_cast; field_simp; ring
      simp only [hA, lg, this, ofReal_one]
    have aN : A N = (ec u θ + 1) * log (ec u θ + 1) - (ec u θ + 1) := by
      have : (((N : ℝ) - 2 * N) / N : ℝ) = -1 := by field_simp; ring
      simp only [hA, lg, this, ofReal_neg, ofReal_one, sub_neg_eq_add]
    rw [a0, aN, Xi, eq_sub_of_add_eq s2.symm]
    have s3 : ∑ i ∈ Finset.range N, lg N u θ i =
      ∑ i ∈ Finset.range (N + 1), lg N u θ i - lg N u θ N := by rw [s1]; ring
    rw [s3]
    field_simp
    ring
  rw [e4, norm_mul] at h
  have e5 : ‖(2 / N : ℂ)‖ = 2 / N := by rw [norm_div]; simp
  rw [e5] at h
  have e6 : (2 / (N : ℝ)) ^ 2 / 4 * (2 * Real.pi / (Real.cosh u - 1)) =
      2 / N * (Real.pi / (N * (Real.cosh u - 1))) := by field_simp; ring
  rw [e6] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem sum_split (f : ℕ → ℂ) {N r : ℕ} (h : 2 * r + 2 ≤ N) :
    ∑ i ∈ Finset.range (N + 1), f i = ∑ i ∈ Finset.Icc (r + 1) (N - (r + 1)), f i +
      (f 0 + f N) + ∑ i ∈ Finset.range r, (f (i + 1) + f (N - (i + 1))) := by
  have h1 : Finset.Icc (r + 1) (N - (r + 1)) = Finset.Ico (r + 1) (N - r) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have h2 : ∑ i ∈ Finset.range (r + 1), f (N - i) = ∑ i ∈ Finset.Ico (N - r) (N + 1), f i := by
    refine Finset.sum_nbij' (N - ·) (N - ·) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp only [Finset.mem_range, Finset.mem_Ico] at * <;> try omega
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive f (Nat.zero_le (r + 1)) (by omega),
    ← Finset.sum_Ico_consecutive f (show r + 1 ≤ N - r by omega) (by omega), h1, ← h2,
    ← Finset.range_eq_Ico, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_add_distrib]
  simp only [Nat.sub_zero]
  ring

/-- The normalised error in the exponent. -/
def expErr (N r : ℕ) (u θ : ℝ) : ℂ := rawErr N r u θ - rawErr N r u 0

/-- The logarithm `lg` of one factor at `θ` minus its value at `θ = 0`. -/
def dlg (N : ℕ) (u θ : ℝ) (i : ℕ) : ℂ := lg N u θ i - lg N u 0 i

/-- The error is the trapezoid error minus the contribution of the zeros that `Q_{N,r+1}` lacks, where
the two end points `±1` count half. -/
theorem expErr_eq {N r : ℕ} (h : 2 * r + 2 ≤ N) {u θ : ℝ} (hu : 0 < u) (h0 : 0 ≤ θ)
    (h1 : θ ≤ Real.pi / 2) :
    ‖expErr N (r + 1) u θ + (dlg N u θ 0 + dlg N u θ N) / 2 +
      ∑ i ∈ Finset.range r, (dlg N u θ (i + 1) + dlg N u θ (N - (i + 1)))‖ ≤
      2 * (Real.pi / (N * (Real.cosh u - 1))) := by
  have hN : 0 < N := by omega
  have t1 := trapezoid_all hN hu h0 h1
  have t2 := trapezoid_all hN hu le_rfl (by linarith [Real.pi_pos] : (0 : ℝ) ≤ Real.pi / 2)
  rw [sum_split _ h] at t1 t2
  have := (norm_sub_le _ _).trans (add_le_add t1 t2)
  rw [← two_mul] at this
  refine le_trans (le_of_eq ?_) this
  congr 1
  simp only [expErr, rawErr, dlg, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- `Q_{N,r}(cosh w)` as an exponential. -/
theorem aeval_Q_exp (N r : ℕ) {u θ : ℝ} (hu : 0 < u) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    Polynomial.aeval (ec u θ) (Q N r) = exp (N * Xi u θ + rawErr N r u θ) := by
  rw [rawErr, add_sub_cancel, exp_sum, Q, map_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hx : ((N : ℝ) - 2 * i) / N ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have : (0 : ℝ) < N := by exact_mod_cast hN
      rw [div_le_one this]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
  rw [lg, exp_log (slitPlane_ne_zero (ec_sub_mem_slitPlane hu h0 h1 hx))]
  simp

end ClosedStringFourPointPositivity23
