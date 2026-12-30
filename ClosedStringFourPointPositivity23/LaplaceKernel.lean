/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.Setup
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination

/-!
# The kernel of the low spins: a bound and the Laplace transform

Let `λ ≥ 1`. The normalised Gegenbauer polynomial in the variable `a` is at most `e^{2 √(Y a)}` in
absolute value for `a ≥ 0`. For `Re z > 0` its Laplace transform with the weight `a^{λ - 1/2}` is a
Gamma function times a power of `z` times the finite sum `Sser` at `1/z`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Filter Topology MeasureTheory

/-! ## 1. The bound -/

theorem abs_prod_bigY_le (N : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) (l i : ℕ) (hi : i ≤ l) :
    |∏ m ∈ Finset.range i, -(bigY N lam l - (lam + m) ^ 2 / N)| ≤ bigY N lam l ^ i := by
  rw [Finset.abs_prod]
  conv_rhs => rw [← Finset.card_range i, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun m hm => ?_
  have hm' : (m : ℝ) ≤ l := by
    have := Finset.mem_range.1 hm
    exact_mod_cast (by omega : m ≤ l)
  have h1 : (lam + m) ^ 2 / N ≤ bigY N lam l := by
    unfold bigY
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : lam + m ≤ l + lam := by linarith
    gcongr ?_ ^ 2 / _
  have h2 : 0 ≤ (lam + m) ^ 2 / (N : ℝ) := by positivity
  rw [abs_neg, abs_of_nonneg (by linarith)]
  linarith

theorem factorial_le_prod (lam : ℝ) (hlam : 1 ≤ lam) (i : ℕ) :
    (i.factorial : ℝ) ≤ ∏ m ∈ Finset.range i, (lam + 1 / 2 + m) := by
  rw [← Finset.prod_range_add_one_eq_factorial]
  push_cast
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun m _ => by linarith

theorem abs_cbar_le_exp (N : ℕ) (lam : ℝ) (hlam : 1 ≤ lam) (l : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    |cbar N lam l a| ≤ Real.exp (2 * √(bigY N lam l * a)) := by
  have hY : 0 ≤ bigY N lam l := by unfold bigY; positivity
  set x := √(bigY N lam l * a) with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : bigY N lam l * a = x ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have h1 : |cbar N lam l a| ≤ ∑ i ∈ Finset.range (l + 1), (x ^ i / (i.factorial : ℝ)) ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hf := factorial_le_prod lam hlam i
    have hf0 : (0 : ℝ) < i.factorial := by positivity
    rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg ha i),
      abs_of_pos (mul_pos (hf0.trans_le hf) hf0)]
    calc _ ≤ bigY N lam l ^ i * a ^ i / ((i.factorial : ℝ) * i.factorial) := by
          gcongr
          exact abs_prod_bigY_le N lam (by linarith) l i (by have := Finset.mem_range.1 hi; omega)
      _ = _ := by rw [← mul_pow, hx2]; ring
  have h2 : ∑ i ∈ Finset.range (l + 1), x ^ i / (i.factorial : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx0 (l + 1)
  calc _ ≤ _ := h1
    _ ≤ (∑ i ∈ Finset.range (l + 1), x ^ i / (i.factorial : ℝ)) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => by positivity
    _ ≤ Real.exp x ^ 2 := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

/-! ## 2. The Laplace transform of a power -/

theorem integrableOn_rpow_exp {p c : ℝ} (hp : -1 < p) (hc : 0 < c) :
    IntegrableOn (fun a : ℝ => a ^ p * Real.exp (-c * a)) (Set.Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow hp zero_lt_one hc
  simpa only [Real.rpow_one] using this

theorem norm_exp_mul_rpow (p : ℝ) (z : ℂ) {a : ℝ} (ha : 0 < a) :
    ‖Complex.exp (-z * a) * ((a ^ p : ℝ) : ℂ)‖ = a ^ p * Real.exp (-z.re * a) := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg ha.le _), mul_comm]
  simp

theorem measurable_kernel (p : ℝ) (z : ℂ) :
    Measurable fun a : ℝ => Complex.exp (-z * a) * ((a ^ p : ℝ) : ℂ) := by fun_prop

theorem integrableOn_exp_mul_rpow {p : ℝ} (hp : -1 < p) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun a : ℝ => Complex.exp (-z * a) * ((a ^ p : ℝ) : ℂ)) (Set.Ioi 0) := by
  refine (integrableOn_rpow_exp hp hz).mono' (measurable_kernel p z).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  exact (norm_exp_mul_rpow p z ha).le

theorem differentiableAt_laplace {p : ℝ} (hp : -1 < p) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun z : ℂ => ∫ a in Set.Ioi (0 : ℝ),
      Complex.exp (-z * a) * ((a ^ p : ℝ) : ℂ)) z := by
  have hs : {w : ℂ | z.re / 2 < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
      change z.re / 2 < z.re; linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi 0))
    (F := fun (z : ℂ) (a : ℝ) => Complex.exp (-z * a) * ((a ^ p : ℝ) : ℂ))
    (F' := fun (z : ℂ) (a : ℝ) => -a * Complex.exp (-z * a) * ((a ^ p : ℝ) : ℂ))
    (bound := fun a => a ^ (p + 1) * Real.exp (-(z.re / 2) * a)) hs
    (Eventually.of_forall fun w => (measurable_kernel p w).aestronglyMeasurable)
    (integrableOn_exp_mul_rpow hp hz) (by
      refine Measurable.aestronglyMeasurable ?_
      fun_prop) ?_
    (integrableOn_rpow_exp (by linarith) (by linarith)) ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha w hw
    have ha' : (0 : ℝ) < a := ha
    rw [mul_assoc, norm_mul, norm_exp_mul_rpow p w ha, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg ha'.le, Real.rpow_add_one ha'.ne', ← mul_assoc, mul_comm a]
    have hw' : z.re / 2 < w.re := hw
    gcongr
  · filter_upwards with a w _
    have := (((hasDerivAt_id w).neg.mul_const (a : ℂ)).cexp).mul_const ((a ^ p : ℝ) : ℂ)
    refine this.congr_deriv ?_
    simp only [id_eq, Pi.neg_apply]
    ring

/-- The Gamma integral for a complex parameter, from the real case by analytic continuation. -/
theorem laplace_rpow {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : 0 < z.re) :
    ∫ a in Set.Ioi (0 : ℝ), Complex.exp (-z * a) * ((a ^ (b - 1) : ℝ) : ℂ) =
      Complex.Gamma (b : ℂ) * z ^ (-(b : ℂ)) := by
  set U : Set ℂ := {w : ℂ | 0 < w.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ (fun z : ℂ => ∫ a in Set.Ioi (0 : ℝ),
      Complex.exp (-z * a) * ((a ^ (b - 1) : ℝ) : ℂ)) U :=
    DifferentiableOn.analyticOnNhd
      (fun w hw => (differentiableAt_laplace (by linarith) hw).differentiableWithinAt) hUo
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => Complex.Gamma (b : ℂ) * z ^ (-(b : ℂ))) U :=
    DifferentiableOn.analyticOnNhd (fun w hw =>
      ((differentiableAt_id.cpow_const (Or.inl hw)).const_mul _).differentiableWithinAt) hUo
  have h1 : (1 : ℂ) ∈ U := by simp [hU]
  refine hf.eqOn_of_preconnected_of_frequently_eq hg hUc h1 ?_ hz
  have hreal : ∀ x : ℝ, 0 < x → ∫ a in Set.Ioi (0 : ℝ),
      Complex.exp (-(x : ℂ) * a) * ((a ^ (b - 1) : ℝ) : ℂ) =
      Complex.Gamma (b : ℂ) * (x : ℂ) ^ (-(b : ℂ)) := by
    intro x hx
    have h2 := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (b : ℂ)) (r := x)
      (by simpa using hb) hx
    rw [mul_comm (Complex.Gamma _), Complex.cpow_neg, ← Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne), ← one_div, ← h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
    rw [Complex.ofReal_cpow (le_of_lt ha), mul_comm, neg_mul]
    push_cast
    rfl
  rw [frequently_nhdsWithin_iff]
  have ht : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    rw [add_zero] at h3
    have h4 := (Complex.continuous_ofReal.tendsto 1).comp h3
    rwa [Complex.ofReal_one] at h4
  refine ht.frequently (Frequently.of_forall fun n => ⟨hreal _ (by positivity), ?_⟩)
  rw [Set.mem_compl_singleton_iff, Ne, ← Complex.ofReal_one, Complex.ofReal_inj]
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-! ## 3. The Laplace transform of the kernel -/

theorem Gamma_add_natCast_eq {b : ℝ} (hb : 0 < b) (i : ℕ) :
    Complex.Gamma ((b + i : ℝ) : ℂ) =
      Complex.Gamma (b : ℂ) * ((∏ m ∈ Finset.range i, (b + m) : ℝ) : ℂ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : ((b + i : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; positivity
    rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, Complex.ofReal_add, Complex.ofReal_one,
      Complex.Gamma_add_one _ h, ih]
    push_cast
    ring

theorem laplace_cbar_eq (N : ℕ) (lam : ℝ) (hlam : 1 ≤ lam) (l : ℕ) (z : ℂ) (hz : 0 < z.re) :
    ∫ a in Set.Ioi (0 : ℝ), Complex.exp (-z * a) * ((a ^ (lam - 1 / 2) * cbar N lam l a : ℝ) : ℂ) =
      Complex.Gamma ((lam + 1 / 2 : ℝ) : ℂ) * z ^ (-((lam + 1 / 2 : ℝ) : ℂ)) *
        Sser N lam l (1 / z) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  set e : ℕ → ℝ := fun i => (∏ m ∈ Finset.range i, -(bigY N lam l - (lam + m) ^ 2 / N)) /
    ((∏ m ∈ Finset.range i, (lam + 1 / 2 + m)) * (i.factorial : ℝ)) with he
  have h1 : ∀ a ∈ Set.Ioi (0 : ℝ),
      Complex.exp (-z * a) * ((a ^ (lam - 1 / 2) * cbar N lam l a : ℝ) : ℂ) =
      ∑ i ∈ Finset.range (l + 1), ((e i : ℝ) : ℂ) *
        (Complex.exp (-z * a) * ((a ^ ((lam + 1 / 2 + i) - 1) : ℝ) : ℂ)) := by
    intro a ha
    have ha' : (0 : ℝ) < a := ha
    rw [cbar, Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show lam + 1 / 2 + (i : ℝ) - 1 = (lam - 1 / 2) + i by ring, Real.rpow_add ha',
      Real.rpow_natCast, he]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_finsetSum _ fun i _ =>
    (integrableOn_exp_mul_rpow (by
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith) hz).const_mul _, Sser, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb : 0 < lam + 1 / 2 := by linarith
  have hP : ((∏ m ∈ Finset.range i, (lam + 1 / 2 + m) : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact (Finset.prod_pos fun m _ => by positivity).ne'
  have hf : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  rw [integral_const_mul, laplace_rpow (by positivity) hz, Gamma_add_natCast_eq hb, he,
    show (-((lam + 1 / 2 + i : ℝ) : ℂ)) = -((lam + 1 / 2 : ℝ) : ℂ) + -(i : ℂ) by push_cast; ring,
    Complex.cpow_add _ _ hz0, Complex.cpow_neg z (i : ℂ), Complex.cpow_natCast, one_div_pow]
  dsimp only
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  generalize ((∏ m ∈ Finset.range i, (lam + 1 / 2 + m) : ℝ) : ℂ) = P at hP ⊢
  generalize z ^ (-((lam + 1 / 2 : ℝ) : ℂ)) = W
  field_simp

end ClosedStringFourPointPositivity23
