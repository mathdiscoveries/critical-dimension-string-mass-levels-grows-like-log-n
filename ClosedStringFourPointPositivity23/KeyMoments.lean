/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.IntegralFormula
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Low spins: moments of the kernel

Let `λ ≥ 1` and `Re z > 0`. The integrals `∫ (a - α)^n e^{-z (a - α)} w(a) da` over `a > 0`, with
the kernel `w(a) = a^{λ - 1/2} cbar(a)`, are up to sign the derivatives in `z` of the one for `n =
0`. That one is `Γ(λ + 1/2) z^{-(λ + 1/2)} e^{α z - Y/z}` times the factor `S(1/z) e^{Y/z}`. Where
this factor is close to 1, Cauchy's estimate at a real `z > 0` bounds the integrals times `e^{-α z}`
and compares these products with `Phi0`, which is `Γ(λ + 1/2) z^{-(λ + 1/2)} e^{-Y/z}`, times the
exact moments `mom`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology MeasureTheory Set

/-! ## 1. The kernel -/

/-- The kernel `a^{λ - 1/2} cbar(a)`. -/
def wker (N : ℕ) (lam : ℝ) (l : ℕ) (a : ℝ) : ℝ := a ^ (lam - 1 / 2) * cbar N lam l a

theorem bigY_nonneg (N : ℕ) (lam : ℝ) (l : ℕ) : 0 ≤ bigY N lam l := by
  unfold bigY; positivity

theorem two_sqrt_le {Y a η : ℝ} (hY : 0 ≤ Y) (ha : 0 ≤ a) (hη : 0 < η) :
    2 * √(Y * a) ≤ Y / η + η * a := by
  have h : Y * a = (Y / η) * (η * a) := by field_simp
  rw [h, Real.sqrt_mul (by positivity)]
  nlinarith [sq_nonneg (√(Y / η) - √(η * a)), Real.sq_sqrt (show 0 ≤ Y / η by positivity),
    Real.sq_sqrt (show 0 ≤ η * a by positivity)]

theorem abs_wker_le (N : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (l : ℕ) {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    |wker N lam l a| ≤ Real.exp (bigY N lam l / η) * (a ^ (lam - 1 / 2) * Real.exp (η * a)) := by
  rw [wker, abs_mul, abs_of_nonneg (Real.rpow_nonneg ha.le _)]
  have h1 := (abs_cbar_le N lam hlam l a ha.le).trans
    (Real.exp_le_exp.2 (two_sqrt_le (bigY_nonneg N lam l) ha.le hη))
  rw [Real.exp_add] at h1
  calc _ ≤ a ^ (lam - 1 / 2) * (Real.exp (bigY N lam l / η) * Real.exp (η * a)) := by gcongr
    _ = _ := by ring

theorem continuousOn_wker (N : ℕ) (lam : ℝ) (l : ℕ) : ContinuousOn (wker N lam l) (Ioi 0) := by
  unfold wker cbar
  refine ContinuousOn.mul (fun a ha => ?_) (Continuous.continuousOn (by fun_prop))
  exact (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt ha))).continuousWithinAt

theorem integrableOn_gamma {lam δ : ℝ} (hlam : 1 ≤ lam) (hδ : 0 < δ) :
    IntegrableOn (fun a : ℝ => a ^ (lam - 1 / 2) * Real.exp (-(δ * a))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := lam - 1 / 2) (b := δ)
    (by linarith) one_pos hδ
  refine this.congr_fun (fun a _ => ?_) measurableSet_Ioi
  simp [Real.rpow_one]

theorem integral_gamma {lam δ : ℝ} (hlam : 1 ≤ lam) (hδ : 0 < δ) :
    ∫ a in Ioi (0 : ℝ), a ^ (lam - 1 / 2) * Real.exp (-(δ * a)) =
      Real.Gamma (lam + 1 / 2) * δ ^ (-(lam + 1 / 2)) := by
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := lam + 1 / 2) (r := δ) (by linarith) hδ
  rw [show lam + 1 / 2 - 1 = lam - 1 / 2 by ring] at this
  rw [this, one_div, Real.inv_rpow hδ.le, Real.rpow_neg hδ.le, mul_comm]

/-! ## 2. The moments as derivatives -/

/-- The integral of `(a - α)^n e^{-z (a - α)}` against the kernel. -/
def momInt (N : ℕ) (lam : ℝ) (l : ℕ) (α : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ∫ a in Ioi (0 : ℝ), ((a - α : ℝ) : ℂ) ^ n * Complex.exp (-z * ((a - α : ℝ) : ℂ)) *
    ((wker N lam l a : ℝ) : ℂ)

/-- The common integrable bound for all `z` in a strip, which allows differentiation under the
integral sign. -/
theorem momInt_integrand_le (N : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (l : ℕ) (α : ℝ) (n : ℕ) {σ : ℝ}
    (hσ : 0 < σ) : ∃ B : ℝ, ∀ a : ℝ, 0 < a → ∀ z : ℂ, σ / 2 ≤ z.re → z.re ≤ 3 * σ / 2 →
      ‖((a - α : ℝ) : ℂ) ^ n * Complex.exp (-z * ((a - α : ℝ) : ℂ)) * ((wker N lam l a : ℝ) : ℂ)‖ ≤
        B * (a ^ (lam - 1 / 2) * Real.exp (-(σ / 4 * a))) := by
  refine ⟨(n.factorial : ℝ) * (8 / σ) ^ n * Real.exp (σ / 8 * |α|) * Real.exp (3 * σ / 2 * |α|) *
    Real.exp (bigY N lam l / (σ / 8)), fun a ha z h1 h2 => ?_⟩
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_exp,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hre : (-z * ((a - α : ℝ) : ℂ)).re = -z.re * (a - α) := by simp
  rw [hre]
  have e1 : |a - α| ^ n ≤ (n.factorial : ℝ) * (8 / σ) ^ n * (Real.exp (σ / 8 * |α|) *
      Real.exp (σ / 8 * a)) := by
    have h3 := Real.pow_div_factorial_le_exp (σ / 8 * |a - α|) (by positivity) n
    have h4 : |a - α| ≤ a + |α| := (abs_sub _ _).trans (by rw [abs_of_pos ha])
    have h5 : Real.exp (σ / 8 * |a - α|) ≤ Real.exp (σ / 8 * |α|) * Real.exp (σ / 8 * a) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    rw [div_le_iff₀ (by positivity)] at h3
    have h6 : |a - α| ^ n = (8 / σ) ^ n * (σ / 8 * |a - α|) ^ n := by
      rw [← mul_pow]; congr 1; field_simp
    rw [h6]
    calc _ ≤ (8 / σ) ^ n * (Real.exp (σ / 8 * |a - α|) * n.factorial) := by gcongr
      _ ≤ (8 / σ) ^ n * ((Real.exp (σ / 8 * |α|) * Real.exp (σ / 8 * a)) * n.factorial) := by gcongr
      _ = _ := by ring
  have e2 : Real.exp (-z.re * (a - α)) ≤ Real.exp (3 * σ / 2 * |α|) * Real.exp (-(σ / 2 * a)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : z.re * α ≤ 3 * σ / 2 * |α| :=
      (mul_le_mul_of_nonneg_left (le_abs_self α) (by linarith)).trans
        (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    nlinarith
  have e3 := abs_wker_le N hlam l ha (show 0 < σ / 8 by positivity)
  calc _ ≤ ((n.factorial : ℝ) * (8 / σ) ^ n * (Real.exp (σ / 8 * |α|) * Real.exp (σ / 8 * a))) *
        (Real.exp (3 * σ / 2 * |α|) * Real.exp (-(σ / 2 * a))) *
        (Real.exp (bigY N lam l / (σ / 8)) * (a ^ (lam - 1 / 2) * Real.exp (σ / 8 * a))) := by
        gcongr
    _ = (n.factorial : ℝ) * (8 / σ) ^ n * Real.exp (σ / 8 * |α|) * Real.exp (3 * σ / 2 * |α|) *
          Real.exp (bigY N lam l / (σ / 8)) * (a ^ (lam - 1 / 2) *
          (Real.exp (σ / 8 * a) * Real.exp (-(σ / 2 * a)) * Real.exp (σ / 8 * a))) := by ring
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 4
        ring

theorem aestronglyMeasurable_momInt (N : ℕ) (lam : ℝ) (l : ℕ) (α : ℝ) (n : ℕ) (z : ℂ) :
    AEStronglyMeasurable (fun a : ℝ => ((a - α : ℝ) : ℂ) ^ n *
      Complex.exp (-z * ((a - α : ℝ) : ℂ)) * ((wker N lam l a : ℝ) : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_
  exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_wker N lam l)

theorem integrableOn_momInt (N : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (l : ℕ) (α : ℝ) (n : ℕ) {z : ℂ}
    (hz : 0 < z.re) : IntegrableOn (fun a : ℝ => ((a - α : ℝ) : ℂ) ^ n *
      Complex.exp (-z * ((a - α : ℝ) : ℂ)) * ((wker N lam l a : ℝ) : ℂ)) (Ioi (0 : ℝ)) := by
  obtain ⟨B, hB⟩ := momInt_integrand_le N hlam l α n hz
  refine Integrable.mono' ((integrableOn_gamma hlam (show 0 < z.re / 4 by positivity)).const_mul B)
    (aestronglyMeasurable_momInt N lam l α n z) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  exact hB a ha z (by linarith) (by linarith)

theorem hasDerivAt_momInt (N : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (l : ℕ) (α : ℝ) (n : ℕ) {z : ℂ}
    (hz : 0 < z.re) :
    HasDerivAt (momInt N lam l α n) (-momInt N lam l α (n + 1) z) z := by
  obtain ⟨B, hB⟩ := momInt_integrand_le N hlam l α (n + 1) hz
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (z : ℂ) (a : ℝ) => ((a - α : ℝ) : ℂ) ^ n *
      Complex.exp (-z * ((a - α : ℝ) : ℂ)) * ((wker N lam l a : ℝ) : ℂ))
    (F' := fun (z : ℂ) (a : ℝ) => -(((a - α : ℝ) : ℂ) ^ (n + 1) *
      Complex.exp (-z * ((a - α : ℝ) : ℂ)) * ((wker N lam l a : ℝ) : ℂ)))
    (x₀ := z) (s := Metric.ball z (z.re / 2)) (bound := fun a =>
      B * (a ^ (lam - 1 / 2) * Real.exp (-(z.re / 4 * a))))
    (Metric.ball_mem_nhds z (by positivity))
    (Eventually.of_forall fun x => aestronglyMeasurable_momInt N lam l α n x)
    (integrableOn_momInt N hlam l α n hz)
    (aestronglyMeasurable_momInt N lam l α (n + 1) z).neg ?_
    ((integrableOn_gamma hlam (show 0 < z.re / 4 by positivity)).const_mul B) ?_
  · have h2 := h.2
    rw [integral_neg] at h2
    exact h2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha x hx
    rw [norm_neg]
    have h1 : |x.re - z.re| < z.re / 2 := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 hx)
    rw [abs_lt] at h1
    exact hB a ha x (by linarith [h1.1]) (by linarith [h1.2])
  · refine Eventually.of_forall fun a x _ => ?_
    have h1 : HasDerivAt (fun x : ℂ => -x * ((a - α : ℝ) : ℂ)) (-1 * ((a - α : ℝ) : ℂ)) x :=
      ((hasDerivAt_id x).neg).mul_const _
    have h2 := ((h1.cexp.const_mul (((a - α : ℝ) : ℂ) ^ n))).mul_const ((wker N lam l a : ℝ) : ℂ)
    refine h2.congr_deriv ?_
    ring

theorem isOpen_re_pos : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re

theorem iteratedDeriv_momInt (N : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (l : ℕ) (α : ℝ) (n : ℕ) :
    ∀ z : ℂ, 0 < z.re →
      iteratedDeriv n (momInt N lam l α 0) z = (-1) ^ n * momInt N lam l α n z := by
  induction n with
  | zero => intro z _; simp
  | succ n ih =>
    intro z hz
    have he : iteratedDeriv n (momInt N lam l α 0) =ᶠ[𝓝 z]
        fun z => (-1) ^ n * momInt N lam l α n z := by
      filter_upwards [isOpen_re_pos.mem_nhds hz] with x hx using ih x hx
    rw [iteratedDeriv_succ, he.deriv_eq, ((hasDerivAt_momInt N hlam l α n hz).const_mul _).deriv]
    ring

/-! ## 3. The exact function -/

/-- The function `e^{α z} z^{-b} e^{-Y/z}`. -/
def pureF (b Y α : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (α * z) * z ^ (-(b : ℂ)) * Complex.exp (-(Y / z))

theorem hasDerivAt_pureF (b Y α : ℝ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (pureF b Y α) ((α - b * (1 / z) + Y * (1 / z) ^ 2) * pureF b Y α z) z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hs : z ∈ Complex.slitPlane := Or.inl hz
  have h1 : HasDerivAt (fun z : ℂ => Complex.exp (α * z)) (Complex.exp (α * z) * (α * 1)) z :=
    ((hasDerivAt_id z).const_mul (α : ℂ)).cexp
  have h2 : HasDerivAt (fun z : ℂ => z ^ (-(b : ℂ))) (-(b : ℂ) * z ^ (-(b : ℂ) - 1) * 1) z :=
    (hasDerivAt_id z).cpow_const hs
  have h3 : HasDerivAt (fun z : ℂ => Complex.exp (-(Y / z)))
      (Complex.exp (-(Y / z)) * (-(Y * -(z ^ 2)⁻¹))) z := by
    have := ((hasDerivAt_inv hz0).const_mul (Y : ℂ)).fun_neg.cexp
    simpa only [div_eq_mul_inv] using this
  refine ((h1.fun_mul h2).fun_mul h3).congr_deriv ?_
  rw [Complex.cpow_sub _ _ hz0, Complex.cpow_one, pureF]
  field_simp
  ring

theorem iteratedDeriv_pureF (b Y α : ℝ) (n : ℕ) : ∀ z : ℂ, 0 < z.re →
    iteratedDeriv n (pureF b Y α) z =
      (-1) ^ n * (aeval (1 / z) (momPoly b Y α n) * pureF b Y α z) := by
  induction n with
  | zero => intro z _; simp [momPoly]
  | succ n ih =>
    intro z hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have he : iteratedDeriv n (pureF b Y α) =ᶠ[𝓝 z]
        fun z => (-1) ^ n * (aeval (1 / z) (momPoly b Y α n) * pureF b Y α z) := by
      filter_upwards [isOpen_re_pos.mem_nhds hz] with x hx using ih x hx
    have h1 : HasDerivAt (fun z : ℂ => 1 / z) (-(z ^ 2)⁻¹) z := by
      simpa only [one_div] using hasDerivAt_inv hz0
    have h2 : HasDerivAt (fun z : ℂ => aeval (1 / z) (momPoly b Y α n))
        (aeval (1 / z) (derivative (momPoly b Y α n)) * -(z ^ 2)⁻¹) z :=
      (Polynomial.hasDerivAt_aeval (momPoly b Y α n) (1 / z)).comp z h1
    rw [iteratedDeriv_succ, he.deriv_eq,
      ((h2.fun_mul (hasDerivAt_pureF b Y α hz)).const_mul _).deriv, momPoly]
    simp only [map_add, map_mul, map_sub, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
    field_simp
    ring

theorem pureF_real (b Y α : ℝ) {z : ℝ} (hz : 0 < z) :
    pureF b Y α z = ((Real.exp (α * z) * z ^ (-b) * Real.exp (-(Y / z)) : ℝ) : ℂ) := by
  rw [pureF]
  push_cast
  rw [Complex.ofReal_cpow hz.le]
  push_cast
  rfl

theorem mom_eq (b Y α z : ℝ) (n : ℕ) :
    aeval (1 / (z : ℂ)) (momPoly b Y α n) = ((mom b Y α z n : ℝ) : ℂ) := by
  rw [mom, show (1 / (z : ℂ)) = ((1 / z : ℝ) : ℂ) by push_cast; rfl]
  exact (Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (1 / z) (momPoly b Y α n))

/-- The logarithm of the modulus is at least its linear part minus a quadratic error. -/
theorem log_norm_ge {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    w.re - 5 * ‖w‖ ^ 2 ≤ Real.log ‖1 + w‖ := by
  have h1 : ‖1 + w‖ ^ 2 = 1 + (2 * w.re + ‖w‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp; ring
  have h2 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have h3 := abs_le.1 h2
  have h0 := norm_nonneg w
  set x := 2 * w.re + ‖w‖ ^ 2 with hx
  have hx1 : -(1 / 2) ≤ x := by nlinarith
  have hpos : 0 < 1 + x := by linarith
  have h4 : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := Real.one_sub_inv_le_log_of_pos hpos
  have h5 : x - 2 * x ^ 2 ≤ 1 - (1 + x)⁻¹ := by
    have : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [this, le_div_iff₀ hpos]
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (show 0 ≤ 1 + 2 * x by linarith)]
  have h6 : Real.log (1 + x) = 2 * Real.log ‖1 + w‖ := by
    rw [← h1, Real.log_pow]; push_cast; ring
  have h7 : x ^ 2 ≤ (9 / 4 * ‖w‖) ^ 2 := sq_le_sq' (by nlinarith) (by nlinarith)
  nlinarith

/-- The bound for the modulus of the exact function on a disc around `z₀`. The linear term vanishes
when `α` is the mean `b/z₀ - Y/z₀²`. -/
theorem norm_pureF_le {b Y : ℝ} (α : ℝ) (hb : 0 ≤ b) (hY : 0 ≤ Y) {z₀ : ℝ} (hz : 0 < z₀) {h : ℂ}
    (hh : ‖h‖ ≤ z₀ / 4) :
    ‖pureF b Y α (z₀ + h)‖ ≤ (Real.exp (α * z₀) * z₀ ^ (-b) * Real.exp (-(Y / z₀))) *
      Real.exp (|α - (b / z₀ - Y / z₀ ^ 2)| * ‖h‖ + ‖h‖ ^ 2 * (5 * b / z₀ ^ 2 + 2 * Y / z₀ ^ 3)) := by
  have hre : |h.re| ≤ ‖h‖ := Complex.abs_re_le_norm h
  have hre' := abs_le.1 hre
  have hzc : (z₀ : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hpos : 0 < (z₀ + h : ℂ).re := by simp; linarith
  have hne : (z₀ + h : ℂ) ≠ 0 := by intro h0; rw [h0] at hpos; simp at hpos
  have hnz : 3 / 4 * z₀ ≤ ‖(z₀ + h : ℂ)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp; linarith
  set w : ℂ := h / z₀ with hw
  have hwn : ‖w‖ = ‖h‖ / z₀ := by
    rw [hw, norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le]
  have hwr : w.re = h.re / z₀ := by rw [hw, Complex.div_ofReal_re]
  have hw4 : ‖w‖ ≤ 1 / 4 := by rw [hwn, div_le_iff₀ hz]; linarith
  have hfac : (z₀ + h : ℂ) = z₀ * (1 + w) := by rw [hw]; field_simp
  have hlog := log_norm_ge hw4
  have h1wpos : 0 < ‖1 + w‖ := norm_pos_iff.2 fun h0 => hne (by rw [hfac, h0, mul_zero])
  have e2 : ‖(z₀ + h : ℂ) ^ (-(b : ℂ))‖ ≤ z₀ ^ (-b) * Real.exp (-b * (w.re - 5 * ‖w‖ ^ 2)) := by
    rw [Complex.norm_cpow_of_ne_zero hne]
    have : (-(b : ℂ)).im = 0 := by simp
    rw [this, mul_zero, Real.exp_zero, div_one, hfac, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hz.le, show (-(b : ℂ)).re = -b by simp,
      Real.mul_rpow hz.le (norm_nonneg _), Real.rpow_def_of_pos h1wpos]
    gcongr ?_ * Real.exp ?_
    nlinarith
  have e1 : ‖Complex.exp (α * (z₀ + h : ℂ))‖ = Real.exp (α * z₀) * Real.exp (α * h.re) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    simp; ring
  have e3 : ‖Complex.exp (-(Y / (z₀ + h : ℂ)))‖ ≤ Real.exp (-(Y / z₀)) *
      Real.exp (Y * h.re / z₀ ^ 2 + 2 * Y / z₀ ^ 3 * ‖h‖ ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (-(Y / (z₀ + h : ℂ))) = ((-(Y / z₀) : ℝ) : ℂ) + ((Y / z₀ ^ 2 : ℝ) : ℂ) * h -
        ((Y / z₀ ^ 2 : ℝ) : ℂ) * (h ^ 2 / (z₀ + h)) := by
      push_cast; field_simp; ring
    rw [this, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    have hq : ‖h ^ 2 / (z₀ + h)‖ ≤ 2 / z₀ * ‖h‖ ^ 2 := by
      rw [norm_div, norm_pow, div_le_iff₀ (by linarith)]
      have : 2 / z₀ * ‖h‖ ^ 2 * (3 / 4 * z₀) = 3 / 2 * ‖h‖ ^ 2 := by field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left hnz (show 0 ≤ 2 / z₀ * ‖h‖ ^ 2 by positivity),
        sq_nonneg ‖h‖]
    have hq' := (abs_le.1 ((Complex.abs_re_le_norm _).trans hq)).1
    have hc : 0 ≤ Y / z₀ ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hq' hc
    have e : Y / z₀ ^ 2 * -(2 / z₀ * ‖h‖ ^ 2) = -(2 * Y / z₀ ^ 3 * ‖h‖ ^ 2) := by field_simp
    rw [e] at this
    have e' : Y / z₀ ^ 2 * h.re = Y * h.re / z₀ ^ 2 := by ring
    linarith
  rw [pureF, norm_mul, norm_mul, e1]
  calc _ ≤ Real.exp (α * z₀) * Real.exp (α * h.re) *
        (z₀ ^ (-b) * Real.exp (-b * (w.re - 5 * ‖w‖ ^ 2))) *
        (Real.exp (-(Y / z₀)) * Real.exp (Y * h.re / z₀ ^ 2 + 2 * Y / z₀ ^ 3 * ‖h‖ ^ 2)) := by
        gcongr
    _ = (Real.exp (α * z₀) * z₀ ^ (-b) * Real.exp (-(Y / z₀))) *
        Real.exp (α * h.re + -b * (w.re - 5 * ‖w‖ ^ 2) +
          (Y * h.re / z₀ ^ 2 + 2 * Y / z₀ ^ 3 * ‖h‖ ^ 2)) := by
        rw [Real.exp_add (α * h.re + -b * (w.re - 5 * ‖w‖ ^ 2)), Real.exp_add (α * h.re)]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        rw [hwr, hwn]
        have e : α * h.re + -b * (h.re / z₀ - 5 * (‖h‖ / z₀) ^ 2) +
            (Y * h.re / z₀ ^ 2 + 2 * Y / z₀ ^ 3 * ‖h‖ ^ 2) =
            (α - (b / z₀ - Y / z₀ ^ 2)) * h.re +
              ‖h‖ ^ 2 * (5 * b / z₀ ^ 2 + 2 * Y / z₀ ^ 3) := by ring
        rw [e]
        have : (α - (b / z₀ - Y / z₀ ^ 2)) * h.re ≤ |α - (b / z₀ - Y / z₀ ^ 2)| * ‖h‖ :=
          (le_abs_self _).trans (by rw [abs_mul]; gcongr)
        linarith

/-! ## 4. Comparison -/

theorem momInt_zero_eq (N : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (l : ℕ) (α : ℝ) {z : ℂ} (hz : 0 < z.re) :
    momInt N lam l α 0 z = Real.Gamma (lam + 1 / 2) * pureF (lam + 1 / 2) (bigY N lam l) α z *
      (Sser N lam l (1 / z) * Complex.exp (bigY N lam l * (1 / z))) := by
  have h := laplace_cbar N lam hlam l z hz
  have h1 : momInt N lam l α 0 z = Complex.exp (α * z) *
      ∫ a in Ioi (0 : ℝ), Complex.exp (-z * a) * ((a ^ (lam - 1 / 2) * cbar N lam l a : ℝ) : ℂ) := by
    rw [momInt, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
    simp only [pow_zero, one_mul, wker]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [h1, h, pureF, Complex.Gamma_ofReal]
  have : Complex.exp (-((bigY N lam l : ℂ) / z)) * Complex.exp (bigY N lam l * (1 / z)) = 1 := by
    rw [← Complex.exp_add, mul_one_div, neg_add_cancel, Complex.exp_zero]
  linear_combination (-(Complex.exp (α * z) * (Real.Gamma (lam + 1 / 2) : ℂ) *
    z ^ (-((lam + 1 / 2 : ℝ) : ℂ)) * Sser N lam l (1 / z))) * this

/-- The normalising constant `Γ(b) z₀^{-b} e^{-Y/z₀}`. -/
def Phi0 (N : ℕ) (lam : ℝ) (l : ℕ) (z₀ : ℝ) : ℝ :=
  Real.Gamma (lam + 1 / 2) * z₀ ^ (-(lam + 1 / 2)) * Real.exp (-(bigY N lam l / z₀))

theorem Phi0_pos (N : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (l : ℕ) {z₀ : ℝ} (hz : 0 < z₀) :
    0 < Phi0 N lam l z₀ := by
  have := Real.Gamma_pos_of_pos (show 0 < lam + 1 / 2 by linarith)
  unfold Phi0; positivity

/-- Cauchy's estimate for the moments and for their distance to `Phi0` times the exact moments. -/
theorem moment_estimates (N : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (l : ℕ) (α : ℝ) {z₀ R ε : ℝ}
    (hz : 0 < z₀) (hR : 0 < R) (hR4 : R ≤ z₀ / 4) (hε : ε ≤ 1)
    (hS : ∀ z : ℂ, 3 / 4 * z₀ ≤ ‖z‖ →
      ‖Sser N lam l (1 / z) * Complex.exp (bigY N lam l * (1 / z)) - 1‖ ≤ ε) (n : ℕ) :
    ‖(Real.exp (-(α * z₀)) : ℂ) * momInt N lam l α n z₀‖ ≤ n.factorial * (2 * Phi0 N lam l z₀ *
      Real.exp (|α - ((lam + 1 / 2) / z₀ - bigY N lam l / z₀ ^ 2)| * R +
        R ^ 2 * (5 * (lam + 1 / 2) / z₀ ^ 2 + 2 * bigY N lam l / z₀ ^ 3))) / R ^ n ∧
    ‖(Real.exp (-(α * z₀)) : ℂ) * momInt N lam l α n z₀ -
        (Phi0 N lam l z₀ * mom (lam + 1 / 2) (bigY N lam l) α z₀ n : ℝ)‖ ≤
      n.factorial * (ε * Phi0 N lam l z₀ *
      Real.exp (|α - ((lam + 1 / 2) / z₀ - bigY N lam l / z₀ ^ 2)| * R +
        R ^ 2 * (5 * (lam + 1 / 2) / z₀ ^ 2 + 2 * bigY N lam l / z₀ ^ 3))) / R ^ n := by
  set b := lam + 1 / 2 with hb
  set Y := bigY N lam l with hY
  set P := Phi0 N lam l z₀ with hP
  set W := Real.exp (|α - (b / z₀ - Y / z₀ ^ 2)| * R +
        R ^ 2 * (5 * b / z₀ ^ 2 + 2 * Y / z₀ ^ 3)) with hW
  have hY0 : 0 ≤ Y := bigY_nonneg N lam l
  have hb0 : 0 < b := by linarith
  have hG := Real.Gamma_pos_of_pos hb0
  have hPpos : 0 < P := Phi0_pos N hlam l hz
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hS (z₀ : ℂ) (by
    rw [Complex.norm_real, Real.norm_of_nonneg hz.le]; linarith))
  have hreball : ∀ z ∈ Metric.closedBall (z₀ : ℂ) R, 0 < z.re ∧ 3 / 4 * z₀ ≤ ‖z‖ := by
    intro z hz'
    have h1 := (Complex.abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 hz')
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    have h2 := (abs_le.1 h1).1
    exact ⟨by linarith, by linarith [Complex.re_le_norm z]⟩
  have hsub : Metric.closedBall (z₀ : ℂ) R ⊆ {z : ℂ | 0 < z.re} := fun z hz' => (hreball z hz').1
  have hd1 : DifferentiableOn ℂ (momInt N lam l α 0) {z : ℂ | 0 < z.re} := fun z hz' =>
    (hasDerivAt_momInt N hlam l α 0 hz').differentiableAt.differentiableWithinAt
  have hd2 : DifferentiableOn ℂ (pureF b Y α) {z : ℂ | 0 < z.re} := fun z hz' =>
    (hasDerivAt_pureF b Y α hz').differentiableAt.differentiableWithinAt
  have hz0re : (0 : ℝ) < (z₀ : ℂ).re := by simpa using hz
  have hpF : ∀ z ∈ Metric.sphere (z₀ : ℂ) R, ‖pureF b Y α z‖ ≤
      (Real.exp (α * z₀) * z₀ ^ (-b) * Real.exp (-(Y / z₀))) * W := by
    intro z hz'
    have h1 : ‖z - z₀‖ = R := mem_sphere_iff_norm.1 hz'
    have h2 := norm_pureF_le α hb0.le hY0 hz (h := z - z₀) (by rw [h1]; exact hR4)
    rwa [add_sub_cancel, h1] at h2
  have hEP : Real.exp (-(α * z₀)) * (Real.Gamma b * (Real.exp (α * z₀) * z₀ ^ (-b) *
      Real.exp (-(Y / z₀)))) = P := by
    have : Real.exp (-(α * z₀)) * Real.exp (α * z₀) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hP, Phi0]
    linear_combination (Real.Gamma b * z₀ ^ (-b) * Real.exp (-(Y / z₀))) * this
  have hEn : ‖((Real.exp (-(α * z₀)) : ℝ) : ℂ)‖ = Real.exp (-(α * z₀)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hneg : ‖((-1 : ℂ)) ^ n‖ = 1 := by simp
  constructor
  · have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
      (f := momInt N lam l α 0) (c := (z₀ : ℂ))
      (C := 2 * (Real.Gamma b * ((Real.exp (α * z₀) * z₀ ^ (-b) * Real.exp (-(Y / z₀))) * W)))
      ((hd1.mono hsub).diffContOnCl_ball subset_rfl) (fun z hz' => by
        have hzz := hreball z (Metric.sphere_subset_closedBall hz')
        rw [momInt_zero_eq N hlam l α hzz.1, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hG.le]
        have h3 : ‖Sser N lam l (1 / z) * Complex.exp (Y * (1 / z))‖ ≤ 2 := by
          have := norm_le_norm_add_norm_sub' (Sser N lam l (1 / z) * Complex.exp (Y * (1 / z))) 1
          rw [norm_one] at this
          linarith [hS z hzz.2]
        have h4 := hpF z hz'
        calc _ ≤ Real.Gamma b * ((Real.exp (α * z₀) * z₀ ^ (-b) * Real.exp (-(Y / z₀))) * W) *
              2 := by gcongr
          _ = _ := by ring)
    rw [iteratedDeriv_momInt N hlam l α n _ hz0re, norm_mul, hneg, one_mul] at h1
    rw [norm_mul, hEn]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← hEP]; ring
  · have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
      (f := fun z => momInt N lam l α 0 z - Real.Gamma b * pureF b Y α z) (c := (z₀ : ℂ))
      (C := ε * (Real.Gamma b * ((Real.exp (α * z₀) * z₀ ^ (-b) * Real.exp (-(Y / z₀))) * W)))
      (((hd1.sub (hd2.const_mul _)).mono hsub).diffContOnCl_ball subset_rfl) (fun z hz' => by
        have hzz := hreball z (Metric.sphere_subset_closedBall hz')
        have h5 : momInt N lam l α 0 z - Real.Gamma b * pureF b Y α z =
            Real.Gamma b * pureF b Y α z *
              (Sser N lam l (1 / z) * Complex.exp (Y * (1 / z)) - 1) := by
          rw [momInt_zero_eq N hlam l α hzz.1]; ring
        rw [h5, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hG.le]
        have h4 := hpF z hz'
        have h3 := hS z hzz.2
        calc _ ≤ Real.Gamma b * ((Real.exp (α * z₀) * z₀ ^ (-b) * Real.exp (-(Y / z₀))) * W) *
              ε := by gcongr
          _ = _ := by ring)
    have hc1 : ContDiffAt ℂ n (momInt N lam l α 0) (z₀ : ℂ) :=
      (hd1.contDiffOn isOpen_re_pos).contDiffAt (isOpen_re_pos.mem_nhds hz0re)
    have hc2 : ContDiffAt ℂ n (fun z => (Real.Gamma b : ℂ) * pureF b Y α z) (z₀ : ℂ) :=
      ((hd2.const_mul _).contDiffOn isOpen_re_pos).contDiffAt (isOpen_re_pos.mem_nhds hz0re)
    have hc3 : ContDiffAt ℂ n (pureF b Y α) (z₀ : ℂ) :=
      (hd2.contDiffOn isOpen_re_pos).contDiffAt (isOpen_re_pos.mem_nhds hz0re)
    have h6 : iteratedDeriv n (fun z => momInt N lam l α 0 z - Real.Gamma b * pureF b Y α z)
        (z₀ : ℂ) = (-1) ^ n * (momInt N lam l α n z₀ -
          Real.Gamma b * (mom b Y α z₀ n * pureF b Y α z₀)) := by
      rw [iteratedDeriv_fun_sub hc1 hc2, iteratedDeriv_const_mul_field,
        iteratedDeriv_momInt N hlam l α n _ hz0re, iteratedDeriv_pureF b Y α n _ hz0re, mom_eq]
      ring
    rw [h6, norm_mul, hneg, one_mul] at h1
    have h7 : (Real.exp (-(α * z₀)) : ℂ) * momInt N lam l α n z₀ - (P * mom b Y α z₀ n : ℝ) =
        ((Real.exp (-(α * z₀)) : ℝ) : ℂ) * (momInt N lam l α n z₀ -
          Real.Gamma b * (mom b Y α z₀ n * pureF b Y α z₀)) := by
      rw [pureF_real b Y α hz, ← hEP]
      push_cast; ring
    rw [h7, norm_mul, hEn]
    refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← hEP]; ring

end ClosedStringFourPointPositivity23
