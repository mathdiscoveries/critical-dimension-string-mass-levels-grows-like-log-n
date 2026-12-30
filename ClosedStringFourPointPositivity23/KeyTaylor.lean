/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.LimitFunction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Low spins: Taylor coefficients of the level function

The level function times the weight factor `(1 - a/N)^{λ - 1/2}` is analytic for `|a| < N`. For `λ
≥ 1` with `λ = O(Λ_N)` and large `N` it is close to the limit function on every fixed disc. Hence
its Taylor coefficients at a bounded real point decay geometrically and are close to those of the
limit function.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Filter Topology Set

/-! ## 1. Growth of `Λ_N` -/

theorem tendsto_Lam : Tendsto Lam atTop atTop :=
  tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem exp_Lam_bounds {N : ℕ} (hN : 1 ≤ N) :
    Real.exp (Lam N - 1) ≤ N ∧ (N : ℝ) ≤ Real.exp (Lam N) := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := Real.one_half_lt_eulerMascheroniConstant
  have h2 := Real.eulerMascheroniConstant_lt_two_thirds
  constructor
  · calc _ ≤ Real.exp (Real.log N) := Real.exp_le_exp.2 (by unfold Lam; linarith)
      _ = N := Real.exp_log h0
  · calc (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log h0).symm
      _ ≤ _ := Real.exp_le_exp.2 (by unfold Lam; linarith)

/-- Powers of `Λ_N` are negligible against `√N`. -/
theorem eventually_pow_le_sqrt (K : ℝ) (p : ℕ) : ∀ᶠ N : ℕ in atTop, K * Lam N ^ p ≤ √(N : ℝ) := by
  have h1 : Tendsto (fun x : ℝ => x ^ p * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p
  have h2 : Tendsto (fun N : ℕ => Lam N / 2) atTop atTop :=
    tendsto_Lam.atTop_div_const two_pos
  have h3 := ((h1.comp h2).const_mul (|K| * 2 ^ p * Real.exp (1 / 2)))
  rw [mul_zero] at h3
  filter_upwards [h3.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 1,
    tendsto_Lam.eventually_ge_atTop 0] with N hN h1N hL
  have h4 : Real.exp (Lam N / 2 - 1 / 2) ≤ √(N : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.exp_nat_mul]
    refine le_trans (le_of_eq ?_) (exp_Lam_bounds h1N).1
    congr 1; push_cast; ring
  refine le_trans ?_ h4
  simp only [Function.comp] at hN
  have e : |K| * 2 ^ p * Real.exp (1 / 2) * ((Lam N / 2) ^ p * Real.exp (-(Lam N / 2))) =
      |K| * Lam N ^ p / Real.exp (Lam N / 2 - 1 / 2) := by
    rw [div_pow, Real.exp_sub, Real.exp_neg]
    field_simp
  rw [e, div_lt_one (Real.exp_pos _)] at hN
  exact (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans hN.le

/-! ## 2. The function -/

/-- The level function times the weight factor, in the variable `a`. -/
def Fhat (k r N : ℕ) (lam : ℝ) (a : ℂ) : ℂ :=
  Flevel k r N (a - r) * (1 - a / N) ^ ((lam - 1 / 2 : ℝ) : ℂ)

/-- Taylor coefficients of `Fhat`. -/
def pcoef (k r N : ℕ) (lam : ℝ) (n : ℕ) (α : ℝ) : ℂ :=
  iteratedDeriv n (Fhat k r N lam) (α : ℂ) / (n.factorial : ℂ)

theorem differentiable_Flevel (k r N : ℕ) : Differentiable ℂ (Flevel k r N) := by
  unfold Flevel
  fun_prop

theorem differentiableOn_Fhat (k r : ℕ) {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) :
    DifferentiableOn ℂ (Fhat k r N lam) (Metric.ball 0 N) := by
  intro a ha
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ‖a / N‖ < 1 := by
    rw [norm_div, Complex.norm_natCast, div_lt_one h0]
    simpa using ha
  have h2 : (1 - a / N : ℂ) ∈ Complex.slitPlane := by
    left
    have := (Complex.re_le_norm (a / N)).trans_lt h1
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold Fhat
  refine DifferentiableAt.mul ?_ ?_
  · exact (differentiable_Flevel k r N).differentiableAt.comp a (by fun_prop)
  · exact DifferentiableAt.cpow (by fun_prop) (by fun_prop) h2

theorem Fhat_approx (k r : ℕ) (Kb ρ : ℝ) (hKb : 0 < Kb) (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ lam : ℝ, 1 ≤ lam → lam ≤ Kb * Lam N →
      ∀ a : ℂ, ‖a‖ ≤ ρ → ‖Fhat k r N lam a - Gfun k (a - r)‖ ≤ K * Lam N / N := by
  obtain ⟨K₁, hK₁, h1⟩ := Flevel_approx k r (ρ + r) (by positivity)
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : ℂ) (ρ + r)).exists_bound_of_continuousOn
    (differentiable_Gfun k).continuous.continuousOn
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 (by simp; positivity))
  refine ⟨3 * K₁ + G * (3 * ρ * Kb), by positivity, ?_⟩
  filter_upwards [h1, eventually_ge_atTop 1, tendsto_Lam.eventually_ge_atTop 1,
    eventually_pow_le_sqrt (2 * ρ + 3 * ρ * Kb) 1] with N hN h1N hL hsq lam hlam1 hlam2 a ha
  have h0 : (1 : ℝ) ≤ N := by exact_mod_cast h1N
  have hsN : √(N : ℝ) ≤ N := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hbig : (2 * ρ + 3 * ρ * Kb) * Lam N ≤ N := by simpa using hsq.trans hsN
  have hb1 : 2 * ρ ≤ N := by nlinarith [mul_pos hρ hKb]
  have hb2 : 3 * ρ * Kb * Lam N ≤ N := by nlinarith
  have har : ‖a - r‖ ≤ ρ + r := (norm_sub_le _ _).trans (by simpa using ha)
  have hF := hN _ har
  have hGa := hG (a - r) (by simpa using har)
  set x : ℂ := -(a / N) with hx
  have hxn : ‖x‖ ≤ ρ / N := by
    rw [hx, norm_neg, norm_div, Complex.norm_natCast]; gcongr
  have hx2 : ‖x‖ ≤ 1 / 2 := hxn.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hlog := Complex.norm_log_one_add_half_le_self hx2
  have hs0 : 0 ≤ lam - 1 / 2 := by linarith
  have hxne : (1 + x : ℂ) ≠ 0 := by
    intro h
    have : x = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hx2
    norm_num at hx2
  have hp : ‖(1 - a / N : ℂ) ^ ((lam - 1 / 2 : ℝ) : ℂ) - 1‖ ≤ 3 * ρ * Kb * Lam N / N := by
    rw [sub_eq_add_neg 1 (a / (N : ℂ)), ← hx, Complex.cpow_def_of_ne_zero hxne]
    have h3 : ‖Complex.log (1 + x) * ((lam - 1 / 2 : ℝ) : ℂ)‖ ≤ 3 / 2 * ρ * Kb * Lam N / N := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
      calc _ ≤ (3 / 2 * (ρ / N)) * (Kb * Lam N) := by gcongr <;> linarith
        _ = _ := by ring
    have h4 : 3 / 2 * ρ * Kb * Lam N / N ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [mul_pos (mul_pos hρ hKb) (show 0 < Lam N by linarith)]
    refine (Complex.norm_exp_sub_one_le (h3.trans h4)).trans ?_
    calc _ ≤ 2 * (3 / 2 * ρ * Kb * Lam N / N) := by gcongr
      _ = _ := by ring
  have hp1 : ‖(1 - a / N : ℂ) ^ ((lam - 1 / 2 : ℝ) : ℂ)‖ ≤ 3 := by
    have h5 := norm_le_norm_add_norm_sub' ((1 - a / N : ℂ) ^ ((lam - 1 / 2 : ℝ) : ℂ)) 1
    have h6 : 3 * ρ * Kb * Lam N / N ≤ 1 := by rw [div_le_one (by positivity)]; exact hb2
    rw [norm_one] at h5
    linarith
  have e : Fhat k r N lam a - Gfun k (a - r) =
      (Flevel k r N (a - r) - Gfun k (a - r)) * (1 - a / N : ℂ) ^ ((lam - 1 / 2 : ℝ) : ℂ) +
        Gfun k (a - r) * ((1 - a / N : ℂ) ^ ((lam - 1 / 2 : ℝ) : ℂ) - 1) := by
    unfold Fhat; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc _ ≤ K₁ / N * 3 + G * (3 * ρ * Kb * Lam N / N) := by gcongr
    _ ≤ K₁ * Lam N / N * 3 + G * (3 * ρ * Kb * Lam N / N) := by gcongr; nlinarith
    _ = _ := by ring

theorem Fhat_bound (k r : ℕ) (Kb ρ : ℝ) (hKb : 0 < Kb) (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ lam : ℝ, 1 ≤ lam → lam ≤ Kb * Lam N →
      ∀ a : ℂ, ‖a‖ ≤ ρ → ‖Fhat k r N lam a‖ ≤ K := by
  obtain ⟨K₁, hK₁, h1⟩ := Fhat_approx k r Kb ρ hKb hρ
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : ℂ) (ρ + r)).exists_bound_of_continuousOn
    (differentiable_Gfun k).continuous.continuousOn
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 (by simp; positivity))
  refine ⟨1 + G, by positivity, ?_⟩
  filter_upwards [h1, eventually_ge_atTop 1, eventually_pow_le_sqrt K₁ 1] with
    N hN h1N hsq lam hlam1 hlam2 a ha
  have h0 : (1 : ℝ) ≤ N := by exact_mod_cast h1N
  have hsN : √(N : ℝ) ≤ N := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have har : ‖a - r‖ ≤ ρ + r := (norm_sub_le _ _).trans (by simpa using ha)
  have hGa := hG (a - r) (by simpa using har)
  have h2 := hN lam hlam1 hlam2 a ha
  have h3 : K₁ * Lam N / N ≤ 1 := by
    rw [div_le_one (by positivity)]; simpa using hsq.trans hsN
  have h4 := norm_le_norm_add_norm_sub' (Fhat k r N lam a) (Gfun k (a - r))
  linarith

/-! ## 3. Taylor coefficients -/

/-- Cauchy's estimates and the Taylor remainder on `|a - α| ≤ ρ/3`. -/
theorem taylor_Fhat (k r : ℕ) (Kb R ρ : ℝ) (hKb : 0 < Kb) (hR : 0 < R) (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ lam : ℝ, 1 ≤ lam → lam ≤ Kb * Lam N →
      ∀ α : ℝ, |α| ≤ R → (∀ n : ℕ, ‖pcoef k r N lam n α‖ ≤ K / ρ ^ n) ∧
        ∀ a : ℝ, |a - α| ≤ ρ / 3 → ∀ n : ℕ,
          ‖Fhat k r N lam a - ∑ i ∈ Finset.range n, pcoef k r N lam i α * ((a - α : ℝ) : ℂ) ^ i‖ ≤
            K * Real.exp (-n) := by
  obtain ⟨K, hK, h1⟩ := Fhat_bound k r Kb (ρ + R) hKb (by positivity)
  refine ⟨2 * K, by positivity, ?_⟩
  filter_upwards [h1, eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    (ρ + R)] with N hN h1N hbig lam hlam1 hlam2 α hα
  have hsub : Metric.closedBall (α : ℂ) ρ ⊆ Metric.closedBall 0 (ρ + R) := by
    refine Metric.closedBall_subset_closedBall' ?_
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hd : DifferentiableOn ℂ (Fhat k r N lam) (Metric.closedBall (α : ℂ) ρ) :=
    (differentiableOn_Fhat k r h1N lam).mono
      (hsub.trans (Metric.closedBall_subset_ball hbig))
  have hc : ∀ n : ℕ, ‖pcoef k r N lam n α‖ ≤ K / ρ ^ n := by
    intro n
    have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ
      (hd.diffContOnCl_ball subset_rfl) (C := K) fun z hz =>
        hN lam hlam1 hlam2 z (by simpa using hsub (Metric.sphere_subset_closedBall hz))
    have hf : (0 : ℝ) < n.factorial := by positivity
    rw [pcoef, norm_div, Complex.norm_natCast, div_le_iff₀ hf]
    refine h2.trans (le_of_eq (by ring))
  refine ⟨fun n => (hc n).trans (by gcongr; linarith), fun a ha n => ?_⟩
  have hmem : (a : ℂ) ∈ Metric.ball (α : ℂ) ρ := by
    rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hs := Complex.hasSum_taylorSeries_on_ball (hd.mono Metric.ball_subset_closedBall) hmem
  have hs' : HasSum (fun i : ℕ => pcoef k r N lam i α * ((a - α : ℝ) : ℂ) ^ i)
      (Fhat k r N lam a) := by
    refine hs.congr_fun fun i => ?_
    rw [pcoef, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have h3 := norm_sub_le_of_geometric_bound_of_hasSum (r := 1 / 3) (C := K) (by norm_num)
    (fun i => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ K / ρ ^ i * (ρ / 3) ^ i := by gcongr; exact hc i
        _ = K * (1 / 3) ^ i := by rw [div_pow, div_pow, one_pow]; field_simp) hs' n
  rw [norm_sub_rev]
  refine h3.trans ?_
  have h4 : ((1 : ℝ) / 3) ^ n ≤ Real.exp (-n) := by
    rw [show (-(n : ℝ)) = n * (-1) by ring, Real.exp_nat_mul]
    gcongr
    rw [Real.exp_neg, one_div]
    gcongr
    linarith [Real.exp_one_lt_d9]
  calc K * (1 / 3) ^ n / (1 - 1 / 3) = 3 / 2 * K * (1 / 3) ^ n := by ring
    _ ≤ 2 * K * Real.exp (-n) := by gcongr; norm_num

theorem pcoef_approx (k r : ℕ) (Kb R : ℝ) (hKb : 0 < Kb) (hR : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ lam : ℝ, 1 ≤ lam → lam ≤ Kb * Lam N →
      ∀ α : ℝ, |α| ≤ R → ∀ n : ℕ, ‖pcoef k r N lam n α - gc k n (α - r)‖ ≤ K * Lam N / N := by
  obtain ⟨K, hK, h1⟩ := Fhat_approx k r Kb (1 + R) hKb (by positivity)
  refine ⟨K, hK, ?_⟩
  filter_upwards [h1, eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    (1 + R)] with N hN h1N hbig lam hlam1 hlam2 α hα n
  have hsub : Metric.closedBall (α : ℂ) 1 ⊆ Metric.closedBall 0 (1 + R) := by
    refine Metric.closedBall_subset_closedBall' ?_
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hnn : (α : ℂ) ∈ Metric.ball (0 : ℂ) N := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hd1 := differentiableOn_Fhat k r h1N lam
  have hd2 : Differentiable ℂ fun a : ℂ => Gfun k (a - r) :=
    (differentiable_Gfun k).comp (by fun_prop)
  have hd : DifferentiableOn ℂ (fun a : ℂ => Fhat k r N lam a - Gfun k (a - r))
      (Metric.closedBall (α : ℂ) 1) :=
    (hd1.mono (hsub.trans (Metric.closedBall_subset_ball hbig))).sub hd2.differentiableOn
  have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n one_pos
    (hd.diffContOnCl_ball subset_rfl) (C := K * Lam N / N) fun z hz =>
      hN lam hlam1 hlam2 z (by simpa using hsub (Metric.sphere_subset_closedBall hz))
  rw [iteratedDeriv_fun_sub
    ((hd1.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds hnn))
    hd2.contDiff.contDiffAt, iteratedDeriv_comp_sub_const, one_pow, div_one] at h2
  have hf : (0 : ℝ) < n.factorial := by positivity
  have hf' : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast hf.ne'
  rw [← iteratedDeriv_Gfun, pcoef, ← sub_div, norm_div, Complex.norm_natCast, div_le_iff₀ hf]
  refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq (by ring)))
  push_cast
  rfl

end ClosedStringFourPointPositivity23
