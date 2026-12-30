/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.LimitProduct
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Tactic.LinearCombination

/-!
# Low spins: Taylor coefficients of the limit function

The Taylor coefficients `e_n` of `Efun` at the origin satisfy `e_0 = 1` and
`(n + 1) e_{n+1} = -∑_{s=2}^{n+1} ζ(s) e_{n+1-s}`. The recursion holds for the finite products with
the partial sums of the zeta values, and it passes to the limit.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Filter Topology

/-- The `n`-th Taylor coefficient at the origin. -/
def tc (n : ℕ) (f : ℂ → ℂ) : ℂ := iteratedDeriv n f 0 / (n.factorial : ℂ)

/-! ## 1. Taylor coefficients of products and derivatives -/

theorem taylor_mul {f g : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (n : ℕ) :
    iteratedDeriv n (fun y => f y * g y) x / (n.factorial : ℂ) = ∑ i ∈ Finset.range (n + 1),
      iteratedDeriv i f x / (i.factorial : ℂ) * (iteratedDeriv (n - i) g x / ((n - i).factorial : ℂ)) := by
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := by rw [Finset.mem_range] at hi; omega
  have h1 : (n.factorial : ℂ) = n.choose i * i.factorial * (n - i).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hin).symm
  have h2 : (n.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hin).ne'
  have h3 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h4 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  rw [h1]
  field_simp

theorem tc_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    tc n (fun y => f y * g y) = ∑ i ∈ Finset.range (n + 1), tc i f * tc (n - i) g :=
  taylor_mul hf hg n

theorem tc_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    tc n (fun y => f y + g y) = tc n f + tc n g := by
  rw [tc, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div, tc, tc]

theorem tc_deriv (f : ℂ → ℂ) (n : ℕ) : tc n (deriv f) = (n + 1) * tc (n + 1) f := by
  have h1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [tc, tc, iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  field_simp

theorem tc_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (n : ℕ) : tc n f = tc n g := by
  rw [tc, tc, h.iteratedDeriv_eq]

/-! ## 2. The logarithmic derivative of the finite products -/

/-- Minus the logarithmic derivative of `weier m`. -/
def weierLog (m : ℕ) (y : ℂ) : ℂ := ∑ i ∈ Finset.Icc 1 m, (((i : ℂ) - y)⁻¹ - (i : ℂ)⁻¹)

theorem differentiable_weier (m : ℕ) : Differentiable ℂ (weier m) := by
  unfold weier
  fun_prop

theorem hasDerivAt_weier (m : ℕ) (y : ℂ) (hy : ‖y‖ < 1) :
    HasDerivAt (weier m) (-(weier m y * weierLog m y)) y := by
  induction m with
  | zero =>
    have : weier 0 = fun _ => 1 := by funext z; simp [weier]
    rw [this]
    simpa [weierLog] using hasDerivAt_const y (1 : ℂ)
  | succ m ih =>
    set c : ℂ := ((m + 1 : ℕ) : ℂ) with hc
    have hc0 : c ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
    have hcy : c - y ≠ 0 := by
      intro h
      have h1 : y = c := by linear_combination -h
      rw [h1, hc, Complex.norm_natCast] at hy
      have : 1 ≤ m + 1 := by omega
      exact absurd hy (not_lt.2 (by exact_mod_cast this))
    have h1 : HasDerivAt (fun z : ℂ => (1 - z / c) * Complex.exp (z / c))
        (-(1 / c) * Complex.exp (y / c) + (1 - y / c) * (Complex.exp (y / c) * (1 / c))) y :=
      (((hasDerivAt_id y).div_const c).const_sub 1).mul ((hasDerivAt_id y).div_const c).cexp
    have h2 := ih.mul h1
    have e : weier (m + 1) = fun z => weier m z * ((1 - z / c) * Complex.exp (z / c)) := by
      funext z; exact weier_succ m z
    have e2 : weierLog (m + 1) y = weierLog m y + ((c - y)⁻¹ - c⁻¹) := by
      rw [weierLog, Finset.sum_Icc_succ_top (by omega), weierLog]
    rw [e, e2]
    refine h2.congr_deriv ?_
    field_simp
    ring

theorem tc_inv_sub {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    AnalyticAt ℂ (fun y : ℂ => (c - y)⁻¹) 0 ∧ tc n (fun y : ℂ => (c - y)⁻¹) = (c⁻¹) ^ (n + 1) := by
  have hev : ∀ᶠ y in 𝓝 (0 : ℂ), c - y ≠ 0 := by
    have : ContinuousAt (fun y : ℂ => c - y) 0 := by fun_prop
    exact this.eventually_ne (by simpa using hc)
  have hf : AnalyticAt ℂ (fun y : ℂ => (c - y)⁻¹) 0 :=
    (analyticAt_const.sub analyticAt_id).inv (by simpa using hc)
  refine ⟨hf, ?_⟩
  have key : ∀ n : ℕ, iteratedDeriv n (fun y : ℂ => (c - y)⁻¹) =ᶠ[𝓝 0]
      fun y => (n.factorial : ℂ) * ((c - y)⁻¹) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ]
      refine ih.deriv.trans ?_
      filter_upwards [hev] with y hy
      have h1 : HasDerivAt (fun y : ℂ => (c - y)⁻¹) (((c - y)⁻¹) ^ 2) y := by
        refine (((hasDerivAt_id y).const_sub c).inv hy).congr_deriv ?_
        simp
      have h2 := (h1.pow (n + 1)).const_mul (n.factorial : ℂ)
      refine h2.deriv.trans ?_
      rw [Nat.factorial_succ]
      push_cast
      ring
  have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [tc, (key n).eq_of_nhds, sub_zero, mul_div_cancel_left₀ _ h3]

theorem analyticAt_weierLog (m : ℕ) : AnalyticAt ℂ (weierLog m) 0 := by
  unfold weierLog
  refine Finset.analyticAt_fun_sum _ fun i hi => ?_
  have : (i : ℂ) ≠ 0 := by
    have := (Finset.mem_Icc.1 hi).1
    exact_mod_cast (by omega : i ≠ 0)
  exact (tc_inv_sub this 0).1.sub analyticAt_const

theorem tc_weierLog (m n : ℕ) : tc n (weierLog m) =
    if n = 0 then 0 else ∑ i ∈ Finset.Icc 1 m, 1 / (i : ℂ) ^ (n + 1) := by
  induction m with
  | zero =>
    have : weierLog 0 = fun _ => 0 := by funext z; simp [weierLog]
    rw [this, tc]
    simp
  | succ m ih =>
    set c : ℂ := ((m + 1 : ℕ) : ℂ) with hc
    have hc0 : c ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
    have e : weierLog (m + 1) = fun y => (weierLog m y + (c - y)⁻¹) + (-c⁻¹) := by
      funext z
      rw [weierLog, Finset.sum_Icc_succ_top (by omega), weierLog]
      ring
    have h1 := (analyticAt_weierLog m)
    have h2 := (tc_inv_sub hc0 n)
    have hs : tc n (weierLog (m + 1)) =
        tc n (weierLog m) + tc n (fun y : ℂ => (c - y)⁻¹) + tc n (fun _ => -c⁻¹) := by
      have h4 : AnalyticAt ℂ (fun y => weierLog m y + (c - y)⁻¹) 0 := h1.add h2.1
      rw [e, tc_add h4 analyticAt_const, tc_add h1 h2.1]
    rw [hs, ih, h2.2]
    have h3 : tc n (fun _ => -c⁻¹) = if n = 0 then -c⁻¹ else 0 := by
      rw [tc, iteratedDeriv_const]
      split_ifs with h
      · simp [h]
      · simp
    rw [h3]
    split_ifs with h
    · subst h; simp
    · rw [Finset.sum_Icc_succ_top (by omega), add_zero, inv_pow, one_div]

theorem weier_recursion (m n : ℕ) : ((n : ℂ) + 1) * tc (n + 1) (weier m) =
    -∑ i ∈ Finset.range (n + 1), tc i (weier m) * tc (n - i) (weierLog m) := by
  have h : deriv (weier m) =ᶠ[𝓝 0] fun y => (-weier m y) * weierLog m y := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with y hy
    rw [(hasDerivAt_weier m y (by simpa using hy)).deriv]; ring
  have ha : AnalyticAt ℂ (weier m) 0 := (differentiable_weier m).analyticAt 0
  have hn : AnalyticAt ℂ (fun y => -weier m y) 0 := ha.neg
  rw [← tc_deriv, tc_congr h, tc_mul hn (analyticAt_weierLog m), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : tc i (fun y => -weier m y) = -tc i (weier m) := by
    rw [tc, iteratedDeriv_fun_neg, tc, neg_div]
  rw [← neg_mul, ← this]

/-! ## 3. Passage to the limit -/

theorem differentiable_Efun : Differentiable ℂ Efun := by
  unfold Efun
  have h := Complex.differentiable_one_div_Gamma
  have h2 : Differentiable ℂ fun y : ℂ => (Complex.Gamma (1 - y))⁻¹ :=
    h.comp ((differentiable_const 1).sub differentiable_id)
  fun_prop

theorem tendsto_tc_weier (n : ℕ) : Tendsto (fun m => tc n (weier m)) atTop (𝓝 (tc n Efun)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun m : ℕ => Real.exp (6 * 1 ^ 2) * (3 * 1 ^ 2) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hd : Differentiable ℂ (fun y => Efun y - weier m y) :=
    differentiable_Efun.sub (differentiable_weier m)
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (c := 0) (R := 1) one_pos
    hd.diffContOnCl (C := Real.exp (6 * 1 ^ 2) * (3 * 1 ^ 2) / (m : ℝ)) fun z hz =>
      norm_Efun_sub_weier_le (ρ := 1) (by simpa using (mem_sphere_iff_norm.1 hz).le) m hm
        (by exact_mod_cast hm)
  have e : tc n (weier m) - tc n Efun = -(iteratedDeriv n (fun y => Efun y - weier m y) 0 / n.factorial) := by
    rw [iteratedDeriv_fun_sub (differentiable_Efun.contDiff.contDiffAt)
      ((differentiable_weier m).contDiff.contDiffAt), tc, tc]
    ring
  have h3 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [e, norm_neg, norm_div, Complex.norm_natCast, div_le_iff₀ h3]
  refine h1.trans (le_of_eq ?_)
  rw [one_pow]
  ring

theorem zetaVal_ofReal {s : ℕ} (hs : 1 < s) :
    ((zetaVal s : ℝ) : ℂ) = riemannZeta s ∧
      Tendsto (fun m : ℕ => ∑ i ∈ Finset.Icc 1 m, 1 / (i : ℂ) ^ s) atTop (𝓝 ((zetaVal s : ℝ) : ℂ)) := by
  have h1 := zeta_nat_eq_tsum_of_gt_one hs
  have hsum : Summable fun n : ℕ => 1 / (n : ℝ) ^ s := Real.summable_one_div_nat_pow.2 hs
  have h2 : riemannZeta s = ((∑' n : ℕ, 1 / (n : ℝ) ^ s : ℝ) : ℂ) := by
    rw [h1]; push_cast; rfl
  have h3 : ((zetaVal s : ℝ) : ℂ) = riemannZeta s := by
    rw [zetaVal, h2, Complex.ofReal_re]
  refine ⟨h3, ?_⟩
  rw [h3, h2]
  have h4 := (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  refine ((Complex.continuous_ofReal.tendsto _).comp h4).congr fun m => ?_
  simp only [Function.comp_apply]
  rw [Finset.sum_range_succ', Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i : ℕ => 1 / (i : ℝ) ^ s) 0 m 1]
  have : Finset.Ico (0 + 1) (m + 1) = Finset.Icc 1 m := by
    ext i; rw [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [this]
  push_cast
  simp
  omega

/-- The coefficients `0, ζ(2), ζ(3), …` of minus the logarithmic derivative of `Efun`. -/
def zc (n : ℕ) : ℝ := if n = 0 then 0 else zetaVal (n + 1)

theorem Efun_recursion (n : ℕ) : ((n : ℂ) + 1) * tc (n + 1) Efun =
    -∑ i ∈ Finset.range (n + 1), tc i Efun * (zc (n - i) : ℂ) := by
  have h1 := (tendsto_tc_weier (n + 1)).const_mul ((n : ℂ) + 1)
  refine tendsto_nhds_unique h1 ?_
  simp only [weier_recursion]
  refine (tendsto_finsetSum _ fun i _ => (tendsto_tc_weier i).mul ?_).neg
  simp only [tc_weierLog, zc]
  split_ifs with h
  · simp
  · exact (zetaVal_ofReal (s := n - i + 1) (by omega)).2

theorem tc_zero_Efun : tc 0 Efun = 1 := by
  simp [tc, Efun]

end ClosedStringFourPointPositivity23
