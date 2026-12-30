/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.Setup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

/-!
# Low spins: convergence of the finite products

The finite Weierstrass products `∏_{i=1}^{m} (1 - y/i) e^{y/i}` converge to `Efun y` with an error
`O(1/m)`, uniformly on discs, and `Λ_N` differs from the harmonic number of index `N - 2r` by
`O(1/N)`. So `Flevel k r N` converges to `Gfun k` with an error `O(1/N)`, uniformly on discs. For
`r ≥ 1` and large `N` the file also relates `levelProd` to `Flevel` and bounds `levelProd r N a`
for `r ≤ a ≤ N / 2`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Filter Topology

/-- The finite Weierstrass product `∏_{i=1}^{m} (1 - y/i) e^{y/i}`. -/
def weier (m : ℕ) (y : ℂ) : ℂ :=
  ∏ i ∈ Finset.Icc 1 m, ((1 - y / (i : ℂ)) * Complex.exp (y / (i : ℂ)))

/-! ## 1. One factor -/

theorem norm_factor_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(1 - w) * Complex.exp w - 1‖ ≤ 3 * ‖w‖ ^ 2 := by
  have h1 := Complex.norm_exp_sub_one_sub_id_le hw
  have h2 := Complex.norm_exp_sub_one_le hw
  have e : (1 - w) * Complex.exp w - 1 = (Complex.exp w - 1 - w) - w * (Complex.exp w - 1) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  nlinarith [norm_nonneg w]

theorem norm_factor_le (w : ℂ) : ‖(1 - w) * Complex.exp w‖ ≤ Real.exp (3 * ‖w‖ ^ 2) := by
  rcases le_total ‖w‖ 1 with hw | hw
  · have h1 := norm_factor_sub_one_le hw
    have h2 : ‖(1 - w) * Complex.exp w‖ ≤ ‖(1 - w) * Complex.exp w - 1‖ + ‖(1 : ℂ)‖ := by
      simpa using norm_add_le ((1 - w) * Complex.exp w - 1) 1
    rw [norm_one] at h2
    have := Real.add_one_le_exp (3 * ‖w‖ ^ 2)
    linarith
  · rw [norm_mul]
    have h1 : ‖1 - w‖ ≤ Real.exp ‖w‖ := by
      have := norm_sub_le (1 : ℂ) w
      rw [norm_one] at this
      have := Real.add_one_le_exp ‖w‖
      linarith
    have h2 : ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := Complex.norm_exp_le_exp_norm w
    calc ‖1 - w‖ * ‖Complex.exp w‖ ≤ Real.exp ‖w‖ * Real.exp ‖w‖ := by gcongr
      _ = Real.exp (‖w‖ + ‖w‖) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

/-! ## 2. The finite products on a disc -/

theorem weier_succ (m : ℕ) (y : ℂ) :
    weier (m + 1) y = weier m y * ((1 - y / ((m + 1 : ℕ) : ℂ)) * Complex.exp (y / ((m + 1 : ℕ) : ℂ))) := by
  rw [weier, Finset.prod_Icc_succ_top (by omega), weier]

theorem norm_div_nat_le {y : ℂ} {ρ : ℝ} (hy : ‖y‖ ≤ ρ) (i : ℕ) : ‖y / (i : ℂ)‖ ≤ ρ / i := by
  rw [norm_div, Complex.norm_natCast]
  gcongr

theorem inv_sq_step (m : ℕ) (hm : 1 ≤ m) :
    1 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
  have h : (0 : ℝ) < m := by exact_mod_cast hm
  push_cast
  rw [div_sub_div _ _ h.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The uniform bound is stated with a telescoping term, so that the induction closes. -/
theorem norm_weier_le {ρ : ℝ} {y : ℂ} (hy : ‖y‖ ≤ ρ) (m : ℕ) (hm : 1 ≤ m) :
    ‖weier m y‖ ≤ Real.exp (3 * ρ ^ 2 * (2 - 1 / m)) := by
  have h0 : 0 ≤ ρ := (norm_nonneg y).trans hy
  induction m, hm using Nat.le_induction with
  | base =>
    have : weier 1 y = (1 - y) * Complex.exp y := by simp [weier]
    rw [this]
    refine (norm_factor_le y).trans (Real.exp_le_exp.2 ?_)
    norm_num
    gcongr
  | succ m hm ih =>
    rw [weier_succ, norm_mul]
    calc _ ≤ Real.exp (3 * ρ ^ 2 * (2 - 1 / m)) * Real.exp (3 * (ρ / ((m + 1 : ℕ) : ℝ)) ^ 2) := by
          gcongr
          refine (norm_factor_le _).trans (Real.exp_le_exp.2 ?_)
          have := norm_div_nat_le hy (m + 1)
          gcongr
      _ ≤ _ := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left (inv_sq_step m hm) (by positivity : 0 ≤ 3 * ρ ^ 2)
          rw [div_pow]
          have e : 3 * (ρ ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2) = 3 * ρ ^ 2 * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by ring
          rw [e]
          linarith

theorem norm_weier_le' {ρ : ℝ} {y : ℂ} (hy : ‖y‖ ≤ ρ) (m : ℕ) : ‖weier m y‖ ≤ Real.exp (6 * ρ ^ 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [weier, zero_lt_one, Finset.Icc_eq_empty_of_lt, Finset.prod_empty, norm_one]
    exact Real.one_le_exp (by positivity)
  · refine (norm_weier_le hy m hm).trans (Real.exp_le_exp.2 ?_)
    have : (0 : ℝ) ≤ 1 / m := by positivity
    nlinarith [sq_nonneg ρ, mul_nonneg (sq_nonneg ρ) this]

theorem norm_weier_sub_le {ρ : ℝ} {y : ℂ} (hy : ‖y‖ ≤ ρ) (m : ℕ) (hm : 1 ≤ m) (hρ : ρ ≤ m) (n : ℕ)
    (hn : m ≤ n) :
    ‖weier n y - weier m y‖ ≤ Real.exp (6 * ρ ^ 2) * (3 * ρ ^ 2) * (1 / m - 1 / n) := by
  have h0 : 0 ≤ ρ := (norm_nonneg y).trans hy
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn1 : 1 ≤ n := hm.trans hn
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hw := norm_div_nat_le hy (n + 1)
    have hw1 : ‖y / ((n + 1 : ℕ) : ℂ)‖ ≤ 1 := hw.trans (by
      rw [div_le_one (by positivity)]; push_cast; linarith)
    have h1 : ‖weier (n + 1) y - weier n y‖ ≤
        Real.exp (6 * ρ ^ 2) * (3 * ρ ^ 2) * (1 / n - 1 / ((n + 1 : ℕ) : ℝ)) := by
      have e : weier (n + 1) y - weier n y = weier n y *
          ((1 - y / ((n + 1 : ℕ) : ℂ)) * Complex.exp (y / ((n + 1 : ℕ) : ℂ)) - 1) := by
        rw [weier_succ]; ring
      rw [e, norm_mul]
      calc _ ≤ Real.exp (6 * ρ ^ 2) * (3 * (ρ / ((n + 1 : ℕ) : ℝ)) ^ 2) := by
            gcongr
            · exact norm_weier_le' hy n
            · exact (norm_factor_sub_one_le hw1).trans (by gcongr)
        _ = Real.exp (6 * ρ ^ 2) * (3 * ρ ^ 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ _ := by
            have := inv_sq_step n hn1
            gcongr
    have e : weier (n + 1) y - weier m y =
        (weier (n + 1) y - weier n y) + (weier n y - weier m y) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith

/-! ## 3. The limit -/

theorem weier_eq (m : ℕ) (y : ℂ) :
    weier m y = Complex.exp ((harmonic m : ℝ) * y) * ∏ i ∈ Finset.Icc 1 m, (1 - y / (i : ℂ)) := by
  rw [weier, Finset.prod_mul_distrib, ← Complex.exp_sum, mul_comm]
  congr 2
  rw [harmonic_eq_sum_Icc]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [div_eq_inv_mul]

theorem prod_one_sub_eq (y : ℂ) (m : ℕ) :
    ∏ i ∈ Finset.Icc 1 m, (1 - y / (i : ℂ)) =
      (∏ j ∈ Finset.range m, (1 - y + j)) / (m.factorial : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
    have h2 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem tendsto_prod_mul_exp (y : ℂ) :
    Tendsto (fun n : ℕ => Complex.exp (Real.log n * y) * ∏ i ∈ Finset.Icc 1 (n + 1), (1 - y / (i : ℂ)))
      atTop (𝓝 (Complex.Gamma (1 - y))⁻¹) := by
  have key : ∀ n : ℕ, 1 ≤ n → Complex.exp (Real.log n * y) *
      ∏ i ∈ Finset.Icc 1 (n + 1), (1 - y / (i : ℂ)) =
        (n : ℂ) / (n + 1) * (Complex.GammaSeq (1 - y) n)⁻¹ := by
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hc : (n : ℂ) ^ (1 - y) = n * Complex.exp (-(Real.log n * y)) := by
      rw [Complex.cpow_def_of_ne_zero hn0, mul_sub, mul_one, sub_eq_add_neg,
        Complex.exp_add, Complex.exp_log hn0, Complex.natCast_log]
    rw [prod_one_sub_eq, Complex.GammaSeq, hc, Nat.factorial_succ]
    have h1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
    have h2 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [Complex.exp_neg, inv_div]
    have h3 := Complex.exp_ne_zero (Real.log n * y)
    push_cast
    field_simp
  have h1 : Tendsto (fun n : ℕ => (n : ℂ) / (n + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (𝕜 := ℂ) 1
  by_cases hG : Complex.Gamma (1 - y) = 0
  · obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff _).1 hG
    have hy : y = ((m + 1 : ℕ) : ℂ) := by push_cast; linear_combination -hm
    rw [hG, inv_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    symm
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := m + 1) (by simp; omega) ?_)
    rw [hy, div_self (by exact_mod_cast (by omega : m + 1 ≠ 0)), sub_self]
  · have h2 := h1.mul ((Complex.GammaSeq_tendsto_Gamma (1 - y)).inv₀ hG)
    rw [one_mul] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (key n hn).symm

theorem tendsto_weier (y : ℂ) : Tendsto (fun m : ℕ => weier m y) atTop (𝓝 (Efun y)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 : Tendsto (fun n : ℕ => (((harmonic (n + 1) : ℚ) : ℝ) - Real.log n)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
    have h := Real.tendsto_harmonic_sub_log.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h
    refine h.congr fun n => ?_
    rw [harmonic_succ]
    push_cast
    ring
  have h2 : Tendsto (fun n : ℕ => Complex.exp
      ((((((harmonic (n + 1) : ℚ) : ℝ) - Real.log n : ℝ)) : ℂ) * y)) atTop
        (𝓝 (Complex.exp (Real.eulerMascheroniConstant * y))) :=
    (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp h1).mul_const y)
  refine (h2.mul (tendsto_prod_mul_exp y)).congr fun n => ?_
  rw [weier_eq, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem norm_Efun_sub_weier_le {ρ : ℝ} {y : ℂ} (hy : ‖y‖ ≤ ρ) (m : ℕ) (hm : 1 ≤ m) (hρ : ρ ≤ m) :
    ‖Efun y - weier m y‖ ≤ Real.exp (6 * ρ ^ 2) * (3 * ρ ^ 2) / m := by
  refine le_of_tendsto (((tendsto_weier y).sub_const _).norm) ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  refine (norm_weier_sub_le hy m hm hρ n hn).trans ?_
  have h : (0 : ℝ) ≤ 1 / n := by positivity
  have h' : 0 ≤ Real.exp (6 * ρ ^ 2) * (3 * ρ ^ 2) := by positivity
  calc _ ≤ Real.exp (6 * ρ ^ 2) * (3 * ρ ^ 2) * (1 / m) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ h) h'
    _ = _ := by ring

theorem norm_Efun_le {ρ : ℝ} {y : ℂ} (hy : ‖y‖ ≤ ρ) : ‖Efun y‖ ≤ Real.exp (6 * ρ ^ 2) :=
  le_of_tendsto (tendsto_weier y).norm (Eventually.of_forall fun m => norm_weier_le' hy m)

/-! ## 4. `Λ_N` and harmonic numbers -/

theorem harmonic_le_Lam {r N : ℕ} (hr : 1 ≤ r) (hN : 2 * r + 1 ≤ N) :
    ((harmonic (N - 2 * r) : ℚ) : ℝ) ≤ Lam N := by
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant (N - 2 * r)
  rw [Real.eulerMascheroniSeq] at h1
  have h2 : Real.log (((N - 2 * r : ℕ) : ℝ) + 1) ≤ Real.log N := by
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast (by omega : N - 2 * r + 1 ≤ N)
  rw [Lam]
  linarith

theorem abs_Lam_sub_harmonic_le {r N : ℕ} (hN : 2 * r + 1 ≤ N) :
    |Lam N - ((harmonic (N - 2 * r) : ℚ) : ℝ)| ≤ (2 * r + 1) / ((N - 2 * r : ℕ) : ℝ) := by
  have hmN : N = (N - 2 * r) + 2 * r := by omega
  have hm1 : 1 ≤ N - 2 * r := by omega
  generalize N - 2 * r = m at hmN hm1
  subst hmN
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant m
  have h2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' m
  rw [Real.eulerMascheroniSeq] at h1
  rw [Real.eulerMascheroniSeq', ite_eq_right (by omega)] at h2
  have h3 : Real.log ((m + 2 * r : ℕ) : ℝ) - Real.log m ≤ 2 * r / m := by
    rw [← Real.log_div (by positivity) hm0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    push_cast
    field_simp
    ring
  have h4 : Real.log ((m : ℝ) + 1) - Real.log m ≤ 1 / m := by
    rw [← Real.log_div (by positivity) hm0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have h5 : Real.log m ≤ Real.log ((m + 2 * r : ℕ) : ℝ) := by
    refine Real.log_le_log hm0 ?_
    push_cast
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  rw [Lam, abs_le, add_div]
  have h6 : (0 : ℝ) ≤ 2 * r / m := by positivity
  have h7 : (0 : ℝ) ≤ 1 / m := by positivity
  constructor <;> linarith

/-! ## 5. Convergence of the level functions -/

theorem Flevel_eq (k r N : ℕ) (y : ℂ) : Flevel k r N y =
    (-y * (Complex.exp ((Lam N - ((harmonic (N - 2 * r) : ℚ) : ℝ) : ℝ) * y) * weier (N - 2 * r) y)) ^ k := by
  rw [Flevel, weier_eq, ← mul_assoc (Complex.exp _), ← Complex.exp_add, ← mul_assoc]
  congr 4
  push_cast
  ring

theorem norm_pow_sub_pow_le {a b : ℂ} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (k : ℕ) :
    ‖a ^ k - b ^ k‖ ≤ k * B ^ (k - 1) * ‖a - b‖ := by
  have hB : 0 ≤ B := (norm_nonneg a).trans ha
  rw [← (Commute.all a b).geom_sum₂_mul, norm_mul]
  gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B ^ (k - 1)) fun i hi => ?_).trans ?_)
  · rw [Finset.mem_range] at hi
    rw [norm_mul, norm_pow, norm_pow, show k - 1 = i + (k - 1 - i) by omega, pow_add]
    have : k - 1 - i = i + (k - 1 - i) - i := by omega
    rw [← this]
    gcongr
  · simp

theorem Flevel_approx (k r : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ y : ℂ, ‖y‖ ≤ ρ → ‖Flevel k r N y - Gfun k y‖ ≤ K / N := by
  set B := Real.exp (6 * ρ ^ 2) with hB
  have hB1 : 1 ≤ B := Real.one_le_exp (by positivity)
  set K₁ : ℝ := ρ * (2 * ((2 * r + 1) * ρ) * B + B * (3 * ρ ^ 2)) with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  refine ⟨k * (ρ * (3 * B)) ^ (k - 1) * (K₁ * 2) + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 * r + 2), eventually_ge_atTop (2 * (⌈(2 * r + 1) * ρ⌉₊ + ⌈ρ⌉₊))]
    with N hN hN2 y hy
  set m := N - 2 * r with hm
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hmN : (N : ℝ) ≤ 2 * m := by exact_mod_cast (by omega : N ≤ 2 * m)
  have hm2 : ((⌈(2 * (r : ℝ) + 1) * ρ⌉₊ + ⌈ρ⌉₊ : ℕ) : ℝ) ≤ m := by
    refine Nat.cast_le.2 ?_
    omega
  push_cast at hm2
  have hc1 := Nat.le_ceil ((2 * (r : ℝ) + 1) * ρ)
  have hc2 := Nat.le_ceil ρ
  have hc3 : (0 : ℝ) ≤ ⌈ρ⌉₊ := Nat.cast_nonneg _
  have hc4 : (0 : ℝ) ≤ ⌈(2 * (r : ℝ) + 1) * ρ⌉₊ := Nat.cast_nonneg _
  have hW := norm_weier_le' hy m
  have hE := norm_Efun_le hy
  have hEW := norm_Efun_sub_weier_le hy m hm1 (by linarith)
  set η : ℂ := ((Lam N - ((harmonic m : ℚ) : ℝ) : ℝ) : ℂ) * y with hη
  have hη1 : ‖η‖ ≤ (2 * r + 1) * ρ / m := by
    have := abs_Lam_sub_harmonic_le (r := r) (N := N) (by omega)
    rw [hη, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_div_right_comm]
    gcongr
  have hη2 : ‖η‖ ≤ 1 := hη1.trans (by rw [div_le_one hm0]; linarith)
  have hexp := Complex.norm_exp_sub_one_le hη2
  have h1 : ‖Complex.exp η * weier m y - Efun y‖ ≤
      2 * ((2 * r + 1) * ρ / m) * B + B * (3 * ρ ^ 2) / m := by
    have e : Complex.exp η * weier m y - Efun y =
        (Complex.exp η - 1) * weier m y - (Efun y - weier m y) := by ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hEW)
    rw [norm_mul]
    gcongr
    exact hexp.trans (by gcongr)
  have h2 : ‖Complex.exp η * weier m y‖ ≤ 3 * B := by
    rw [norm_mul]
    gcongr
    have : ‖Complex.exp η‖ ≤ ‖Complex.exp η - 1‖ + ‖(1 : ℂ)‖ := by
      simpa using norm_add_le (Complex.exp η - 1) 1
    rw [norm_one] at this
    linarith
  rw [Flevel_eq, Gfun]
  have ha : ‖-y * (Complex.exp η * weier m y)‖ ≤ ρ * (3 * B) := by
    rw [norm_mul, norm_neg]; gcongr
  have hb : ‖-y * Efun y‖ ≤ ρ * (3 * B) := by
    rw [norm_mul, norm_neg]; gcongr; linarith
  refine (norm_pow_sub_pow_le ha hb k).trans ?_
  have h3 : ‖-y * (Complex.exp η * weier m y) - -y * Efun y‖ ≤ K₁ * (2 / N) := by
    rw [← mul_sub, norm_mul, norm_neg]
    calc _ ≤ ρ * (2 * ((2 * r + 1) * ρ / m) * B + B * (3 * ρ ^ 2) / m) := by gcongr
      _ = K₁ * (1 / m) := by rw [hK₁]; ring
      _ ≤ _ := by
          have : 1 / (m : ℝ) ≤ 2 / N := by
            rw [div_le_div_iff₀ hm0 hN0]; linarith
          gcongr
  calc _ ≤ k * (ρ * (3 * B)) ^ (k - 1) * (K₁ * (2 / N)) := by gcongr
    _ = k * (ρ * (3 * B)) ^ (k - 1) * (K₁ * 2) / N := by ring
    _ ≤ _ := by gcongr; linarith

/-! ## 6. The product over the levels -/

theorem levelProd_shift (r m : ℕ) (hr : 1 ≤ r) (a : ℝ) :
    levelProd r (2 * r + m) a =
      -(a - r) / r * (∏ i ∈ Finset.Icc 1 m, ((i : ℝ) / (r + i))) * ∏ i ∈ Finset.Icc 1 m, (1 - (a - r) / i) := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  rw [levelProd, show 2 * r + m - r = r + m by omega]
  induction m with
  | zero =>
    simp
    field_simp
  | succ m ih =>
    rw [← add_assoc, Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_Icc_succ_top (by omega),
      Finset.prod_Icc_succ_top (by omega)]
    have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((r : ℝ) + (m + 1)) ≠ 0 := by positivity
    have e : 1 - a / ((r + m + 1 : ℕ) : ℝ) =
        (((m + 1 : ℕ) : ℝ) / (r + ((m + 1 : ℕ) : ℝ))) * (1 - (a - r) / ((m + 1 : ℕ) : ℝ)) := by
      push_cast
      have h3 : ((r : ℝ) + m + 1) ≠ 0 := by positivity
      field_simp
      ring
    rw [e]
    ring

theorem levelProd_eq_Flevel (k r : ℕ) (hr : 1 ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∃ c : ℝ, 0 < c ∧ c ≤ K ∧ ∀ a : ℝ,
      Complex.exp (-(k * Lam N * a : ℝ)) * Flevel k r N ((a - r : ℝ) : ℂ) =
        ((c * levelProd r N a ^ k : ℝ) : ℂ) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨(r : ℝ) ^ k, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * r + 1)] with N hN
  obtain ⟨m, rfl⟩ : ∃ m, N = 2 * r + m := ⟨N - 2 * r, by omega⟩
  have hH := harmonic_le_Lam hr hN
  rw [show 2 * r + m - 2 * r = m by omega] at hH
  set Λ := Lam (2 * r + m)
  set P : ℝ := ∏ i ∈ Finset.Icc 1 m, ((i : ℝ) / (r + i)) with hP
  have hP0 : 0 < P := Finset.prod_pos fun i hi => by
    have : 1 ≤ i := (Finset.mem_Icc.1 hi).1
    positivity
  refine ⟨(Real.exp (-(Λ * r)) * (r / P)) ^ k, by positivity, ?_, fun a => ?_⟩
  · refine pow_le_pow_left₀ (by positivity) ?_ k
    have h1 : 1 / P ≤ Real.exp (Λ * r) := by
      rw [hP, one_div, ← Finset.prod_inv_distrib]
      calc _ ≤ ∏ i ∈ Finset.Icc 1 m, Real.exp (r * (i : ℝ)⁻¹) := by
            refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
            have hi1 : (0 : ℝ) < i := by exact_mod_cast (Finset.mem_Icc.1 hi).1
            have := Real.add_one_le_exp (r * (i : ℝ)⁻¹)
            refine le_trans (le_of_eq ?_) this
            field_simp
        _ = Real.exp (r * ((harmonic m : ℚ) : ℝ)) := by
            rw [← Real.exp_sum, ← Finset.mul_sum, harmonic_eq_sum_Icc]
            push_cast; rfl
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    calc Real.exp (-(Λ * r)) * (r / P) = r * (Real.exp (-(Λ * r)) * (1 / P)) := by ring
      _ ≤ r * (Real.exp (-(Λ * r)) * Real.exp (Λ * r)) := by gcongr
      _ = r := by rw [← Real.exp_add]; simp
  · rw [Flevel, show 2 * r + m - 2 * r = m by omega, levelProd_shift r m hr a, ← hP]
    have e : Complex.exp (-(k * Λ * a : ℝ)) = Complex.exp (-(Λ * a : ℝ)) ^ k := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [e, ← mul_pow, ← mul_pow]
    push_cast
    congr 1
    have hPc : (P : ℂ) ≠ 0 := by exact_mod_cast hP0.ne'
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have e2 : Complex.exp (-(Λ * r)) = Complex.exp (-(Λ * a)) * Complex.exp (Λ * (a - r)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [e2, show Lam (2 * r + m) = Λ from rfl]
    field_simp

/-! ## 7. The product away from the origin -/

theorem prod_below_le (r n : ℕ) (hr : 1 ≤ r) (hn : r ≤ n) :
    ∏ i ∈ Finset.Ico r n, (((n : ℝ) - i) / i) ≤ ((r - 1).factorial : ℝ) := by
  have h1 : ∏ i ∈ Finset.Ico r n, ((n : ℝ) - i) = ((n - r).factorial : ℝ) := by
    obtain ⟨d, rfl⟩ : ∃ d, n = r + d := ⟨n - r, by omega⟩
    rw [Finset.prod_Ico_eq_prod_range, show r + d - r = d by omega, ← Finset.prod_range_reflect,
      ← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [show d - 1 - i = d - (i + 1) by omega, Nat.cast_add r (d - (i + 1)), Nat.cast_sub (by omega)]
    push_cast; ring
  have h2 : ((r - 1).factorial : ℝ) * ∏ i ∈ Finset.Ico r n, (i : ℝ) = ((n - 1).factorial : ℝ) := by
    obtain ⟨d, rfl⟩ : ∃ d, n = r + d := ⟨n - r, by omega⟩
    clear h1 hn
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Finset.prod_Ico_succ_top (by omega), ← mul_assoc, ih,
        show r + d + 1 - 1 = (r + d - 1) + 1 by omega, Nat.factorial_succ,
        show r + d - 1 + 1 = r + d by omega]
      push_cast; ring
  have hpos : (0 : ℝ) < ∏ i ∈ Finset.Ico r n, (i : ℝ) := Finset.prod_pos fun i hi => by
    exact_mod_cast (by have := (Finset.mem_Ico.1 hi).1; omega : 0 < i)
  rw [Finset.prod_div_distrib, h1, div_le_iff₀ hpos, h2]
  exact_mod_cast Nat.factorial_le (by omega)

theorem log_le_sum_inv (n q : ℕ) (hn : 1 ≤ n) (hq : n ≤ q) :
    Real.log (q / n) ≤ ∑ i ∈ Finset.Ico n q, 1 / (i : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  induction q, hq using Nat.le_induction with
  | base => simp [hn0.ne']
  | succ q hq ih =>
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    rw [Finset.sum_Ico_succ_top hq]
    have e : ((q + 1 : ℕ) : ℝ) / n = q / n * (1 + 1 / q) := by push_cast; field_simp
    rw [e, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / q by positivity)
    linarith

theorem abs_levelProd_le (r : ℕ) (hr : 1 ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ a : ℝ, (r : ℝ) ≤ a → a ≤ N / 2 →
      |levelProd r N a| ≤ K * Real.exp (-(a * Real.log ((N - r + 1) / (a + 1)))) := by
  refine ⟨((r - 1).factorial : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * r + 2)] with N hN a ha haN
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have ha0 : 0 < a := hr0.trans_le ha
  set n := ⌈a⌉₊ with hn
  have hna : a ≤ n := Nat.le_ceil a
  have hna1 : (n : ℝ) < a + 1 := Nat.ceil_lt_add_one ha0.le
  have hrn : r ≤ n := by exact_mod_cast ha.trans hna
  have hn1 : 1 ≤ n := hr.trans hrn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnN : n ≤ N - r + 1 := by
    have h1 : (n : ℝ) * 2 < N + 2 := by linarith
    have h2 : n * 2 < N + 2 := by exact_mod_cast h1
    omega
  have hset : Finset.Icc r (N - r) = Finset.Ico r (N - r + 1) := by ext i; rw [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [levelProd, hset, ← Finset.prod_Ico_consecutive _ hrn hnN, abs_mul, Finset.abs_prod,
    Finset.abs_prod]
  refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  · refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => ?_).trans (prod_below_le r n hr hrn)
    rw [Finset.mem_Ico] at hi
    have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    have hia : (i : ℝ) < a := Nat.lt_ceil.1 hi.2
    rw [abs_sub_comm, abs_of_nonneg (by rw [sub_nonneg, le_div_iff₀ hi0]; linarith),
      div_sub_one hi0.ne']
    gcongr
  · calc _ ≤ ∏ i ∈ Finset.Ico n (N - r + 1), Real.exp (-(a * (1 / (i : ℝ)))) := by
          refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => ?_
          rw [Finset.mem_Ico] at hi
          have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
          have hia : a ≤ i := hna.trans (by exact_mod_cast hi.1)
          rw [abs_of_nonneg (by rw [sub_nonneg, div_le_one hi0]; exact hia)]
          have := Real.add_one_le_exp (-(a * (1 / (i : ℝ))))
          have e : a / (i : ℝ) = a * (1 / i) := by ring
          rw [e]; linarith
      _ = Real.exp (-(a * ∑ i ∈ Finset.Ico n (N - r + 1), 1 / (i : ℝ))) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib, Finset.mul_sum]
      _ ≤ _ := by
          refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ ha0.le))
          refine le_trans ?_ (log_le_sum_inv n (N - r + 1) hn1 hnN)
          have e : ((N - r + 1 : ℕ) : ℝ) = N - r + 1 := by
            push_cast [Nat.cast_sub (show r ≤ N by omega)]; rfl
          rw [e]
          have hp : (0 : ℝ) < N - r + 1 := by
            rw [← e]; positivity
          refine Real.log_le_log (by positivity) ?_
          gcongr

end ClosedStringFourPointPositivity23
