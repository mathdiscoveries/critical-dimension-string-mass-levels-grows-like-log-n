/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.Setup
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination

/-!
# Low spins: the finite sum is close to an exponential

The function `T(u) = S(u) e^{Y u}` solves a differential equation with a small factor `1/N`. For
constants `K, M, ρ > 0`, large `N`, `0 ≤ λ ≤ K Λ_N` and `l ≤ M √N Λ_N` this forces it to be close
to 1 on the disc `|u| ≤ ρ / Λ_N`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics MeasureTheory

/-! ## 1. The differential equation -/

/-- The coefficient of `u^i` in `Sser`. -/
def serCoeff (N : ℕ) (lam : ℝ) (l i : ℕ) : ℝ :=
  (∏ m ∈ Finset.range i, -(bigY N lam l - (lam + m) ^ 2 / N)) / (i.factorial : ℝ)

/-- `Sser` as a polynomial. -/
def serPoly (N : ℕ) (lam : ℝ) (l : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range (l + 1), C ((serCoeff N lam l i : ℝ) : ℂ) * X ^ i

theorem serPoly_eval (N : ℕ) (lam : ℝ) (l : ℕ) (u : ℂ) :
    (serPoly N lam l).eval u = Sser N lam l u := by
  rw [serPoly, Sser, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, serCoeff]
  push_cast
  ring

theorem serCoeff_succ (N : ℕ) (lam : ℝ) (l i : ℕ) :
    serCoeff N lam l (i + 1) * (i + 1) =
      -(bigY N lam l - (lam + i) ^ 2 / N) * serCoeff N lam l i := by
  have h : (i.factorial : ℝ) ≠ 0 := by positivity
  rw [serCoeff, serCoeff, Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  field_simp

/-- The sum defining `Sser` ends at `i = l` because the next coefficient vanishes. -/
theorem serCoeff_eq_zero (N : ℕ) (lam : ℝ) (l i : ℕ) (h : l < i) : serCoeff N lam l i = 0 := by
  rw [serCoeff, Finset.prod_eq_zero (Finset.mem_range.2 h), zero_div]
  rw [bigY, add_comm lam (l : ℝ), sub_self, neg_zero]

theorem serPoly_coeff (N : ℕ) (lam : ℝ) (l i : ℕ) :
    (serPoly N lam l).coeff i = ((serCoeff N lam l i : ℝ) : ℂ) := by
  rw [serPoly, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [serCoeff_eq_zero N lam l i (by omega), Complex.ofReal_zero]

theorem serPoly_ode (N : ℕ) (lam : ℝ) (l : ℕ) :
    derivative (serPoly N lam l) = -C ((bigY N lam l : ℝ) : ℂ) * serPoly N lam l +
      C (1 / (N : ℂ)) * (C ((lam : ℂ) ^ 2) * serPoly N lam l +
        C (2 * (lam : ℂ) + 1) * (X * derivative (serPoly N lam l)) +
        X * (X * derivative (derivative (serPoly N lam l)))) := by
  ext i
  have h := congrArg (fun x : ℝ => (x : ℂ)) (serCoeff_succ N lam l i)
  push_cast at h
  have e : -C ((bigY N lam l : ℝ) : ℂ) = C (-((bigY N lam l : ℝ) : ℂ)) := by rw [C_neg]
  rw [e]
  simp only [coeff_add, coeff_C_mul, coeff_derivative, serPoly_coeff]
  rcases i with _ | _ | i
  · simp only [coeff_X_mul_zero]
    push_cast at h ⊢
    linear_combination h
  · simp only [coeff_X_mul, coeff_X_mul_zero, coeff_derivative, serPoly_coeff]
    push_cast at h ⊢
    linear_combination h
  · simp only [coeff_X_mul, coeff_derivative, serPoly_coeff]
    push_cast at h ⊢
    linear_combination h

/-- The function `T(u) = S(u) e^{Y u}`. -/
def serT (N : ℕ) (lam : ℝ) (l : ℕ) (u : ℂ) : ℂ :=
  Sser N lam l u * Complex.exp (bigY N lam l * u)

theorem serT_eq (N : ℕ) (lam : ℝ) (l : ℕ) :
    serT N lam l = fun u => (serPoly N lam l).eval u * Complex.exp (bigY N lam l * u) := by
  funext u
  rw [serT, serPoly_eval]

theorem hasDerivAt_exp_mul (c u : ℂ) :
    HasDerivAt (fun u => Complex.exp (c * u)) (c * Complex.exp (c * u)) u := by
  have := ((hasDerivAt_id u).const_mul c).cexp
  simpa [mul_comm] using this

theorem deriv_serT (N : ℕ) (lam : ℝ) (l : ℕ) :
    deriv (serT N lam l) = fun u => ((derivative (serPoly N lam l)).eval u +
      bigY N lam l * (serPoly N lam l).eval u) * Complex.exp (bigY N lam l * u) := by
  funext u
  rw [serT_eq]
  refine (((serPoly N lam l).hasDerivAt u).mul (hasDerivAt_exp_mul _ u)).deriv.trans ?_
  ring

theorem deriv_deriv_serT (N : ℕ) (lam : ℝ) (l : ℕ) :
    deriv (deriv (serT N lam l)) = fun u => ((derivative (derivative (serPoly N lam l))).eval u +
      2 * bigY N lam l * (derivative (serPoly N lam l)).eval u +
      (bigY N lam l : ℂ) ^ 2 * (serPoly N lam l).eval u) * Complex.exp (bigY N lam l * u) := by
  funext u
  rw [deriv_serT]
  refine ((((derivative (serPoly N lam l)).hasDerivAt u).add
    (((serPoly N lam l).hasDerivAt u).const_mul _)).mul (hasDerivAt_exp_mul _ u)).deriv.trans ?_
  simp only [Pi.add_apply]
  ring

theorem differentiable_serT (N : ℕ) (lam : ℝ) (l : ℕ) : Differentiable ℂ (serT N lam l) := by
  rw [serT_eq]
  exact fun u => (((serPoly N lam l).hasDerivAt u).mul (hasDerivAt_exp_mul _ u)).differentiableAt

/-- The equation `T' = (1/N) (λ - Y u + u d/du)² T`. -/
theorem serT_ode (N : ℕ) (lam : ℝ) (l : ℕ) (u : ℂ) :
    deriv (serT N lam l) u = 1 / (N : ℂ) * ((lam : ℂ) ^ 2 * serT N lam l u +
      (2 * lam + 1) * u * (deriv (serT N lam l) u - bigY N lam l * serT N lam l u) +
      u ^ 2 * (deriv (deriv (serT N lam l)) u - 2 * bigY N lam l * deriv (serT N lam l) u +
        (bigY N lam l : ℂ) ^ 2 * serT N lam l u)) := by
  have h := congrArg (eval u) (serPoly_ode N lam l)
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg] at h
  rw [deriv_deriv_serT, deriv_serT, serT_eq]
  linear_combination Complex.exp (bigY N lam l * u) * h

theorem serT_zero (N : ℕ) (lam : ℝ) (l : ℕ) : serT N lam l 0 = 1 := by
  rw [serT_eq]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  rw [← coeff_zero_eq_eval_zero, serPoly_coeff, serCoeff]
  simp

/-! ## 2. One step of the iteration -/

theorem norm_deriv_serT_le (N : ℕ) (lam : ℝ) (l : ℕ) {A R δ : ℝ} (hδ : 0 < δ)
    (hA : ∀ u : ℂ, ‖u‖ ≤ R → ‖serT N lam l u‖ ≤ A) (u : ℂ) (hu : ‖u‖ ≤ R - δ) :
    ‖deriv (serT N lam l) u‖ ≤ A / δ ∧ ‖deriv (deriv (serT N lam l)) u‖ ≤ 2 * A / δ ^ 2 := by
  have hs : ∀ z ∈ Metric.sphere u δ, ‖serT N lam l z‖ ≤ A := by
    intro z hz
    refine hA z ?_
    have h1 : ‖z - u‖ = δ := by rwa [mem_sphere_iff_norm] at hz
    have := norm_add_le u (z - u)
    rw [add_sub_cancel] at this
    linarith
  constructor
  · exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
      (differentiable_serT N lam l).diffContOnCl hs
  · have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hδ
      (differentiable_serT N lam l).diffContOnCl hs
    rw [iteratedDeriv_succ, iteratedDeriv_one] at this
    simpa using this

theorem serT_step (N : ℕ) (hN : 0 < N) (lam : ℝ) (hlam : 0 ≤ lam) (l : ℕ) {A R δ : ℝ} (hδ : 0 < δ)
    (hR : δ ≤ R) (hA : ∀ u : ℂ, ‖u‖ ≤ R → ‖serT N lam l u‖ ≤ A) (u : ℂ) (hu : ‖u‖ ≤ R - δ) :
    ‖serT N lam l u - 1‖ ≤ R * (1 / N * (lam ^ 2 + (2 * lam + 1) * (R / δ + R * bigY N lam l) +
      (2 * (R / δ) ^ 2 + 2 * (R / δ) * (R * bigY N lam l) + (R * bigY N lam l) ^ 2)) * A) := by
  have hY : 0 ≤ bigY N lam l := by unfold bigY; positivity
  have hR0 : 0 < R := hδ.trans_le hR
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simpa using hR0.le))
  have hYn : ‖((bigY N lam l : ℝ) : ℂ)‖ = bigY N lam l := by
    rw [Complex.norm_real, Real.norm_of_nonneg hY]
  have key : ∀ v ∈ Metric.closedBall (0 : ℂ) (R - δ), ‖deriv (serT N lam l) v‖ ≤
      1 / N * (lam ^ 2 + (2 * lam + 1) * (R / δ + R * bigY N lam l) +
      (2 * (R / δ) ^ 2 + 2 * (R / δ) * (R * bigY N lam l) + (R * bigY N lam l) ^ 2)) * A := by
    intro v hv
    rw [mem_closedBall_zero_iff] at hv
    obtain ⟨h1, h2⟩ := norm_deriv_serT_le N lam l hδ hA v hv
    have hvR : ‖v‖ ≤ R := by linarith
    have h0 := hA v hvR
    have hl1 : ‖(2 * lam + 1 : ℂ)‖ = 2 * lam + 1 := by
      rw [show (2 * lam + 1 : ℂ) = ((2 * lam + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have hl2 : ‖(lam : ℂ) ^ 2‖ = lam ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hlam]
    rw [serT_ode, norm_mul]
    have hn : ‖1 / (N : ℂ)‖ = 1 / N := by rw [norm_div, norm_one, Complex.norm_natCast]
    rw [hn, mul_assoc (1 / (N : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ lam ^ 2 * A + (2 * lam + 1) * R * (A / δ + bigY N lam l * A) +
          R ^ 2 * (2 * A / δ ^ 2 + 2 * bigY N lam l * (A / δ) + bigY N lam l ^ 2 * A) := by
          refine (norm_add₃_le).trans (add_le_add_three ?_ ?_ ?_)
          · rw [norm_mul, hl2]; gcongr
          · rw [norm_mul, norm_mul, hl1]
            gcongr
            refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
            rw [norm_mul, hYn]; gcongr
          · rw [norm_mul, norm_pow]
            gcongr
            refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
              (add_le_add h2 ?_)) ?_)
            · rw [norm_mul, norm_mul, hYn, Complex.norm_ofNat]; gcongr
            · rw [norm_mul, norm_pow, hYn]; gcongr
      _ = _ := by field_simp
  have := (convex_closedBall (0 : ℂ) (R - δ)).norm_image_sub_le_of_norm_deriv_le
    (fun v _ => differentiable_serT N lam l v) key
    (Metric.mem_closedBall_self (by linarith)) (mem_closedBall_zero_iff.2 hu)
  rw [serT_zero, sub_zero] at this
  refine this.trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right (by linarith) ?_))
  positivity

/-! ## 3. The first bound and the iteration -/

theorem abs_serCoeff_le (N : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) (l i : ℕ) (hi : i ≤ l) :
    |serCoeff N lam l i| ≤ bigY N lam l ^ i / (i.factorial : ℝ) := by
  rw [serCoeff, abs_div, Nat.abs_cast, Finset.abs_prod]
  gcongr
  rw [← Finset.card_range i, ← Finset.prod_const, Finset.card_range]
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

theorem norm_serT_le (N : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) (l : ℕ) (u : ℂ) :
    ‖serT N lam l u‖ ≤ Real.exp (2 * bigY N lam l * ‖u‖) := by
  have hY : 0 ≤ bigY N lam l := by unfold bigY; positivity
  have h1 : ‖(serPoly N lam l).eval u‖ ≤ Real.exp (bigY N lam l * ‖u‖) := by
    rw [serPoly, eval_finsetSum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi => ?_).trans
      (Real.sum_le_exp_of_nonneg (by positivity) (l + 1)))
    rw [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, mul_div_right_comm]
    gcongr
    exact abs_serCoeff_le N lam hlam l i (by have := Finset.mem_range.1 hi; omega)
  rw [serT_eq]
  dsimp only
  rw [norm_mul, Complex.norm_exp, show 2 * bigY N lam l * ‖u‖ =
    bigY N lam l * ‖u‖ + bigY N lam l * ‖u‖ by ring, Real.exp_add]
  refine mul_le_mul h1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
  rw [Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm u) hY

/-- The step on the radii `r (2 - j/m)`. -/
theorem serT_refine (N : ℕ) (hN : 0 < N) (lam : ℝ) (hlam : 0 ≤ lam) (l m : ℕ) (hm : 0 < m)
    {r q A : ℝ} (hr : 0 < r)
    (hq : 2 * r * (1 / N * (lam ^ 2 + (2 * lam + 1) * (2 * m + 2 * r * bigY N lam l) +
      (2 * (2 * m) ^ 2 + 2 * (2 * m) * (2 * r * bigY N lam l) + (2 * r * bigY N lam l) ^ 2))) ≤ q)
    (hA0 : 0 ≤ A) (j : ℕ) (hj : j + 1 ≤ m)
    (hA : ∀ u : ℂ, ‖u‖ ≤ r * (2 - j / m) → ‖serT N lam l u‖ ≤ A) :
    ∀ u : ℂ, ‖u‖ ≤ r * (2 - (j + 1 : ℕ) / m) → ‖serT N lam l u - 1‖ ≤ q * A := by
  intro u hu
  have hY : 0 ≤ bigY N lam l := by unfold bigY; positivity
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
  have hjm : (j : ℝ) / m + 1 / m ≤ 1 := by rw [← add_div, div_le_one hm']; exact hj'
  have hδ : 0 < r / m := by positivity
  have hjn : 0 ≤ (j : ℝ) / m := by positivity
  have hR2 : r * (2 - j / m) ≤ 2 * r := by nlinarith
  have hRδ : r / m ≤ r * (2 - j / m) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by linarith) hr.le
  have hR0 : 0 < r * (2 - (j : ℝ) / m) := hδ.trans_le hRδ
  have h := serT_step N hN lam hlam l hδ hRδ hA u (by
    refine hu.trans (le_of_eq ?_)
    push_cast
    ring)
  have hquot : r * (2 - j / m) / (r / m) ≤ 2 * m := by
    rw [div_le_iff₀ hδ, show 2 * (m : ℝ) * (r / m) = 2 * r by field_simp]
    exact hR2
  refine h.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hq) hA0
  gcongr

/-- After `j ≤ m` steps the bound is `2 + q ^ j * exp c` on the disc of radius `r (2 - j/m)`. In
`Sser_approx` the parameters are chosen so that, for large `N`, the last bound used is at most 3. -/
theorem serT_iterate (N : ℕ) (hN : 0 < N) (lam : ℝ) (hlam : 0 ≤ lam) (l m : ℕ) (hm : 0 < m)
    {r c q : ℝ} (hr : 0 < r) (hq0 : 0 ≤ q)
    (hq : 2 * r * (1 / N * (lam ^ 2 + (2 * lam + 1) * (2 * m + 2 * r * bigY N lam l) +
      (2 * (2 * m) ^ 2 + 2 * (2 * m) * (2 * r * bigY N lam l) + (2 * r * bigY N lam l) ^ 2))) ≤ q)
    (hq2 : q ≤ 1 / 2) (hc : 4 * r * bigY N lam l ≤ c) (j : ℕ) (hj : j ≤ m) :
    ∀ u : ℂ, ‖u‖ ≤ r * (2 - j / m) → ‖serT N lam l u‖ ≤ 2 + q ^ j * Real.exp c := by
  have hY : 0 ≤ bigY N lam l := by unfold bigY; positivity
  induction j with
  | zero =>
    intro u hu
    refine (norm_serT_le N lam hlam l u).trans ?_
    have : Real.exp (2 * bigY N lam l * ‖u‖) ≤ Real.exp c := by
      refine Real.exp_le_exp.2 (le_trans ?_ hc)
      rw [Nat.cast_zero, zero_div, sub_zero] at hu
      nlinarith
    rw [pow_zero, one_mul]
    linarith
  | succ j ih =>
    intro u hu
    have hstep := serT_refine N hN lam hlam l m hm hr hq (by positivity) j hj (ih (by omega)) u hu
    have := norm_add_le (serT N lam l u - 1) 1
    rw [sub_add_cancel, norm_one] at this
    calc _ ≤ q * (2 + q ^ j * Real.exp c) + 1 := by linarith
      _ ≤ _ := by rw [pow_succ]; nlinarith

theorem eventually_Lam_le (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, Lam N ≤ ε * √(N : ℝ) := by
  have h1 := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 := h1.bound (half_pos hε)
  have h3 : ∀ᶠ N : ℕ in atTop, 2 / ε * Real.eulerMascheroniConstant ≤ √(N : ℝ) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [h2, h3] with N h2 h3
  simp only [Function.comp_apply, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at h2
  have h4 := (le_abs_self _).trans h2
  have h5 : Real.eulerMascheroniConstant ≤ ε / 2 * √(N : ℝ) := by
    calc _ = ε / 2 * (2 / ε * Real.eulerMascheroniConstant) := by field_simp
      _ ≤ _ := by gcongr
  rw [Lam]
  linarith

theorem eventually_one_le_Lam : ∀ᶠ N : ℕ in atTop, 1 ≤ Lam N := by
  have h := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [h] with N h
  have := Real.one_half_lt_eulerMascheroniConstant
  simp only [Function.comp_apply] at h
  rw [Lam]
  linarith

theorem Sser_approx (K M ρ : ℝ) (hK : 0 < K) (hM : 0 < M) (hρ : 0 < ρ) :
    ∀ᶠ N : ℕ in atTop, ∀ lam : ℝ, 0 ≤ lam → lam ≤ K * Lam N → ∀ l : ℕ, (l : ℝ) ≤ M * √(N : ℝ) * Lam N →
      ∀ u : ℂ, ‖u‖ ≤ ρ / Lam N →
        ‖Sser N lam l u * Complex.exp (bigY N lam l * u) - 1‖ ≤ 1 / √(N : ℝ) := by
  set P : ℝ := (K + M) ^ 2 with hP
  have hP0 : 0 < P := by positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (8 * ρ * P)
  set n : ℝ := ((m + 1 : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set B : ℝ := K ^ 2 + (2 * K + 1) * (2 * n + 2 * ρ * P) +
    (2 * (2 * n) ^ 2 + 2 * (2 * n) * (2 * ρ * P) + (2 * ρ * P) ^ 2) with hB
  have hB0 : 0 < B := by positivity
  filter_upwards [eventually_one_le_Lam, eventually_Lam_le (1 / (8 * ρ * B)) (by positivity),
    eventually_ge_atTop 1] with N hL1 hL2 hN lam hlam0 hlam l hl u hu
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL0 : 0 < Lam N := by linarith
  have hs1 : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 hNr
  have hs2 : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt (by linarith)
  have hY0 : 0 ≤ bigY N lam l := by unfold bigY; positivity
  have hY : bigY N lam l ≤ P * Lam N ^ 2 := by
    rw [bigY, div_le_iff₀ (by linarith)]
    have h1 : (l : ℝ) + lam ≤ (K + M) * √(N : ℝ) * Lam N := by
      have : K * Lam N ≤ K * √(N : ℝ) * Lam N := by
        rw [mul_right_comm]; exact le_mul_of_one_le_right (by positivity) hs1
      linarith
    calc ((l : ℝ) + lam) ^ 2 ≤ ((K + M) * √(N : ℝ) * Lam N) ^ 2 := by gcongr
      _ = P * Lam N ^ 2 * (√(N : ℝ) * √(N : ℝ)) := by rw [hP]; ring
      _ = _ := by rw [hs2]
  set r : ℝ := ρ / Lam N with hr
  have hr0 : 0 < r := by positivity
  have hrY : r * bigY N lam l ≤ ρ * P * Lam N := by
    calc r * bigY N lam l ≤ r * (P * Lam N ^ 2) := by gcongr
      _ = _ := by rw [hr]; field_simp
  have hrY0 : 0 ≤ r * bigY N lam l := by positivity
  set q : ℝ := 1 / (4 * √(N : ℝ)) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq2 : q ≤ 1 / 2 := by
    rw [hq]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hqB : 2 * r * (1 / N * (lam ^ 2 + (2 * lam + 1) * (2 * n + 2 * r * bigY N lam l) +
      (2 * (2 * n) ^ 2 + 2 * (2 * n) * (2 * r * bigY N lam l) + (2 * r * bigY N lam l) ^ 2))) ≤ q := by
    have e1 : 2 * n ≤ 2 * n * Lam N := le_mul_of_one_le_right (by positivity) hL1
    have e2 : 2 * r * bigY N lam l ≤ 2 * ρ * P * Lam N := by linarith
    have e2' : 0 ≤ 2 * r * bigY N lam l := by positivity
    have e3 : 2 * lam + 1 ≤ (2 * K + 1) * Lam N := by linarith
    have hb : lam ^ 2 + (2 * lam + 1) * (2 * n + 2 * r * bigY N lam l) +
        (2 * (2 * n) ^ 2 + 2 * (2 * n) * (2 * r * bigY N lam l) + (2 * r * bigY N lam l) ^ 2) ≤
        B * Lam N ^ 2 := by
      calc _ ≤ (K * Lam N) ^ 2 + ((2 * K + 1) * Lam N) * (2 * n * Lam N + 2 * ρ * P * Lam N) +
          (2 * (2 * n * Lam N) ^ 2 + 2 * (2 * n * Lam N) * (2 * ρ * P * Lam N) +
            (2 * ρ * P * Lam N) ^ 2) := by gcongr
        _ = _ := by rw [hB]; ring
    calc _ ≤ 2 * r * (1 / N * (B * Lam N ^ 2)) := by gcongr
      _ = 2 * ρ * B * Lam N / N := by rw [hr]; field_simp
      _ ≤ 2 * ρ * B * (1 / (8 * ρ * B) * √(N : ℝ)) / N := by gcongr
      _ = q := by
        rw [hq]
        nth_rewrite 2 [← hs2]
        field_simp
        norm_num
  have hc : 4 * r * bigY N lam l ≤ 4 * ρ * P * Lam N := by linarith
  have hit := serT_iterate N hN lam hlam0 l (m + 1) (Nat.succ_pos m) hr0 hq0 hqB hq2 hc m (by omega)
  have hfin := serT_refine N hN lam hlam0 l (m + 1) (Nat.succ_pos m) hr0 hqB (by positivity) m le_rfl
    hit u (by
      refine hu.trans (le_of_eq ?_)
      rw [div_self (by positivity)]
      ring)
  have hsmall : q ^ m * Real.exp (4 * ρ * P * Lam N) ≤ 1 := by
    have hq3 : q ≤ Real.exp (-(Real.log N / 2 + 1)) := by
      have h4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      have h5 : √(N : ℝ) = Real.exp (Real.log N / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; ring_nf
      rw [Real.exp_neg, Real.exp_add, ← h5, hq, one_div]
      refine inv_anti₀ (by positivity) ?_
      rw [mul_comm 4]
      gcongr
    have hlog : 0 ≤ Real.log N := Real.log_nonneg hNr
    have hγ := Real.eulerMascheroniConstant_lt_two_thirds
    calc _ ≤ Real.exp (-(Real.log N / 2 + 1)) ^ m * Real.exp (4 * ρ * P * Lam N) := by gcongr
      _ = Real.exp (m * -(Real.log N / 2 + 1) + 4 * ρ * P * Lam N) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ 1 := by
        rw [Real.exp_le_one_iff, Lam]
        have h6 : 8 * ρ * P * (Real.log N / 2 + 1) ≤ m * (Real.log N / 2 + 1) := by gcongr
        have h7 : 0 < ρ * P := by positivity
        nlinarith
  refine hfin.trans ?_
  calc _ ≤ q * (2 + 1) := by gcongr
    _ ≤ 1 / √(N : ℝ) := by
      rw [hq, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith

end ClosedStringFourPointPositivity23
