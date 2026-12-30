/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.KeyMoments
public import ClosedStringFourPointPositivity23.KeyTaylor

/-!
# Low spins: replacing the level function by a Taylor polynomial

Let `k ∈ {1, 2}`, `r ≥ 1`, `λ ≥ 1` with `λ = O(Λ_N)`, and `Y = O(Λ_N²)`. In the integral over `0 ≤
a ≤ N/2` the level function, with its weight factor, may be replaced by its Taylor polynomial of
degree of order `Λ_N` at a bounded real point, and the integral extended to all `a > 0`. For large
`N` the error is at most a constant times `e^{-Λ_N}` times the main term. There are three ranges:
`a ≤ A` (Taylor remainder), `a > A` for the polynomial (exponential decay), and `A < a ≤ N/2` for
the level function itself.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Filter Topology MeasureTheory Set

/-- Comparison of a Gamma integral with the main term. -/
theorem gamma_ratio (N : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (l : ℕ) {z₀ δ x y : ℝ} (hz : 0 < z₀)
    (hδ : 0 < δ) (h : x + bigY N lam l / z₀ + (lam + 1 / 2) * Real.log (z₀ / δ) ≤ y) :
    Real.exp x * (Real.Gamma (lam + 1 / 2) * δ ^ (-(lam + 1 / 2))) ≤
      Real.exp y * Phi0 N lam l z₀ := by
  have hG := Real.Gamma_pos_of_pos (show 0 < lam + 1 / 2 by linarith)
  have h1 : δ ^ (-(lam + 1 / 2)) = z₀ ^ (-(lam + 1 / 2)) *
      Real.exp ((lam + 1 / 2) * Real.log (z₀ / δ)) := by
    rw [Real.rpow_def_of_pos hδ, Real.rpow_def_of_pos hz, ← Real.exp_add,
      Real.log_div hz.ne' hδ.ne']
    congr 1; ring
  rw [h1, Phi0]
  calc _ = Real.Gamma (lam + 1 / 2) * z₀ ^ (-(lam + 1 / 2)) * Real.exp (-(bigY N lam l / z₀)) *
        Real.exp (x + bigY N lam l / z₀ + (lam + 1 / 2) * Real.log (z₀ / δ)) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_neg]; field_simp
    _ ≤ Real.Gamma (lam + 1 / 2) * z₀ ^ (-(lam + 1 / 2)) * Real.exp (-(bigY N lam l / z₀)) *
        Real.exp y := by gcongr
    _ = _ := by ring

/-- On the real axis the integrand is a constant times a power of the level polynomial and two
weights that depend on `a`. -/
theorem level_integrand_eq {k r N : ℕ} (hN : 1 ≤ N) {c : ℝ}
    (hc : ∀ a : ℝ, Complex.exp (-(k * Lam N * a : ℝ)) * Flevel k r N ((a - r : ℝ) : ℂ) =
        ((c * levelProd r N a ^ k : ℝ) : ℂ)) (lam : ℝ) (l : ℕ) {a : ℝ} (ha : a ≤ N / 2) :
    Complex.exp (-(k * Lam N * a : ℝ)) * Fhat k r N lam a * ((wker N lam l a : ℝ) : ℂ) =
      ((c * (levelProd r N a ^ k * (1 - a / N) ^ (lam - 1 / 2) * wker N lam l a) : ℝ) : ℂ) := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 0 ≤ 1 - a / N := by
    rw [sub_nonneg, div_le_one h0]; linarith
  have h2 : (1 - (a : ℂ) / N) ^ ((lam - 1 / 2 : ℝ) : ℂ) = (((1 - a / N) ^ (lam - 1 / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow h1]; push_cast; rfl
  have h3 := hc a
  rw [Fhat, h2]
  have h4 : ((a : ℂ) - r) = ((a - r : ℝ) : ℂ) := by push_cast; rfl
  rw [h4]
  calc _ = (Complex.exp (-(k * Lam N * a : ℝ)) * Flevel k r N ((a - r : ℝ) : ℂ)) *
        (((1 - a / N) ^ (lam - 1 / 2) : ℝ) : ℂ) * ((wker N lam l a : ℝ) : ℂ) := by ring
    _ = _ := by rw [h3]; push_cast; ring

/-- The range `A ≤ a ≤ N/2`: the product over the level is small. -/
theorem level_tail (k r : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ lam : ℝ, 1 ≤ lam → ∀ l : ℕ, ∀ A a : ℝ, (r : ℝ) ≤ A →
      A ≤ a → a ≤ N / 2 →
      ‖Complex.exp (-(k * Lam N * a : ℝ)) * Fhat k r N lam a * ((wker N lam l a : ℝ) : ℂ)‖ ≤
        K * (Real.exp (32 * bigY N lam l / (k * Lam N) - k * Lam N * A / 32) *
            (a ^ (lam - 1 / 2) * Real.exp (-(k * Lam N / 16 * a))) +
          Real.exp (8 * bigY N lam l - √(N : ℝ) / 16) *
            (a ^ (lam - 1 / 2) * Real.exp (-(1 / 16 * a)))) := by
  obtain ⟨K₁, hK₁, h1⟩ := levelProd_eq_Flevel k r hr
  obtain ⟨K₂, hK₂, h2⟩ := abs_levelProd_le r hr
  have hk1 : (1 : ℝ) ≤ k := by rcases hk with rfl | rfl <;> norm_num
  refine ⟨K₁ * K₂ ^ k, by positivity, ?_⟩
  filter_upwards [h1, h2, eventually_ge_atTop (4 * r + 2), tendsto_Lam.eventually_ge_atTop 8] with
    N hN1 hN2 hNr hL lam hlam l A a hrA hAa ha
  obtain ⟨c, hc0, hcK, hc⟩ := hN1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hNr' : 4 * (r : ℝ) + 2 ≤ N := by exact_mod_cast hNr
  have h1N : 1 ≤ N := by omega
  have h0 : (0 : ℝ) < N := by linarith
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hs : 0 ≤ lam - 1 / 2 := by linarith
  have hrat0 : 0 ≤ 1 - a / N := by rw [sub_nonneg, div_le_one h0]; linarith
  have hrat : (1 - a / N) ^ (lam - 1 / 2) ≤ 1 :=
    Real.rpow_le_one hrat0 (by linarith [show 0 ≤ a / N by positivity]) hs
  set z := k * Lam N with hz
  set Y := bigY N lam l with hY
  have hY0 : 0 ≤ Y := bigY_nonneg N lam l
  have hz0 : 0 < z := by rw [hz]; nlinarith
  set ell := Real.log ((N - r + 1) / (a + 1)) with hell
  rw [level_integrand_eq h1N hc lam l ha, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_mul, abs_of_pos hc0, abs_pow, abs_of_nonneg (Real.rpow_nonneg hrat0 _)]
  have hP : |levelProd r N a| ^ k ≤ K₂ ^ k * Real.exp (-(k * (a * ell))) := by
    calc _ ≤ (K₂ * Real.exp (-(a * ell))) ^ k := by gcongr; exact hN2 a (by linarith) ha
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hmain : ∀ η E : ℝ, 0 < η → -(k * (a * ell)) + (Y / η + η * a) ≤ E →
      c * (|levelProd r N a| ^ k * (1 - a / N) ^ (lam - 1 / 2) * |wker N lam l a|) ≤
        K₁ * K₂ ^ k * (a ^ (lam - 1 / 2) * Real.exp E) := by
    intro η E hη hE
    have h3 := abs_wker_le N hlam l ha0 hη
    calc _ ≤ K₁ * ((K₂ ^ k * Real.exp (-(k * (a * ell)))) * 1 *
          (Real.exp (Y / η) * (a ^ (lam - 1 / 2) * Real.exp (η * a)))) := by gcongr
      _ = K₁ * K₂ ^ k * (a ^ (lam - 1 / 2) *
          Real.exp (-(k * (a * ell)) + (Y / η + η * a))) := by
          rw [Real.exp_add, Real.exp_add]; ring
      _ ≤ _ := by gcongr
  have hapos : 0 < a ^ (lam - 1 / 2) := Real.rpow_pos_of_pos ha0 _
  rcases le_total a √(N : ℝ) with hsq | hsq
  · have hl : Lam N / 4 ≤ ell := by
      have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 h0
      have h4 : √(N : ℝ) / 4 ≤ (N - r + 1) / (a + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith [Real.mul_self_sqrt h0.le]
      have h5 : Real.log (√(N : ℝ) / 4) ≤ ell := Real.log_le_log (by positivity) h4
      rw [Real.log_div hsN.ne' (by norm_num), Real.log_sqrt h0.le] at h5
      have h6 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have h7 := Real.log_two_lt_d9
      have h8 := Real.eulerMascheroniConstant_lt_two_thirds
      have h9 : Lam N = Real.log N + Real.eulerMascheroniConstant := rfl
      linarith
    have h10 : z / 4 * a ≤ k * (a * ell) := by
      calc _ = k * (a * (Lam N / 4)) := by rw [hz]; ring
        _ ≤ _ := by gcongr
    have hzA : z * A ≤ z * a := by gcongr
    refine (hmain (z / 32) ((32 * Y / z - z * A / 32) + -(z / 16 * a)) (by positivity) ?_).trans ?_
    · have e : Y / (z / 32) = 32 * Y / z := by field_simp
      rw [e]
      nlinarith [mul_pos hz0 ha0]
    · rw [Real.exp_add]
      have : 0 ≤ Real.exp (8 * Y - √(N : ℝ) / 16) *
          (a ^ (lam - 1 / 2) * Real.exp (-(1 / 16 * a))) := by positivity
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
  · have hl : 1 / 4 ≤ ell := by
      have h4 : (3 : ℝ) / 2 ≤ (N - r + 1) / (a + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      have h5 : Real.log (3 / 2) ≤ ell := Real.log_le_log (by norm_num) h4
      have h6 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      norm_num at h6
      linarith
    have h10 : 1 / 4 * a ≤ k * (a * ell) := by
      calc _ = 1 * (a * (1 / 4)) := by ring
        _ ≤ _ := by gcongr
    refine (hmain (1 / 8) ((8 * Y - √(N : ℝ) / 16) + -(1 / 16 * a)) (by norm_num) ?_).trans ?_
    · have e : Y / (1 / 8) = 8 * Y := by ring
      rw [e]
      linarith
    · rw [Real.exp_add]
      have : 0 ≤ Real.exp (32 * Y / z - z * A / 32) *
          (a ^ (lam - 1 / 2) * Real.exp (-(z / 16 * a))) := by positivity
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith

/-- The Taylor polynomial grows at most like a small exponential. -/
theorem polynomial_tail {K ρ x κ : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hx : 0 ≤ x) (T : ℕ) {p : ℕ → ℂ}
    (hp : ∀ n, ‖p n‖ ≤ K / ρ ^ n) (d : ℝ) (hd : |d| ≤ ρ * x) (hκ : T * x ≤ κ) :
    ‖∑ n ∈ Finset.range T, p n * (d : ℂ) ^ n‖ ≤ K * T * Real.exp κ := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ n ∈ Finset.range T, ‖p n * (d : ℂ) ^ n‖ ≤ K * Real.exp κ := by
    intro n hn
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hn' : (n : ℝ) ≤ T := by exact_mod_cast (Finset.mem_range.1 hn).le
    have h1 : |d| ^ n ≤ ρ ^ n * Real.exp κ := by
      calc |d| ^ n ≤ (ρ * x) ^ n := by gcongr
        _ = ρ ^ n * x ^ n := mul_pow _ _ _
        _ ≤ ρ ^ n * Real.exp x ^ n := by gcongr; linarith [Real.add_one_le_exp x]
        _ = ρ ^ n * Real.exp (n * x) := by rw [Real.exp_nat_mul]
        _ ≤ _ := by gcongr; exact (mul_le_mul_of_nonneg_right hn' hx).trans hκ
    calc _ ≤ K / ρ ^ n * (ρ ^ n * Real.exp κ) := by gcongr; exact hp n
      _ = _ := by field_simp
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- One monomial of the Taylor polynomial against the kernel. The sum over the monomials is taken in
`integral_compare`. -/
theorem momInt_scaled (N : ℕ) (lam : ℝ) (l : ℕ) (α z₀ : ℝ) (n : ℕ) :
    (Real.exp (-(α * z₀)) : ℂ) * momInt N lam l α n z₀ =
      ∫ a in Ioi (0 : ℝ), ((a - α : ℝ) : ℂ) ^ n * Complex.exp (-(z₀ * a : ℝ)) *
        ((wker N lam l a : ℝ) : ℂ) := by
  rw [momInt, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
  have : Complex.exp (-(z₀ * a : ℝ)) = (Real.exp (-(α * z₀)) : ℂ) *
      Complex.exp (-(z₀ : ℂ) * ((a - α : ℝ) : ℂ)) := by
    push_cast
    rw [← Complex.exp_add]
    congr 1; ring
  rw [this]; ring

theorem norm_cexp_neg_real (x : ℝ) : ‖Complex.exp (-(x : ℂ))‖ = Real.exp (-x) := by
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The range `a ≤ A`, from the Taylor remainder. -/
theorem near_bound (N : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (l : ℕ) {a z K c t : ℝ} (ha : 0 < a)
    (hz : 0 < z) (hK : 0 ≤ K) {E : ℂ} (hE : ‖E‖ ≤ K * Real.exp (-t)) (hct : c ≤ t) :
    ‖E * (Complex.exp (-(z * a : ℝ)) * ((wker N lam l a : ℝ) : ℂ))‖ ≤
      K * Real.exp (-c + 2 * bigY N lam l / z) *
        (a ^ (lam - 1 / 2) * Real.exp (-(z / 2 * a))) := by
  have h4 := abs_wker_le N hlam l ha (show 0 < z / 2 by positivity)
  rw [norm_mul, norm_mul, norm_cexp_neg_real, Complex.norm_real, Real.norm_eq_abs]
  have h5 : ‖E‖ ≤ K * Real.exp (-c) := hE.trans (by gcongr)
  have e5 : bigY N lam l / (z / 2) = 2 * bigY N lam l / z := by field_simp
  have e6 : -(z / 2 * a) = -(z * a) + z / 2 * a := by ring
  rw [e5] at h4
  calc _ ≤ (K * Real.exp (-c)) * (Real.exp (-(z * a)) * (Real.exp (2 * bigY N lam l / z) *
        (a ^ (lam - 1 / 2) * Real.exp (z / 2 * a)))) := by gcongr
    _ = _ := by rw [e6, Real.exp_add (-(z * a)), Real.exp_add (-c)]; ring

/-- The range `a > A` for the Taylor polynomial. -/
theorem far_poly_bound (N : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (l : ℕ) {a A z K t : ℝ} (ha : 0 < a)
    (haA : A ≤ a) (hz : 0 < z) (hK : 0 ≤ K) {E : ℂ}
    (hE : ‖E‖ ≤ K * Real.exp t * Real.exp (z / 8 * a)) :
    ‖E * (Complex.exp (-(z * a : ℝ)) * ((wker N lam l a : ℝ) : ℂ))‖ ≤
      K * Real.exp (t + 8 * bigY N lam l / z - z * A / 4) *
        (a ^ (lam - 1 / 2) * Real.exp (-(z / 2 * a))) := by
  have h4 := abs_wker_le N hlam l ha (show 0 < z / 8 by positivity)
  rw [norm_mul, norm_mul, norm_cexp_neg_real, Complex.norm_real, Real.norm_eq_abs]
  have e5 : bigY N lam l / (z / 8) = 8 * bigY N lam l / z := by field_simp
  rw [e5] at h4
  have h6 : Real.exp (t + 8 * bigY N lam l / z) * Real.exp (z / 8 * a + -(z * a) + z / 8 * a) ≤
      Real.exp (t + 8 * bigY N lam l / z - z * A / 4) * Real.exp (-(z / 2 * a)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left haA hz.le]
  have hpos : 0 < a ^ (lam - 1 / 2) := Real.rpow_pos_of_pos ha _
  calc _ ≤ (K * Real.exp t * Real.exp (z / 8 * a)) * (Real.exp (-(z * a)) *
        (Real.exp (8 * bigY N lam l / z) * (a ^ (lam - 1 / 2) * Real.exp (z / 8 * a)))) := by
        gcongr
    _ = K * a ^ (lam - 1 / 2) * (Real.exp (t + 8 * bigY N lam l / z) *
        Real.exp (z / 8 * a + -(z * a) + z / 8 * a)) := by
        rw [Real.exp_add t, Real.exp_add, Real.exp_add]; ring
    _ ≤ K * a ^ (lam - 1 / 2) * (Real.exp (t + 8 * bigY N lam l / z - z * A / 4) *
        Real.exp (-(z / 2 * a))) := by gcongr
    _ = _ := by ring

/-- The integral of the four majorants. -/
theorem integral_majorant {lam : ℝ} (hlam : 1 ≤ lam) {z : ℝ} (hz : 0 < z) (c₁ c₂ c₃ c₄ : ℝ) :
    IntegrableOn (fun a : ℝ => c₁ * (a ^ (lam - 1 / 2) * Real.exp (-(z / 2 * a))) +
      c₂ * (a ^ (lam - 1 / 2) * Real.exp (-(z / 2 * a))) +
      c₃ * (a ^ (lam - 1 / 2) * Real.exp (-(z / 16 * a))) +
      c₄ * (a ^ (lam - 1 / 2) * Real.exp (-(1 / 16 * a)))) (Ioi 0) ∧
    ∫ a in Ioi (0 : ℝ), (c₁ * (a ^ (lam - 1 / 2) * Real.exp (-(z / 2 * a))) +
      c₂ * (a ^ (lam - 1 / 2) * Real.exp (-(z / 2 * a))) +
      c₃ * (a ^ (lam - 1 / 2) * Real.exp (-(z / 16 * a))) +
      c₄ * (a ^ (lam - 1 / 2) * Real.exp (-(1 / 16 * a)))) =
      c₁ * (Real.Gamma (lam + 1 / 2) * (z / 2) ^ (-(lam + 1 / 2))) +
      c₂ * (Real.Gamma (lam + 1 / 2) * (z / 2) ^ (-(lam + 1 / 2))) +
      c₃ * (Real.Gamma (lam + 1 / 2) * (z / 16) ^ (-(lam + 1 / 2))) +
      c₄ * (Real.Gamma (lam + 1 / 2) * (1 / 16) ^ (-(lam + 1 / 2))) := by
  have i1 := (integrableOn_gamma hlam (show 0 < z / 2 by positivity)).const_mul c₁
  have i2 := (integrableOn_gamma hlam (show 0 < z / 2 by positivity)).const_mul c₂
  have i3 := (integrableOn_gamma hlam (show 0 < z / 16 by positivity)).const_mul c₃
  have i4 := (integrableOn_gamma hlam (show (0 : ℝ) < 1 / 16 by norm_num)).const_mul c₄
  have i12 : IntegrableOn (fun a : ℝ => c₁ * (a ^ (lam - 1 / 2) * Real.exp (-(z / 2 * a))) +
      c₂ * (a ^ (lam - 1 / 2) * Real.exp (-(z / 2 * a)))) (Ioi 0) := i1.add i2
  have i123 : IntegrableOn (fun a : ℝ => c₁ * (a ^ (lam - 1 / 2) * Real.exp (-(z / 2 * a))) +
      c₂ * (a ^ (lam - 1 / 2) * Real.exp (-(z / 2 * a))) +
      c₃ * (a ^ (lam - 1 / 2) * Real.exp (-(z / 16 * a)))) (Ioi 0) := i12.add i3
  refine ⟨i123.add i4, ?_⟩
  rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_gamma hlam (by positivity), integral_gamma hlam (by positivity),
    integral_gamma hlam (by norm_num)]

/-- The scaled moment integrands are integrable. -/
theorem integrableOn_scaled (N : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (l : ℕ) (α : ℝ) {z : ℝ}
    (hz : 0 < z) (n : ℕ) :
    IntegrableOn (fun a : ℝ => ((a - α : ℝ) : ℂ) ^ n * Complex.exp (-(z * a : ℝ)) *
      ((wker N lam l a : ℝ) : ℂ)) (Ioi 0) := by
  have h3 := (integrableOn_momInt N hlam l α n (z := (z : ℂ)) (by simpa using hz)).const_mul
    (Real.exp (-(α * z)) : ℂ)
  refine IntegrableOn.congr_fun h3 (fun a _ => ?_) measurableSet_Ioi
  have : Complex.exp (-(z * a : ℝ)) = (Real.exp (-(α * z)) : ℂ) *
      Complex.exp (-(z : ℂ) * ((a - α : ℝ) : ℂ)) := by
    push_cast
    rw [← Complex.exp_add]
    congr 1; ring
  rw [this]; ring

/-- The passage from a pointwise bound to the integrals. -/
theorem integral_compare (N : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (l : ℕ) (α : ℝ) {z B : ℝ}
    (hz : 0 < z) (hB : 0 ≤ B) (F : ℂ → ℂ) (hF : ContinuousOn (fun a : ℝ => F a) (Ioc 0 B))
    (p : ℕ → ℂ) (T : ℕ) {bd : ℝ → ℝ} (hbd : IntegrableOn bd (Ioi 0))
    (h : ∀ a ∈ Ioi (0 : ℝ), ‖(Ioc 0 B).indicator (fun a : ℝ => Complex.exp (-(z * a : ℝ)) * F a *
      ((wker N lam l a : ℝ) : ℂ)) a - (∑ n ∈ Finset.range T, p n * ((a - α : ℝ) : ℂ) ^ n) *
      (Complex.exp (-(z * a : ℝ)) * ((wker N lam l a : ℝ) : ℂ))‖ ≤ bd a) :
    ‖(∫ a in (0 : ℝ)..B, Complex.exp (-(z * a : ℝ)) * F a * ((wker N lam l a : ℝ) : ℂ)) -
      ∑ n ∈ Finset.range T, p n * ((Real.exp (-(α * z)) : ℂ) * momInt N lam l α n (z : ℂ))‖ ≤
      ∫ a in Ioi (0 : ℝ), bd a := by
  set f : ℝ → ℂ := fun a => Complex.exp (-(z * a : ℝ)) * F a * ((wker N lam l a : ℝ) : ℂ) with hf
  set P : ℝ → ℂ := fun a => ∑ n ∈ Finset.range T, p n *
    (((a - α : ℝ) : ℂ) ^ n * Complex.exp (-(z * a : ℝ)) * ((wker N lam l a : ℝ) : ℂ)) with hP
  have hpoint : ∀ a ∈ Ioi (0 : ℝ), ‖(Ioc 0 B).indicator f a - P a‖ ≤ bd a := by
    intro a ha
    have : P a = (∑ n ∈ Finset.range T, p n * ((a - α : ℝ) : ℂ) ^ n) *
        (Complex.exp (-(z * a : ℝ)) * ((wker N lam l a : ℝ) : ℂ)) := by
      simp only [hP]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ => by ring
    rw [this]; exact h a ha
  have hterm := fun n => (integrableOn_scaled N hlam l α hz n).const_mul (p n)
  have hPint : IntegrableOn P (Ioi 0) := integrable_finsetSum _ fun n _ => hterm n
  have hfmeas : AEStronglyMeasurable ((Ioc 0 B).indicator f) (volume.restrict (Ioi (0 : ℝ))) := by
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc, Measure.restrict_restrict
      measurableSet_Ioc]
    refine AEStronglyMeasurable.mono_set (t := Ioc 0 B) inter_subset_left ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine ContinuousOn.mul (ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) hF) ?_
    exact Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_wker N lam l).mono Ioc_subset_Ioi_self)
  have hdint : IntegrableOn (fun a => (Ioc 0 B).indicator f a - P a) (Ioi 0) := by
    refine Integrable.mono' hbd (hfmeas.sub hPint.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha using hpoint a ha
  have hfint : IntegrableOn ((Ioc 0 B).indicator f) (Ioi 0) := by
    refine (hdint.add hPint).congr (Eventually.of_forall fun a => ?_)
    simp
  have hI : (∫ a in (0 : ℝ)..B, f a) = ∫ a in Ioi (0 : ℝ), (Ioc 0 B).indicator f a := by
    rw [intervalIntegral.integral_of_le hB, setIntegral_indicator measurableSet_Ioc,
      inter_eq_self_of_subset_right Ioc_subset_Ioi_self]
  have hS : (∑ n ∈ Finset.range T, p n *
      ((Real.exp (-(α * z)) : ℂ) * momInt N lam l α n (z : ℂ))) = ∫ a in Ioi (0 : ℝ), P a := by
    simp only [hP]
    rw [integral_finsetSum _ fun n _ => hterm n]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [momInt_scaled, integral_const_mul]
  rw [hI, hS, ← integral_sub hfint hPint]
  exact norm_integral_le_of_norm_le hbd ((ae_restrict_mem measurableSet_Ioi).mono hpoint)

/-- The four Gamma integrals against the main term. -/
theorem majorant_le (N : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (l : ℕ) {z A Kb KY K₁ K₂ : ℝ}
    (hL : 1 ≤ Lam N) (hzL : Lam N ≤ z) (hz2L : z ≤ 2 * Lam N)
    (hY : bigY N lam l ≤ KY * Lam N ^ 2) (hlamK : lam + 1 / 2 ≤ Kb * Lam N) (hKY : 0 < KY)
    (hA : 0 ≤ A) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hYz : bigY N lam l / z ≤ KY * Lam N)
    (hLb : Lam N * (4 * (Kb + 9 * KY + 2)) ≤ Lam N * A)
    (hLb' : Lam N * (32 * (3 * Kb + 33 * KY + 1)) ≤ Lam N * A)
    (hsq : 16 * (32 * Kb + 9 * KY + 1) * Lam N ^ 2 ≤ √(N : ℝ)) :
    K₁ * Real.exp (-((3 * KY + Kb + 1) * Lam N) + 2 * bigY N lam l / z) *
        (Real.Gamma (lam + 1 / 2) * (z / 2) ^ (-(lam + 1 / 2))) +
      K₁ * (3 * (3 * KY + Kb + 1)) * Real.exp (Lam N + 8 * bigY N lam l / z - z * A / 4) *
        (Real.Gamma (lam + 1 / 2) * (z / 2) ^ (-(lam + 1 / 2))) +
      K₂ * Real.exp (32 * bigY N lam l / z - z * A / 32) *
        (Real.Gamma (lam + 1 / 2) * (z / 16) ^ (-(lam + 1 / 2))) +
      K₂ * Real.exp (8 * bigY N lam l - √(N : ℝ) / 16) *
        (Real.Gamma (lam + 1 / 2) * (1 / 16) ^ (-(lam + 1 / 2))) ≤
      (K₁ * (2 + 3 * (3 * KY + Kb + 1)) + 2 * K₂) * Real.exp (-Lam N) * Phi0 N lam l z := by
  have hL0 : 0 < Lam N := by linarith
  have hz0 : 0 < z := by linarith
  have hb0 : 0 < lam + 1 / 2 := by linarith
  have hKb : 0 < Kb := pos_of_mul_pos_left (hb0.trans_le hlamK) hL0.le
  have hC : 0 ≤ 3 * KY + Kb + 1 := by linarith
  set Y := bigY N lam l with hYdef
  have hY0 : 0 ≤ Y := bigY_nonneg N lam l
  have hPhi := Phi0_pos N hlam l hz0
  have hl2 : Real.log (z / (z / 2)) ≤ 1 := by
    rw [show z / (z / 2) = 2 by field_simp]; linarith [Real.log_two_lt_d9]
  have hl16 : Real.log (z / (z / 16)) ≤ 3 := by
    rw [show z / (z / 16) = 2 ^ 4 by field_simp; norm_num, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9]
  have hlz : Real.log (z / (1 / 16)) ≤ 32 * Lam N := by
    rw [show z / (1 / 16) = 16 * z by ring]
    have := Real.log_le_sub_one_of_pos (show 0 < 16 * z by positivity)
    linarith
  have hzA : Lam N * A ≤ z * A := by gcongr
  have hYe : ∀ c : ℝ, c * Y / z = c * (Y / z) := fun c => by ring
  have m2 := mul_le_mul_of_nonneg_left hl2 hb0.le
  have m16 := mul_le_mul_of_nonneg_left hl16 hb0.le
  have mz := (mul_le_mul_of_nonneg_left hlz hb0.le).trans
    (mul_le_mul_of_nonneg_right hlamK (by positivity : 0 ≤ 32 * Lam N))
  have r1 := gamma_ratio N hlam l (z₀ := z) (δ := z / 2) (x := -((3 * KY + Kb + 1) * Lam N) + 2 * Y / z)
    (y := -Lam N) hz0 (by positivity) (by rw [hYe]; nlinarith)
  have r2 := gamma_ratio N hlam l (z₀ := z) (δ := z / 2) (x := Lam N + 8 * Y / z - z * A / 4)
    (y := -Lam N) hz0 (by positivity) (by rw [hYe]; nlinarith)
  have r3 := gamma_ratio N hlam l (z₀ := z) (δ := z / 16) (x := 32 * Y / z - z * A / 32)
    (y := -Lam N) hz0 (by positivity) (by rw [hYe]; nlinarith)
  have r4 := gamma_ratio N hlam l (z₀ := z) (δ := 1 / 16) (x := 8 * Y - √(N : ℝ) / 16)
    (y := -Lam N) hz0 (by norm_num) (by
      have hLL : Lam N ≤ Lam N ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hLL hKY.le
      nlinarith)
  set q := Real.exp (-Lam N) * Phi0 N lam l z with hq
  have hq0 : 0 ≤ q := by positivity
  calc _ = K₁ * (Real.exp (-((3 * KY + Kb + 1) * Lam N) + 2 * Y / z) *
          (Real.Gamma (lam + 1 / 2) * (z / 2) ^ (-(lam + 1 / 2)))) +
        K₁ * (3 * (3 * KY + Kb + 1)) * (Real.exp (Lam N + 8 * Y / z - z * A / 4) *
          (Real.Gamma (lam + 1 / 2) * (z / 2) ^ (-(lam + 1 / 2)))) +
        K₂ * (Real.exp (32 * Y / z - z * A / 32) *
          (Real.Gamma (lam + 1 / 2) * (z / 16) ^ (-(lam + 1 / 2)))) +
        K₂ * (Real.exp (8 * Y - √(N : ℝ) / 16) *
          (Real.Gamma (lam + 1 / 2) * (1 / 16) ^ (-(lam + 1 / 2)))) := by ring
    _ ≤ K₁ * q + K₁ * (3 * (3 * KY + Kb + 1)) * q + K₂ * q + K₂ * q := by gcongr
    _ ≤ (K₁ * (2 + 3 * (3 * KY + Kb + 1)) + 2 * K₂) * q := by nlinarith [mul_nonneg hK₁ hq0]
    _ = _ := by rw [hq]; ring

/-- The three ranges together, with a Taylor polynomial of degree of order `log N`. -/
theorem tail_estimate (k r : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r) (Kb KY R : ℝ) (hKb : 0 < Kb)
    (hKY : 0 < KY) (hR : 0 < R) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ ρ₀ : ℝ, 0 < ρ₀ → ∃ ρ : ℝ, ρ₀ ≤ ρ ∧ ∃ K : ℝ, 0 < K ∧
      ∀ᶠ N : ℕ in atTop, ∀ lam : ℝ, 1 ≤ lam → lam + 1 / 2 ≤ Kb * Lam N → ∀ l : ℕ,
        bigY N lam l ≤ KY * Lam N ^ 2 → ∀ α : ℝ, |α| ≤ R →
        (∀ n : ℕ, ‖pcoef k r N lam n α‖ ≤ K / ρ ^ n) ∧
        ‖(∫ a in (0 : ℝ)..(N / 2 : ℝ), Complex.exp (-(k * Lam N * a : ℝ)) * Fhat k r N lam a *
            ((wker N lam l a : ℝ) : ℂ)) -
          ∑ n ∈ Finset.range (⌈C₁ * Lam N⌉₊ + 1), pcoef k r N lam n α *
            ((Real.exp (-(α * (k * Lam N))) : ℂ) * momInt N lam l α n ((k * Lam N : ℝ) : ℂ))‖ ≤
          K * Real.exp (-Lam N) * Phi0 N lam l (k * Lam N) := by
  have hk1 : (1 : ℝ) ≤ k := by rcases hk with rfl | rfl <;> norm_num
  have hk2 : (k : ℝ) ≤ 2 := by rcases hk with rfl | rfl <;> norm_num
  set C₁ : ℝ := 3 * KY + Kb + 1 with hC₁
  refine ⟨C₁, by linarith, fun ρ₀ hρ₀ => ?_⟩
  set A : ℝ := R + r + 1 + 48 * C₁ + 4 * (Kb + 9 * KY + 2) + 32 * (3 * Kb + 33 * KY + 1) with hA
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set ρ : ℝ := 3 * (A + R) + ρ₀ with hρdef
  have hApos : 0 < A := by positivity
  have hρ : 0 < ρ := by positivity
  obtain ⟨K₁, hK₁, h1⟩ := taylor_Fhat k r Kb R ρ hKb hR hρ
  obtain ⟨K₂, hK₂, h2⟩ := level_tail k r hk hr
  refine ⟨ρ, by linarith, K₁ * (2 + 3 * C₁) + 2 * K₂, by positivity, ?_⟩
  filter_upwards [h1, h2, eventually_ge_atTop 1, tendsto_Lam.eventually_ge_atTop 1,
    eventually_pow_le_sqrt (16 * (32 * Kb + 9 * KY + 1)) 2,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * A)] with
    N hN1 hN2 h1N hL hsq hNA lam hlam hlamK l hY α hα
  obtain ⟨hp, hrem⟩ := hN1 lam hlam (by linarith) α hα
  refine ⟨fun n => (hp n).trans (by gcongr; nlinarith), ?_⟩
  set z := k * Lam N with hz
  set Y := bigY N lam l with hYdef
  set T := ⌈C₁ * Lam N⌉₊ + 1 with hT
  have hY0 : 0 ≤ Y := bigY_nonneg N lam l
  have hL0 : 0 < Lam N := by linarith
  have hzL : Lam N ≤ z := by rw [hz]; nlinarith
  have hz2L : z ≤ 2 * Lam N := by rw [hz]; nlinarith
  have hz0 : 0 < z := by linarith
  have hYz : Y / z ≤ KY * Lam N := by
    rw [div_le_iff₀ hz0]
    calc Y ≤ KY * Lam N * Lam N := by linarith [hY, sq (Lam N), mul_assoc KY (Lam N) (Lam N)]
      _ ≤ _ := by gcongr
  have hYz0 : 0 ≤ Y / z := by positivity
  have hT1 : C₁ * Lam N ≤ T := by
    rw [hT]; push_cast; linarith [Nat.le_ceil (C₁ * Lam N)]
  have hC₁1 : 1 ≤ C₁ := by linarith
  have hT2 : (T : ℝ) ≤ 3 * C₁ * Lam N := by
    rw [hT]; push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ C₁ * Lam N by positivity)
    nlinarith
  have hb0 : 0 < lam + 1 / 2 := by linarith
  have hLb : Lam N * (4 * (Kb + 9 * KY + 2)) ≤ Lam N * A := by
    refine mul_le_mul_of_nonneg_left ?_ hL0.le
    linarith
  have hLb' : Lam N * (32 * (3 * Kb + 33 * KY + 1)) ≤ Lam N * A := by
    refine mul_le_mul_of_nonneg_left ?_ hL0.le
    linarith
  have hTe : (T : ℝ) ≤ 3 * C₁ * Real.exp (Lam N) := by
    refine hT2.trans ?_
    gcongr
    linarith [Real.add_one_le_exp (Lam N)]
  have hT48 : (T : ℝ) * 2 ≤ z / 8 * ρ := by
    have h7 : 48 * C₁ ≤ ρ := by linarith
    have h8 : Lam N * (48 * C₁) ≤ z * ρ := by gcongr
    linarith
  have hsum := integral_majorant hlam hz0 (K₁ * Real.exp (-(C₁ * Lam N) + 2 * Y / z))
    (K₁ * (3 * C₁) * Real.exp (Lam N + 8 * Y / z - z * A / 4))
    (K₂ * Real.exp (32 * Y / z - z * A / 32)) (K₂ * Real.exp (8 * Y - √(N : ℝ) / 16))
  have hcont : ContinuousOn (fun a : ℝ => Fhat k r N lam a) (Ioc 0 (N / 2 : ℝ)) := by
    refine (differentiableOn_Fhat k r h1N lam).continuousOn.comp
      Complex.continuous_ofReal.continuousOn fun a ha => ?_
    have h0 : (0 : ℝ) < N := by exact_mod_cast h1N
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ha.1.le]
    linarith [ha.2]
  refine (integral_compare N hlam l α hz0 (by positivity) (Fhat k r N lam) hcont
    (fun n => pcoef k r N lam n α) T hsum.1 ?_).trans ?_
  · intro a ha
    have ha0 : 0 < a := ha
    have hpw : 0 < a ^ (lam - 1 / 2) := Real.rpow_pos_of_pos ha0 _
    have t1 : 0 ≤ K₁ * Real.exp (-(C₁ * Lam N) + 2 * Y / z) *
      (a ^ (lam - 1 / 2) * Real.exp (-(z / 2 * a))) := by positivity
    have t2 : 0 ≤ K₁ * (3 * C₁) * Real.exp (Lam N + 8 * Y / z - z * A / 4) *
      (a ^ (lam - 1 / 2) * Real.exp (-(z / 2 * a))) := by positivity
    have t3 : 0 ≤ K₂ * Real.exp (32 * Y / z - z * A / 32) *
      (a ^ (lam - 1 / 2) * Real.exp (-(z / 16 * a))) := by positivity
    have t4 : 0 ≤ K₂ * Real.exp (8 * Y - √(N : ℝ) / 16) *
      (a ^ (lam - 1 / 2) * Real.exp (-(1 / 16 * a))) := by positivity
    have hda : |a - α| ≤ a + R := by
      have := abs_sub a α
      rw [abs_of_pos ha0] at this
      linarith
    rcases le_or_gt a A with haA | haA
    · have hmem : a ∈ Ioc 0 (N / 2 : ℝ) := ⟨ha0, by linarith⟩
      have h3 := hrem a (by linarith) T
      have h5 := near_bound N hlam l ha0 hz0 hK₁.le h3 hT1
      have e : ∀ S : ℂ, (Ioc 0 (N / 2 : ℝ)).indicator (fun a : ℝ => Complex.exp (-(z * a : ℝ)) *
          Fhat k r N lam a * ((wker N lam l a : ℝ) : ℂ)) a -
          S * (Complex.exp (-(z * a : ℝ)) * ((wker N lam l a : ℝ) : ℂ)) =
          (Fhat k r N lam a - S) * (Complex.exp (-(z * a : ℝ)) * ((wker N lam l a : ℝ) : ℂ)) := by
        intro S; rw [indicator_of_mem hmem]; ring
      rw [e]
      exact h5.trans (by linarith)
    · have h5 := polynomial_tail hK₁.le hρ (show 0 ≤ 2 * a / ρ by positivity) T hp (a - α)
        (by
          have e6 : ρ * (2 * a / ρ) = 2 * a := by field_simp
          rw [e6]
          linarith) (κ := z / 8 * a) (by
          calc (T : ℝ) * (2 * a / ρ) = (T * 2) * a / ρ := by ring
            _ ≤ (z / 8 * ρ) * a / ρ := by gcongr
            _ = _ := by field_simp)
      have h6 := far_poly_bound N hlam l ha0 haA.le hz0 (K := K₁ * (3 * C₁)) (t := Lam N)
        (by positivity) (h5.trans (by
          rw [mul_assoc K₁ (3 * C₁)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTe hK₁.le)
            (Real.exp_pos _).le))
      have hfb : ‖(Ioc 0 (N / 2 : ℝ)).indicator (fun a : ℝ => Complex.exp (-(z * a : ℝ)) *
          Fhat k r N lam a * ((wker N lam l a : ℝ) : ℂ)) a‖ ≤
          K₂ * Real.exp (32 * Y / z - z * A / 32) *
            (a ^ (lam - 1 / 2) * Real.exp (-(z / 16 * a))) +
          K₂ * Real.exp (8 * Y - √(N : ℝ) / 16) *
            (a ^ (lam - 1 / 2) * Real.exp (-(1 / 16 * a))) := by
        by_cases hmem : a ∈ Ioc 0 (N / 2 : ℝ)
        · rw [indicator_of_mem hmem]
          refine (hN2 lam hlam l A a (by linarith) haA.le hmem.2).trans (le_of_eq ?_)
          ring
        · rw [indicator_of_notMem hmem, norm_zero]; linarith
      refine (norm_sub_le _ _).trans ?_
      linarith
  rw [hsum.2]
  exact majorant_le N hlam l hL hzL hz2L hY hlamK hKY (by linarith) hK₁.le hK₂.le hYz hLb hLb' hsq

end ClosedStringFourPointPositivity23
