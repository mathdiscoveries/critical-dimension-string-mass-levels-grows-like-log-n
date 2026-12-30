/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.KeyTails
public import ClosedStringFourPointPositivity23.KeySum
public import ClosedStringFourPointPositivity23.SeriesBound

/-!
# Low spins: the expansion of a coefficient

Let `k ∈ {1, 2}`, `r ≥ 1`, `z = k Λ_N` and `b = λ + 1/2` with `|b - k² r Λ_N| ≤ 3`, and let the
spin `l` be allowed and at most `M √N Λ_N`, for a constant `M > 0`. For large `N` the coefficient,
times a positive factor, is a finite sum of Taylor coefficients of the limit function times moments
about a point `α`, with an error of at most a constant times `1/Λ_N^q`. The number of terms is
`2q`, the point `α` may be any real number within `1/√Λ_N` of `b/z - Y/z²`, and the constant does
not depend on `λ`, `l` or `α`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics MeasureTheory Set

/-- The integral of the integral formula, in complex form. -/
theorem level_integral_eq {k r N : ℕ} (hN : 1 ≤ N) {c : ℝ}
    (hc : ∀ a : ℝ, Complex.exp (-(k * Lam N * a : ℝ)) * Flevel k r N ((a - r : ℝ) : ℂ) =
        ((c * levelProd r N a ^ k : ℝ) : ℂ)) (lam : ℝ) (l : ℕ) :
    (∫ a in (0 : ℝ)..(N / 2 : ℝ), Complex.exp (-(k * Lam N * a : ℝ)) * Fhat k r N lam a *
        ((wker N lam l a : ℝ) : ℂ)) =
      ((c * ∫ a in (0 : ℝ)..(N / 2 : ℝ), levelProd r N a ^ k * (1 - a / N) ^ (lam - 1 / 2) *
        a ^ (lam - 1 / 2) * cbar N lam l a : ℝ) : ℂ) := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun a ha => ?_
  rw [uIcc_of_le (by positivity)] at ha
  rw [level_integrand_eq hN hc lam l ha.2, wker]
  congr 1; ring

/-- In the low-spin range the parameters are of the sizes the moment estimates need. -/
theorem lowSpin_sizes (k r : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ lam : ℝ, |lam + 1 / 2 - k ^ 2 * r * Lam N| ≤ 3 →
      1 ≤ lam ∧ lam + 1 / 2 ≤ (4 * r + 3) * Lam N ∧
      ∀ l : ℕ, (l : ℝ) ≤ M * √(N : ℝ) * Lam N → bigY N lam l ≤ (M + 1) ^ 2 * Lam N ^ 2 := by
  filter_upwards [tendsto_Lam.eventually_ge_atTop 5, eventually_pow_le_sqrt (4 * r + 3) 1,
    eventually_ge_atTop 1] with N hL hsq hN lam hlam
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by rcases hk with rfl | rfl <;> norm_num
  have hk4 : (k : ℝ) ^ 2 ≤ 4 := by rcases hk with rfl | rfl <;> norm_num
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hL0 : 0 < Lam N := by linarith
  obtain ⟨h1, h2⟩ := abs_le.1 hlam
  have h3 : Lam N ≤ k ^ 2 * r * Lam N :=
    le_mul_of_one_le_left hL0.le (one_le_mul_of_one_le_of_one_le hk1 hr1)
  have h4 : (k : ℝ) ^ 2 * r * Lam N ≤ 4 * r * Lam N := by gcongr
  have hlam1 : 1 ≤ lam := by linarith
  have hb : lam + 1 / 2 ≤ (4 * r + 3) * Lam N := by nlinarith
  refine ⟨hlam1, hb, fun l hl => ?_⟩
  rw [pow_one] at hsq
  have h5 : (l : ℝ) + lam ≤ (M + 1) * √(N : ℝ) * Lam N := by
    have : √(N : ℝ) ≤ √(N : ℝ) * Lam N := le_mul_of_one_le_right (Real.sqrt_nonneg _) (by linarith)
    linarith
  rw [bigY, div_le_iff₀ h0]
  calc _ ≤ ((M + 1) * √(N : ℝ) * Lam N) ^ 2 := by gcongr
    _ = (M + 1) ^ 2 * Lam N ^ 2 * √(N : ℝ) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt h0.le]

/-- Upper bounds for the three small quantities in the error of `key_expansion`, for each fixed
`q`. -/
theorem small_errors (q : ℕ) : ∀ᶠ N : ℕ in atTop, 1 / √(N : ℝ) ≤ 1 / Lam N ^ q ∧
    Lam N / N ≤ 1 / Lam N ^ q ∧ Real.exp (-Lam N) ≤ q.factorial / Lam N ^ q := by
  filter_upwards [tendsto_Lam.eventually_ge_atTop 1, eventually_pow_le_sqrt 1 (q + 1),
    eventually_ge_atTop 1] with N hL hsq hN
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL0 : 0 < Lam N := by linarith
  rw [one_mul] at hsq
  have h2 : Lam N ^ q ≤ Lam N ^ (q + 1) := pow_le_pow_right₀ hL (Nat.le_succ q)
  have h3 : √(N : ℝ) ≤ N := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
  refine ⟨one_div_le_one_div_of_le (by positivity) (h2.trans hsq), ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ']
    exact hsq.trans h3
  · have := Real.pow_div_factorial_le_exp (Lam N) hL0.le q
    rw [Real.exp_neg, ← inv_div]
    exact inv_anti₀ (by positivity) this

/-- The admissible points `α` stay bounded. -/
theorem abs_alpha_le {b Y Kb KY z L α : ℝ} (hL : 1 ≤ L) (hLz : L ≤ z) (hb0 : 0 ≤ b) (hY0 : 0 ≤ Y)
    (hb : b ≤ Kb * L) (hY : Y ≤ KY * L ^ 2) (hα : |α - (b / z - Y / z ^ 2)| ≤ 1 / √L) :
    |α| ≤ Kb + KY + 1 := by
  have hL0 : 0 < L := by linarith
  have hz : 0 < z := by linarith
  have h2 : b / z ≤ Kb := by
    rw [div_le_iff₀ hz]
    exact hb.trans (mul_le_mul_of_nonneg_left hLz (nonneg_of_mul_nonneg_left (hb0.trans hb) hL0))
  have h3 : Y / z ^ 2 ≤ KY := by
    rw [div_le_iff₀ (by positivity)]
    exact hY.trans (mul_le_mul_of_nonneg_left (by gcongr)
      (nonneg_of_mul_nonneg_left (hY0.trans hY) (by positivity)))
  have h4 : 0 ≤ b / z := by positivity
  have h5 : 0 ≤ Y / z ^ 2 := by positivity
  have h1 : |b / z - Y / z ^ 2| ≤ Kb + KY := by rw [abs_le]; constructor <;> linarith
  have h6 : 1 / √L ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.2 hL0)]; exact Real.one_le_sqrt.2 hL
  have h7 := abs_sub_abs_le_abs_sub α (b / z - Y / z ^ 2)
  linarith

/-- The degree of the Taylor polynomial is at least `2q` and of order `log N`. -/
theorem truncation_range {C₁ L : ℝ} {q : ℕ} (hC₁ : 1 ≤ C₁) (hL : 1 ≤ L) (hq : 2 * (q : ℝ) ≤ L) :
    2 * q ≤ ⌈C₁ * L⌉₊ + 1 ∧ ∀ n < ⌈C₁ * L⌉₊ + 1, (n : ℝ) ≤ 2 * C₁ * L := by
  have hCL : L ≤ C₁ * L := le_mul_of_one_le_left (by linarith) hC₁
  constructor
  · have h1 : ((2 * q : ℕ) : ℝ) ≤ (⌈C₁ * L⌉₊ : ℝ) := by
      push_cast; exact (hq.trans hCL).trans (Nat.le_ceil _)
    have : 2 * q ≤ ⌈C₁ * L⌉₊ := by exact_mod_cast h1
    omega
  · intro n hn
    have h1 : (n : ℝ) ≤ (⌈C₁ * L⌉₊ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 hn
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ C₁ * L by linarith)
    linarith

/-- The assembly of the errors, after division by the main term. -/
theorem final_step {Φ κ₀ c W A Kp K₃ G E S L e₁ e₂ e₃ P F : ℝ} {I s s₁ s₂ : ℂ} (hΦ : 0 < Φ)
    (hκ₀ : 0 < κ₀) (hW : W = κ₀ * A) (hI : I = ((c * A : ℝ) : ℂ))
    (hint : ‖I - s‖ ≤ Kp * e₃ * Φ) (hs : s₁ + s₂ = s)
    (h₁ : ‖s₁ - (Φ * P : ℝ)‖ ≤ Φ * (F * E * (Kp * e₁ + 3 * (K₃ * L / e₂))))
    (h₂ : ‖s₂‖ ≤ Φ * (2 * Kp * E * S / G)) (hFE : 0 ≤ F * E) (hKp : 0 ≤ Kp) (hK₃ : 0 ≤ K₃)
    (he₁ : e₁ ≤ 1 / G) (he₂ : L / e₂ ≤ 1 / G) {f : ℝ} (he₃ : e₃ ≤ f / G) :
    |c / (κ₀ * Φ) * W - P| ≤ (F * E * (Kp + 3 * K₃) + 2 * Kp * E * S + Kp * f) / G := by
  have e : ((Φ * (c / (κ₀ * Φ) * W - P) : ℝ) : ℂ) = (I - s) + (s₁ - (Φ * P : ℝ)) + s₂ := by
    have : Φ * (c / (κ₀ * Φ) * W - P) = c * A - Φ * P := by rw [hW]; field_simp
    rw [this, hI, ← hs]; push_cast; ring
  have h : Φ * |c / (κ₀ * Φ) * W - P| ≤
      Φ * ((F * E * (Kp + 3 * K₃) + 2 * Kp * E * S + Kp * f) / G) := by
    calc _ = ‖((Φ * (c / (κ₀ * Φ) * W - P) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hΦ]
      _ ≤ Kp * e₃ * Φ + Φ * (F * E * (Kp * e₁ + 3 * (K₃ * L / e₂))) +
          Φ * (2 * Kp * E * S / G) := by
          rw [e]; exact (norm_add₃_le).trans (by gcongr)
      _ ≤ Kp * (f / G) * Φ + Φ * (F * E * (Kp * (1 / G) + 3 * (K₃ * (1 / G)))) +
          Φ * (2 * Kp * E * S / G) := by
          rw [mul_div_assoc K₃]; gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h hΦ

theorem key_expansion (k r : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r) (M : ℝ) (hM : 0 < M) (q : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ lam : ℝ, |lam + 1 / 2 - k ^ 2 * r * Lam N| ≤ 3 →
      ∀ l : ℕ, Allowed k r N l → (l : ℝ) ≤ M * √(N : ℝ) * Lam N →
      ∃ κ : ℝ, 0 < κ ∧ ∀ α : ℝ,
        |α - ((lam + 1 / 2) / (k * Lam N) - bigY N lam l / (k * Lam N) ^ 2)| ≤ 1 / √(Lam N) →
        |κ * waveCoeff k r N (2 * lam + 3) l -
          ∑ n ∈ Finset.range (2 * q), gc k n (α - r) *
            mom (lam + 1 / 2) (bigY N lam l) α (k * Lam N) n| ≤ K / Lam N ^ q := by
  obtain ⟨Kb, hKbdef⟩ : ∃ Kb : ℝ, Kb = 4 * r + 3 := ⟨_, rfl⟩
  obtain ⟨KY, hKYdef⟩ : ∃ KY : ℝ, KY = (M + 1) ^ 2 := ⟨_, rfl⟩
  have hKb : 0 < Kb := by rw [hKbdef]; positivity
  have hKY : 0 < KY := by rw [hKYdef]; positivity
  obtain ⟨C₁, hC₁, htail⟩ := tail_estimate k r hk hr Kb KY (Kb + KY + 1) hKb hKY (by positivity)
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (1 + (5 * Kb + 2 * KY)) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * C₁ := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by linarith
  obtain ⟨ρ, hρ, Kp, hKp, htail⟩ := htail (1 + 2 * (E * (4 * √C) * √C)) (by positivity)
  have hρ1 : 1 ≤ ρ := by
    have : 0 ≤ 2 * (E * (4 * √C) * √C) := by positivity
    linarith
  obtain ⟨K₃, hK₃, hpc⟩ := pcoef_approx k r Kb (Kb + KY + 1) hKb (by positivity)
  obtain ⟨_, _, hlev⟩ := levelProd_eq_Flevel k r hr
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ n ∈ Finset.range (2 * q), (n.factorial : ℝ) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hS0 : 0 ≤ tailSum q := tsum_nonneg fun n => by positivity
  refine ⟨F * E * (Kp + 3 * K₃) + 2 * Kp * E * tailSum q + Kp * q.factorial, by positivity, ?_⟩
  filter_upwards [htail, hpc, hlev, lowSpin_sizes k r hk hr M, small_errors q,
    Sser_approx Kb M 2 hKb hM two_pos, tendsto_Lam.eventually_ge_atTop (max 4 (2 * q)),
    eventually_ge_atTop (2 * r + 1)] with
    N hN1 hN2 hN3 hN4 hN5 hN6 hLq hNr lam hlam l hl hlM
  obtain ⟨hlam1, hb, hY⟩ := hN4 lam hlam
  rw [← hKbdef] at hb
  rw [← hKYdef] at hY
  replace hY := hY l hlM
  obtain ⟨c, hc0, -, hc⟩ := hN3
  obtain ⟨κ₀, hκ₀, hwave⟩ := waveCoeff_eq_integral k r N hr hNr lam hlam1 l hl
  have hL4 : 4 ≤ Lam N := (le_max_left _ _).trans hLq
  have hLq' : 2 * (q : ℝ) ≤ Lam N := (le_max_right _ _).trans hLq
  have hL0 : 0 < Lam N := by linarith
  have hk1 : (1 : ℝ) ≤ k := by rcases hk with rfl | rfl <;> norm_num
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hzL : Lam N ≤ k * Lam N := le_mul_of_one_le_left hL0.le hk1
  have hz0 : 0 < k * Lam N := by linarith
  have hPhi := Phi0_pos N hlam1 l hz0
  refine ⟨c / (κ₀ * Phi0 N lam l (k * Lam N)), by positivity, fun α hα => ?_⟩
  have hαR := abs_alpha_le (by linarith) hzL (by linarith) (bigY_nonneg N lam l) hb hY hα
  obtain ⟨hp, hint⟩ := hN1 lam hlam1 hb l hY α hαR
  have hg := hN2 lam hlam1 (by linarith) α hαR
  have hε0 : 0 ≤ 1 / √(N : ℝ) := by positivity
  have hε1 : 1 / √(N : ℝ) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.2 (by linarith))]; exact Real.one_le_sqrt.2 hN0
  have hS : ∀ w : ℂ, 3 / 4 * (k * Lam N) ≤ ‖w‖ →
      ‖Sser N lam l (1 / w) * Complex.exp (bigY N lam l * (1 / w)) - 1‖ ≤ 1 / √(N : ℝ) := by
    intro w hw
    refine hN6 lam (by linarith) (by linarith) l hlM (1 / w) ?_
    rw [norm_div, norm_one, div_le_div_iff₀ (by linarith) hL0]
    linarith
  obtain ⟨hTq, hTC⟩ := truncation_range hC₁ (by linarith) hLq'
  rw [← hC] at hTC
  have hbig := discarded_terms (Φ := Phi0 N lam l (k * Lam N)) (E := E) (C := C) (L := Lam N)
    (Kp := Kp) (ρ := ρ) (J := scMom N lam l α (k * Lam N)) hPhi.le hE1 hC1 (by linarith) hKp.le
    (by linarith) q _ hp
    (fun n hn => hE ▸ moment_size N hlam1 l (by linarith) hzL hb hY hKb.le hKY.le hC1 hε1 hS hα
      (hTC n hn)) hTC
  have hfix := moment_fixed N hlam1 l hL4 hzL hb hY hKb.le hKY.le hε0 hε1 hS hα
  rw [← hE] at hfix
  have hsmall := kept_terms (Φ := Phi0 N lam l (k * Lam N)) (E := E) hPhi.le (by linarith) hε1
    hKp.le (2 * q) (fun n => (hp n).trans (div_le_self hKp.le (one_le_pow₀ hρ1))) hg
    (fun n => (hfix n).1) (fun n => (hfix n).2)
  rw [← hF] at hsmall
  exact final_step hPhi hκ₀ hwave (level_integral_eq (by omega) hc lam l) hint
    (Finset.sum_range_add_sum_Ico _ hTq) hsmall hbig (by positivity) hKp.le hK₃.le hN5.1 hN5.2.1
    hN5.2.2

end ClosedStringFourPointPositivity23
