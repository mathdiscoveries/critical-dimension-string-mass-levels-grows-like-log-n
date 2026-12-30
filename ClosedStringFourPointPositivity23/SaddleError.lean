/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.SaddleComparison
public import Mathlib.Tactic.GCongr

/-!
# High spins: bounds for the error in the exponent

Let `0 ≤ θ ≤ π/2`, `u > 0`, `cosh u ≤ 11` and `N ≥ 4 (r + 1)`; the polynomial is `Q_{N,r+1}`. If
also `N (cosh u - 1) ≥ 4 (r + 1)`, the real part of the error in the exponent is at most `24 (r +
1)`. If `sin θ / sinh u ≤ 1/288`, the error is at most `8 / (N (cosh u - 1)) + 432 (r + 1) sin θ /
sinh u` in absolute value.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Complex

theorem dlg_re (N : ℕ) (u θ : ℝ) (i : ℕ) : (dlg N u θ i).re =
    Real.log ‖ec u θ - (((N : ℝ) - 2 * i) / N : ℝ)‖ -
      Real.log ‖ec u 0 - (((N : ℝ) - 2 * i) / N : ℝ)‖ := by
  rw [dlg, lg, lg, sub_re, log_re, log_re]

theorem norm_ec_zero_sub {u x : ℝ} (hx : x ≤ 1) : ‖ec u 0 - x‖ = Real.cosh u - x := by
  rw [ec_zero, ← ofReal_sub, norm_real, Real.norm_of_nonneg]
  linarith [Real.one_le_cosh u]

/-- A missing zero near `x = 1`. -/
theorem dlg_re_left {N i : ℕ} (hN : 0 < N) {u θ : ℝ} (hu : 0 < u) (h0 : 0 ≤ θ)
    (h1 : θ ≤ Real.pi / 2) (hi : 2 * (i : ℝ) ≤ N * (Real.cosh u - 1)) :
    -1 ≤ (dlg N u θ i).re := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hε : 0 < Real.cosh u - 1 := by linarith [one_lt_cosh_of_pos hu]
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have ex : ((N : ℝ) - 2 * i) / N = 1 - 2 * i / N := by field_simp
  have b1 : 2 * (i : ℝ) / N ≤ Real.cosh u - 1 := by rw [div_le_iff₀ hNr]; linarith
  have b0 : 0 ≤ 2 * (i : ℝ) / N := by positivity
  rw [dlg_re, ex, norm_ec_zero_sub (by linarith)]
  have b2 := Real.log_le_log hε
    (le_norm_ec_sub (u := u) h0 h1 (x := 1 - 2 * (i : ℝ) / N) (by linarith))
  have b3 : Real.log (Real.cosh u - (1 - 2 * i / N)) ≤ Real.log (2 * (Real.cosh u - 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul two_ne_zero hε.ne'] at b3
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

/-- A missing zero near `x = -1`. -/
theorem dlg_re_right {N i : ℕ} (hN : 0 < N) {u θ : ℝ} (hh : Real.cosh u ≤ 11) (h0 : 0 ≤ θ)
    (h1 : θ ≤ Real.pi / 2) (hi : 4 * i ≤ N) : -23 ≤ (dlg N u θ (N - i)).re := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hi' : 4 * (i : ℝ) ≤ N := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have ex : ((N : ℝ) - 2 * (N - i : ℕ)) / N = -1 + 2 * i / N := by
    rw [Nat.cast_sub (by omega)]; field_simp; ring
  have b1 : 2 * (i : ℝ) / N ≤ 1 / 2 := by rw [div_le_iff₀ hNr]; linarith
  have b0 : 0 ≤ 2 * (i : ℝ) / N := by positivity
  rw [dlg_re, ex, norm_ec_zero_sub (by linarith)]
  set x := -1 + 2 * (i : ℝ) / N with hx
  have b2 : 1 / 2 ≤ ‖ec u θ - x‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [sub_re, ec_re, ofReal_re]
    have := mul_nonneg (Real.cosh_pos u).le (cos_sin_nonneg h0 h1).1
    linarith
  have b3 := Real.log_le_log (by norm_num) b2
  have b4 : Real.log (Real.cosh u - x) ≤ Real.log (24 * (1 / 2)) :=
    Real.log_le_log (by linarith [Real.one_le_cosh u]) (by linarith)
  rw [Real.log_mul (by norm_num) (by norm_num)] at b4
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 24 by norm_num)]

theorem expErr_re_le {N r : ℕ} (h : 4 * (r + 1) ≤ N) {u θ : ℝ} (hu : 0 < u)
    (hh : Real.cosh u ≤ 11) (hn : 4 * ((r : ℝ) + 1) ≤ N * (Real.cosh u - 1)) (h0 : 0 ≤ θ)
    (h1 : θ ≤ Real.pi / 2) : (expErr N (r + 1) u θ).re ≤ 24 * (r + 1) := by
  have hN : 0 < N := by omega
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have key := (re_le_norm _).trans (expErr_eq (N := N) (r := r) (by omega) hu h0 h1)
  have a0 := dlg_re_left (i := 0) hN hu h0 h1 (by push_cast; linarith)
  have aN := dlg_re_right (i := 0) hN hh h0 h1 (by omega)
  have aS : -(24 * (r : ℝ)) ≤
      (∑ i ∈ Finset.range r, (dlg N u θ (i + 1) + dlg N u θ (N - (i + 1)))).re := by
    rw [re_sum]
    have : ∀ i ∈ Finset.range r, (-24 : ℝ) ≤ (dlg N u θ (i + 1) + dlg N u θ (N - (i + 1))).re := by
      intro i hi
      have hi := Finset.mem_range.1 hi
      have hi' : (i : ℝ) + 1 ≤ r := by exact_mod_cast hi
      have c1 := dlg_re_left (i := i + 1) hN hu h0 h1 (by push_cast; linarith)
      have c2 := dlg_re_right (i := i + 1) hN hh h0 h1 (by omega)
      rw [add_re]; linarith
    have := Finset.card_nsmul_le_sum _ _ _ this
    rw [Finset.card_range, nsmul_eq_mul] at this
    linarith
  have hπ : Real.pi / (N * (Real.cosh u - 1)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith [Real.pi_le_four]
  have e2 : ((dlg N u θ 0 + dlg N u θ N) / 2).re = ((dlg N u θ 0).re + (dlg N u θ N).re) / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_ofReal_re, add_re]
  rw [add_re, add_re, e2] at key
  rw [Nat.sub_zero] at aN
  linarith

theorem norm_dlg_le {N i : ℕ} (hN : 0 < N) {u θ : ℝ} (hu : 0 < u) (hs : ‖ec u θ - ec u 0‖ ≤ (Real.cosh u - 1) / 2) :
    ‖dlg N u θ i‖ ≤ 3 / 2 * (‖ec u θ - ec u 0‖ / (Real.cosh u - 1)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hε : 0 < Real.cosh u - 1 := by linarith [one_lt_cosh_of_pos hu]
  have hx : ((N : ℝ) - 2 * i) / N ≤ 1 := by
    rw [div_le_one hNr]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  set x := ((N : ℝ) - 2 * i) / N
  have hp : 0 < Real.cosh u - x := by linarith
  have hpc : ((Real.cosh u - x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set ζ : ℂ := (ec u θ - ec u 0) / ((Real.cosh u - x : ℝ) : ℂ) with hζ
  have e0 : ec u 0 - (x : ℂ) = ((Real.cosh u - x : ℝ) : ℂ) := by rw [ec_zero]; push_cast; ring
  have e1 : ec u θ - (x : ℂ) = ((Real.cosh u - x : ℝ) : ℂ) * (1 + ζ) := by
    rw [hζ, mul_add, mul_one, mul_div_cancel₀ _ hpc, ← e0]; ring
  have hζn : ‖ζ‖ ≤ ‖ec u θ - ec u 0‖ / (Real.cosh u - 1) := by
    rw [hζ, norm_div, norm_real, Real.norm_of_nonneg hp.le]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hε (by linarith)
  have hζ2 : ‖ζ‖ ≤ 1 / 2 := hζn.trans (by rw [div_le_iff₀ hε]; linarith)
  have hne : 1 + ζ ≠ 0 := by
    intro h'
    have : ζ = -1 := by linear_combination h'
    rw [this] at hζ2; norm_num at hζ2
  have e2 : dlg N u θ i = log (1 + ζ) := by
    rw [dlg, lg, lg]
    change log (ec u θ - (x : ℂ)) - log (ec u 0 - (x : ℂ)) = _
    rw [e1, e0, log_ofReal_mul hp hne, ofReal_log hp.le]; ring
  rw [e2]
  exact (norm_log_one_add_half_le_self hζ2).trans (by linarith)

theorem norm_ec_sub_ec_zero {u θ : ℝ} (hh : Real.cosh u ≤ 11) (hu : 0 < u) (h0 : 0 ≤ θ)
    (h1 : θ ≤ Real.pi / 2) (hθ : Real.sin θ ≤ Real.sinh u) :
    ‖ec u θ - ec u 0‖ ≤ 144 * (Real.sin θ / Real.sinh u) * (Real.cosh u - 1) := by
  obtain ⟨hc, hs⟩ := cos_sin_nonneg h0 h1
  have hsp := Real.sinh_pos_iff.2 hu
  have hc1 := one_lt_cosh_of_pos hu
  set τ := Real.sin θ / Real.sinh u with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := by rw [hτ, div_le_one hsp]; exact hθ
  have es' : Real.sin θ = Real.sinh u * τ := by rw [hτ]; field_simp
  have e : ec u θ - ec u 0 = ((Real.cosh u * (Real.cos θ - 1) : ℝ) : ℂ) +
      ((Real.sinh u * Real.sin θ : ℝ) : ℂ) * I := by
    rw [ec_eq, ec_zero]; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, norm_real, norm_real,
    Real.norm_of_nonneg (mul_nonneg hsp.le hs), mul_one, norm_mul,
    Real.norm_of_nonneg (by linarith : 0 ≤ Real.cosh u), Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (by linarith [Real.cos_le_one θ])]
  have h2 : 1 - Real.cos θ ≤ Real.sin θ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.cos_le_one θ]
  have h3 : Real.sinh u ^ 2 = (Real.cosh u - 1) * (Real.cosh u + 1) := by
    have := Real.cosh_sq u; linear_combination -this
  have hτ2 : τ ^ 2 ≤ τ := by nlinarith
  calc Real.cosh u * (1 - Real.cos θ) + Real.sinh u * Real.sin θ
      ≤ 11 * Real.sin θ ^ 2 + Real.sinh u * Real.sin θ := by
        gcongr
        linarith [Real.cos_le_one θ]
    _ = (Real.cosh u - 1) * ((Real.cosh u + 1) * (11 * τ ^ 2 + τ)) := by
        rw [es']; linear_combination (11 * τ ^ 2 + τ) * h3
    _ ≤ (Real.cosh u - 1) * (12 * (11 * τ + τ)) := by
        have : 0 ≤ Real.cosh u - 1 := by linarith
        gcongr
        linarith
    _ = _ := by ring

theorem norm_expErr_le {N r : ℕ} (h : 4 * (r + 1) ≤ N) {u θ : ℝ} (hu : 0 < u)
    (hh : Real.cosh u ≤ 11) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2)
    (hθ : 288 * (Real.sin θ / Real.sinh u) ≤ 1) :
    ‖expErr N (r + 1) u θ‖ ≤ 8 / (N * (Real.cosh u - 1)) +
      432 * (r + 1) * (Real.sin θ / Real.sinh u) := by
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsp := Real.sinh_pos_iff.2 hu
  have hε : 0 < Real.cosh u - 1 := by linarith [one_lt_cosh_of_pos hu]
  set τ := Real.sin θ / Real.sinh u with hτ
  have hτ1 : Real.sin θ ≤ Real.sinh u := by
    have : τ ≤ 1 := by linarith
    rwa [hτ, div_le_one hsp] at this
  have b1 := norm_ec_sub_ec_zero hh hu h0 h1 hτ1
  rw [← hτ] at b1
  have b2 : ‖ec u θ - ec u 0‖ / (Real.cosh u - 1) ≤ 144 * τ := by rwa [div_le_iff₀ hε]
  have b3 : ‖ec u θ - ec u 0‖ ≤ (Real.cosh u - 1) / 2 := by nlinarith
  have b4 : ∀ i, ‖dlg N u θ i‖ ≤ 216 * τ := fun i =>
    (norm_dlg_le hN hu b3).trans (by linarith)
  have key := expErr_eq (N := N) (r := r) (by omega) hu h0 h1
  set S := ∑ i ∈ Finset.range r, (dlg N u θ (i + 1) + dlg N u θ (N - (i + 1)))
  have c1 : ‖S‖ ≤ r * (432 * τ) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (432 * τ) fun i _ => ?_).trans (by simp)
    exact (norm_add_le _ _).trans (by linarith [b4 (i + 1), b4 (N - (i + 1))])
  have c2 : ‖(dlg N u θ 0 + dlg N u θ N) / 2‖ ≤ 216 * τ := by
    rw [norm_div, norm_ofNat]
    linarith [norm_add_le (dlg N u θ 0) (dlg N u θ N), b4 0, b4 N]
  have hτ0 : 0 ≤ τ := by linarith [norm_nonneg (dlg N u θ 0), b4 0]
  have c3 : 2 * (Real.pi / (N * (Real.cosh u - 1))) ≤ 8 / (N * (Real.cosh u - 1)) := by
    rw [← mul_div_assoc]; gcongr; linarith [Real.pi_le_four]
  have e : expErr N (r + 1) u θ = (expErr N (r + 1) u θ + (dlg N u θ 0 + dlg N u θ N) / 2 + S) -
      ((dlg N u θ 0 + dlg N u θ N) / 2 + S) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le ((dlg N u θ 0 + dlg N u θ N) / 2) S
  nlinarith

end ClosedStringFourPointPositivity23
