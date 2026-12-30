/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import ClosedStringFourPointPositivity23.SaddleModulus
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# High spins: Taylor expansion at the saddle point

The explicit part of the exponent of the integrand, its first three derivatives along the segment,
and the quadratic approximation at a point where the first derivative vanishes.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Complex

/-- The explicit exponent `a Ξ(w) + b log (sinh w) - m i θ` at `w = u + iθ`. -/
def Psi (a b m u θ : ℝ) : ℂ := a * Xi u θ + b * log (es u θ) - m * (θ * I)

/-- `-i` times the first derivative of the exponent. -/
def psiV (a b m u θ : ℝ) : ℂ := a * (es u θ * LC u θ) + b * (ec u θ / es u θ) - m

/-- `-1` times the second derivative of the exponent. -/
def psiW (a b u θ : ℝ) : ℂ := a * (ec u θ * LC u θ - 1) - b / es u θ ^ 2

/-- `i` times the third derivative of the exponent. -/
def psiZ (a b u θ : ℝ) : ℂ :=
  a * (es u θ * LC u θ - ec u θ / es u θ) + 2 * b * (ec u θ / es u θ ^ 3)

theorem hasDerivAt_Psi {a b m u θ : ℝ} (hu : 0 < u) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    HasDerivAt (Psi a b m u) (I * psiV a b m u θ) θ := by
  have hs := es_ne_zero hu θ
  have d1 := (hasDerivAt_Xi hu h0 h1).const_mul (a : ℂ)
  have d2 := ((hasDerivAt_es u θ).clog_real (es_mem_slitPlane hu h0 h1)).const_mul (b : ℂ)
  have d3 := (((hasDerivAt_id θ).ofReal_comp).mul_const I).const_mul (m : ℂ)
  refine ((d1.add d2).sub d3).congr_deriv ?_
  rw [psiV]; push_cast; ring

theorem hasDerivAt_psiV {a b m u θ : ℝ} (hu : 0 < u) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    HasDerivAt (psiV a b m u) (I * psiW a b u θ) θ := by
  have hs := es_ne_zero hu θ
  have d1 := ((hasDerivAt_es u θ).mul (hasDerivAt_LC hu h0 h1)).const_mul (a : ℂ)
  have d2 := ((hasDerivAt_ec u θ).div (hasDerivAt_es u θ) hs).const_mul (b : ℂ)
  refine ((d1.add d2).sub_const (m : ℂ)).congr_deriv ?_
  have := ec_sq_sub_one u θ
  rw [psiW]; field_simp
  linear_combination (-(b : ℂ)) * this

theorem hasDerivAt_psiW {a b u θ : ℝ} (hu : 0 < u) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    HasDerivAt (psiW a b u) (I * psiZ a b u θ) θ := by
  have hs := es_ne_zero hu θ
  have d1 := (((hasDerivAt_ec u θ).mul (hasDerivAt_LC hu h0 h1)).sub_const 1).const_mul (a : ℂ)
  have d2 := (hasDerivAt_const θ (b : ℂ)).div ((hasDerivAt_es u θ).fun_pow 2)
    (pow_ne_zero 2 hs)
  refine (d1.sub d2).congr_deriv ?_
  rw [psiZ]; push_cast; field_simp; ring

theorem norm_sub_le_of_hasDerivAt {f f' : ℝ → ℂ} {t C : ℝ} (h0 : 0 ≤ t)
    (hf : ∀ x ∈ Set.Icc 0 t, HasDerivAt f (f' x) x) (hb : ∀ x ∈ Set.Icc 0 t, ‖f' x‖ ≤ C) :
    ‖f t - f 0‖ ≤ C * t := by
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (hf x hx).hasDerivWithinAt) (fun x hx => hb x (Set.Ico_subset_Icc_self hx))
    t ⟨h0, le_rfl⟩
  simpa using this

theorem Tu_pos {u : ℝ} (hu : 0 < u) : 1 / Real.cosh u ≤ Tu u := by
  have := le_re_LC (θ := 0) hu (by simp)
  rw [LC_zero hu, ofReal_re, Real.cos_zero] at this
  have h2 : 0 ≤ (1 / Real.cosh u) ^ 3 / 3 := by have := Real.cosh_pos u; positivity
  linarith

theorem sinh_mul_Tu_le {u : ℝ} (hu : 0 < u) : Real.sinh u * (Tu u + 1) ≤ Real.cosh u + 1 := by
  have hs := Real.sinh_pos_iff.2 hu
  have hc := Real.cosh_pos u
  have := Real.log_le_sub_one_of_pos (show 0 < (Real.cosh u + 1) / Real.sinh u by positivity)
  rw [Real.log_div (by positivity) hs.ne'] at this
  calc Real.sinh u * (Tu u + 1) ≤ Real.sinh u * ((Real.cosh u + 1) / Real.sinh u) := by
        gcongr; rw [Tu]; linarith
    _ = _ := by field_simp

theorem norm_es_bounds {u θ : ℝ} (hu : 0 < u) (hθ : Real.sin θ ^ 2 ≤ Real.sinh u ^ 2) :
    Real.sinh u ≤ ‖es u θ‖ ∧ ‖es u θ‖ ≤ 3 / 2 * Real.sinh u := by
  have hs := Real.sinh_pos_iff.2 hu
  have := norm_es_sq u θ
  constructor
  · exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (Real.sin θ)]) (norm_nonneg _) |>.2
  · exact abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2

theorem norm_ec_le (u θ : ℝ) : ‖ec u θ‖ ≤ Real.cosh u := by
  have := norm_ec_sq u θ
  exact abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (Real.sin θ)]) (Real.cosh_pos u).le |>.2

theorem norm_LC_le {u θ : ℝ} (hu : 0 < u) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2)
    (hθ : Real.sin θ ≤ Real.sinh u) : ‖LC u θ‖ ≤ Tu u + 2 := by
  have hs := Real.sinh_pos_iff.2 hu
  have key := norm_sub_le_of_hasDerivAt (C := 1 / Real.sinh u) h0
    (fun x hx => hasDerivAt_LC hu hx.1 (hx.2.trans h1)) (fun x hx => by
      rw [norm_div, norm_neg, norm_I]
      exact one_div_le_one_div_of_le hs (abs_le_of_sq_le_sq'
        (by rw [norm_es_sq]; nlinarith [sq_nonneg (Real.sin x)]) (norm_nonneg _) |>.2))
  have hT := (one_div_pos.2 (Real.cosh_pos u)).trans_le (Tu_pos hu)
  have h2 : 1 / Real.sinh u * θ ≤ 2 := by
    rw [one_div, inv_mul_le_iff₀ hs]
    have := Real.mul_le_sin h0 h1
    have hp := Real.pi_le_four
    have : θ / 2 ≤ 2 / Real.pi * θ := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ two_pos Real.pi_pos]; nlinarith
    linarith
  rw [LC_zero hu] at key
  have := norm_le_norm_sub_add (LC u θ) (Tu u : ℂ)
  rw [norm_real, Real.norm_of_nonneg hT.le] at this
  linarith

theorem norm_psiZ_le {a b u θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 < u)
    (hh : Real.cosh u ≤ 11) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2)
    (hθ : Real.sin θ ≤ Real.sinh u) :
    ‖psiZ a b u θ‖ ≤ 500 * (a / Real.sinh u + b / Real.sinh u ^ 3) := by
  have hs := Real.sinh_pos_iff.2 hu
  have hsh : Real.sinh u ≤ 11 := (Real.sinh_lt_cosh u).le.trans hh
  have hT := (one_div_pos.2 (Real.cosh_pos u)).trans_le (Tu_pos hu)
  obtain ⟨-, hsin⟩ := cos_sin_nonneg h0 h1
  obtain ⟨e1, e2⟩ := norm_es_bounds hu (pow_le_pow_left₀ hsin hθ 2)
  have e3 := (norm_ec_le u θ).trans hh
  have e4 := norm_LC_le hu h0 h1 hθ
  have e5 := sinh_mul_Tu_le hu
  have a1 : ‖es u θ * LC u θ‖ ≤ 385 / Real.sinh u := by
    have hp : 0 ≤ 3 / 2 * Real.sinh u * (Tu u + 2) := by positivity
    rw [norm_mul, le_div_iff₀ hs]
    calc ‖es u θ‖ * ‖LC u θ‖ * Real.sinh u ≤ 3 / 2 * Real.sinh u * (Tu u + 2) * 11 := by gcongr
      _ = 33 / 2 * (Real.sinh u * (Tu u + 1) + Real.sinh u) := by ring
      _ ≤ 33 / 2 * (12 + 11) := by gcongr; linarith
      _ ≤ 385 := by norm_num
  have a2 : ‖ec u θ / es u θ‖ ≤ 11 / Real.sinh u := by rw [norm_div]; gcongr
  have a3 : ‖ec u θ / es u θ ^ 3‖ ≤ 11 / Real.sinh u ^ 3 := by
    rw [norm_div, norm_pow]; gcongr
  rw [psiZ]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb, norm_ofNat]
  have a4 := (norm_sub_le (es u θ * LC u θ) (ec u θ / es u θ)).trans (add_le_add a1 a2)
  calc _ ≤ a * (385 / Real.sinh u + 11 / Real.sinh u) + 2 * b * (11 / Real.sinh u ^ 3) := by gcongr
    _ = 396 * (a / Real.sinh u) + 22 * (b / Real.sinh u ^ 3) := by ring
    _ ≤ _ := by
      have : 0 ≤ a / Real.sinh u := by positivity
      have : 0 ≤ b / Real.sinh u ^ 3 := by positivity
      linarith

/-- The curvature at the saddle point. -/
def curv (a b u : ℝ) : ℝ := a * (Real.cosh u * Tu u - 1) - b / Real.sinh u ^ 2

theorem Psi_taylor {a b m u θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 < u)
    (hh : Real.cosh u ≤ 11) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) (hθ : Real.sin θ ≤ Real.sinh u)
    (hm : a * (Real.sinh u * Tu u) + b * (Real.cosh u / Real.sinh u) = m) :
    ‖Psi a b m u θ - Psi a b m u 0 + (curv a b u * θ ^ 2 / 2 : ℝ)‖ ≤
      500 * (a / Real.sinh u + b / Real.sinh u ^ 3) * θ ^ 3 := by
  set C := 500 * (a / Real.sinh u + b / Real.sinh u ^ 3) with hC
  have hs := Real.sinh_pos_iff.2 hu
  have hC0 : 0 ≤ C := by positivity
  have hW0 : psiW a b u 0 = (curv a b u : ℂ) := by
    rw [psiW, curv, ec_zero, es_zero, LC_zero hu]; push_cast; ring
  have hV0 : psiV a b m u 0 = 0 := by
    rw [psiV, ec_zero, es_zero, LC_zero hu, ← hm]; push_cast; ring
  have hsinle : ∀ t ∈ Set.Icc 0 θ, Real.sin t ≤ Real.sinh u := fun t ht =>
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, ht.1]) h1 ht.2).trans hθ
  have s1 : ∀ t ∈ Set.Icc 0 θ, ‖psiW a b u t - (curv a b u : ℂ)‖ ≤ C * θ := by
    intro t ht
    rw [← hW0]
    refine (norm_sub_le_of_hasDerivAt (C := C) ht.1
      (fun x hx => hasDerivAt_psiW hu hx.1 (hx.2.trans (ht.2.trans h1))) fun x hx => ?_).trans
      (by gcongr; exact ht.2)
    rw [norm_mul, norm_I, one_mul]
    exact norm_psiZ_le ha hb hu hh hx.1 (hx.2.trans (ht.2.trans h1)) (hsinle x ⟨hx.1, hx.2.trans ht.2⟩)
  have s2 : ∀ t ∈ Set.Icc 0 θ, ‖psiV a b m u t - (curv a b u : ℂ) * (t * I)‖ ≤ C * θ * θ := by
    intro t ht
    have d : ∀ x ∈ Set.Icc 0 t, HasDerivAt (fun x : ℝ => psiV a b m u x - (curv a b u : ℂ) * (x * I))
        (I * (psiW a b u x - curv a b u)) x := by
      intro x hx
      refine ((hasDerivAt_psiV hu hx.1 (hx.2.trans (ht.2.trans h1))).sub
        ((((hasDerivAt_id x).ofReal_comp).mul_const I).const_mul (curv a b u : ℂ))).congr_deriv ?_
      push_cast; ring
    have := norm_sub_le_of_hasDerivAt (C := C * θ) ht.1 d fun x hx => by
      rw [norm_mul, norm_I, one_mul]; exact s1 x ⟨hx.1, hx.2.trans ht.2⟩
    simp only [hV0, ofReal_zero, zero_mul, mul_zero, sub_zero] at this
    exact this.trans (by gcongr; exact ht.2)
  have d : ∀ x ∈ Set.Icc 0 θ, HasDerivAt
      (fun x : ℝ => Psi a b m u x + ((curv a b u * x ^ 2 / 2 : ℝ) : ℂ))
      (I * (psiV a b m u x - (curv a b u : ℂ) * (x * I))) x := by
    intro x hx
    have dq : HasDerivAt (fun x : ℝ => curv a b u * x ^ 2 / 2) (curv a b u * x) x := by
      refine (((hasDerivAt_pow 2 x).const_mul (curv a b u)).div_const 2).congr_deriv ?_
      push_cast; ring
    refine ((hasDerivAt_Psi hu hx.1 (hx.2.trans h1)).add dq.ofReal_comp).congr_deriv ?_
    push_cast
    linear_combination ((curv a b u : ℂ) * x) * I_sq
  have := norm_sub_le_of_hasDerivAt (C := C * θ * θ) h0 d fun x hx => by
    rw [norm_mul, norm_I, one_mul]; exact s2 x hx
  have e : Psi a b m u θ - Psi a b m u 0 + ((curv a b u * θ ^ 2 / 2 : ℝ) : ℂ) =
      Psi a b m u θ + ((curv a b u * θ ^ 2 / 2 : ℝ) : ℂ) -
        (Psi a b m u 0 + ((curv a b u * 0 ^ 2 / 2 : ℝ) : ℂ)) := by push_cast; ring
  rw [e]
  exact this.trans (le_of_eq (by ring))

end ClosedStringFourPointPositivity23
