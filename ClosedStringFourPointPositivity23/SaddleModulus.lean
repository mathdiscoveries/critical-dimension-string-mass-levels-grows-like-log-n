/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.SaddleGeometry
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# High spins: decay of the modulus

Lower bounds for `Re (Ξ(u) - Ξ(u + iθ))`, `0 ≤ θ ≤ π/2`. One holds for every `u > 0`. The two
others hold for `u > 0` with `sinh u ≤ e^{-12}`, one for `sin² θ ≤ sinh u` and one for
`sin² θ ≥ sinh u`. Together they give `log ((cosh u + 1) / sinh u) · min (sin² θ) (sinh u) / 8`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Complex

/-- `log ((cosh u + 1) / sinh u)`. -/
def Tu (u : ℝ) : ℝ := Real.log (Real.cosh u + 1) - Real.log (Real.sinh u)

/-- `Re (Ξ(u) - Ξ(u + iθ))`. -/
def mth (u θ : ℝ) : ℝ := (Xi u 0 - Xi u θ).re

theorem hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).re) f'.re x :=
  (reCLM.hasFDerivAt (x := f x)).comp_hasDerivAt x h

theorem hasDerivAt_im_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).im) f'.im x :=
  (imCLM.hasFDerivAt (x := f x)).comp_hasDerivAt x h

theorem monotoneOn_of_hasDerivAt {f f' : ℝ → ℝ} {b : ℝ}
    (hf : ∀ x ∈ Set.Icc 0 b, HasDerivAt f (f' x) x) (h : ∀ x ∈ Set.Icc 0 b, 0 ≤ f' x) :
    MonotoneOn f (Set.Icc 0 b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_)
  rw [(hf x (interior_subset hx)).deriv]
  exact h x (interior_subset hx)

theorem re_LC (u θ : ℝ) : (LC u θ).re =
    (Real.log (Real.cosh u + Real.cos θ) - Real.log (Real.cosh u - Real.cos θ)) / 2 := by
  rw [LC, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_ofReal_re, sub_re, log_re, log_re,
    norm_ec_add_one, norm_ec_sub_one]

theorem log_cosh_sub_one {u : ℝ} (hu : 0 < u) :
    Real.log (Real.cosh u - 1) = 2 * Real.log (Real.sinh u) - Real.log (Real.cosh u + 1) := by
  have h1 := one_lt_cosh_of_pos hu
  have h2 := Real.sinh_pos_iff.2 hu
  have h3 : Real.sinh u ^ 2 = (Real.cosh u - 1) * (Real.cosh u + 1) := by
    have := Real.cosh_sq u; linear_combination -this
  have h4 := congrArg Real.log h3
  rw [Real.log_pow, Real.log_mul (by linarith) (by linarith)] at h4
  push_cast at h4
  linarith

theorem LC_zero {u : ℝ} (hu : 0 < u) : LC u 0 = (Tu u : ℂ) := by
  have h1 := one_lt_cosh_of_pos hu
  have e1 : (Real.cosh u : ℂ) + 1 = ((Real.cosh u + 1 : ℝ) : ℂ) := by push_cast; ring
  have e2 : (Real.cosh u : ℂ) - 1 = ((Real.cosh u - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [LC, ec_zero, e1, e2, ← ofReal_log (by linarith), ← ofReal_log (by linarith),
    log_cosh_sub_one hu, Tu]
  push_cast
  ring

theorem re_LC_le {u θ : ℝ} (hu : 0 < u) : (LC u θ).re ≤ Tu u := by
  have h1 := one_lt_cosh_of_pos hu
  have a1 : Real.log (Real.cosh u + Real.cos θ) ≤ Real.log (Real.cosh u + 1) :=
    Real.log_le_log (by linarith [Real.neg_one_le_cos θ]) (by linarith [Real.cos_le_one θ])
  have a2 : Real.log (Real.cosh u - 1) ≤ Real.log (Real.cosh u - Real.cos θ) :=
    Real.log_le_log (by linarith) (by linarith [Real.cos_le_one θ])
  rw [re_LC, Tu]
  rw [log_cosh_sub_one hu] at a2
  linarith

/-- The cubic lower bound for `artanh (cos θ / cosh u)`. -/
theorem le_re_LC {u θ : ℝ} (hu : 0 < u) (hc : 0 ≤ Real.cos θ) :
    Real.cos θ / Real.cosh u + (Real.cos θ / Real.cosh u) ^ 3 / 3 ≤ (LC u θ).re := by
  have h1 := one_lt_cosh_of_pos hu
  set y := Real.cos θ / Real.cosh u with hy
  have hh : 0 < Real.cosh u := by linarith
  have y0 : 0 ≤ y := div_nonneg hc hh.le
  have y1 : y < 1 := by rw [hy, div_lt_one hh]; linarith [Real.cos_le_one θ]
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (show |y| < 1 by rwa [abs_of_nonneg y0])
  have h2 := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) hs
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h2
  have e1 : Real.cosh u + Real.cos θ = Real.cosh u * (1 + y) := by rw [hy]; field_simp
  have e2 : Real.cosh u - Real.cos θ = Real.cosh u * (1 - y) := by rw [hy]; field_simp
  rw [re_LC, e1, e2, Real.log_mul hh.ne' (by linarith), Real.log_mul hh.ne' (by linarith)]
  norm_num at h2
  linarith

/-- The angle between `cosh w - 1` and `cosh w + 1` is at most twice `sin θ / sinh u`. -/
theorem le_im_LC {u θ : ℝ} (hu : 0 < u) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    -(Real.sin θ / Real.sinh u) ≤ (LC u θ).im := by
  have hs := Real.sinh_pos_iff.2 hu
  have hd : ∀ x ∈ Set.Icc 0 (Real.pi / 2), HasDerivAt
      (fun x => (LC u x).im + Real.sin x / Real.sinh u)
      ((-I / es u x).im + Real.cos x / Real.sinh u) x := by
    intro x hx
    have := (hasDerivAt_LC hu hx.1 hx.2)
    exact (hasDerivAt_im_comp this).add ((Real.hasDerivAt_sin x).div_const _)
  have hm := monotoneOn_of_hasDerivAt hd (fun x hx => by
    obtain ⟨hc, -⟩ := cos_sin_nonneg hx.1 hx.2
    have e : (-I / es u x).im = -(Real.sinh u * Real.cos x) / (Real.sinh u ^ 2 + Real.sin x ^ 2) := by
      rw [div_im, normSq_eq_norm_sq, norm_es_sq, es_re, es_im]
      simp
    rw [e]
    have : Real.sinh u * Real.cos x / (Real.sinh u ^ 2 + Real.sin x ^ 2) ≤
        Real.cos x / Real.sinh u := by
      rw [div_le_div_iff₀ (by positivity) hs]
      nlinarith [mul_nonneg hc (sq_nonneg (Real.sin x))]
    rw [neg_div]
    linarith)
  have := hm ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨h0, h1⟩ h0
  simp only [LC_zero hu, ofReal_im, Real.sin_zero, zero_div, add_zero] at this
  linarith

theorem hasDerivAt_mth {u θ : ℝ} (hu : 0 < u) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    HasDerivAt (mth u) (Real.cosh u * Real.sin θ * (LC u θ).re +
      Real.sinh u * Real.cos θ * (LC u θ).im) θ := by
  have := hasDerivAt_re_comp ((hasDerivAt_Xi hu h0 h1).const_sub (Xi u 0))
  refine this.congr_deriv ?_
  simp only [neg_re, mul_re, mul_im, I_re, I_im, es_re, es_im]
  ring

theorem mth_deriv_ge {u θ : ℝ} (hu : 0 < u) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    Real.cosh u * Real.sin θ * (LC u θ).re - Real.sin θ * Real.cos θ ≤
      Real.cosh u * Real.sin θ * (LC u θ).re + Real.sinh u * Real.cos θ * (LC u θ).im := by
  obtain ⟨hc, -⟩ := cos_sin_nonneg h0 h1
  have hs := Real.sinh_pos_iff.2 hu
  have := mul_le_mul_of_nonneg_left (le_im_LC hu h0 h1) (mul_nonneg hs.le hc)
  have e : Real.sinh u * Real.cos θ * -(Real.sin θ / Real.sinh u) = -(Real.sin θ * Real.cos θ) := by
    field_simp
  linarith

theorem mth_deriv_ge_cube {u θ : ℝ} (hu : 0 < u) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    Real.sin θ * Real.cos θ ^ 3 / (3 * Real.cosh u ^ 2) ≤
      Real.cosh u * Real.sin θ * (LC u θ).re + Real.sinh u * Real.cos θ * (LC u θ).im := by
  obtain ⟨hc, hs⟩ := cos_sin_nonneg h0 h1
  have hh := Real.cosh_pos u
  refine le_trans ?_ (mth_deriv_ge hu h0 h1)
  have := mul_le_mul_of_nonneg_left (le_re_LC hu hc) (mul_nonneg hh.le hs)
  refine le_trans (le_of_eq ?_) (sub_le_sub_right this _)
  field_simp
  ring

theorem mth_zero (u : ℝ) : mth u 0 = 0 := by simp [mth]

theorem mth_monotoneOn {u : ℝ} (hu : 0 < u) : MonotoneOn (mth u) (Set.Icc 0 (Real.pi / 2)) :=
  monotoneOn_of_hasDerivAt (fun _ hx => hasDerivAt_mth hu hx.1 hx.2) fun x hx => by
    obtain ⟨hc, hs⟩ := cos_sin_nonneg hx.1 hx.2
    exact le_trans (by positivity) (mth_deriv_ge_cube hu hx.1 hx.2)

/-- The bound that holds for every `u > 0`. -/
theorem mth_ge {u θ : ℝ} (hu : 0 < u) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    Real.sin θ ^ 2 / (12 * Real.cosh u ^ 2) ≤ mth u θ := by
  have hh := Real.cosh_pos u
  have hd : ∀ x ∈ Set.Icc 0 (Real.pi / 2), HasDerivAt
      (fun x => mth u x + Real.cos x ^ 4 / (12 * Real.cosh u ^ 2))
      (Real.cosh u * Real.sin x * (LC u x).re + Real.sinh u * Real.cos x * (LC u x).im +
        (4 * Real.cos x ^ 3 * -Real.sin x) / (12 * Real.cosh u ^ 2)) x := by
    intro x hx
    refine (hasDerivAt_mth hu hx.1 hx.2).add (HasDerivAt.div_const ?_ _)
    simpa using (Real.hasDerivAt_cos x).fun_pow 4
  have hm := monotoneOn_of_hasDerivAt hd (fun x hx => by
    have := mth_deriv_ge_cube hu hx.1 hx.2
    have e : (4 * Real.cos x ^ 3 * -Real.sin x) / (12 * Real.cosh u ^ 2) =
      -(Real.sin x * Real.cos x ^ 3 / (3 * Real.cosh u ^ 2)) := by field_simp; ring
    rw [e]
    linarith)
  have := hm ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨h0, h1⟩ h0
  simp only [mth_zero, Real.cos_zero, one_pow, zero_add] at this
  have h2 := Real.sin_sq_add_cos_sq θ
  have h3 : Real.sin θ ^ 2 ≤ 1 - Real.cos θ ^ 4 := by
    nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ),
      mul_nonneg (sq_nonneg (Real.sin θ)) (sq_nonneg (Real.cos θ))]
  have h4 := div_le_div_of_nonneg_right h3 (show 0 ≤ 12 * Real.cosh u ^ 2 by positivity)
  rw [sub_div] at h4
  linarith

/-- The logarithm in the bound for small `u`. -/
theorem re_LC_small {u θ : ℝ} (hu : 0 < u) (hs : Real.sinh u ≤ Real.exp (-12))
    (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) (hθ : Real.sin θ ^ 2 ≤ Real.sinh u) :
    Tu u / 3 ≤ (LC u θ).re ∧ 12 ≤ Tu u := by
  obtain ⟨hc, hs0⟩ := cos_sin_nonneg h0 h1
  have hsp := Real.sinh_pos_iff.2 hu
  have hh := one_lt_cosh_of_pos hu
  have hs1 : Real.sinh u ≤ 1 := hs.trans (Real.exp_le_one_iff.2 (by norm_num))
  have hh2 : Real.cosh u ≤ 1 + Real.sinh u ^ 2 / 2 := by
    have := Real.cosh_sq u
    nlinarith [sq_nonneg (Real.sinh u ^ 2)]
  have hlog : Real.log (Real.sinh u) ≤ -12 := by
    rw [← Real.log_exp (-12)]; exact Real.log_le_log hsp hs
  have hc2 : 1 - Real.cos θ ≤ Real.sin θ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.cos_le_one θ]
  have b1 : Real.cosh u - Real.cos θ ≤ 2 * Real.sinh u := by nlinarith
  have b2 : 0 ≤ Real.log (Real.cosh u + Real.cos θ) := Real.log_nonneg (by linarith)
  have b3 : Real.log (Real.cosh u - Real.cos θ) ≤ 1 + Real.log (Real.sinh u) := by
    refine (Real.log_le_log (by linarith [Real.cos_le_one θ]) b1).trans ?_
    rw [Real.log_mul two_ne_zero hsp.ne']
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have b4 : Real.log (Real.cosh u + 1) ≤ 2 := by
    refine (Real.log_le_sub_one_of_pos (by linarith)).trans ?_
    nlinarith
  have b5 : 0 ≤ Real.log (Real.cosh u + 1) := Real.log_nonneg (by linarith)
  rw [re_LC, Tu]
  constructor <;> linarith

theorem mth_ge_small {u θ : ℝ} (hu : 0 < u) (hs : Real.sinh u ≤ Real.exp (-12))
    (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) (hθ : Real.sin θ ^ 2 ≤ Real.sinh u) :
    Tu u * Real.sin θ ^ 2 / 8 ≤ mth u θ := by
  have hd : ∀ x ∈ Set.Icc 0 θ, HasDerivAt
      (fun x => mth u x - Tu u * Real.sin x ^ 2 / 8)
      (Real.cosh u * Real.sin x * (LC u x).re + Real.sinh u * Real.cos x * (LC u x).im -
        Tu u * (2 * Real.sin x * Real.cos x) / 8) x := by
    intro x hx
    refine (hasDerivAt_mth hu hx.1 (hx.2.trans h1)).sub (HasDerivAt.div_const ?_ _)
    refine HasDerivAt.const_mul _ ?_
    simpa using (Real.hasDerivAt_sin x).fun_pow 2
  have hm := monotoneOn_of_hasDerivAt hd (fun x hx => by
    have hx2 := hx.2.trans h1
    obtain ⟨hc, hs0⟩ := cos_sin_nonneg hx.1 hx2
    have hsin : Real.sin x ≤ Real.sin θ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, Real.pi_pos]) h1 hx.2
    obtain ⟨c1, c2⟩ := re_LC_small hu hs hx.1 hx2
      ((pow_le_pow_left₀ hs0 hsin 2).trans hθ)
    have c3 := mth_deriv_ge hu hx.1 hx2
    have c4 : Real.sin x * Real.cos x * (Tu u / 3) ≤ Real.cosh u * Real.sin x * (LC u x).re := by
      have q1 : Real.cos x ≤ Real.cosh u := (Real.cos_le_one x).trans (Real.one_le_cosh u)
      calc Real.sin x * Real.cos x * (Tu u / 3) ≤ Real.sin x * Real.cosh u * (Tu u / 3) := by
            gcongr
        _ ≤ Real.sin x * Real.cosh u * (LC u x).re := by gcongr
        _ = _ := by ring
    have c5 : 0 ≤ Real.sin x * Real.cos x * (Tu u - 12) :=
      mul_nonneg (mul_nonneg hs0 hc) (by linarith)
    nlinarith)
  have := hm ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
  simp only [mth_zero, Real.sin_zero] at this
  norm_num at this
  linarith

theorem mth_ge_small' {u θ : ℝ} (hu : 0 < u) (hs : Real.sinh u ≤ Real.exp (-12))
    (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) (hθ : Real.sinh u ≤ Real.sin θ ^ 2) :
    Tu u * Real.sinh u / 8 ≤ mth u θ := by
  have hsp := Real.sinh_pos_iff.2 hu
  have hs1 : Real.sinh u ≤ 1 := hs.trans (Real.exp_le_one_iff.2 (by norm_num))
  obtain ⟨-, hs0⟩ := cos_sin_nonneg h0 h1
  have hq : √(Real.sinh u) ≤ Real.sin θ := Real.sqrt_le_iff.2 ⟨hs0, hθ⟩
  have hq0 := Real.sqrt_nonneg (Real.sinh u)
  have hsin : Real.sin (Real.arcsin √(Real.sinh u)) = √(Real.sinh u) :=
    Real.sin_arcsin (by linarith) (hq.trans (Real.sin_le_one θ))
  have hsq : Real.sin (Real.arcsin √(Real.sinh u)) ^ 2 = Real.sinh u := by
    rw [hsin, Real.sq_sqrt hsp.le]
  have a0 : 0 ≤ Real.arcsin √(Real.sinh u) := Real.arcsin_nonneg.2 hq0
  have a1 := Real.arcsin_le_pi_div_two √(Real.sinh u)
  have a2 : Real.arcsin √(Real.sinh u) ≤ θ := by
    rw [← Real.arcsin_sin (by linarith [Real.pi_pos]) h1]
    exact Real.arcsin_le_arcsin hq
  have := mth_ge_small hu hs a0 a1 hsq.le
  rw [hsq] at this
  exact this.trans (mth_monotoneOn hu ⟨a0, a1⟩ ⟨h0, h1⟩ a2)

end ClosedStringFourPointPositivity23
