/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.SignReal
public import ClosedStringFourPointPositivity23.SignTools
public import ClosedStringFourPointPositivity23.FormalExpansion
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# The explicit data at second order

The approximate critical points and values behind the asymptotic law: explicit polynomials in `e`.
In the critical equations they leave value residuals of order `O(e³)` for both strings, and for
closed strings a derivative residual whose square is `O(e³)`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics


/-- Euler's evaluations of `ζ(2)` and `ζ(4)` give `ζ(4) = (2/5) ζ(2)²`. -/
theorem zetaVal_four : zetaVal 4 = 2 / 5 * zetaVal 2 ^ 2 := by
  have h2 : zetaVal 2 = Real.pi ^ 2 / 6 := by
    have : ((2 : ℕ) : ℂ) = 2 := by norm_num
    rw [zetaVal, this, riemannZeta_two, show (Real.pi : ℂ) ^ 2 / 6 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have h4 : zetaVal 4 = Real.pi ^ 4 / 90 := by
    have : ((4 : ℕ) : ℂ) = 4 := by norm_num
    rw [zetaVal, this, riemannZeta_four, show (Real.pi : ℂ) ^ 4 / 90 = ((Real.pi ^ 4 / 90 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [h2, h4]; ring

theorem zetaVal_two_pos : 0 < zetaVal 2 := by
  have : ((2 : ℕ) : ℂ) = 2 := by norm_num
  rw [zetaVal, this, riemannZeta_two, show (Real.pi : ℂ) ^ 2 / 6 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]
  positivity

/-- A polynomial value at bounded arguments is bounded. -/
theorem eval_bounded (R : ℝ) (hR : 1 ≤ R) (q : MvPolynomial (Fin 3) ℝ) : ∃ K : ℝ, 0 < K ∧
    ∀ t Δ e : ℝ, |t| ≤ R → |Δ| ≤ R → |e| ≤ 1 → |MvPolynomial.eval ![t, Δ, e] q| ≤ K := by
  obtain ⟨K, K0, H⟩ := eval_taylor R hR q
  exact ⟨K, K0, fun t Δ e a b c => (H t t Δ Δ e a a b b (c.trans hR)).1⟩

/-- The high moments are small, by the weights. -/
theorem mom_closed_small (r : ℕ) (R : ℝ) (hR : 1 ≤ R) (n m : ℕ) (h : 3 * m < 2 * n + 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ b Y z : ℝ, 1 ≤ z → |b - Y / z - r * z| ≤ R → |2 * r * z - b| ≤ R →
      |mom b Y r z n| ≤ K * (1 / z) ^ m := by
  obtain ⟨q, hq⟩ := X_pow_dvd_closedMom (r : ℝ) n m h
  obtain ⟨K, K0, H⟩ := eval_bounded R hR q
  refine ⟨K, K0, fun b Y z hz h1 h2 => ?_⟩
  have z0 : 0 < z := by linarith
  have e1 : |1 / z| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one z0]; exact hz
  have h3 := mom_eq_closedMom (RingHom.id ℝ) (r : ℝ) b Y n z z0
  rw [RingHom.id_apply, hq, MvPolynomial.eval₂_id] at h3
  rw [h3, map_mul, map_pow, MvPolynomial.eval_X, abs_mul, mul_comm]
  have h4 := H _ _ _ h1 h2 e1
  have h5 : |(![b - Y / z - r * z, 2 * r * z - b, 1 / z] 2) ^ m| = (1 / z) ^ m := by
    rw [show (![b - Y / z - r * z, 2 * r * z - b, 1 / z] : Fin 3 → ℝ) 2 = 1 / z from rfl,
      abs_of_pos (by positivity)]
  rw [h5]
  gcongr

theorem mom_open_small (r : ℕ) (R : ℝ) (hR : 1 ≤ R) (n m : ℕ) (h : 2 * m < n + 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ b Y z : ℝ, 1 ≤ z → |Y / z| ≤ R → |b - r * z| ≤ R →
      |mom b Y r z n| ≤ K * (1 / z) ^ m := by
  obtain ⟨q, hq⟩ := X_pow_dvd_openMom (r : ℝ) n m h
  obtain ⟨K, K0, H⟩ := eval_bounded R hR q
  refine ⟨K, K0, fun b Y z hz h1 h2 => ?_⟩
  have z0 : 0 < z := by linarith
  have e1 : |1 / z| ≤ 1 := by
    rw [abs_of_pos (by positivity), div_le_one z0]; exact hz
  have h3 := mom_eq_openMom (RingHom.id ℝ) (r : ℝ) b Y n z z0
  rw [RingHom.id_apply, hq, MvPolynomial.eval₂_id] at h3
  rw [h3, map_mul, map_pow, MvPolynomial.eval_X, abs_mul, mul_comm]
  have h4 := H _ _ _ h1 h2 e1
  have h5 : |(![Y / z, b - r * z, 1 / z] 2) ^ m| = (1 / z) ^ m := by
    rw [show (![Y / z, b - r * z, 1 / z] : Fin 3 → ℝ) 2 = 1 / z from rfl, abs_of_pos (by positivity)]
  rw [h5]
  gcongr

theorem bounded_on_unit (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ K : ℝ, 0 < K ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → |f e| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) hf.continuousOn
  exact ⟨|K| + 1, by positivity, fun e h0 h1 => by
    have := hK e ⟨h0.le, h1⟩
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self K]⟩

/-- `T` at second order, for closed strings. -/
def closedT (r : ℕ) (e : ℝ) : ℝ := -1 - 4 * r * zetaVal 2 * e

/-- `δ` at second order, for closed strings. -/
def closedD (r : ℕ) (e : ℝ) : ℝ := 1 - 4 * r * zetaVal 2 * e -
  (8 * r * zetaVal 3 + 4 * r ^ 2 * zetaVal 2 ^ 2 - 20 * r ^ 2 * zetaVal 4) * e ^ 2

/-- The first coefficient of `δ` for open strings. -/
def openD₁ (r : ℕ) : ℝ := r * zetaVal 2 + r ^ 2 * zetaVal 3

/-- The second coefficient of `δ` for open strings. -/
def openD₂ (r : ℕ) : ℝ := 2 * r * zetaVal 3 + r ^ 2 * (5 * zetaVal 4 - zetaVal 2 ^ 2) +
  r ^ 3 * (3 * zetaVal 5 - zetaVal 2 * zetaVal 3)

/-- `δ` at second order, for open strings. -/
def openD (r : ℕ) (e : ℝ) : ℝ := openD₁ r * e + openD₂ r * e ^ 2

theorem closed_crit_two (r : ℕ) (s q : MvPolynomial (Fin 3) ℝ) (hs : ClosedPoly r 2 s)
    (hq : s = MvPolynomial.C (4 * r * zetaVal 2) * (3 + 2 * MvPolynomial.X 0) + MvPolynomial.X 2 * q) :
    ClosedCrit 2 s (closedT r) (closedD r) := by
  obtain ⟨KT, KT0, HT⟩ := bounded_on_unit (closedT r) (by unfold closedT; fun_prop)
  obtain ⟨KD, KD0, HD⟩ := bounded_on_unit (closedD r) (by unfold closedD; fun_prop)
  set R := 1 + KT + KD with hR
  have R1 : 1 ≤ R := by linarith
  obtain ⟨K₁, h₁, H₁⟩ := bounded_on_unit (fun _ => 4 * r * zetaVal 2) (by fun_prop)
  obtain ⟨K₂, h₂, H₂⟩ := bounded_on_unit (fun e => 4 * r * zetaVal 2 +
    (8 * r * zetaVal 3 + 4 * r ^ 2 * zetaVal 2 ^ 2 - 20 * r ^ 2 * zetaVal 4) * e) (by fun_prop)
  obtain ⟨K₇, h₇, H₇⟩ := mom_closed_small r R R1 7 5 (by norm_num)
  obtain ⟨K₈, h₈, H₈⟩ := mom_closed_small r R R1 8 5 (by norm_num)
  obtain ⟨K₉, h₉, H₉⟩ := mom_closed_small r R R1 9 5 (by norm_num)
  obtain ⟨Kq, hq0, Hq⟩ := eval_bounded R R1 (MvPolynomial.pderiv 0 q)
  obtain ⟨W, W0, HW⟩ : ∃ W : ℝ, 0 < W ∧ ∀ e : ℝ, 0 < e → e ≤ 1 →
      |(closedT r e + 1) ^ 2 + closedD r e - 1 + e * MvPolynomial.eval ![closedT r e, closedD r e, e] s -
        (1 / e) ^ 2 * (gc 2 7 0 * mom (2 * r * (1 / e) - closedD r e)
            (1 / e * (r * (1 / e) - closedD r e - closedT r e)) r (1 / e) 7 +
          gc 2 8 0 * mom (2 * r * (1 / e) - closedD r e)
            (1 / e * (r * (1 / e) - closedD r e - closedT r e)) r (1 / e) 8 +
          gc 2 9 0 * mom (2 * r * (1 / e) - closedD r e)
            (1 / e * (r * (1 / e) - closedD r e - closedT r e)) r (1 / e) 9)| ≤ W * e ^ 3 := by
    obtain ⟨W, W0, HW⟩ := bounded_on_unit (fun e => (fun a c r : ℝ =>
      e*(e*(e*(e*(e*(e*(e*r^3*(-2304*a^2*c^3 + r*(17280*a^4*c^2 + r*(47904*a^8*r/5 -
        24768*a^6*c))) + r^3*(-21888*a^3*c^2 + r*(-198624*a^7*r/5 + 66432*a^5*c))) +
        r^2*(3648*a^2*c^2 + r*(a*(-50304*a^3*c + 2560*c^3) + r*(9088*a^5*c*r/3 + a^3*(56880*a^3
        - 17920*c^2/3))))) + r^2*(45888*a^3*c/5 - 3200*c^3/3 + r*(-8800*a^4*c*r +
        a^2*(-159744*a^3/5 + 9600*c^2)))) + r*(-288*a^2*c/5 + r*(a*(27168*a^3/5 - 9536*c^2/3) +
        r*(656*a^5*r + 7488*a^3*c)))) + r*(-144*a^3/5 + 32*c^2 + r*(-1032*a^4*r -
        6176*a^2*c/3))) + r*(32*a*c + r*(1392*a^3/5 + 800*a^2*c*r/3 - 320*c^2/3))) +
        r*(-32*a^2/5 - 640*a*c*r/3)) (zetaVal 2) (zetaVal 3) r) (by fun_prop)
    refine ⟨W, W0, fun e e0 e1 => ?_⟩
    have z0 : 0 < 1 / e := by positivity
    have h1 := hs (2 * r * (1 / e) - closedD r e) (1 / e * (r * (1 / e) - closedD r e - closedT r e)) (1 / e) z0
    have e2 : 1 / e * (r * (1 / e) - closedD r e - closedT r e) / (1 / e) =
      r * (1 / e) - closedD r e - closedT r e := by field_simp
    have e3 : 2 * r * (1 / e) - closedD r e - (r * (1 / e) - closedD r e - closedT r e) - r * (1 / e) =
      closedT r e := by ring
    have e4 : 2 * r * (1 / e) - (2 * r * (1 / e) - closedD r e) = closedD r e := by ring
    rw [e2, e3, e4, one_div_one_div] at h1
    rw [← h1]
    obtain ⟨m0, m1, m2, m3, m4, m5, m6⟩ := mom_cumul (2 * r * (1 / e) - closedD r e)
      (1 / e * (r * (1 / e) - closedD r e - closedT r e)) r z0
    have k : ∀ m, cumul (2 * r * (1 / e) - closedD r e)
        (1 / e * (r * (1 / e) - closedD r e - closedT r e)) (1 / e) m =
        m.factorial * ((1 - m) * r + m * closedD r e * e + (m + 1) * (closedT r e * e)) * e ^ m := by
      intro m
      rw [cumul_closed (r := r) z0 m, one_div_one_div]
      congr 3
      · ring
      · field_simp; ring
    obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := gc_two_values
    simp only [show 2 * (2 + 3) = 10 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3,
      m4, m5, m6, g0, g1, g2, g3, g4, g5, g6, k, zetaVal_four, Nat.factorial]
    have h2 := mul_le_mul_of_nonneg_right (HW e e0 e1) (pow_pos e0 3).le
    refine le_trans (le_of_eq ?_) h2
    rw [← abs_of_pos (pow_pos e0 3), ← abs_mul, abs_of_pos (pow_pos e0 3)]
    congr 1
    generalize mom (2 * r * (1 / e) - closedD r e) (1 / e * (r * (1 / e) - closedD r e - closedT r e)) r (1 / e) 7 = x7
    generalize mom (2 * r * (1 / e) - closedD r e) (1 / e * (r * (1 / e) - closedD r e - closedT r e)) r (1 / e) 8 = x8
    generalize mom (2 * r * (1 / e) - closedD r e) (1 / e * (r * (1 / e) - closedD r e - closedT r e)) r (1 / e) 9 = x9
    simp only [closedT, closedD, zetaVal_four]
    push_cast
    field_simp
    ring
  refine ⟨K₁ + K₂ + (W + |gc 2 7 0| * K₇ + |gc 2 8 0| * K₈ + |gc 2 9 0| * K₉) + Kq ^ 2, by positivity,
    fun e e0 e1 => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h1 : closedT r e + 1 = -(4 * r * zetaVal 2 * e) := by rw [closedT]; ring
    rw [h1, abs_neg, abs_mul, abs_of_pos e0]
    have h2 : 0 ≤ K₂ + (W + |gc 2 7 0| * K₇ + |gc 2 8 0| * K₈ + |gc 2 9 0| * K₉) + Kq ^ 2 := by positivity
    gcongr
    linarith [H₁ e e0 e1]
  · have h1 : closedD r e - 1 = -((4 * r * zetaVal 2 +
        (8 * r * zetaVal 3 + 4 * r ^ 2 * zetaVal 2 ^ 2 - 20 * r ^ 2 * zetaVal 4) * e) * e) := by
      rw [closedD]; ring
    rw [h1, abs_neg, abs_mul, abs_of_pos e0]
    have h2 : 0 ≤ K₁ + (W + |gc 2 7 0| * K₇ + |gc 2 8 0| * K₈ + |gc 2 9 0| * K₉) + Kq ^ 2 := by positivity
    gcongr
    linarith [H₂ e e0 e1]
  · have z1 : 1 ≤ 1 / e := by rw [le_div_iff₀ e0]; linarith
    obtain ⟨b, hb⟩ : ∃ b, b = 2 * r * (1 / e) - closedD r e := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = 1 / e * (r * (1 / e) - closedD r e - closedT r e) := ⟨_, rfl⟩
    have t1 : |b - Y / (1 / e) - r * (1 / e)| ≤ R := by
      have : b - Y / (1 / e) - r * (1 / e) = closedT r e := by rw [hb, hY]; field_simp; ring
      rw [this]; linarith [HT e e0 e1]
    have t2 : |2 * r * (1 / e) - b| ≤ R := by
      have : 2 * r * (1 / e) - b = closedD r e := by rw [hb]; ring
      rw [this]; linarith [HD e e0 e1]
    have a7 := H₇ b Y (1 / e) z1 t1 t2
    have a8 := H₈ b Y (1 / e) z1 t1 t2
    have a9 := H₉ b Y (1 / e) z1 t1 t2
    have a0 := HW e e0 e1
    rw [← hb, ← hY] at a0
    rw [one_div_one_div] at a7 a8 a9
    generalize mom b Y r (1 / e) 7 = x7 at *
    generalize mom b Y r (1 / e) 8 = x8 at *
    generalize mom b Y r (1 / e) 9 = x9 at *
    have b7 := abs_mul_le_of (le_refl |gc 2 7 0|) a7
    have b8 := abs_mul_le_of (le_refl |gc 2 8 0|) a8
    have b9 := abs_mul_le_of (le_refl |gc 2 9 0|) a9
    have b0 : |(1 / e) ^ 2 * (gc 2 7 0 * x7 + gc 2 8 0 * x8 + gc 2 9 0 * x9)| ≤
        (|gc 2 7 0| * K₇ + |gc 2 8 0| * K₈ + |gc 2 9 0| * K₉) * e ^ 3 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / e) ^ 2)]
      calc _ ≤ (1 / e) ^ 2 * (|gc 2 7 0| * (K₇ * e ^ 5) + |gc 2 8 0| * (K₈ * e ^ 5) + |gc 2 9 0| * (K₉ * e ^ 5)) := by
            gcongr
            refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b7 b8)) b9)
        _ = _ := by field_simp
    have h3 : 0 ≤ (K₁ + K₂ + Kq ^ 2) * e ^ 3 := by positivity
    rw [show 2 + 1 = 3 from rfl]
    rw [abs_le] at a0 b0 ⊢
    constructor <;> linarith [a0.1, a0.2, b0.1, b0.2]
  · have h1 : MvPolynomial.eval ![closedT r e, closedD r e, e] (MvPolynomial.pderiv 0 s) =
        8 * r * zetaVal 2 + e * MvPolynomial.eval ![closedT r e, closedD r e, e] (MvPolynomial.pderiv 0 q) := by
      rw [hq]
      simp [MvPolynomial.pderiv_X, pderiv_two_eq, show MvPolynomial.pderiv (0 : Fin 3) (3 : MvPolynomial (Fin 3) ℝ) = 0 by
        simpa using (MvPolynomial.pderiv (R := ℝ) (0 : Fin 3)).map_natCast 3]
      ring
    have h2 := Hq (closedT r e) (closedD r e) e (by linarith [HT e e0 e1]) (by linarith [HD e e0 e1])
      (by rwa [abs_of_pos e0])
    rw [h1]
    generalize MvPolynomial.eval ![closedT r e, closedD r e, e] (MvPolynomial.pderiv 0 q) = x at *
    have h3 : 2 * (closedT r e + 1) + e * (8 * r * zetaVal 2 + e * x) = e ^ 2 * x := by rw [closedT]; ring
    rw [h3, mul_pow, ← sq_abs x, show 2 + 1 = 3 from rfl]
    have h4 : (e ^ 2) ^ 2 ≤ e ^ 3 := by nlinarith [pow_pos e0 3]
    have h5 : |x| ^ 2 ≤ Kq ^ 2 := by gcongr
    have h6 : 0 ≤ (K₁ + K₂ + (W + |gc 2 7 0| * K₇ + |gc 2 8 0| * K₈ + |gc 2 9 0| * K₉)) * e ^ 3 := by positivity
    calc _ ≤ e ^ 3 * Kq ^ 2 := by gcongr
      _ ≤ _ := by linarith

theorem open_crit_two (r : ℕ) (s : MvPolynomial (Fin 3) ℝ) (hs : OpenPoly r 2 s) :
    OpenCrit 2 s (openD r) := by
  obtain ⟨KD, KD0, HD⟩ := bounded_on_unit (openD r) (by unfold openD; fun_prop)
  set R := 1 + KD with hR
  have R1 : 1 ≤ R := by linarith
  obtain ⟨K₂, h₂, H₂⟩ := bounded_on_unit (fun e => openD₁ r + openD₂ r * e) (by fun_prop)
  obtain ⟨K₇, h₇, H₇⟩ := mom_open_small r R R1 7 4 (by norm_num)
  obtain ⟨W, W0, HW⟩ : ∃ W : ℝ, 0 < W ∧ ∀ e : ℝ, 0 < e → e ≤ 1 →
      |-openD r e + e * MvPolynomial.eval ![0, openD r e, e] s -
        1 / e * (gc 1 7 0 * mom (r * (1 / e) + openD r e) 0 r (1 / e) 7)| ≤ W * e ^ 3 := by
    obtain ⟨W, W0, HW⟩ := bounded_on_unit (fun e => (fun g g3 g4 g5 g6 r a c h : ℝ =>
      e^8*g^6*g6 + 15*e^7*g^5*g6 + e^6*(g^5*g5 + 85*g^4*g6) + e^5*(10*g^4*g5 + 15*g^4*g6*r + 225*g^3*g6) +
      e^4*(g^4*g4 + 35*g^3*g5 + 130*g^3*g6*r + 274*g^2*g6) +
      e^3*(6*g^3*g4 + 10*g^3*g5*r + 50*g^2*g5 + 375*g^2*g6*r + 120*g*g6) +
      e^2*(g^3*g3 + 11*g^2*g4 + 50*g^2*g5*r + 45*g^2*g6*r^2 + 24*g*g5 + 404*g*g6*r) +
      e*(3*g^2*g3 + 6*g^2*g4*r + 6*g*g4 + 70*g*g5*r + 165*g*g6*r^2 + 120*g6*r) +
      2*g*g3 + 14*g*g4*r + 15*g*g5*r^2 + 24*g5*r + 130*g6*r^2 -
      3*a*r^2*(-a^2*r + a*c*r^2 - 2*c - 3*h*r^2)/2) (openD₁ r + openD₂ r * e) (gc 1 3 0) (gc 1 4 0)
        (gc 1 5 0) (gc 1 6 0) r (zetaVal 2) (zetaVal 3) (zetaVal 5)) (by fun_prop)
    refine ⟨W, W0, fun e e0 e1 => ?_⟩
    have z0 : 0 < 1 / e := by positivity
    have h1 := hs (r * (1 / e) + openD r e) 0 (1 / e) z0
    have e3 : r * (1 / e) + openD r e - r * (1 / e) = openD r e := by ring
    rw [zero_div, e3, one_div_one_div, zero_sub] at h1
    rw [← h1]
    obtain ⟨m0, m1, m2, m3, m4, m5, m6⟩ := mom_cumul (r * (1 / e) + openD r e) 0 r z0
    have k : ∀ m, cumul (r * (1 / e) + openD r e) 0 (1 / e) m =
        m.factorial * (r - m * ((openD₁ r + openD₂ r * e) * e) * e +
          (m + 1) * ((openD₁ r + openD₂ r * e) * e ^ 2)) * e ^ m := by
      intro m
      rw [cumul_open (r := r) z0 m, one_div_one_div]
      congr 3
      · rw [openD]; ring
      · rw [openD]; field_simp; ring
    obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := gc_one_values
    have h2 := mul_le_mul_of_nonneg_right (HW e e0 e1) (pow_pos e0 3).le
    refine le_trans (le_of_eq ?_) h2
    rw [← abs_of_pos (pow_pos e0 3), ← abs_mul, abs_of_pos (pow_pos e0 3)]
    congr 1
    simp only [show 2 * (2 + 2) = 8 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3,
      m4, m5, m6, g0, g1, g2, k, Nat.factorial]
    generalize mom (r * (1 / e) + openD r e) 0 r (1 / e) 7 = x7
    -- the terms below `e⁴`, by the choice of the two coefficients
    have low : e ^ 3 * (3 * (openD₁ r + openD₂ r * e) * gc 1 3 0 * r + 6 * gc 1 4 0 * r + 20 * gc 1 5 0 * r ^ 2 +
        15 * gc 1 6 0 * r ^ 3) + e ^ 2 * (-(openD₁ r + openD₂ r * e) + 2 * gc 1 3 0 * r + 3 * gc 1 4 0 * r ^ 2) =
        e ^ 4 * (-3 * zetaVal 2 * r ^ 2 * (-zetaVal 2 ^ 2 * r + zetaVal 2 * zetaVal 3 * r ^ 2 - 2 * zetaVal 3 -
          3 * zetaVal 5 * r ^ 2) / 2) := by
      rw [g3, g4, g5, g6, openD₁, openD₂, zetaVal_four]; ring
    generalize openD₁ r + openD₂ r * e = g at *
    generalize gc 1 3 0 = y3 at *
    generalize gc 1 4 0 = y4 at *
    generalize gc 1 5 0 = y5 at *
    generalize gc 1 6 0 = y6 at *
    push_cast
    field_simp
    linear_combination 2 * low
  refine ⟨K₂ + (W + |gc 1 7 0| * K₇), by positivity, fun e e0 e1 => ⟨?_, ?_⟩⟩
  · have h1 : openD r e = (openD₁ r + openD₂ r * e) * e := by rw [openD]; ring
    rw [h1, abs_mul, abs_of_pos e0]
    have h2 : 0 ≤ W + |gc 1 7 0| * K₇ := by positivity
    gcongr
    linarith [H₂ e e0 e1]
  · have z1 : 1 ≤ 1 / e := by rw [le_div_iff₀ e0]; linarith
    have a7 := H₇ (r * (1 / e) + openD r e) 0 (1 / e) z1 (by simp; linarith) (by
      rw [add_sub_cancel_left]; linarith [HD e e0 e1])
    have a0 := HW e e0 e1
    rw [one_div_one_div] at a7
    generalize mom (r * (1 / e) + openD r e) 0 r (1 / e) 7 = x7 at *
    have b0 : |1 / e * (gc 1 7 0 * x7)| ≤ |gc 1 7 0| * K₇ * e ^ 3 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / e)]
      calc _ ≤ 1 / e * (|gc 1 7 0| * (K₇ * e ^ 4)) := by gcongr; exact abs_mul_le_of le_rfl a7
        _ = _ := by field_simp
    have h3 : 0 ≤ K₂ * e ^ 3 := by positivity
    rw [show 2 + 1 = 3 from rfl]
    rw [abs_le] at a0 b0 ⊢
    constructor <;> linarith [a0.1, a0.2, b0.1, b0.2]

end ClosedStringFourPointPositivity23
