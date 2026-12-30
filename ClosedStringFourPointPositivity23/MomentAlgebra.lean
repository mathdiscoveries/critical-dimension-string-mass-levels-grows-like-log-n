/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.Setup
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Tactic.LinearCombination

/-!
# The moments as polynomials

The moments of `z ↦ z^{-b} e^{-Y/z}`, `z > 0`, satisfy a recursion in `z`, and those of order at
most 6 are written in terms of the cumulants. For polynomials in three variables a weight argument
shows which powers of the last variable divide them.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics

/-! ## 1. The recursion in `z`, and the cumulants -/

theorem mom_hasDerivAt (b Y α : ℝ) (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun z => mom b Y α z n)
      ((b / z - Y / z ^ 2 - α) * mom b Y α z n - mom b Y α z (n + 1)) z := by
  have h1 : HasDerivAt (fun z : ℝ => 1 / z) (-(1 / z ^ 2)) z := by
    simpa [one_div] using hasDerivAt_inv hz
  have h2 := ((momPoly b Y α n).hasDerivAt (1 / z)).comp z h1
  refine h2.congr_deriv ?_
  simp only [mom, momPoly, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C]
  ring

/-- The cumulant `κ_i = (i-1)! b / z^i - i! Y / z^{i+1}` for `i = m + 1`. -/
def cumul (b Y z : ℝ) (m : ℕ) : ℝ :=
  (m.factorial : ℝ) * b / z ^ (m + 1) - ((m + 1).factorial : ℝ) * Y / z ^ (m + 2)

theorem cumul_hasDerivAt (b Y : ℝ) (m : ℕ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun z => cumul b Y z m) (-cumul b Y z (m + 1)) z := by
  have h : ∀ (c : ℝ) (p : ℕ), HasDerivAt (fun z : ℝ => c / z ^ p) (-(p * c / z ^ (p + 1))) z := by
    intro c p
    have := ((hasDerivAt_pow p z).inv (pow_ne_zero p hz)).const_mul c
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · simp [div_eq_mul_inv]
    · rcases p with _ | p
      · simp
      · field_simp
        simp only [Nat.add_sub_cancel]
        ring
  refine ((h ((m.factorial : ℝ) * b) (m + 1)).sub (h (((m + 1).factorial : ℝ) * Y) (m + 2))).congr_deriv ?_
  simp only [cumul, Nat.factorial_succ]
  push_cast
  ring

/-- The first moments in terms of the cumulants, with `c = κ_1 - α` (the formulas for `M_n` in the
written proof, Section 4.4). -/
theorem mom_cumul (b Y α : ℝ) {z : ℝ} (hz : 0 < z) :
    mom b Y α z 0 = 1 ∧
    mom b Y α z 1 = (cumul b Y z 0 - α) ∧
    mom b Y α z 2 = cumul b Y z 1 + (cumul b Y z 0 - α) ^ 2 ∧
    mom b Y α z 3 = cumul b Y z 2 + 3 * (cumul b Y z 0 - α) * cumul b Y z 1 +
      (cumul b Y z 0 - α) ^ 3 ∧
    mom b Y α z 4 = cumul b Y z 3 + 4 * cumul b Y z 2 * (cumul b Y z 0 - α) +
      3 * cumul b Y z 1 ^ 2 + 6 * cumul b Y z 1 * (cumul b Y z 0 - α) ^ 2 +
      (cumul b Y z 0 - α) ^ 4 ∧
    mom b Y α z 5 = cumul b Y z 4 + 5 * cumul b Y z 3 * (cumul b Y z 0 - α) +
      10 * cumul b Y z 2 * cumul b Y z 1 + 10 * cumul b Y z 2 * (cumul b Y z 0 - α) ^ 2 +
      15 * cumul b Y z 1 ^ 2 * (cumul b Y z 0 - α) + 10 * cumul b Y z 1 * (cumul b Y z 0 - α) ^ 3 +
      (cumul b Y z 0 - α) ^ 5 ∧
    mom b Y α z 6 = cumul b Y z 5 + 6 * cumul b Y z 4 * (cumul b Y z 0 - α) +
      15 * cumul b Y z 3 * cumul b Y z 1 + 10 * cumul b Y z 2 ^ 2 +
      15 * cumul b Y z 3 * (cumul b Y z 0 - α) ^ 2 +
      60 * cumul b Y z 2 * cumul b Y z 1 * (cumul b Y z 0 - α) + 15 * cumul b Y z 1 ^ 3 +
      20 * cumul b Y z 2 * (cumul b Y z 0 - α) ^ 3 +
      45 * cumul b Y z 1 ^ 2 * (cumul b Y z 0 - α) ^ 2 +
      15 * cumul b Y z 1 * (cumul b Y z 0 - α) ^ 4 + (cumul b Y z 0 - α) ^ 6 := by
  have step : ∀ (n : ℕ) (f f' : ℝ → ℝ), (∀ z, 0 < z → mom b Y α z n = f z) →
      (∀ z, 0 < z → HasDerivAt f (f' z) z) →
      ∀ z, 0 < z → mom b Y α z (n + 1) = (cumul b Y z 0 - α) * f z - f' z := by
    intro n f f' h1 h2 z hz
    have h3 := mom_hasDerivAt b Y α n hz.ne'
    have h4 : HasDerivAt (fun z => mom b Y α z n) (f' z) z :=
      (h2 z hz).congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds hz] with y hy using h1 y hy)
    have h5 := h3.unique h4
    rw [h1 z hz] at h5
    have h6 : cumul b Y z 0 = b / z - Y / z ^ 2 := by simp [cumul]
    rw [h6]
    linarith
  have c : ∀ m z, 0 < z → HasDerivAt (fun z => cumul b Y z m) (-cumul b Y z (m + 1)) z :=
    fun m z hz => cumul_hasDerivAt b Y m hz.ne'
  have c0 : ∀ z, 0 < z → HasDerivAt (fun z => cumul b Y z 0 - α) (-cumul b Y z 1) z :=
    fun z hz => (c 0 z hz).sub_const α
  have e0 : ∀ z, 0 < z → mom b Y α z 0 = 1 := fun z _ => by simp [mom, momPoly]
  have e1 : ∀ z, 0 < z → mom b Y α z 1 = (cumul b Y z 0 - α) := fun z hz => by
    rw [step 0 _ _ e0 (fun z _ => hasDerivAt_const z 1) z hz]; ring
  have e2 : ∀ z, 0 < z → mom b Y α z 2 = cumul b Y z 1 + (cumul b Y z 0 - α) ^ 2 := fun z hz => by
    rw [step 1 _ _ e1 c0 z hz]; ring
  have e3 := step 2 _ _ e2 (fun z hz => (c 1 z hz).add ((c0 z hz).fun_pow 2))
  have e3' : ∀ z, 0 < z → mom b Y α z 3 = cumul b Y z 2 + 3 * (cumul b Y z 0 - α) * cumul b Y z 1 +
      (cumul b Y z 0 - α) ^ 3 := fun z hz => by rw [e3 z hz]; push_cast; ring
  have e4 := step 3 _ _ e3' (fun z hz => ((c 2 z hz).add (((c0 z hz).const_mul 3).mul (c 1 z hz))).add
    ((c0 z hz).fun_pow 3))
  have e4' : ∀ z, 0 < z → mom b Y α z 4 = cumul b Y z 3 + 4 * cumul b Y z 2 * (cumul b Y z 0 - α) +
      3 * cumul b Y z 1 ^ 2 + 6 * cumul b Y z 1 * (cumul b Y z 0 - α) ^ 2 +
      (cumul b Y z 0 - α) ^ 4 := fun z hz => by rw [e4 z hz]; push_cast; ring
  have e5 := step 4 _ _ e4' (fun z hz => ((((c 3 z hz).add (((c 2 z hz).const_mul 4).mul (c0 z hz))).add
    (((c 1 z hz).fun_pow 2).const_mul 3)).add (((c 1 z hz).const_mul 6).mul ((c0 z hz).fun_pow 2))).add
    ((c0 z hz).fun_pow 4))
  have e5' : ∀ z, 0 < z → mom b Y α z 5 = cumul b Y z 4 + 5 * cumul b Y z 3 * (cumul b Y z 0 - α) +
      10 * cumul b Y z 2 * cumul b Y z 1 + 10 * cumul b Y z 2 * (cumul b Y z 0 - α) ^ 2 +
      15 * cumul b Y z 1 ^ 2 * (cumul b Y z 0 - α) + 10 * cumul b Y z 1 * (cumul b Y z 0 - α) ^ 3 +
      (cumul b Y z 0 - α) ^ 5 := fun z hz => by rw [e5 z hz]; push_cast; ring
  have e6 := step 5 _ _ e5' (fun z hz => ((((((c 4 z hz).add (((c 3 z hz).const_mul 5).mul (c0 z hz))).add
    (((c 2 z hz).const_mul 10).mul (c 1 z hz))).add
    (((c 2 z hz).const_mul 10).mul ((c0 z hz).fun_pow 2))).add
    ((((c 1 z hz).fun_pow 2).const_mul 15).mul (c0 z hz))).add
    (((c 1 z hz).const_mul 10).mul ((c0 z hz).fun_pow 3))).add ((c0 z hz).fun_pow 5))
  refine ⟨e0 z hz, e1 z hz, e2 z hz, e3' z hz, e4' z hz, e5' z hz, ?_⟩
  rw [e6 z hz]; push_cast; ring

/-! ## 2. Weights -/

open MvPolynomial in
/-- All monomials `X₀^i X₁^j X₂^m` of the polynomial satisfy `w + a₀ i + a₁ j ≤ a₂ m`. -/
def HasWeight {A : Type*} [CommRing A] (a₀ a₁ a₂ : ℤ) (w : ℤ) (p : MvPolynomial (Fin 3) A) : Prop :=
  ∀ s ∈ p.support, w + a₀ * s 0 + a₁ * s 1 ≤ a₂ * s 2

namespace HasWeight

variable {A : Type*} [CommRing A] {a₀ a₁ a₂ w w' : ℤ} {p q : MvPolynomial (Fin 3) A}

theorem mono (h : HasWeight a₀ a₁ a₂ w p) (hw : w' ≤ w) : HasWeight a₀ a₁ a₂ w' p :=
  fun s hs => by linarith [h s hs]

theorem add (hp : HasWeight a₀ a₁ a₂ w p) (hq : HasWeight a₀ a₁ a₂ w q) :
    HasWeight a₀ a₁ a₂ w (p + q) := fun s hs => by
  classical
  rcases Finset.mem_union.1 (MvPolynomial.support_add hs) with h | h
  · exact hp s h
  · exact hq s h

theorem mul (hp : HasWeight a₀ a₁ a₂ w p) (hq : HasWeight a₀ a₁ a₂ w' q) :
    HasWeight a₀ a₁ a₂ (w + w') (p * q) := fun s hs => by
  classical
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hs)
  have h1 := hp x hx
  have h2 := hq y hy
  simp only [Finsupp.add_apply]
  push_cast
  linarith

theorem C (c : A) : HasWeight a₀ a₁ a₂ 0 (MvPolynomial.C c) := fun s hs => by
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hs
  have : s = 0 := by by_contra h; exact hs (ite_eq_right (fun h' => h h'.symm))
  simp [this]

theorem X_zero : HasWeight a₀ a₁ a₂ (-a₀) (MvPolynomial.X 0 : MvPolynomial (Fin 3) A) := fun s hs => by
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hs
  have : Finsupp.single 0 1 = s := by by_contra h; exact hs (ite_eq_right h)
  simp [← this]

theorem X_one : HasWeight a₀ a₁ a₂ (-a₁) (MvPolynomial.X 1 : MvPolynomial (Fin 3) A) := fun s hs => by
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hs
  have : Finsupp.single 1 1 = s := by by_contra h; exact hs (ite_eq_right h)
  simp [← this]

theorem X_two : HasWeight a₀ a₁ a₂ a₂ (MvPolynomial.X 2 : MvPolynomial (Fin 3) A) := fun s hs => by
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hs
  have : Finsupp.single 2 1 = s := by by_contra h; exact hs (ite_eq_right h)
  simp [← this]

theorem pderiv_aux (i : Fin 3) (s : Fin 3 →₀ ℕ)
    (hs : s ∈ (MvPolynomial.pderiv i p).support) : s + Finsupp.single i 1 ∈ p.support := by
  classical
  by_contra h
  rw [MvPolynomial.mem_support_iff] at hs
  apply hs
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.notMem_support_iff.1 h, zero_mul]

theorem pderiv_zero (hp : HasWeight a₀ a₁ a₂ w p) :
    HasWeight a₀ a₁ a₂ (w + a₀) (MvPolynomial.pderiv 0 p) := fun s hs => by
  have := hp _ (pderiv_aux 0 s hs)
  simp at this
  linarith

theorem pderiv_one (hp : HasWeight a₀ a₁ a₂ w p) :
    HasWeight a₀ a₁ a₂ (w + a₁) (MvPolynomial.pderiv 1 p) := fun s hs => by
  have := hp _ (pderiv_aux 1 s hs)
  simp at this
  linarith

theorem pderiv_two (hp : HasWeight a₀ a₁ a₂ w p) :
    HasWeight a₀ a₁ a₂ (w - a₂) (MvPolynomial.pderiv 2 p) := fun s hs => by
  have := hp _ (pderiv_aux 2 s hs)
  simp at this
  linarith

theorem X_pow_dvd (hp : HasWeight a₀ a₁ a₂ w p) (h0 : 0 ≤ a₀) (h1 : 0 ≤ a₁) (h2 : 0 < a₂) (m : ℕ)
    (hm : a₂ * (m - 1) < w) : (MvPolynomial.X 2) ^ m ∣ p := by
  classical
  rw [p.as_sum]
  refine Finset.dvd_sum fun s hs => ?_
  have h := hp s hs
  have h3 : (m : ℤ) ≤ s 2 := by
    by_contra h4
    have h5 : (s 2 : ℤ) ≤ m - 1 := by omega
    have h6 : (0 : ℤ) ≤ a₀ * s 0 := by positivity
    have h7 : (0 : ℤ) ≤ a₁ * s 1 := by positivity
    nlinarith
  rw [MvPolynomial.X_pow_eq_monomial]
  refine ⟨MvPolynomial.monomial (s - Finsupp.single 2 m) (p.coeff s), ?_⟩
  rw [MvPolynomial.monomial_mul_monomial, one_mul, add_tsub_cancel_of_le]
  rw [Finsupp.single_le_iff]
  exact_mod_cast h3

end HasWeight

end ClosedStringFourPointPositivity23
