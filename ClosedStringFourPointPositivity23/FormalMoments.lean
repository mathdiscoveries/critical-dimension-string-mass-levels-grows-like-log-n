/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.MomentAlgebra
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The moments as polynomials in the variables of the two problems

The moments about `r` are polynomials in three variables: `t`, `Δ`, `e` for closed strings and `X`,
`Δ`, `e` for open strings, with `e = 1/z`. Take the sum of the first `n` coefficients of a sequence
times the moments. For closed strings, if the sequence begins with 0, 0, 1, 0 and `n ≥ 5`, it is
`e² S` with `S = (t + 1)² + Δ - 1 + e s(t, Δ, e)` for a polynomial `s`. For open strings, if the
sequence begins with 0, -1, 0 and `n ≥ 3`, it is `e S` with `S = X - Δ + e s(X, Δ, e)`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open MvPolynomial Filter Topology

/-! ## 1. The moments in the variables of the two problems -/

section Moments

variable {A : Type*} [CommRing A]

/-- The moments about `r` for closed strings, as polynomials in `t = X₀`, `Δ = X₁`, `e = X₂`. -/
def closedMom (r : A) : ℕ → MvPolynomial (Fin 3) A
  | 0 => 1
  | n + 1 => X 0 * X 2 * closedMom r n - C (2 * r) * pderiv 1 (closedMom r n) +
      (X 1 + X 0) * X 2 * pderiv 0 (closedMom r n) + X 2 ^ 2 * pderiv 2 (closedMom r n)

/-- The moments about `r` for open strings, as polynomials in `X = X₀`, `Δ = X₁`, `e = X₂`. -/
def openMom (r : A) : ℕ → MvPolynomial (Fin 3) A
  | 0 => 1
  | n + 1 => (X 1 - X 0) * X 2 * openMom r n + C r * pderiv 1 (openMom r n) +
      X 0 * X 2 * pderiv 0 (openMom r n) + X 2 ^ 2 * pderiv 2 (openMom r n)

theorem closedMom_weight (r : A) (n : ℕ) : HasWeight 1 2 3 (2 * n) (closedMom r n) := by
  induction n with
  | zero => simpa [closedMom] using HasWeight.C (a₀ := 1) (a₁ := 2) (a₂ := 3) (1 : A)
  | succ n ih =>
    have x0 := HasWeight.X_zero (A := A) (a₀ := 1) (a₁ := 2) (a₂ := 3)
    have x1 := HasWeight.X_one (A := A) (a₀ := 1) (a₁ := 2) (a₂ := 3)
    have x2 := HasWeight.X_two (A := A) (a₀ := 1) (a₁ := 2) (a₂ := 3)
    rw [closedMom, sub_eq_add_neg, ← neg_mul, ← map_neg C]
    push_cast
    refine ((HasWeight.add ?_ ?_).add ?_).add ?_
    · exact ((x0.mul x2).mul ih).mono (by linarith)
    · exact ((HasWeight.C _).mul ih.pderiv_one).mono (by linarith)
    · exact (((x1.add (x0.mono (by norm_num))).mul x2).mul ih.pderiv_zero).mono
        (w := (-2 + 3) + (2 * n + 1)) (by linarith)
    · rw [pow_two]
      exact ((x2.mul x2).mul ih.pderiv_two).mono (by linarith)

theorem openMom_weight (r : A) (n : ℕ) : HasWeight 0 1 2 n (openMom r n) := by
  induction n with
  | zero => simpa [openMom] using HasWeight.C (a₀ := 0) (a₁ := 1) (a₂ := 2) (1 : A)
  | succ n ih =>
    have x0 := HasWeight.X_zero (A := A) (a₀ := 0) (a₁ := 1) (a₂ := 2)
    have x1 := HasWeight.X_one (A := A) (a₀ := 0) (a₁ := 1) (a₂ := 2)
    have x2 := HasWeight.X_two (A := A) (a₀ := 0) (a₁ := 1) (a₂ := 2)
    have x0' : HasWeight 0 1 2 (-1) (-X 0 : MvPolynomial (Fin 3) A) := by
      have := (HasWeight.C (-1 : A)).mul x0
      rw [map_neg, C_1, neg_one_mul] at this
      exact this.mono (by norm_num)
    rw [openMom, sub_eq_add_neg]
    push_cast
    refine ((HasWeight.add ?_ ?_).add ?_).add ?_
    · exact (((x1.add x0').mul x2).mul ih).mono (by linarith)
    · exact ((HasWeight.C _).mul ih.pderiv_one).mono (by linarith)
    · exact ((x0.mul x2).mul ih.pderiv_zero).mono (by linarith)
    · rw [pow_two]
      exact ((x2.mul x2).mul ih.pderiv_two).mono (by linarith)

theorem X_pow_dvd_closedMom (r : A) (n m : ℕ) (h : 3 * m < 2 * n + 3) :
    X 2 ^ m ∣ closedMom r n :=
  (closedMom_weight r n).X_pow_dvd (by norm_num) (by norm_num) (by norm_num) m (by omega)

theorem X_pow_dvd_openMom (r : A) (n m : ℕ) (h : 2 * m < n + 2) : X 2 ^ m ∣ openMom r n :=
  (openMom_weight r n).X_pow_dvd (by norm_num) (by norm_num) (by norm_num) m (by omega)

theorem hasDerivAt_eval₂ (φ : A →+* ℝ) (p : MvPolynomial (Fin 3) A) {f g h : ℝ → ℝ} {f' g' h' z : ℝ}
    (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) (hh : HasDerivAt h h' z) :
    HasDerivAt (fun z => p.eval₂ φ ![f z, g z, h z])
      (f' * (pderiv 0 p).eval₂ φ ![f z, g z, h z] + g' * (pderiv 1 p).eval₂ φ ![f z, g z, h z] +
        h' * (pderiv 2 p).eval₂ φ ![f z, g z, h z]) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const z (φ a)
  | add p q hp hq =>
    simp only [eval₂_add, map_add]
    exact (hp.add hq).congr_deriv (by ring)
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X, Derivation.leibniz, eval₂_add, smul_eq_mul]
    fin_cases i
    · refine (hp.mul hf).congr_deriv ?_
      simp [pderiv_X]; ring
    · refine (hp.mul hg).congr_deriv ?_
      simp [pderiv_X]; ring
    · refine (hp.mul hh).congr_deriv ?_
      simp [pderiv_X]; ring

theorem mom_step {b Y α : ℝ} {n : ℕ} {f : ℝ → ℝ} {f' z : ℝ} (hz : 0 < z)
    (h1 : ∀ z, 0 < z → mom b Y α z n = f z) (h2 : HasDerivAt f f' z) :
    mom b Y α z (n + 1) = (b / z - Y / z ^ 2 - α) * f z - f' := by
  have h4 : HasDerivAt (fun z => mom b Y α z n) f' z :=
    h2.congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds hz] with y hy using h1 y hy)
  have h5 := (mom_hasDerivAt b Y α n hz.ne').unique h4
  rw [h1 z hz] at h5
  linarith

theorem mom_eq_closedMom (φ : A →+* ℝ) (r : A) (b Y : ℝ) (n : ℕ) : ∀ z, 0 < z →
    mom b Y (φ r) z n =
      (closedMom r n).eval₂ φ ![b - Y / z - φ r * z, 2 * φ r * z - b, 1 / z] := by
  induction n with
  | zero => intro z _; simp [mom, momPoly, closedMom]
  | succ n ih =>
    intro z hz
    have d0 : HasDerivAt (fun z : ℝ => Y / z) (-(Y / z ^ 2)) z := by
      have := (hasDerivAt_inv hz.ne').const_mul Y
      simpa [div_eq_mul_inv] using this
    have d1 : HasDerivAt (fun z : ℝ => 1 / z) (-(1 / z ^ 2)) z := by
      simpa [one_div] using hasDerivAt_inv hz.ne'
    have d2 : HasDerivAt (fun z : ℝ => b - Y / z - φ r * z) (Y / z ^ 2 - φ r) z :=
      ((d0.const_sub b).sub ((hasDerivAt_id z).const_mul (φ r))).congr_deriv (by ring)
    have d3 : HasDerivAt (fun z : ℝ => 2 * φ r * z - b) (2 * φ r) z :=
      (((hasDerivAt_id z).const_mul (2 * φ r)).sub_const b).congr_deriv (by ring)
    rw [mom_step hz ih (hasDerivAt_eval₂ φ (closedMom r n) d2 d3 d1), closedMom]
    simp only [← coe_eval₂Hom, map_add, map_sub, map_mul, map_pow, eval₂Hom_X', eval₂Hom_C,
      map_ofNat, Matrix.cons_val]
    field_simp
    ring

theorem mom_eq_openMom (φ : A →+* ℝ) (r : A) (b Y : ℝ) (n : ℕ) : ∀ z, 0 < z →
    mom b Y (φ r) z n = (openMom r n).eval₂ φ ![Y / z, b - φ r * z, 1 / z] := by
  induction n with
  | zero => intro z _; simp [mom, momPoly, openMom]
  | succ n ih =>
    intro z hz
    have d0 : HasDerivAt (fun z : ℝ => Y / z) (-(Y / z ^ 2)) z := by
      have := (hasDerivAt_inv hz.ne').const_mul Y
      simpa [div_eq_mul_inv] using this
    have d1 : HasDerivAt (fun z : ℝ => 1 / z) (-(1 / z ^ 2)) z := by
      simpa [one_div] using hasDerivAt_inv hz.ne'
    have d3 : HasDerivAt (fun z : ℝ => b - φ r * z) (-φ r) z :=
      (((hasDerivAt_id z).const_mul (φ r)).const_sub b).congr_deriv (by ring)
    rw [mom_step hz ih (hasDerivAt_eval₂ φ (openMom r n) d0 d3 d1), openMom]
    simp only [← coe_eval₂Hom, map_add, map_sub, map_mul, map_pow, eval₂Hom_X', eval₂Hom_C,
      Matrix.cons_val]
    field_simp
    ring

/-! ## 2. The sums -/

theorem pderiv_two_eq (i : Fin 3) : pderiv i (2 : MvPolynomial (Fin 3) A) = 0 := by
  have := (pderiv (R := A) i).map_natCast 2
  simpa using this

theorem C_two_eq : (C 2 : MvPolynomial (Fin 3) A) = 2 := map_ofNat C 2

theorem C_four_eq : (C 4 : MvPolynomial (Fin 3) A) = 4 := map_ofNat C 4

theorem closedMom_two (r : A) : closedMom r 2 = X 2 ^ 2 * (X 0 ^ 2 + 2 * X 0 + X 1) := by
  simp [closedMom, pderiv_X]
  ring

theorem closedMom_four (r : A) : ∃ q, closedMom r 4 =
    X 2 ^ 3 * (C (-4 * r) * (3 + 2 * X 0) + X 2 * q) := by
  have h3 : closedMom r 3 = X 2 ^ 2 * C (-2 * r) + X 2 ^ 3 *
      (X 0 * (X 0 ^ 2 + 2 * X 0 + X 1) + (X 1 + X 0) * (2 * X 0 + 2) +
        2 * (X 0 ^ 2 + 2 * X 0 + X 1)) := by
    rw [closedMom, closedMom_two]
    simp [pderiv_X, pderiv_two_eq, C_two_eq]
    ring
  refine ⟨X 0 * (X 0 * (X 0 ^ 2 + 2 * X 0 + X 1) + (X 1 + X 0) * (2 * X 0 + 2) +
        2 * (X 0 ^ 2 + 2 * X 0 + X 1)) + (X 1 + X 0) * (pderiv 0 (X 0 * (X 0 ^ 2 + 2 * X 0 + X 1) +
        (X 1 + X 0) * (2 * X 0 + 2) + 2 * (X 0 ^ 2 + 2 * X 0 + X 1))) +
        3 * (X 0 * (X 0 ^ 2 + 2 * X 0 + X 1) + (X 1 + X 0) * (2 * X 0 + 2) +
        2 * (X 0 ^ 2 + 2 * X 0 + X 1)), ?_⟩
  rw [closedMom, h3]
  simp [pderiv_X, pderiv_two_eq, C_two_eq, C_four_eq]
  ring

theorem closedSum_eq (r : A) (g : ℕ → A) (h0 : g 0 = 0) (h1 : g 1 = 0) (h2 : g 2 = 1)
    (h3 : g 3 = 0) (Q : ℕ) : ∃ q, ∑ n ∈ Finset.range (Q + 5), C (g n) * closedMom r n =
      X 2 ^ 2 * ((X 0 + 1) ^ 2 + X 1 - 1 +
        X 2 * (C (-4 * r * g 4) * (3 + 2 * X 0) + X 2 * q)) := by
  obtain ⟨q4, hq4⟩ := closedMom_four r
  induction Q with
  | zero =>
    refine ⟨C (g 4) * q4, ?_⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, hq4, closedMom_two,
      C_0, C_1, C_mul]
    ring
  | succ Q ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨p, hp⟩ := X_pow_dvd_closedMom r (Q + 5) 4 (by omega)
    refine ⟨q + C (g (Q + 5)) * p, ?_⟩
    rw [show Q + 1 + 5 = Q + 5 + 1 by ring, Finset.sum_range_succ, hq, hp]
    ring

theorem openSum_eq (r : A) (g : ℕ → A) (h0 : g 0 = 0) (h1 : g 1 = -1) (h2 : g 2 = 0) (Q : ℕ) :
    ∃ q, ∑ n ∈ Finset.range (Q + 3), C (g n) * openMom r n =
      X 2 * (X 0 - X 1 + X 2 * q) := by
  induction Q with
  | zero =>
    refine ⟨0, ?_⟩
    simp [Finset.sum_range_succ, h0, h1, h2, openMom]
    ring
  | succ Q ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨p, hp⟩ := X_pow_dvd_openMom r (Q + 3) 2 (by omega)
    refine ⟨q + C (g (Q + 3)) * p, ?_⟩
    rw [show Q + 1 + 3 = Q + 3 + 1 by ring, Finset.sum_range_succ, hq, hp]
    ring

end Moments

end ClosedStringFourPointPositivity23
