/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.Main
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.Tactic.NormNum

/-!
# Witnesses and tests

The first part gives, for each compared theorem with hypotheses, objects that satisfy them. The
second part tests each definition with a statement that holds and a statement that fails. Most tests
use level `N = 3` for `k = r = 1`, where `Q_{3,1}(x) = x² - 1/9` and the critical dimension is 10.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23.Sanity

open ClosedStringFourPointPositivity23 Polynomial

/-! ## 1. Witnesses for the hypotheses -/

theorem amplitude_residues_nonvacuous :
    ∃ (N : ℕ) (_ : 5 ≤ N) (t : ℂ) (_ : ∀ m : ℤ, t ≠ m), True := by
  refine ⟨5, le_rfl, 1 / 2, fun m hm => ?_, trivial⟩
  have h : ((1 : ℤ) : ℂ) = ((2 * m : ℤ) : ℂ) := by push_cast; rw [← hm]; norm_num
  have := Int.cast_injective h
  omega

theorem partial_wave_expansion_nonvacuous :
    ∃ (_ : ℕ) (_ : ℕ) (_ : ℕ) (D : ℝ) (_ : 3 < D), True :=
  ⟨2, 1, 4, 23, by norm_num, trivial⟩

theorem one_spin_not_monotone_nonvacuous : ∃ (D : ℝ) (_ : 3 < D), True :=
  ⟨15, by norm_num, trivial⟩

theorem excluded_levels_nonvacuous :
    ∃ (k : ℕ) (r : ℕ) (N : ℕ) (_ : k = 1 ∨ k = 2) (_ : 1 ≤ r) (_ : N = 2 * r - 1 ∨ N = 2 * r)
      (D : ℝ) (_ : 3 < D), True :=
  ⟨2, 1, 2, Or.inr rfl, le_rfl, Or.inr rfl, 4, by norm_num, trivial⟩

theorem critical_dimension_nonvacuous :
    ∃ (k : ℕ) (r : ℕ) (N : ℕ) (_ : k = 1 ∨ k = 2) (_ : 1 ≤ r) (_ : 2 * r + 1 ≤ N), True :=
  ⟨2, 1, 4, Or.inr rfl, le_rfl, by norm_num, trivial⟩

theorem asymptotic_law_nonvacuous : ∃ (r : ℕ) (_ : 1 ≤ r), True := ⟨2, by norm_num, trivial⟩

theorem leading_law_nonvacuous : ∃ (r : ℕ) (_ : 1 ≤ r), True := ⟨2, by norm_num, trivial⟩

theorem finitely_many_violations_nonvacuous :
    ∃ (k : ℕ) (r : ℕ) (_ : k = 1 ∨ k = 2) (_ : 1 ≤ r), True :=
  ⟨2, 1, Or.inr rfl, le_rfl, trivial⟩

theorem counting_violating_levels_nonvacuous : ∃ (r : ℕ) (_ : 1 ≤ r), True :=
  ⟨2, by norm_num, trivial⟩

theorem critical_spin_nonvacuous : ∃ (r : ℕ) (_ : 1 ≤ r), True := ⟨2, by norm_num, trivial⟩

theorem positive_up_to_five_nonvacuous :
    ∃ (_ : ℕ) (r : ℕ) (N : ℕ) (_ : 1 ≤ r) (_ : 2 * r + 1 ≤ N) (D : ℝ) (_ : 3 < D) (_ : D ≤ 5), True :=
  ⟨2, 1, 4, le_rfl, by norm_num, 4, by norm_num, by norm_num, trivial⟩

theorem largest_dimension_nonvacuous :
    ∃ (k : ℕ) (r : ℕ) (N : ℕ) (_ : k = 1 ∨ k = 2) (_ : 1 ≤ r) (_ : 2 * r + 1 ≤ N), True :=
  ⟨2, 1, 4, Or.inr rfl, le_rfl, by norm_num, trivial⟩

theorem largest_dimension_asymptotic_law_nonvacuous : ∃ (r : ℕ) (_ : 1 ≤ r), True :=
  ⟨2, by norm_num, trivial⟩

/-! ## 2. Tests of the polynomials -/

theorem geg_pos : geg 1 2 = C 4 * X ^ 2 - 1 := by
  refine Polynomial.funext fun x => ?_
  simp [geg]
  ring
theorem geg_neg : geg 1 1 ≠ X := by
  intro h
  have := congrArg (eval 1) h
  simp [geg] at this

theorem Q_pos : Q 3 1 = X ^ 2 - C (1 / 9) := by
  have e : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  refine Polynomial.funext fun x => ?_
  rw [Q, e, Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow]
  push_cast
  ring
theorem Q_neg : Q 3 1 ≠ X ^ 2 := by
  rw [Q_pos]
  intro h
  have := congrArg (eval 0) h
  norm_num at this

theorem allowed_pos : Allowed 1 1 3 2 := by unfold Allowed; decide
theorem allowed_neg : ¬ Allowed 1 1 3 1 := by unfold Allowed; decide

/-! ## 3. Tests of the partial waves and the critical dimension -/

theorem waveCoeff_level_three {D : ℝ} (hD : 3 < D) :
    waveCoeff 1 1 3 D 0 = (10 - D) / (9 * (D - 1)) ∧
      waveCoeff 1 1 3 D 2 = 2 / ((D - 3) * (D - 1)) := by
  have a1 : D - 3 ≠ 0 := by linarith
  have a2 : D - 1 ≠ 0 := by linarith
  have h := waveCoeff_of_expansion 1 1 3 hD (fun l => match l with
      | 0 => (10 - D) / (9 * (D - 1))
      | 2 => 2 / ((D - 3) * (D - 1))
      | _ => 0) (by
    refine Polynomial.funext fun x => ?_
    rw [Q_pos]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, geg, eval_add, eval_mul, eval_sub,
      eval_C, eval_X, eval_one, eval_pow, pow_one, eval_zero, C_0, zero_mul]
    push_cast
    field_simp
    ring)
  exact ⟨h 0 (by norm_num), h 2 (by norm_num)⟩

theorem levelPos_level_three {D : ℝ} (hD : 3 < D) : LevelPos 1 1 3 D ↔ D ≤ 10 := by
  obtain ⟨h0, h2⟩ := waveCoeff_level_three hD
  have b1 : 0 < D - 1 := by linarith
  have b3 : 0 < D - 3 := by linarith
  rw [(partial_wave_expansion 1 1 3 D hD).2.2.2]
  constructor
  · intro h
    have := h 0 (by unfold Allowed; decide)
    rw [h0, le_div_iff₀ (by positivity)] at this
    linarith
  · rintro h l ⟨hl, hp⟩
    have hl' : l = 0 ∨ l = 2 := by omega
    rcases hl' with rfl | rfl
    · rw [h0]; exact div_nonneg (by linarith) (by positivity)
    · rw [h2]; positivity

theorem levelPos_pos : LevelPos 1 1 3 10 := (levelPos_level_three (by norm_num)).2 le_rfl
theorem levelPos_neg : ¬ LevelPos 1 1 3 11 := by
  rw [levelPos_level_three (by norm_num)]; norm_num

theorem waveCoeff_pos : waveCoeff 1 1 3 10 0 = 0 := by
  rw [(waveCoeff_level_three (by norm_num)).1]; norm_num
theorem waveCoeff_neg : waveCoeff 1 1 3 11 0 ≠ 0 := by
  rw [(waveCoeff_level_three (by norm_num)).1]; norm_num

theorem Dcrit_pos : Dcrit 1 1 3 = 10 := by
  have h : {D : ℝ | 3 < D ∧ ¬ LevelPos 1 1 3 D} = Set.Ioi 10 := by
    ext D
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    constructor
    · rintro ⟨h1, h2⟩
      rw [levelPos_level_three h1] at h2
      exact not_le.1 h2
    · intro h
      have h1 : 3 < D := by linarith
      exact ⟨h1, by rw [levelPos_level_three h1]; exact not_le.2 h⟩
  rw [Dcrit, h, csInf_Ioi]
theorem Dcrit_neg : Dcrit 1 1 3 ≠ 11 := by rw [Dcrit_pos]; norm_num

theorem Dsup_pos : Dsup 1 1 3 = 10 := by
  rw [(largest_dimension 1 1 3 (Or.inl rfl) le_rfl (by norm_num)).2.1, Dcrit_pos]
theorem Dsup_neg : Dsup 1 1 3 ≠ 11 := by rw [Dsup_pos]; norm_num

theorem violatingLevels_pos : 3 ∈ violatingLevels 1 1 11 := ⟨by norm_num, levelPos_neg⟩
theorem violatingLevels_neg : ¬ 3 ∈ violatingLevels 1 1 10 := fun h => h.2 levelPos_pos

/-! ## 4. Tests of the constants and the amplitudes -/

theorem Lam_pos : Lam 1 = Real.eulerMascheroniConstant := by simp [Lam]
theorem Lam_neg : Lam 1 ≠ 0 := by
  rw [Lam_pos]
  have := Real.one_half_lt_eulerMascheroniConstant
  linarith

theorem zetaVal_pos : zetaVal 2 = Real.pi ^ 2 / 6 := by
  have h : riemannZeta ((2 : ℕ) : ℂ) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    push_cast; exact riemannZeta_two
  rw [zetaVal, h, Complex.ofReal_re]
theorem zetaVal_neg : zetaVal 2 ≠ 0 := by
  rw [zetaVal_pos]
  have := Real.pi_pos
  positivity

theorem openSuperstring_pos : openSuperstring (-1) (-1) = 1 / 2 := by
  have h : Complex.Gamma 3 = 2 := by
    rw [show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
    norm_num
  rw [openSuperstring, neg_neg, Complex.Gamma_one, show (1 : ℂ) - -1 - -1 = 3 by norm_num, h, one_mul]
theorem openSuperstring_neg : openSuperstring (-1) (-1) ≠ 0 := by
  rw [openSuperstring_pos]; norm_num

theorem openBosonic_pos : openBosonic (-2) (-2) = 1 := by
  rw [openBosonic, show (-1 : ℂ) - -2 = 1 by norm_num, show (-2 : ℂ) - -2 - -2 = 1 + 1 by norm_num,
    Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one]
  norm_num
theorem openBosonic_neg : openBosonic (-2) (-2) ≠ 0 := by rw [openBosonic_pos]; norm_num

/-- The factor `1 / Γ(1 + s)` vanishes at `s = -1`. -/
theorem closedTypeII_pos : closedTypeII (-1) (1 / 2) = 0 := by
  rw [closedTypeII, show (1 : ℂ) + -1 = 0 by norm_num, Complex.Gamma_zero]
  simp
theorem closedTypeII_neg : closedTypeII (-1 / 2) (-1 / 4) ≠ 0 := by
  have h : Complex.Gamma (-(-(-1 / 2) - (-1 / 4))) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm => ?_
    have h1 : ((3 : ℕ) : ℂ) = ((4 * m : ℕ) : ℂ) := by
      push_cast
      linear_combination (-4) * hm
    have := Nat.cast_injective h1
    omega
  refine mul_ne_zero (mul_ne_zero (div_ne_zero ?_ ?_) (div_ne_zero ?_ ?_)) (div_ne_zero h ?_) <;>
    exact Complex.Gamma_ne_zero_of_re_pos (by norm_num)

/-- The factor `1 / Γ(2 + s)` vanishes at `s = -2`. -/
theorem closedBosonic_pos : closedBosonic (-2) (-1 / 2) = 0 := by
  rw [closedBosonic, show (2 : ℂ) + -2 = 0 by norm_num, Complex.Gamma_zero]
  simp
theorem closedBosonic_neg : closedBosonic (-4 / 3) (-4 / 3) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (div_ne_zero ?_ ?_) (div_ne_zero ?_ ?_)) (div_ne_zero ?_ ?_) <;>
    exact Complex.Gamma_ne_zero_of_re_pos (by norm_num)

end ClosedStringFourPointPositivity23.Sanity
