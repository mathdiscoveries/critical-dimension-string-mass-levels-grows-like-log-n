/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.Defs
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Partial-wave expansions

For `lam > 0` the Gegenbauer polynomial `C_l^{(lam)}` has degree `l`, so these polynomials form a
basis of the real polynomials. Hence for `D > 3` the partial-wave expansion of `Q_{N,r}^k` exists and
is unique. By parity the coefficients of the spins that are not allowed vanish. The file ends with the
residue polynomials of the levels `N = 2r - 1`, `N = 2r`, and `N = 5` for `k = r = 1`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial

/-! ## 1. The Gegenbauer basis -/

theorem geg_degree {lam : ℝ} (h : 0 < lam) (l : ℕ) :
    (geg lam l).natDegree ≤ l ∧ 0 < (geg lam l).coeff l := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    match l with
    | 0 => simp [geg]
    | 1 =>
      constructor
      · simp only [geg]
        exact (natDegree_C_mul_le _ _).trans natDegree_X_le
      · simp only [geg, coeff_C_mul, coeff_X_one]
        linarith
    | n + 2 =>
      obtain ⟨d1, c1⟩ := ih (n + 1) (by omega)
      obtain ⟨d0, -⟩ := ih n (by omega)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      constructor
      · rw [geg, mul_assoc]
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
          have := natDegree_X_le (R := ℝ)
          omega
        · exact (natDegree_C_mul_le _ _).trans (by omega)
      · rw [geg, mul_assoc, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul,
          coeff_eq_zero_of_natDegree_lt (show (geg lam n).natDegree < n + 2 by omega),
          mul_zero, sub_zero]
        positivity

theorem geg_degree_eq {lam : ℝ} (h : 0 < lam) (l : ℕ) : (geg lam l).degree = l :=
  le_antisymm (natDegree_le_iff_degree_le.mp (geg_degree h l).1)
    (le_degree_of_ne_zero (geg_degree h l).2.ne')

/-- The Gegenbauer polynomials with index `lam > 0` as a polynomial sequence. -/
def gegSequence (lam : ℝ) (h : 0 < lam) : Polynomial.Sequence ℝ where
  elems' := geg lam
  degree_eq' := geg_degree_eq h

theorem gegSequence_isUnit (lam : ℝ) (h : 0 < lam) (l : ℕ) :
    IsUnit (gegSequence lam h l).leadingCoeff := by
  rw [isUnit_iff_ne_zero, Ne, leadingCoeff_eq_zero, ← degree_eq_bot]
  have : (gegSequence lam h l).degree = l := geg_degree_eq h l
  rw [this]
  exact WithBot.coe_ne_bot

/-- The Gegenbauer polynomials with index `lam > 0` as a basis of the real polynomials. -/
def gegBasis (lam : ℝ) (h : 0 < lam) : Module.Basis ℕ ℝ ℝ[X] :=
  (gegSequence lam h).basis (gegSequence_isUnit lam h)

theorem gegBasis_apply (lam : ℝ) (h : 0 < lam) (l : ℕ) : gegBasis lam h l = geg lam l := by
  simp only [gegBasis, Polynomial.Sequence.basis_eq_self]
  rfl

theorem eq_sum_geg_iff (lam : ℝ) (h : 0 < lam) (p : ℝ[X]) (c : ℕ →₀ ℝ) :
    (p = c.sum fun i a => C a * geg lam i) ↔ c = (gegBasis lam h).repr p := by
  have : (c.sum fun i a => C a * geg lam i) = (gegBasis lam h).repr.symm c := by
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun l _ => ?_
    rw [gegBasis_apply, smul_eq_C_mul]
  rw [this, LinearEquiv.eq_symm_apply, eq_comm]

theorem index_pos {D : ℝ} (hD : 3 < D) : 0 < (D - 3) / 2 := by linarith

theorem waveCoeff_eq_repr (k r N : ℕ) {D : ℝ} (hD : 3 < D) (l : ℕ) :
    waveCoeff k r N D l = (gegBasis _ (index_pos hD)).repr ((Q N r) ^ k) l := by
  have h : ∃ c : ℕ →₀ ℝ, (Q N r) ^ k = c.sum fun i a => C a * geg ((D - 3) / 2) i :=
    ⟨_, (eq_sum_geg_iff _ (index_pos hD) _ _).2 rfl⟩
  have := (eq_sum_geg_iff _ (index_pos hD) _ _).1 (Classical.epsilon_spec h)
  rw [waveCoeff, this]

theorem repr_sum_range (lam : ℝ) (h : 0 < lam) (n : ℕ) (c : ℕ → ℝ) (l : ℕ) :
    (gegBasis lam h).repr (∑ i ∈ Finset.range n, C (c i) * geg lam i) l =
      if l < n then c l else 0 := by
  simp only [← gegBasis_apply lam h, ← smul_eq_C_mul, map_sum, map_smul, Module.Basis.repr_self,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]

theorem repr_eq_zero_of_natDegree_lt (lam : ℝ) (h : 0 < lam) (n : ℕ) :
    ∀ p : ℝ[X], p.natDegree < n → ∀ l, n ≤ l → (gegBasis lam h).repr p l = 0 := by
  induction n with
  | zero => intro p hp; omega
  | succ n ih =>
    intro p hp l hl
    obtain ⟨hd, hc⟩ := geg_degree h n
    set a : ℝ := p.coeff n / (geg lam n).coeff n with ha
    have hq : (gegBasis lam h).repr (p - C a * geg lam n) l = 0 := by
      have hdeg : (p - C a * geg lam n).natDegree ≤ n :=
        (natDegree_sub_le _ _).trans (max_le (by omega) ((natDegree_C_mul_le _ _).trans hd))
      have h0 : (p - C a * geg lam n).coeff n = 0 := by
        rw [coeff_sub, coeff_C_mul, ha, div_mul_cancel₀ _ hc.ne', sub_self]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : p - C a * geg lam 0 = 0 := by
          rw [eq_C_of_natDegree_le_zero hdeg, h0, C_0]
        rw [this, map_zero, Finsupp.zero_apply]
      · refine ih _ (lt_of_le_of_ne hdeg fun he => ?_) l (by omega)
        have hne : p - C a * geg lam n ≠ 0 := fun h' => by
          rw [h', natDegree_zero] at he; omega
        exact hne (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, he, h0]))
    have hs : p = (p - C a * geg lam n) + a • gegBasis lam h n := by
      rw [gegBasis_apply, smul_eq_C_mul]; ring
    rw [hs, map_add, Finsupp.add_apply, hq, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_apply, ite_eq_right (by omega), smul_zero, add_zero]

/-! ## 2. Degree and parity -/

theorem Q_natDegree (N r : ℕ) : (Q N r).natDegree = N + 1 - 2 * r := by
  rw [Q, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  omega

theorem Q_monic (N r : ℕ) : (Q N r).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem geg_comp_neg (lam : ℝ) (l : ℕ) : (geg lam l).comp (-X) = C ((-1) ^ l) * geg lam l := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    match l with
    | 0 => simp [geg]
    | 1 => simp [geg]
    | n + 2 =>
      rw [geg]
      simp only [sub_comp, mul_comp, C_comp, X_comp, ih (n + 1) (by omega), ih n (by omega),
        pow_succ, C_mul, C_neg, C_1]
      ring

theorem Q_comp_neg (N r : ℕ) : (Q N r).comp (-X) = C ((-1) ^ (N + 1 - 2 * r)) * Q N r := by
  have hcard : (Finset.Icc r (N - r)).card = N + 1 - 2 * r := by rw [Nat.card_Icc]; omega
  have hr : Q N r = ∏ j ∈ Finset.Icc r (N - r), (X + C (((N : ℝ) - 2 * (j : ℝ)) / (N : ℝ))) := by
    rw [Q]
    refine Finset.prod_nbij' (N - ·) (N - ·) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Nat.cast_sub (by omega), sub_eq_add_neg, ← C_neg]
      congr 2
      ring
  conv_rhs => rw [hr, ← hcard, ← Finset.prod_const, map_prod, ← Finset.prod_mul_distrib]
  rw [Q, prod_comp]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [sub_comp, X_comp, C_comp, C_neg, C_1]
  ring

theorem repr_comp_neg (lam : ℝ) (h : 0 < lam) (p : ℝ[X]) (l : ℕ) :
    (gegBasis lam h).repr (p.comp (-X)) l = (-1) ^ l * (gegBasis lam h).repr p l := by
  obtain ⟨c, rfl⟩ := (gegBasis lam h).repr.symm.surjective p
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq =>
    rw [map_add, add_comp, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hp, hq, mul_add]
  | single i a =>
    rw [Module.Basis.repr_symm_single, smul_comp, gegBasis_apply, geg_comp_neg, ← smul_eq_C_mul,
      ← gegBasis_apply lam h, map_smul, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
    split_ifs with hi
    · rw [hi]; simp only [smul_eq_mul]; ring
    · simp

theorem waveCoeff_eq_zero (k r N : ℕ) {D : ℝ} (hD : 3 < D) (l : ℕ) (hl : ¬ Allowed k r N l) :
    waveCoeff k r N D l = 0 := by
  rw [waveCoeff_eq_repr k r N hD]
  rcases lt_or_ge (k * (N + 1 - 2 * r)) l with h | h
  · refine repr_eq_zero_of_natDegree_lt _ _ (k * (N + 1 - 2 * r) + 1) _ ?_ l h
    rw [(Q_monic N r).natDegree_pow, Q_natDegree]
    omega
  · have hp : l % 2 ≠ k * (N + 1 - 2 * r) % 2 := fun he => hl ⟨h, he⟩
    have h1 := repr_comp_neg _ (index_pos hD) ((Q N r) ^ k) l
    rw [pow_comp, Q_comp_neg, mul_pow, ← C_pow, ← smul_eq_C_mul, map_smul, Finsupp.smul_apply,
      smul_eq_mul, ← pow_mul, mul_comm _ k] at h1
    rcases Nat.mod_two_eq_zero_or_one l with a | a <;>
      rcases Nat.mod_two_eq_zero_or_one (k * (N + 1 - 2 * r)) with b | b
    · omega
    · rw [(Nat.odd_iff.2 b).neg_one_pow, (Nat.even_iff.2 a).neg_one_pow] at h1; linarith
    · rw [(Nat.even_iff.2 b).neg_one_pow, (Nat.odd_iff.2 a).neg_one_pow] at h1; linarith
    · omega

theorem waveCoeff_of_expansion (k r N : ℕ) {D : ℝ} (hD : 3 < D) (c : ℕ → ℝ)
    (hc : (Q N r) ^ k = ∑ l ∈ Finset.range (k * (N + 1 - 2 * r) + 1),
      C (c l) * geg ((D - 3) / 2) l) (l : ℕ) (hl : l ≤ k * (N + 1 - 2 * r)) :
    waveCoeff k r N D l = c l := by
  rw [waveCoeff_eq_repr k r N hD, hc, repr_sum_range, ite_eq_left (by omega)]

theorem expansion_waveCoeff (k r N : ℕ) {D : ℝ} (hD : 3 < D) :
    (Q N r) ^ k = ∑ l ∈ Finset.range (k * (N + 1 - 2 * r) + 1),
      C (waveCoeff k r N D l) * geg ((D - 3) / 2) l := by
  apply (gegBasis _ (index_pos hD)).repr.injective
  ext l
  rw [repr_sum_range, ← waveCoeff_eq_repr k r N hD]
  split_ifs with h
  · rfl
  · exact waveCoeff_eq_zero k r N hD l fun ha => h (by have := ha.1; omega)

/-- **Partial waves.** For real `D > 3`, `Q_{N,r}^k` is the sum of `waveCoeff k r N D l` times
`C_l^{((D-3)/2)}` over `0 ≤ l ≤ k d`, `d = N + 1 - 2r`, and no other coefficients give such an
expansion. The coefficients of the spins that are not allowed vanish. So level `N` is positive exactly
if the coefficients of all allowed spins are nonnegative. -/
theorem partial_wave_expansion (k r N : ℕ) (D : ℝ) (hD : 3 < D) :
    (Q N r) ^ k = ∑ l ∈ Finset.range (k * (N + 1 - 2 * r) + 1),
        C (waveCoeff k r N D l) * geg ((D - 3) / 2) l ∧
    (∀ c : ℕ → ℝ, (Q N r) ^ k = ∑ l ∈ Finset.range (k * (N + 1 - 2 * r) + 1),
        C (c l) * geg ((D - 3) / 2) l →
      ∀ l ≤ k * (N + 1 - 2 * r), c l = waveCoeff k r N D l) ∧
    (∀ l : ℕ, ¬ Allowed k r N l → waveCoeff k r N D l = 0) ∧
    (LevelPos k r N D ↔ ∀ l : ℕ, Allowed k r N l → 0 ≤ waveCoeff k r N D l) := by
  refine ⟨expansion_waveCoeff k r N hD, fun c hc l hl =>
    (waveCoeff_of_expansion k r N hD c hc l hl).symm, waveCoeff_eq_zero k r N hD, ?_, fun h => ?_⟩
  · rintro ⟨c, hc, h0⟩ l hl
    rw [waveCoeff_of_expansion k r N hD c hc l hl.1]
    exact h0 l hl.1
  · refine ⟨_, expansion_waveCoeff k r N hD, fun l _ => ?_⟩
    by_cases ha : Allowed k r N l
    · exact h l ha
    · exact (waveCoeff_eq_zero k r N hD l ha).ge

/-! ## 3. Low levels -/

/-- **One fixed spin is not monotone in `D`.** For `k = 1`, `r = 1`, `N = 5` and `D > 3` the
coefficient of spin 0 is a positive multiple of `9 D² - 250 D + 1616`. It is positive for `D < 10.23`,
negative for `10.24 < D < 17.54` and positive again for `D > 17.55`. -/
theorem one_spin_not_monotone (D : ℝ) (hD : 3 < D) :
    waveCoeff 1 1 5 D 0 = (9 * D ^ 2 - 250 * D + 1616) / (625 * (D ^ 2 - 1)) ∧
    (D < 10.23 → 0 < waveCoeff 1 1 5 D 0) ∧
    (10.24 < D → D < 17.54 → waveCoeff 1 1 5 D 0 < 0) ∧
    (17.55 < D → 0 < waveCoeff 1 1 5 D 0) := by
  have h1 : 0 < D ^ 2 - 1 := by nlinarith
  have key : waveCoeff 1 1 5 D 0 = (9 * D ^ 2 - 250 * D + 1616) / (625 * (D ^ 2 - 1)) := by
    have a1 : D - 3 ≠ 0 := by linarith
    have a2 : D - 1 ≠ 0 := by linarith
    have a3 : D + 1 ≠ 0 := by linarith
    have a4 : D + 3 ≠ 0 := by linarith
    have a5 : D ^ 2 - 1 ≠ 0 := h1.ne'
    refine waveCoeff_of_expansion 1 1 5 hD (fun l => match l with
      | 0 => (9 * D ^ 2 - 250 * D + 1616) / (625 * (D ^ 2 - 1))
      | 2 => 2 / ((D - 3) * (D - 1)) * (6 / (D + 3) - 2 / 5)
      | 4 => 24 / ((D - 3) * (D - 1) * (D + 1) * (D + 3))
      | _ => 0) ?_ 0 (by norm_num)
    refine Polynomial.funext fun x => ?_
    have e : Finset.Icc 1 (5 - 1) = {1, 2, 3, 4} := by decide
    have e2 : D ^ 2 - 1 = (D - 1) * (D + 1) := by ring
    simp only [Q, e, Finset.sum_range_succ, Finset.sum_range_zero, geg, eval_add, eval_mul, eval_sub,
      eval_C, eval_X, eval_one, pow_one, e2, eval_zero, C_0, zero_mul,
      Finset.prod_insert (show (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ) by decide),
      Finset.prod_insert (show (2 : ℕ) ∉ ({3, 4} : Finset ℕ) by decide),
      Finset.prod_insert (show (3 : ℕ) ∉ ({4} : Finset ℕ) by decide), Finset.prod_singleton]
    push_cast
    field_simp
    ring
  refine ⟨key, fun h => ?_, fun h h' => ?_, fun h => ?_⟩ <;> rw [key]
  · exact div_pos (by nlinarith) (by positivity)
  · exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  · exact div_pos (by nlinarith) (by positivity)

/-- **Excluded levels.** For `N = 2r - 1` and `N = 2r` level `N` is positive in every dimension
`D > 3`. -/
theorem excluded_levels (k r N : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r)
    (hN : N = 2 * r - 1 ∨ N = 2 * r) (D : ℝ) (hD : 3 < D) : LevelPos k r N D := by
  have hl : 0 < (D - 3) / 2 := index_pos hD
  rcases hN with rfl | rfl
  · have hQ : Q (2 * r - 1) r = 1 := by
      rw [Q, Finset.Icc_eq_empty (by omega), Finset.prod_empty]
    have hd : k * (2 * r - 1 + 1 - 2 * r) = 0 := by
      rw [show 2 * r - 1 + 1 - 2 * r = 0 by omega, mul_zero]
    refine ⟨fun _ => 1, ?_, fun _ _ => zero_le_one⟩
    rw [hQ, hd, one_pow, zero_add, Finset.sum_range_one, geg, C_1, one_mul]
  · have hQ : Q (2 * r) r = X := by
      rw [Q, show 2 * r - r = r by omega, Finset.Icc_self, Finset.prod_singleton]
      push_cast
      rw [sub_self, zero_div, C_0, sub_zero]
    have hd : k * (2 * r + 1 - 2 * r) = k := by
      rw [show 2 * r + 1 - 2 * r = 1 by omega, mul_one]
    rw [LevelPos, hQ, hd]
    set lam := (D - 3) / 2 with hlam
    rcases hk with rfl | rfl
    · refine ⟨fun l => if l = 1 then 1 / (2 * lam) else 0, ?_, fun l _ => ?_⟩
      · refine Polynomial.funext fun x => ?_
        simp [Finset.sum_range_succ, geg]
        field_simp
      · dsimp only
        split_ifs <;> positivity
    · refine ⟨fun l => if l = 0 then 1 / (2 * (lam + 1)) else
        if l = 2 then 1 / (2 * lam * (lam + 1)) else 0, ?_, fun l _ => ?_⟩
      · refine Polynomial.funext fun x => ?_
        simp [Finset.sum_range_succ, geg]
        field_simp
        ring
      · dsimp only
        split_ifs <;> positivity

end ClosedStringFourPointPositivity23
