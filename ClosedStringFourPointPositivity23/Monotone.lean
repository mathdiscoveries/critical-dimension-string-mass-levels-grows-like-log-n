/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.Setup

/-!
# Monotonicity in the dimension

For indices `0 < lam ≤ mu` the connection formula writes `C_l^{(mu)}` as a combination of the
polynomials `C_{l-2i}^{(lam)}` with nonnegative coefficients. So positivity in one dimension passes to
all lower dimensions `D > 3`. With the continuity of the coefficients in `D`, and the sign of the
second coefficient of `Q_{N,r}^k` for `k ≥ 1`, `r ≥ 1`, `N ≥ 2r + 1`, this gives part 1 of the theorem.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics MeasureTheory

/-! ## 1. The connection formula -/

theorem X_mul_geg {lam : ℝ} (h : 0 < lam) (i : ℕ) :
    X * geg lam i = C (((i : ℝ) + 1) / (2 * (i + lam))) * geg lam (i + 1) +
      C (((i : ℝ) + 2 * lam - 1) / (2 * (i + lam))) * (if i = 0 then 0 else geg lam (i - 1)) := by
  rcases i with _ | n
  · refine Polynomial.funext fun x => ?_
    simp [geg]
    field_simp
  · have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : (n : ℝ) + 1 + lam ≠ 0 := by positivity
    have h3 : (n : ℝ) + 2 ≠ 0 := by positivity
    refine Polynomial.funext fun x => ?_
    rw [geg]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, eval_add,
      eval_mul, eval_sub, eval_C, eval_X]
    push_cast
    field_simp
    ring

/-- Multiplication by `x` in the Gegenbauer basis. -/
theorem repr_X_mul (lam : ℝ) (h : 0 < lam) (p : ℝ[X]) (m : ℕ) :
    (gegBasis lam h).repr (X * p) m =
      (if m = 0 then 0 else (m : ℝ) / (2 * (m - 1 + lam)) * (gegBasis lam h).repr p (m - 1)) +
        ((m : ℝ) + 2 * lam) / (2 * (m + 1 + lam)) * (gegBasis lam h).repr p (m + 1) := by
  obtain ⟨c, rfl⟩ := (gegBasis lam h).repr.symm.surjective p
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add, mul_add, Finsupp.add_apply] at hp hq ⊢
    rw [hp, hq]
    split_ifs <;> ring
  | single i a =>
    have e : X * (gegBasis lam h).repr.symm (Finsupp.single i a) = a • (X * geg lam i) := by
      rw [Module.Basis.repr_symm_single, gegBasis_apply, mul_smul_comm]
    rw [e, X_mul_geg h, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_add, map_smul, map_smul,
      LinearEquiv.apply_symm_apply, ← gegBasis_apply lam h (i + 1), Module.Basis.repr_self]
    simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply, smul_eq_mul]
    have hz : (gegBasis lam h).repr (if i = 0 then 0 else geg lam (i - 1)) m =
        if i = m + 1 then 1 else 0 := by
      rcases i with _ | n
      · simp
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
        rw [← gegBasis_apply lam h n, Module.Basis.repr_self, Finsupp.single_apply]
        simp
    rw [hz]
    rcases m with _ | m
    · by_cases h1 : i = 0 + 1
      · subst h1; simp; ring
      · simp [h1]
    · by_cases h1 : i = m + 1 + 1
      · subst h1
        have h3 : ¬ m + 1 + 1 = m := by omega
        have h4 : ¬ m + 1 + 1 + 1 = m + 1 := by omega
        simp only [h3, h4, ite_true, ite_false, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero,
          and_false]
        push_cast
        ring
      · by_cases h2 : i = m
        · subst h2
          simp only [h1, ite_true, ite_false, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero,
            and_false]
          push_cast
          ring
        · simp [h1, h2]

/-- The coefficient of `C_m^{(lam)}` in `C_{m+2i}^{(mu)}` for `lam > 0`, formula
(1.1) of the written proof. -/
def conn (lam mu : ℝ) (m i : ℕ) : ℝ :=
  (lam + m) / lam * (∏ s ∈ Finset.range (m + i), (mu + s) / (lam + 1 + s)) *
    ∏ s ∈ Finset.range i, (mu - lam + s) / (s + 1)

theorem repr_geg (lam mu : ℝ) (h : 0 < lam) (l : ℕ) :
    ∀ m : ℕ, (∀ i : ℕ, l = m + 2 * i → (gegBasis lam h).repr (geg mu l) m = conn lam mu m i) ∧
      ((∀ i : ℕ, l ≠ m + 2 * i) → (gegBasis lam h).repr (geg mu l) m = 0) := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    match l with
    | 0 =>
      intro m
      have e : geg mu 0 = gegBasis lam h 0 := by rw [gegBasis_apply]; simp [geg]
      rw [e, Module.Basis.repr_self, Finsupp.single_apply]
      constructor
      · intro i hi
        obtain ⟨rfl, rfl⟩ : m = 0 ∧ i = 0 := by omega
        simp [conn, h.ne']
      · intro hm
        rw [ite_eq_right fun h0 => hm 0 (by omega)]
    | 1 =>
      intro m
      have e : geg mu 1 = (mu / lam) • gegBasis lam h 1 := by
        rw [gegBasis_apply, smul_eq_C_mul]
        refine Polynomial.funext fun x => ?_
        simp [geg]
        field_simp
      rw [e, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
      constructor
      · intro i hi
        obtain ⟨rfl, rfl⟩ : m = 1 ∧ i = 0 := by omega
        have : lam + 1 ≠ 0 := by positivity
        simp [conn]
        field_simp
      · intro hm
        rw [ite_eq_right fun h0 => hm 0 (by omega), smul_zero]
    | n + 2 =>
      intro m
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have e : geg mu (n + 2) = (2 * ((n : ℝ) + 1 + mu) / ((n : ℝ) + 2)) • (X * geg mu (n + 1))
          - (((n : ℝ) + 2 * mu) / ((n : ℝ) + 2)) • geg mu n := by
        rw [geg, smul_eq_C_mul, smul_eq_C_mul, mul_assoc]
      rw [e, map_sub, map_smul, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        repr_X_mul, smul_eq_mul, smul_eq_mul]
      constructor
      · intro i hi
        have hmr : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hir : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        rcases i with _ | i
        · -- the diagonal coefficient
          obtain rfl : m = n + 2 := by omega
          rw [(ih (n + 1) (by omega) (n + 2 + 1)).2 (by intro i; omega),
            (ih n (by omega) (n + 2)).2 (by intro i; omega), ite_eq_right (by omega),
            show n + 2 - 1 = n + 1 by omega, (ih (n + 1) (by omega) (n + 1)).1 0 (by omega)]
          simp only [conn, add_zero, Finset.prod_range_zero, mul_one, mul_zero, sub_zero]
          rw [show n + 2 = n + 1 + 1 by omega, Finset.prod_range_succ _ (n + 1)]
          push_cast
          have a1 : lam + 1 + ((n : ℝ) + 1) ≠ 0 := by positivity
          have a2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
          have a3 : (n : ℝ) + 1 + 1 - 1 + lam ≠ 0 := by
            rw [show (n : ℝ) + 1 + 1 - 1 + lam = n + 1 + lam by ring]; positivity
          have a4 : (n : ℝ) + 2 ≠ 0 := by positivity
          field_simp
          ring
        · have hc : (n : ℝ) = m + 2 * i := by
            have : n = m + 2 * i := by omega
            rw [this]; push_cast; ring
          rw [(ih (n + 1) (by omega) (m + 1)).1 i (by omega), (ih n (by omega) m).1 i (by omega)]
          have a0 : lam ≠ 0 := h.ne'
          have a1 : lam + 1 + ((m : ℝ) + i) ≠ 0 := by positivity
          have a2 : (n : ℝ) + 2 ≠ 0 := by positivity
          have a3 : (i : ℝ) + 1 ≠ 0 := by positivity
          have a4 : (m : ℝ) + 1 + lam ≠ 0 := by positivity
          rcases m with _ | m
          · rw [ite_eq_left rfl]
            simp only [conn]
            rw [show 0 + 1 + i = (0 + i) + 1 by omega, show 0 + (i + 1) = (0 + i) + 1 by omega,
              Finset.prod_range_succ _ (0 + i), Finset.prod_range_succ _ i]
            generalize ∏ s ∈ Finset.range (0 + i), (mu + s) / (lam + 1 + s) = A
            generalize ∏ s ∈ Finset.range i, (mu - lam + s) / ((s : ℝ) + 1) = B
            rw [hc] at a2 ⊢
            push_cast at a1 a2 a4 ⊢
            field_simp
            ring
          · have a5 : ((m : ℝ) + 1) - 1 + lam ≠ 0 := by
              rw [show ((m : ℝ) + 1) - 1 + lam = m + lam by ring]; positivity
            rw [ite_eq_right (by omega), Nat.add_sub_cancel,
              (ih (n + 1) (by omega) m).1 (i + 1) (by omega)]
            simp only [conn]
            rw [show m + 1 + 1 + i = (m + 1 + i) + 1 by omega,
              show m + (i + 1) = (m + 1 + i) by omega,
              show m + 1 + (i + 1) = (m + 1 + i) + 1 by omega,
              Finset.prod_range_succ _ (m + 1 + i), Finset.prod_range_succ _ i]
            generalize ∏ s ∈ Finset.range (m + 1 + i), (mu + s) / (lam + 1 + s) = A
            generalize ∏ s ∈ Finset.range i, (mu - lam + s) / ((s : ℝ) + 1) = B
            rw [hc] at a2 ⊢
            push_cast at a1 a2 a4 a5 ⊢
            field_simp
            ring
      · intro hm
        rw [(ih (n + 1) (by omega) (m + 1)).2 fun i hi => hm (i + 1) (by omega),
          (ih n (by omega) m).2 fun i hi => hm (i + 1) (by omega)]
        rcases m with _ | m
        · simp
        · rw [ite_eq_right (by omega), Nat.add_sub_cancel,
            (ih (n + 1) (by omega) m).2 fun i hi => hm i (by omega)]
          simp

theorem conn_nonneg {lam mu : ℝ} (h : 0 < lam) (hm : lam ≤ mu) (m i : ℕ) : 0 ≤ conn lam mu m i := by
  have h1 : 0 ≤ mu - lam := by linarith
  have h2 : 0 < mu := by linarith
  unfold conn
  positivity

theorem conn_diag_pos {lam mu : ℝ} (h : 0 < lam) (hm : lam ≤ mu) (m : ℕ) : 0 < conn lam mu m 0 := by
  have h2 : 0 < mu := by linarith
  unfold conn
  rw [Finset.prod_range_zero, mul_one]
  positivity

/-- The coefficients in dimension `D` from those in a higher dimension. -/
theorem waveCoeff_eq_sum (k r N : ℕ) {D D' : ℝ} (hD : 3 < D) (hD' : 3 < D') (m : ℕ) :
    waveCoeff k r N D m = ∑ l ∈ Finset.range (k * (N + 1 - 2 * r) + 1),
      waveCoeff k r N D' l * (gegBasis _ (index_pos hD)).repr (geg ((D' - 3) / 2) l) m := by
  rw [waveCoeff_eq_repr k r N hD, expansion_waveCoeff k r N hD', map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← smul_eq_C_mul, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem term_nonneg (k r N : ℕ) {D D' : ℝ} (hD : 3 < D) (hDD : D ≤ D') (m l : ℕ)
    (h : Allowed k r N l → m ≤ l → 0 ≤ waveCoeff k r N D' l) :
    0 ≤ waveCoeff k r N D' l * (gegBasis _ (index_pos hD)).repr (geg ((D' - 3) / 2) l) m := by
  by_cases hi : ∃ i, l = m + 2 * i
  · obtain ⟨i, hi⟩ := hi
    rw [((repr_geg _ _ (index_pos hD) l) m).1 i hi]
    have hc := conn_nonneg (index_pos hD) (show (D - 3) / 2 ≤ (D' - 3) / 2 by linarith) m i
    by_cases ha : Allowed k r N l
    · exact mul_nonneg (h ha (by omega)) hc
    · rw [waveCoeff_eq_zero k r N (by linarith) l ha, zero_mul]
  · rw [((repr_geg _ _ (index_pos hD) l) m).2 fun i hl => hi ⟨i, hl⟩, mul_zero]

/-! ## 2. Monotonicity and continuity in the dimension -/

theorem waveCoeff_pos_descend (k r N : ℕ) {D D' : ℝ} (hD : 3 < D) (hDD : D ≤ D') (l₀ : ℝ)
    (h : ∀ l : ℕ, Allowed k r N l → l₀ ≤ l → 0 < waveCoeff k r N D' l) :
    ∀ l : ℕ, Allowed k r N l → l₀ ≤ l → 0 < waveCoeff k r N D l := by
  intro m hm hlm
  rw [waveCoeff_eq_sum k r N hD (by linarith : 3 < D')]
  refine Finset.sum_pos' (fun l _ => term_nonneg k r N hD hDD m l fun ha hl =>
    (h l ha (hlm.trans (by exact_mod_cast hl))).le) ⟨m, ?_, ?_⟩
  · have := hm.1
    rw [Finset.mem_range]; omega
  · rw [((repr_geg _ _ (index_pos hD) m) m).1 0 (by omega)]
    exact mul_pos (h m hm hlm) (conn_diag_pos (index_pos hD) (by linarith) m)

theorem levelPos_descend (k r N : ℕ) {D D' : ℝ} (hD : 3 < D) (hDD : D ≤ D')
    (h : LevelPos k r N D') : LevelPos k r N D := by
  rw [(partial_wave_expansion k r N D' (by linarith)).2.2.2] at h
  rw [(partial_wave_expansion k r N D hD).2.2.2]
  intro m _
  rw [waveCoeff_eq_sum k r N hD (by linarith : 3 < D')]
  exact Finset.sum_nonneg fun l _ => term_nonneg k r N hD hDD m l fun ha _ => h l ha

theorem continuousOn_waveCoeff (k r N l : ℕ) :
    ContinuousOn (fun D : ℝ => waveCoeff k r N D l) (Set.Ioi 3) := by
  intro D₀ hD₀
  have hD₀ : 3 < D₀ := hD₀
  refine ContinuousAt.continuousWithinAt ?_
  set mu : ℝ := (D₀ + 1 - 3) / 2 with hmu
  have key : (fun D : ℝ => waveCoeff k r N D l) =ᶠ[𝓝 D₀] fun D : ℝ =>
      ∑ l' ∈ Finset.range (k * (N + 1 - 2 * r) + 1), waveCoeff k r N (D₀ + 1) l' *
        (if l ≤ l' ∧ (l' - l) % 2 = 0 then conn ((D - 3) / 2) mu l ((l' - l) / 2) else 0) := by
    filter_upwards [lt_mem_nhds hD₀] with D hD
    rw [waveCoeff_eq_sum k r N hD (by linarith : 3 < D₀ + 1)]
    refine Finset.sum_congr rfl fun l' _ => ?_
    congr 1
    split_ifs with hc
    · exact ((repr_geg _ _ (index_pos hD) l') l).1 _ (by omega)
    · exact ((repr_geg _ _ (index_pos hD) l') l).2 fun i hi => hc (by omega)
  refine ContinuousAt.congr ?_ key.symm
  refine tendsto_finsetSum _ fun l' _ => Tendsto.const_mul _ ?_
  split_ifs with hc
  · have h0 : (D₀ - 3) / 2 ≠ 0 := (index_pos hD₀).ne'
    have hs : ∀ s : ℕ, (D₀ - 3) / 2 + 1 + s ≠ 0 := fun s => by
      have := index_pos hD₀
      positivity
    unfold conn
    refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) h0
    · exact tendsto_finsetProd _ fun s _ => ContinuousAt.div (by fun_prop) (by fun_prop) (hs s)
    · exact tendsto_finsetProd _ fun s _ => by
        have : Continuous fun D : ℝ => (mu - (D - 3) / 2 + s) / ((s : ℝ) + 1) := by fun_prop
        exact this.tendsto D₀
  · exact tendsto_const_nhds

/-! ## 3. Some dimension is not positive -/

/-- The two top coefficients of a Gegenbauer polynomial, used for the finiteness of `D_N`. -/
theorem geg_second_coeff {lam : ℝ} (h : 0 < lam) (n : ℕ) :
    (geg lam (n + 1)).coeff (n + 1) = 2 * (n + lam) / (n + 1) * (geg lam n).coeff n ∧
    (geg lam (n + 2)).coeff n =
      -((n + 2) * (n + 1) / (4 * (lam + n + 1))) * (geg lam (n + 2)).coeff (n + 2) := by
  have lead : ∀ n : ℕ, (geg lam (n + 1)).coeff (n + 1) = 2 * (n + lam) / (n + 1) *
      (geg lam n).coeff n := by
    intro n
    rcases n with _ | n
    · simp [geg]
    · rw [geg, mul_assoc, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul,
        coeff_eq_zero_of_natDegree_lt (show (geg lam n).natDegree < n + 1 + 1 by
          have := (geg_degree h n).1; omega)]
      push_cast
      ring
  refine ⟨lead n, ?_⟩
  induction n with
  | zero =>
    have h1 : lam + 1 ≠ 0 := by positivity
    rw [lead (0 + 1), lead 0]
    simp only [geg, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul_zero, coeff_one_zero]
    push_cast
    field_simp
    ring
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [lead (n + 1 + 1), lead (n + 1)]
    rw [lead (n + 1)] at ih
    rw [show n + 1 + 2 = (n + 1) + 2 by rfl, geg, mul_assoc, coeff_sub, coeff_C_mul, coeff_C_mul,
      coeff_X_mul, show n + 1 + 1 = n + 2 by rfl, ih]
    generalize (geg lam (n + 1)).coeff (n + 1) = A
    push_cast
    have a1 : lam + n + 1 ≠ 0 := by positivity
    have a2 : lam + ((n : ℝ) + 1) + 1 ≠ 0 := by positivity
    have a3 : (n : ℝ) + 1 + 2 ≠ 0 := by positivity
    have a4 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    have a5 : (n : ℝ) + 2 + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- The three top coefficients of a product of linear factors. The factor `X ^ 2` avoids special
cases in low degree. -/
theorem top_coeffs {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) :
    ((∏ i ∈ s, (X - C (a i))) * X ^ 2).coeff (s.card + 2) = 1 ∧
    ((∏ i ∈ s, (X - C (a i))) * X ^ 2).coeff (s.card + 1) = -∑ i ∈ s, a i ∧
    2 * ((∏ i ∈ s, (X - C (a i))) * X ^ 2).coeff s.card =
      (∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_X_pow]
  | insert i s hi ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have h4 : ((∏ i ∈ s, (X - C (a i))) * X ^ 2).coeff (s.card + 3) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      rw [(monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).natDegree_mul (monic_X_pow 2),
        natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
      simp
    set p := (∏ i ∈ s, (X - C (a i))) * X ^ 2 with hp
    have e : (∏ j ∈ insert i s, (X - C (a j))) * X ^ 2 = X * p - C (a i) * p := by
      rw [Finset.prod_insert hi, hp]; ring
    rw [e, Finset.card_insert_of_notMem hi, Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨?_, ?_, ?_⟩
    · rw [show s.card + 1 + 2 = (s.card + 2) + 1 by ring, coeff_sub, coeff_X_mul, coeff_C_mul, h1,
        show s.card + 2 + 1 = s.card + 3 by ring, h4]
      ring
    · rw [coeff_sub, coeff_X_mul, coeff_C_mul, h2, show s.card + 1 + 1 = s.card + 2 by ring, h1]
      ring
    · rw [coeff_sub, coeff_X_mul, coeff_C_mul, h2]
      linear_combination h3

theorem Q_pow_second_coeff (k r N : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) (hN : 2 * r + 1 ≤ N) :
    ((Q N r) ^ k * X ^ 2).coeff (k * (N + 1 - 2 * r)) < 0 := by
  classical
  set a : ℕ → ℝ := fun j => ((N : ℝ) - 2 * (j : ℝ)) / (N : ℝ) with ha
  have hcard : (Finset.Icc r (N - r) ×ˢ Finset.range k).card = k * (N + 1 - 2 * r) := by
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range, mul_comm]
    congr 1
    omega
  have e : (Q N r) ^ k = ∏ i ∈ Finset.Icc r (N - r) ×ˢ Finset.range k, (X - C (a i.1)) := by
    rw [Finset.prod_product, Q, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Finset.prod_const, Finset.card_range, ha]
  have h := (top_coeffs (Finset.Icc r (N - r) ×ˢ Finset.range k) fun i => a i.1).2.2
  rw [← e, hcard] at h
  have hN0 : (N : ℝ) ≠ 0 := by
    have : N ≠ 0 := by omega
    exact_mod_cast this
  have h0 : ∑ j ∈ Finset.Icc r (N - r), a j = 0 := by
    have : ∑ j ∈ Finset.Icc r (N - r), a j = ∑ j ∈ Finset.Icc r (N - r), -a j := by
      refine Finset.sum_nbij' (N - ·) (N - ·) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        simp only [ha]
        rw [Nat.cast_sub (by omega)]
        ring
    rw [Finset.sum_neg_distrib] at this
    linarith
  rw [Finset.sum_product, Finset.sum_product] at h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, h0, mul_zero] at h
  have hS : 0 < ∑ j ∈ Finset.Icc r (N - r), a j ^ 2 := by
    refine Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨r, by rw [Finset.mem_Icc]; omega, ?_⟩
    have : a r ≠ 0 := by
      simp only [ha]
      refine div_ne_zero ?_ hN0
      have : (2 * r + 1 : ℝ) ≤ N := by exact_mod_cast hN
      intro h'; linarith
    positivity
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : 0 < (k : ℝ) * ∑ j ∈ Finset.Icc r (N - r), a j ^ 2 := mul_pos hk' hS
  nlinarith

theorem exists_not_levelPos (k r N : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) (hN : 2 * r + 1 ≤ N) :
    ∃ D : ℝ, 3 < D ∧ ¬ LevelPos k r N D := by
  have hneg := Q_pow_second_coeff k r N hk hr hN
  obtain ⟨n, hn⟩ : ∃ n, k * (N + 1 - 2 * r) = n + 2 := by
    refine ⟨k * (N + 1 - 2 * r) - 2, ?_⟩
    have : 1 * 2 ≤ k * (N + 1 - 2 * r) := Nat.mul_le_mul hk (by omega)
    omega
  have hc2 : ((Q N r) ^ k).coeff n < 0 := by
    rw [hn, coeff_mul_X_pow] at hneg
    exact hneg
  set δ : ℝ := -((Q N r) ^ k).coeff n with hδ
  have hδ0 : 0 < δ := by linarith
  -- a large index makes the second nonzero coefficient of the top Gegenbauer polynomial small in
  -- absolute value relative to the leading one
  set lam : ℝ := ((n : ℝ) + 2) * (n + 1) / δ + 1 with hlam
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hl0 : 0 < lam := by positivity
  refine ⟨2 * lam + 3, by linarith, fun hpos => ?_⟩
  have hD : (3 : ℝ) < 2 * lam + 3 := by linarith
  rw [(partial_wave_expansion k r N _ hD).2.2.2] at hpos
  have hE := expansion_waveCoeff k r N hD
  rw [show (2 * lam + 3 - 3) / 2 = lam by ring, hn] at hE
  have hodd : waveCoeff k r N (2 * lam + 3) (n + 1) = 0 := by
    refine waveCoeff_eq_zero k r N hD _ fun ha => ?_
    have := ha.2
    omega
  have hw : 0 ≤ waveCoeff k r N (2 * lam + 3) n := hpos n ⟨by omega, by omega⟩
  have hlow : ∀ j, ∀ i, i < j → (geg lam i).coeff j = 0 := fun j i hij =>
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (geg_degree hl0 i).1 hij)
  have htop : waveCoeff k r N (2 * lam + 3) (n + 2) * (geg lam (n + 2)).coeff (n + 2) = 1 := by
    have h1 := congrArg (fun p => p.coeff (n + 2)) hE
    simp only [finsetSum_coeff, coeff_C_mul] at h1
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add] at h1
    · rw [← h1]
      have hm := (Q_monic N r).pow k
      have hd : ((Q N r) ^ k).natDegree = n + 2 := by rw [(Q_monic N r).natDegree_pow, Q_natDegree, hn]
      rw [← hd]; exact hm
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [hlow _ _ hi, mul_zero]
  have hsec : ((Q N r) ^ k).coeff n = waveCoeff k r N (2 * lam + 3) n * (geg lam n).coeff n +
      waveCoeff k r N (2 * lam + 3) (n + 2) * (geg lam (n + 2)).coeff n := by
    have h1 := congrArg (fun p => p.coeff n) hE
    simp only [finsetSum_coeff, coeff_C_mul] at h1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero,
      zero_add, hodd, zero_mul, add_zero] at h1
    · exact h1
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [hlow _ _ hi, mul_zero]
  rw [(geg_second_coeff hl0 n).2] at hsec
  have h3 : -(((n : ℝ) + 2) * (n + 1) / (4 * (lam + n + 1))) ≤ ((Q N r) ^ k).coeff n := by
    have h4 := mul_nonneg hw (geg_degree hl0 n).2.le
    have h5 : waveCoeff k r N (2 * lam + 3) (n + 2) * (-(((n : ℝ) + 2) * (n + 1) /
        (4 * (lam + n + 1))) * (geg lam (n + 2)).coeff (n + 2)) =
        -(((n : ℝ) + 2) * (n + 1) / (4 * (lam + n + 1))) := by
      linear_combination (-(((n : ℝ) + 2) * (n + 1) / (4 * (lam + n + 1)))) * htop
    rw [h5] at hsec
    linarith
  have h6 : ((n : ℝ) + 2) * (n + 1) / (4 * (lam + n + 1)) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have h7 : δ * lam = ((n : ℝ) + 2) * (n + 1) + δ := by
      rw [hlam]; field_simp
    nlinarith [mul_nonneg hδ0.le hn0]
  linarith

/-! ## 4. The critical dimension -/

/-- **Part 1, all levels.** For `k ∈ {1, 2}`, `r ≥ 1` and every `N ≥ 2r + 1`:
some `D > 3` is not positive, so `D_N` is the infimum of a nonempty set; level `N` is positive in no
dimension `D > D_N` and in every dimension `3 < D ≤ D_N`; positivity in `D'` implies positivity in
every `3 < D ≤ D'`; and `D_N` is the largest `D > 3` in which level `N` is positive, if there is such
a `D`. -/
theorem critical_dimension (k r N : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r) (hN : 2 * r + 1 ≤ N) :
    (∃ D : ℝ, 3 < D ∧ ¬ LevelPos k r N D) ∧
    (∀ D : ℝ, Dcrit k r N < D → ¬ LevelPos k r N D) ∧
    (∀ D : ℝ, 3 < D → D ≤ Dcrit k r N → LevelPos k r N D) ∧
    (∀ D D' : ℝ, 3 < D → D ≤ D' → LevelPos k r N D' → LevelPos k r N D) ∧
    ((∃ D : ℝ, 3 < D ∧ LevelPos k r N D) →
      IsGreatest {D : ℝ | 3 < D ∧ LevelPos k r N D} (Dcrit k r N)) := by
  have h1 := exists_not_levelPos k r N (by omega) hr hN
  have hbdd : BddBelow {D : ℝ | 3 < D ∧ ¬ LevelPos k r N D} := ⟨3, fun D hD => hD.1.le⟩
  have h2 : ∀ D : ℝ, Dcrit k r N < D → ¬ LevelPos k r N D := by
    intro D hD hpos
    obtain ⟨D₁, hD₁, hlt⟩ := exists_lt_of_csInf_lt h1 hD
    exact hD₁.2 (levelPos_descend k r N hD₁.1 hlt.le hpos)
  have h3 : ∀ D : ℝ, 3 < D → D ≤ Dcrit k r N → LevelPos k r N D := by
    intro D hD hle
    have hlt : ∀ D₁ : ℝ, 3 < D₁ → D₁ < D → LevelPos k r N D₁ := by
      intro D₁ h31 hD₁
      by_contra hc
      exact absurd (csInf_le hbdd ⟨h31, hc⟩) (not_le.2 (lt_of_lt_of_le hD₁ hle))
    rw [(partial_wave_expansion k r N D hD).2.2.2]
    intro l hl
    have hcont : ContinuousAt (fun D : ℝ => waveCoeff k r N D l) D :=
      (continuousOn_waveCoeff k r N l).continuousAt (Ioi_mem_nhds hD)
    refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio D))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hD)] with D₁ hD₁ h31
    exact ((partial_wave_expansion k r N D₁ h31).2.2.2.1 (hlt D₁ h31 hD₁)) l hl
  refine ⟨h1, h2, h3, fun D D' hD hDD h => levelPos_descend k r N hD hDD h, ?_⟩
  rintro ⟨D, hD, hpos⟩
  have hle : ∀ D : ℝ, LevelPos k r N D → D ≤ Dcrit k r N := fun D h => by
    by_contra hc
    exact h2 D (not_le.1 hc) h
  have h3D : 3 < Dcrit k r N := lt_of_lt_of_le hD (hle D hpos)
  exact ⟨⟨h3D, h3 _ h3D le_rfl⟩, fun D' hD' => hle D' hD'.2⟩

end ClosedStringFourPointPositivity23
