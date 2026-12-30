/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.Laws
public import ClosedStringFourPointPositivity23.Counting

/-!
# The consequences

The statement for Type II closed strings and open superstrings, the finiteness and the number of the
levels that are not positive in a given dimension, and the critical spin of closed strings.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics


theorem tendsto_Dcrit (k r : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r) :
    Tendsto (fun N : ℕ => Dcrit k r N) atTop atTop := by
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨-, -, -, e2, e1⟩ := leading_law r hr
  rcases hk with rfl | rfl
  · exact e1.symm.tendsto_atTop (hlog.const_mul_atTop (by positivity))
  · exact e2.symm.tendsto_atTop (hlog.const_mul_atTop (by positivity))

theorem not_levelPos_iff (k r N : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r) (hN : 2 * r + 1 ≤ N) (D : ℝ)
    (hD : 3 < D) : ¬ LevelPos k r N D ↔ Dcrit k r N < D := by
  obtain ⟨-, h1, h2, -, -⟩ := critical_dimension k r N hk hr hN
  exact ⟨fun h => not_le.1 fun h' => h (h2 D hD h'), h1 D⟩

theorem finite_violatingLevels (k r : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r) (D : ℝ) (hD : 3 < D) :
    (violatingLevels k r D).Finite := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((tendsto_Dcrit k r hk hr).eventually_ge_atTop D)
  refine (Set.finite_lt_nat B).subset fun N hN => ?_
  by_contra h
  exact absurd ((not_levelPos_iff k r N hk hr hN.1 D hD).1 hN.2) (not_lt.2 (hB N (not_lt.1 h)))

/-- **Consequence 1.** For `k ∈ {1, 2}` and `r ≥ 1`: in every fixed dimension `D > 3` only finitely
many pairs of a level `N ≥ 2r + 1` and an allowed spin have a negative coefficient, and only finitely
many levels are not positive. The infimum of the critical dimensions over all levels `N ≥ 2r + 1` is
attained at some level. -/
theorem finitely_many_violations (k r : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r) :
    (∀ D : ℝ, 3 < D →
      {p : ℕ × ℕ | 2 * r + 1 ≤ p.1 ∧ Allowed k r p.1 p.2 ∧ waveCoeff k r p.1 D p.2 < 0}.Finite ∧
      (violatingLevels k r D).Finite) ∧
    ∃ N₀ : ℕ, 2 * r + 1 ≤ N₀ ∧ ∀ N : ℕ, 2 * r + 1 ≤ N → Dcrit k r N₀ ≤ Dcrit k r N := by
  refine ⟨fun D hD => ⟨?_, finite_violatingLevels k r hk hr D hD⟩, ?_⟩
  · obtain ⟨B, hB⟩ := (finite_violatingLevels k r hk hr D hD).bddAbove
    refine ((Set.finite_Iic B).prod (Set.finite_Iic (k * (B + 1)))).subset fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := hp
    have h4 : p.1 ≤ B := hB ⟨h1, fun h =>
      absurd (((partial_wave_expansion k r p.1 D hD).2.2.2).1 h p.2 h2) (not_le.2 h3)⟩
    exact ⟨h4, h2.1.trans (Nat.mul_le_mul_left k (by omega))⟩
  · obtain ⟨B, hB⟩ := eventually_atTop.1
      ((tendsto_Dcrit k r hk hr).eventually_ge_atTop (Dcrit k r (2 * r + 1)))
    obtain ⟨N₀, h1, h2⟩ := (Finset.Icc (2 * r + 1) (max B (2 * r + 1))).exists_min_image
      (fun N => Dcrit k r N) ⟨2 * r + 1, by simp⟩
    refine ⟨N₀, (Finset.mem_Icc.1 h1).1, fun N hN => ?_⟩
    rcases le_total N (max B (2 * r + 1)) with h | h
    · exact h2 N (Finset.mem_Icc.2 ⟨hN, h⟩)
    · exact (h2 (2 * r + 1) (by simp)).trans (hB N ((le_max_left _ _).trans h))

/-- **Type II closed strings and open superstrings (`r = 1`).** The critical dimension of level `N`
is `8 (log N + γ) + O(1/log N)` for Type II closed strings (`k = 2`) and
`2 (log N + γ) + 2 + O(1/log N)` for open superstrings (`k = 1`). Both have a full expansion in
inverse powers of `Λ_N = log N + γ`. In each fixed dimension `D > 3` only finitely many levels
`N ≥ 1` are not positive. -/
theorem per_level_critical_dimension :
    (fun N : ℕ => Dcrit 2 1 N - 8 * Lam N) =O[atTop] (fun N : ℕ => 1 / Real.log (N : ℝ)) ∧
    (fun N : ℕ => Dcrit 1 1 N - (2 * Lam N + 2)) =O[atTop] (fun N : ℕ => 1 / Real.log (N : ℝ)) ∧
    (∃ a : ℕ → ℝ, ∀ J : ℕ,
      (fun N : ℕ => Dcrit 2 1 N - (8 * Lam N + ∑ j ∈ Finset.range (J + 1), a j / Lam N ^ j))
        =O[atTop] (fun N : ℕ => 1 / Lam N ^ (J + 1))) ∧
    (∃ b : ℕ → ℝ, ∀ J : ℕ,
      (fun N : ℕ => Dcrit 1 1 N - (2 * Lam N + ∑ j ∈ Finset.range (J + 1), b j / Lam N ^ j))
        =O[atTop] (fun N : ℕ => 1 / Lam N ^ (J + 1))) ∧
    (∀ k : ℕ, k = 1 ∨ k = 2 → ∀ D : ℝ, 3 < D → {N : ℕ | 1 ≤ N ∧ ¬ LevelPos k 1 N D}.Finite) := by
  obtain ⟨t2, t1, -, -, -⟩ := leading_law 1 le_rfl
  obtain ⟨A, B, -, -, H⟩ := full_expansion
  have sum_eq : ∀ (c c' : ℕ → ℝ) (x : ℝ) (J : ℕ), (∀ j, c (j + 1) = c' (j + 1)) →
      ∑ j ∈ Finset.range (J + 1), c j / x ^ j = c 0 + ∑ j ∈ Finset.Icc 1 J, c' j / x ^ j := by
    intro c c' x J h
    rw [Finset.sum_range_succ', add_comm, pow_zero, div_one, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h j, add_comm 1 j]
  refine ⟨t2.1.congr_left fun N => ?_, t1.1.congr_left fun N => ?_, ?_, ?_, ?_⟩
  · rw [Lam]; push_cast; ring
  · rw [Lam]; push_cast; ring
  · refine ⟨fun j => if j = 0 then 0 else (A j).eval ((1 : ℕ) : ℝ), fun J => ?_⟩
    refine (H 1 le_rfl J).1.congr_left fun N => ?_
    rw [sum_eq _ (fun j => (A j).eval ((1 : ℕ) : ℝ)) _ _ fun j => by simp]
    simp
  · refine ⟨fun j => if j = 0 then 2 else (B j).eval ((1 : ℕ) : ℝ), fun J => ?_⟩
    refine (H 1 le_rfl J).2.congr_left fun N => ?_
    rw [sum_eq _ (fun j => (B j).eval ((1 : ℕ) : ℝ)) _ _ fun j => by simp]
    simp
    ring
  · intro k hk D hD
    refine (finite_violatingLevels k 1 hk le_rfl D hD).subset fun N hN => ⟨?_, hN.2⟩
    by_contra h
    exact hN.2 (excluded_levels k 1 N hk le_rfl (by have := hN.1; omega) D hD)

/-- **Consequence 2.** For fixed `r ≥ 1` and `k ∈ {1, 2}`, let `V(D)` count the levels
`N ≥ 2r + 1` that are not positive in real dimension `D > 3`. The largest such level is defined
only when `V(D) > 0`, which holds for all sufficiently large `D`. As `D → ∞`, the count and
the largest such level are both equal to
`exp (D/(8r) - γ - 4 ζ(2) r / D + O(1/D²))` for closed strings (`k = 2`) and to
`exp ((D-2)/(2r) - γ - 2 r (ζ(2) + ζ(3) r) / D + O(1/D²))` for open strings (`k = 1`). The four error
terms are `E 0`, `E 1`, `E 2` and `E 3`. -/
theorem counting_violating_levels (r : ℕ) (hr : 1 ≤ r) :
    ∃ E : Fin 4 → ℝ → ℝ, (∀ i, E i =O[atTop] fun D : ℝ => 1 / D ^ 2) ∧
      ∀ᶠ D : ℝ in atTop,
        ((violatingLevels 2 r D).ncard : ℝ) = Real.exp (D / (8 * r) -
          Real.eulerMascheroniConstant - 4 * zetaVal 2 * r / D + E 0 D) ∧
        ((sSup (violatingLevels 2 r D) : ℕ) : ℝ) = Real.exp (D / (8 * r) -
          Real.eulerMascheroniConstant - 4 * zetaVal 2 * r / D + E 1 D) ∧
        ((violatingLevels 1 r D).ncard : ℝ) = Real.exp ((D - 2) / (2 * r) -
          Real.eulerMascheroniConstant - 2 * r * (zetaVal 2 + zetaVal 3 * r) / D + E 2 D) ∧
        ((sSup (violatingLevels 1 r D) : ℕ) : ℝ) = Real.exp ((D - 2) / (2 * r) -
          Real.eulerMascheroniConstant - 2 * r * (zetaVal 2 + zetaVal 3 * r) / D + E 3 D) := by
  obtain ⟨h2, h1⟩ := asymptotic_law r hr
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have z2 := zetaVal_two_pos
  have z3 := zetaVal_three_nonneg
  have cut : ∀ (f : ℕ → ℝ) (g : ℕ → ℝ) (d : ℝ),
      (fun N : ℕ => f N - (g N + d / Lam N ^ 2)) =O[atTop] (fun N : ℕ => 1 / Lam N ^ 3) →
      (fun N : ℕ => f N - g N) =O[atTop] fun N : ℕ => 1 / Lam N ^ 2 := by
    intro f g d h
    have a1 : (fun N : ℕ => 1 / Lam N ^ 3) =O[atTop] fun N : ℕ => 1 / Lam N ^ 2 := by
      simpa only [one_div_pow] using pow_isBigO (show 2 ≤ 3 by norm_num)
    have a2 : (fun N : ℕ => d / Lam N ^ 2) =O[atTop] fun N : ℕ => 1 / Lam N ^ 2 :=
      ((isBigO_refl (fun N : ℕ => 1 / Lam N ^ 2) atTop).const_mul_left d).congr_left fun N => mul_one_div _ _
    refine ((h.trans a1).add a2).congr_left fun N => ?_
    ring
  have hV : ∀ k, k = 1 ∨ k = 2 → ∀ D : ℝ, 3 < D → ∀ N, N ∈ violatingLevels k r D ↔
      2 * r + 1 ≤ N ∧ Dcrit k r N < D := fun k hk D hD N =>
    ⟨fun h => ⟨h.1, (not_levelPos_iff k r N hk hr h.1 D hD).1 h.2⟩,
      fun h => ⟨h.1, (not_levelPos_iff k r N hk hr h.1 D hD).2 h.2⟩⟩
  obtain ⟨E₁, E₂, a1, a2, a3⟩ := counting (fun N => Dcrit 2 r N) (violatingLevels 2 r) (2 * r + 1) (by omega)
    (8 * r) 0 (4 * zetaVal 2 * r) (by positivity) le_rfl (by positivity)
    ((cut _ (fun N => 8 * r * Lam N + 4 * zetaVal 2 * r / Lam N)
      (4 * zetaVal 3 * r - 5 * zetaVal 4 * r ^ 2) (h2.congr_left fun N => by ring)).congr_left
      fun N => by ring) (hV 2 (Or.inr rfl))
  obtain ⟨E₃, E₄, b1, b2, b3⟩ := counting (fun N => Dcrit 1 r N) (violatingLevels 1 r) (2 * r + 1) (by omega)
    (2 * r) 2 (2 * r * (zetaVal 2 + zetaVal 3 * r)) (by positivity) (by norm_num) (by positivity)
    ((cut _ (fun N => 2 * r * Lam N + 2 + 2 * (zetaVal 2 * r + zetaVal 3 * r ^ 2) / Lam N)
      (4 * zetaVal 3 * r + 5 * zetaVal 4 * r ^ 2 + 2 * (3 * zetaVal 5 - zetaVal 2 * zetaVal 3) * r ^ 3)
      (h1.congr_left fun N => by ring)).congr_left fun N => by ring) (hV 1 (Or.inl rfl))
  refine ⟨![E₁, E₂, E₃, E₄], fun i => ?_, ?_⟩
  · fin_cases i
    exacts [a1, a2, b1, b2]
  · filter_upwards [a3, b3] with D ⟨c1, c2⟩ ⟨c3, c4⟩
    rw [sub_zero] at c1 c2
    exact ⟨c1, c2, c3, c4⟩

/-- At the critical dimension some allowed coefficient vanishes, by continuity in `D`. -/
theorem exists_vanishing (k r N : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r) (hN : 2 * r + 1 ≤ N)
    (hD : 3 < Dcrit k r N) : ∃ l : ℕ, Allowed k r N l ∧ waveCoeff k r N (Dcrit k r N) l = 0 := by
  obtain ⟨-, h1, h2, -, -⟩ := critical_dimension k r N hk hr hN
  have h3 := ((partial_wave_expansion k r N _ hD).2.2.2).1 (h2 _ hD le_rfl)
  by_contra hcon
  have h4 : ∀ l, Allowed k r N l → 0 < waveCoeff k r N (Dcrit k r N) l := fun l hl =>
    lt_of_le_of_ne (h3 l hl) fun h => hcon ⟨l, hl, h.symm⟩
  have h5 : ∀ᶠ D in 𝓝 (Dcrit k r N), ∀ l ∈ Finset.range (k * (N + 1 - 2 * r) + 1),
      Allowed k r N l → 0 < waveCoeff k r N D l := by
    rw [Filter.eventually_all_finset]
    intro l _
    by_cases hl : Allowed k r N l
    · filter_upwards [((continuousOn_waveCoeff k r N l).continuousAt (Ioi_mem_nhds hD)).tendsto.eventually_const_lt
        (h4 l hl)] with D h _ using h
    · exact Eventually.of_forall fun D h => absurd h hl
  obtain ⟨D, h6, h7⟩ := ((h5.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (Dcrit k r N) ∈ 𝓝[>] (Dcrit k r N))).exists
  refine h1 D h7 (((partial_wave_expansion k r N D (hD.trans h7)).2.2.2).2 fun l hl => (h6 l ?_ hl).le)
  exact Finset.mem_range.2 (Nat.lt_succ_of_le hl.1)

/-- The sum of the approximate critical point and critical value, to first order. -/
theorem crit_first_order (r : ℕ) (s q : MvPolynomial (Fin 3) ℝ) (T δ : ℝ → ℝ)
    (hq : s = MvPolynomial.C (4 * r * zetaVal 2) * (3 + 2 * MvPolynomial.X 0) + MvPolynomial.X 2 * q)
    (hc : ClosedCrit 3 s T δ) : ∃ K : ℝ, 0 < K ∧ ∀ e : ℝ, 0 < e → e * K ≤ 1 →
      |T e + δ e + 8 * r * zetaVal 2 * e| ≤ K * e ^ 2 := by
  obtain ⟨K₁, h₁, H₁⟩ := hc
  obtain ⟨K₂, h₂, H₂⟩ := eval_bounded 3 (by norm_num) q
  obtain ⟨K₃, h₃, H₃⟩ := eval_bounded 3 (by norm_num) (MvPolynomial.pderiv 0 q)
  have z2 := zetaVal_two_pos
  have r0 : (0 : ℝ) ≤ r := by positivity
  refine ⟨1 + K₁ + (K₁ + 1 + K₃) + (K₁ ^ 2 + K₁ + 8 * r * zetaVal 2 * K₁ + K₂), by positivity,
    fun e e0 he => ?_⟩
  have rz : 0 ≤ r * zetaVal 2 := by positivity
  have e1 : e ≤ 1 := by
    have : 0 ≤ K₁ + (K₁ + 1 + K₃) + (K₁ ^ 2 + K₁ + 8 * r * zetaVal 2 * K₁ + K₂) := by positivity
    nlinarith [mul_nonneg e0.le this]
  have eK : e * K₁ ≤ 1 := by
    have : 0 ≤ 1 + (K₁ + 1 + K₃) + (K₁ ^ 2 + K₁ + 8 * r * zetaVal 2 * K₁ + K₂) := by positivity
    nlinarith [mul_nonneg e0.le this]
  obtain ⟨a1, a2, a3, a4⟩ := H₁ e e0 e1
  have t1 : |T e| ≤ 3 := by rw [abs_le] at a1 ⊢; constructor <;> linarith [a1.1, a1.2]
  have t2 : |δ e| ≤ 3 := by rw [abs_le] at a2 ⊢; constructor <;> linarith [a2.1, a2.2]
  have b2 := H₂ (T e) (δ e) e t1 t2 (by rwa [abs_of_pos e0])
  have b3 := H₃ (T e) (δ e) e t1 t2 (by rwa [abs_of_pos e0])
  have hs : MvPolynomial.eval ![T e, δ e, e] s = 4 * r * zetaVal 2 * (3 + 2 * T e) +
      e * MvPolynomial.eval ![T e, δ e, e] q := by rw [hq]; simp
  have hs' : MvPolynomial.eval ![T e, δ e, e] (MvPolynomial.pderiv 0 s) = 8 * r * zetaVal 2 +
      e * MvPolynomial.eval ![T e, δ e, e] (MvPolynomial.pderiv 0 q) := by
    rw [hq]
    simp [MvPolynomial.pderiv_X, pderiv_two_eq, show MvPolynomial.pderiv (0 : Fin 3) (3 : MvPolynomial (Fin 3) ℝ) = 0 by
      simpa using (MvPolynomial.pderiv (R := ℝ) (0 : Fin 3)).map_natCast 3]
    ring
  rw [hs] at a3
  rw [hs'] at a4
  generalize MvPolynomial.eval ![T e, δ e, e] q = x at *
  generalize MvPolynomial.eval ![T e, δ e, e] (MvPolynomial.pderiv 0 q) = y at *
  generalize T e = T₀ at *
  generalize δ e = δ₀ at *
  have ee : 0 < e ^ 2 := by positivity
  have e4 : e ^ (3 + 1) ≤ e ^ 2 := pow_le_pow_of_le_one e0.le e1 (by norm_num)
  -- first the critical point
  have c1 : |2 * (T₀ + 1) + e * (8 * r * zetaVal 2 + e * y)| ≤ (K₁ + 1) * e ^ 2 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine a4.trans ?_
    calc K₁ * e ^ (3 + 1) ≤ (K₁ + 1) ^ 2 * e ^ (3 + 1) := by gcongr; nlinarith
      _ = _ := by ring
  have c2 : |e * (e * y)| ≤ K₃ * e ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos e0]; nlinarith
  have c3 : |2 * (T₀ + 1 + 4 * r * zetaVal 2 * e)| ≤ (K₁ + 1 + K₃) * e ^ 2 := by
    rw [abs_le] at c1 c2 ⊢; constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]
  -- then the critical value
  have d1 : (T₀ + 1) ^ 2 ≤ K₁ ^ 2 * e ^ 2 := by
    rw [← sq_abs, ← mul_pow]; gcongr
  have d2 : |e * (e * x)| ≤ K₂ * e ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos e0]; nlinarith
  have d3 : |e * (4 * r * zetaVal 2 * (2 * (T₀ + 1)))| ≤ 8 * r * zetaVal 2 * K₁ * e ^ 2 := by
    rw [abs_mul e, abs_mul (4 * r * zetaVal 2), abs_mul 2, abs_of_pos e0,
      abs_of_nonneg (by positivity : 0 ≤ 4 * r * zetaVal 2), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc _ ≤ e * (4 * r * zetaVal 2 * (2 * (K₁ * e))) := by gcongr
      _ = _ := by ring
  have d4 : K₁ * e ^ (3 + 1) ≤ K₁ * e ^ 2 := by gcongr
  have d5 : |δ₀ - 1 + 4 * r * zetaVal 2 * e| ≤ (K₁ ^ 2 + K₁ + 8 * r * zetaVal 2 * K₁ + K₂) * e ^ 2 := by
    have := sq_nonneg (T₀ + 1)
    rw [abs_le] at a3 d2 d3 ⊢
    constructor <;> linarith [a3.1, a3.2, d2.1, d2.2, d3.1, d3.2]
  have d6 : 0 ≤ (1 + K₁) * e ^ 2 := by positivity
  have d7 : 0 ≤ (K₁ + 1 + K₃) * e ^ 2 := by positivity
  rw [abs_le] at c3 d5 ⊢
  constructor <;> linarith [c3.1, c3.2, d5.1, d5.2]

/-- From `Y` to the spin. -/
theorem spin_of_bigY {x z C w η u : ℝ} (z0 : 0 < z) (z1 : 1 ≤ z) (hx : 0 ≤ x) (w0 : 0 ≤ w)
    (h : x ^ 2 = 1 + 2 * w * (1 / z) ^ 2 + η) (hη : |η| ≤ C * (1 / z) ^ 3) (hu : |u| ≤ (1 / z) ^ 3) :
    |x - u - 1 - w * (1 / z) ^ 2| ≤ (C + w ^ 2 + 1) * (1 / z) ^ 3 := by
  have e1 : 1 / z ≤ 1 := by rw [div_le_one z0]; exact z1
  have e0 : 0 < 1 / z := by positivity
  generalize 1 / z = e at *
  have h1 : (x - (1 + w * e ^ 2)) * (x + (1 + w * e ^ 2)) = η - w ^ 2 * e ^ 4 := by
    linear_combination h
  have e4 : e ^ 4 ≤ e ^ 3 := pow_le_pow_of_le_one e0.le e1 (by norm_num)
  have h2 : |x - (1 + w * e ^ 2)| ≤ C * e ^ 3 + w ^ 2 * e ^ 3 := by
    have h3 : 1 ≤ |x + (1 + w * e ^ 2)| := by
      have : 0 ≤ w * e ^ 2 := by positivity
      rw [abs_of_nonneg (by linarith)]; linarith
    calc _ ≤ |x - (1 + w * e ^ 2)| * |x + (1 + w * e ^ 2)| := le_mul_of_one_le_right (abs_nonneg _) h3
      _ = |η - w ^ 2 * e ^ 4| := by rw [← abs_mul, h1]
      _ ≤ |η| + |w ^ 2 * e ^ 4| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (by positivity : 0 ≤ w ^ 2 * e ^ 4)]
        gcongr
  rw [abs_le] at h2 hu ⊢
  constructor <;> linarith [h2.1, h2.2, hu.1, hu.2]

/-- The critical spin, for any approximate critical data of order 3. -/
theorem critical_spin_of (r : ℕ) (hr : 1 ≤ r) (s q : MvPolynomial (Fin 3) ℝ) (T δ : ℝ → ℝ)
    (hs : ClosedPoly r 3 s)
    (hq : s = MvPolynomial.C (4 * r * zetaVal 2) * (3 + 2 * MvPolynomial.X 0) + MvPolynomial.X 2 * q)
    (hc : ClosedCrit 3 s T δ) : ∃ K : ℝ, ∀ᶠ N : ℕ in atTop, ∀ l : ℕ, Allowed 2 r N l →
      waveCoeff 2 r N (Dcrit 2 r N) l = 0 → ∃ ε : ℝ, |ε| ≤ K / Lam N ^ 3 ∧
        (l : ℝ) = 2 * √((r : ℝ) * N) * Lam N * (1 + zetaVal 2 / Lam N ^ 2 + ε) := by
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  have z2 := zetaVal_two_pos
  obtain ⟨A, A0, hA⟩ := closed_zero r hr 3 s T δ hs hc
  obtain ⟨K₁, h₁, H₁⟩ := crit_first_order r s q T δ hq hc
  obtain ⟨C, hC⟩ : ∃ C, C = K₁ + (A + 1) + A := ⟨_, rfl⟩
  have C0 : 0 < C := by rw [hC]; positivity
  refine ⟨C + (4 * zetaVal 2) ^ 2 + 1, ?_⟩
  filter_upwards [hA, eventually_Lam_pow_le 6 (256 * r ^ 2) (by positivity),
    tendsto_Lam.eventually_ge_atTop (max 4 K₁), eventually_ge_atTop (2 * r + 1)]
    with N ⟨lam, hD, lam0, hΔ1, hΔ, hz⟩ hN2 hL hN l hl hw
  rw [hD] at hw
  have ht := hz l hl hw
  have L4 : 4 ≤ Lam N := (le_max_left _ _).trans hL
  have LK : K₁ ≤ Lam N := (le_max_right _ _).trans hL
  have L0 : 0 < Lam N := by linarith
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨z, hzdef⟩ : ∃ z, z = 2 * Lam N := ⟨_, rfl⟩
  rw [← hzdef] at hΔ ht hΔ1
  have z8 : 8 ≤ z := by linarith
  have z0 : 0 < z := by linarith
  have h1 := H₁ (1 / z) (by positivity) (by rw [one_div_mul_eq_div, div_le_one z0]; linarith)
  obtain ⟨t, htdef⟩ : ∃ t, t = lam + 1 / 2 - bigY N lam l / z - r * z := ⟨_, rfl⟩
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ, Δ = 2 * r * z - (lam + 1 / 2) := ⟨_, rfl⟩
  have hlam : lam ≤ 2 * r * z := by linarith [(abs_le.1 hΔ1).1]
  rw [← htdef] at ht
  rw [← hΔdef] at hΔ
  have hY : bigY N lam l = z * (r * z - Δ - t) := by rw [htdef, hΔdef]; field_simp; ring
  obtain ⟨e, he⟩ : ∃ e, e = 1 / z := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ 1 := by rw [he, div_le_one z0]; linarith
  have sN : √((r : ℝ) * N) ^ 2 = r * N := Real.sq_sqrt (by positivity)
  have sN0 : 0 < √((r : ℝ) * N) := Real.sqrt_pos.2 (by positivity)
  rw [← he] at h1 hΔ ht
  generalize T e = T₀ at *
  generalize δ e = D₀ at *
  -- `Y = r z² + 8 r ζ(2) + O(1/z)`
  have s1 : |t - T₀| ≤ (A + 1) * e ^ 2 := by
    refine abs_le_of_sq_le_sq (ht.trans ?_) (by positivity)
    calc A * e ^ (3 + 1) ≤ (A + 1) ^ 2 * e ^ (3 + 1) := by gcongr; nlinarith
      _ = _ := by ring
  have s2 : |Δ - D₀| ≤ A * e ^ 2 := by
    refine hΔ.trans ?_
    gcongr A * ?_
    exact pow_le_pow_of_le_one e0.le e1 (by norm_num)
  have s3 : |Δ + t + 8 * r * zetaVal 2 * e| ≤ C * e ^ 2 := by
    rw [abs_le] at s1 s2 h1 ⊢
    rw [hC]
    constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, h1.1, h1.2]
  have hx2 : (((l : ℝ) + lam) / (√((r : ℝ) * N) * z)) ^ 2 =
      1 + 2 * (4 * zetaVal 2) * (1 / z) ^ 2 + -(e * (Δ + t + 8 * r * zetaVal 2 * e) / r) := by
    have h3 : ((l : ℝ) + lam) ^ 2 = N * (z * (r * z - Δ - t)) := by
      rw [← hY, bigY]; field_simp
    rw [div_pow, h3, mul_pow, sN, he]
    field_simp
    ring
  have hη : |-(e * (Δ + t + 8 * r * zetaVal 2 * e) / r)| ≤ C * (1 / z) ^ 3 := by
    rw [← he, abs_neg, abs_div, abs_mul, abs_of_pos e0, abs_of_pos r0, div_le_iff₀ r0]
    calc _ ≤ e * (C * e ^ 2) := by gcongr
      _ = C * e ^ 3 * 1 := by ring
      _ ≤ _ := by gcongr
  have hu : |lam / (√((r : ℝ) * N) * z)| ≤ (1 / z) ^ 3 := by
    have h2 : 2 * r * z ^ 3 ≤ √((r : ℝ) * N) := by
      refine Real.le_sqrt_of_sq_le ?_
      calc (2 * r * z ^ 3) ^ 2 = 256 * r ^ 2 * Lam N ^ 6 := by rw [hzdef]; ring
        _ ≤ 1 * (N : ℝ) := by rw [one_mul]; exact hN2
        _ ≤ _ := by gcongr
    rw [abs_of_nonneg (by positivity), one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc lam * z ^ 3 ≤ (2 * r * z) * z ^ 3 := by gcongr
      _ = (2 * r * z ^ 3) * z := by ring
      _ ≤ _ := by gcongr
  have fin := spin_of_bigY z0 (by linarith) (by positivity) (by positivity) hx2 hη hu
  refine ⟨(l : ℝ) / (√((r : ℝ) * N) * z) - 1 - zetaVal 2 / Lam N ^ 2, ?_, ?_⟩
  · have e2 : (l : ℝ) / (√((r : ℝ) * N) * z) - 1 - zetaVal 2 / Lam N ^ 2 =
        ((l : ℝ) + lam) / (√((r : ℝ) * N) * z) - lam / (√((r : ℝ) * N) * z) - 1 -
          4 * zetaVal 2 * (1 / z) ^ 2 := by
      rw [add_div, add_sub_cancel_right, hzdef]; field_simp; ring
    rw [e2]
    refine fin.trans ?_
    rw [one_div_pow, mul_one_div]
    have : Lam N ≤ z := by linarith
    gcongr
  · rw [show 1 + zetaVal 2 / Lam N ^ 2 + ((l : ℝ) / (√((r : ℝ) * N) * z) - 1 - zetaVal 2 / Lam N ^ 2) =
      (l : ℝ) / (√((r : ℝ) * N) * z) by ring, hzdef]
    field_simp

/-- **Consequence 3, the critical spin of closed strings (`k = 2`).** For fixed `r ≥ 1` there is a
constant `K` such that for all large `N`, in dimension `D_N`, at least one allowed coefficient
vanishes, and every allowed coefficient that vanishes there has spin
`l = 2 √(r N) Λ_N (1 + ζ(2)/Λ_N² + ε)` with `|ε| ≤ K / Λ_N³`. -/
theorem critical_spin (r : ℕ) (hr : 1 ≤ r) :
    ∃ K : ℝ, ∀ᶠ N : ℕ in atTop,
      (∃ l : ℕ, Allowed 2 r N l ∧ waveCoeff 2 r N (Dcrit 2 r N) l = 0) ∧
      ∀ l : ℕ, Allowed 2 r N l → waveCoeff 2 r N (Dcrit 2 r N) l = 0 →
        ∃ ε : ℝ, |ε| ≤ K / Lam N ^ 3 ∧
          (l : ℝ) = 2 * √((r : ℝ) * N) * Lam N * (1 + zetaVal 2 / Lam N ^ 2 + ε) := by
  obtain ⟨δ, -, H⟩ := closed_formal 3
  obtain ⟨s, q, T, hs, hq, hc⟩ := H r
  obtain ⟨K, hK⟩ := critical_spin_of r hr s q T _ hs hq hc
  refine ⟨K, ?_⟩
  filter_upwards [hK, eventually_ge_atTop (2 * r + 1),
    (tendsto_Dcrit 2 r (Or.inr rfl) hr).eventually_gt_atTop 3] with N h hN hD
  exact ⟨exists_vanishing 2 r N (Or.inr rfl) hr hN hD, h⟩

end ClosedStringFourPointPositivity23
