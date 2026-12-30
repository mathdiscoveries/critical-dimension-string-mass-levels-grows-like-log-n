/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.SignTools
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Counting levels below a dimension

Let `f(N) = m Λ_N + c + a/Λ_N + O(1/Λ_N²)` with `m > 0`, `c ≥ 0`, `a > 0`, and let `n₀ ≥ 1`. For all
sufficiently large `D` the set of `N ≥ n₀` with `f(N) < D` is finite and nonempty. As `D → ∞`,
its size and its largest element are both `exp((D - c)/m - γ - a/D + O(1/D²))`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics


/-- The inverse of `L ↦ m L + c + a/L ± K₁/L²`, up to `O(1/D²)`. -/
theorem level_compare (m c a K₁ : ℝ) (hm : 0 < m) (hc : 0 ≤ c) (ha : 0 < a) (hK : 0 < K₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ D : ℝ in atTop, ∀ L : ℝ, 1 ≤ L →
      (L ≤ (D - c) / m - a / D - K / D ^ 2 → m * L + c + a / L + K₁ / L ^ 2 < D) ∧
      ((D - c) / m - a / D + K / D ^ 2 ≤ L → D ≤ m * L + c + a / L - K₁ / L ^ 2) := by
  obtain ⟨K, hKdef⟩ : ∃ K, K = 2 * a * (c + m * a + 1) + 4 * m * K₁ + 1 := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hKdef]; positivity
  refine ⟨K, K0, ?_⟩
  filter_upwards [eventually_ge_atTop (1 + 2 * (c + a + K₁) + m * K + 4 * m * K₁ / a + 2 * m * a + 2 * (c + m * a) + 2 * m)]
    with D hD L hL
  have q1 : 0 < m * K := by positivity
  have q2 : 0 < 4 * m * K₁ / a := by positivity
  have q3 : 0 < m * a := by positivity
  have D1 : 1 ≤ D := by linarith
  have D0 : 0 < D := by linarith
  have L0 : 0 < L := by linarith
  have aD : a / D ≤ a := div_le_self ha.le D1
  have D2 : D ≤ D ^ 2 := by nlinarith
  have KD : m * (K / D ^ 2) ≤ 1 := by
    rw [mul_div_assoc', div_le_one (by positivity)]; linarith
  have KD0 : 0 < K / D ^ 2 := by positivity
  have aD0 : 0 < a / D := by positivity
  have mc : m * ((D - c) / m) = D - c := by field_simp
  have far : D / (2 * m) ≤ L → K₁ / L ^ 2 ≤ 4 * m ^ 2 * K₁ / D ^ 2 := fun h => by
    rw [div_le_iff₀ (by positivity)] at h
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc K₁ * D ^ 2 ≤ K₁ * (L * (2 * m)) ^ 2 := by gcongr
      _ = _ := by ring
  have key : ∀ s, s = D - m * L → a / L = a * m / D + a * s / (L * D) := by
    rintro s rfl; field_simp; ring
  constructor
  · intro h
    have h1 : m * L ≤ D - c - m * (a / D) - m * (K / D ^ 2) := by
      calc m * L ≤ m * ((D - c) / m - a / D - K / D ^ 2) := by gcongr
        _ = _ := by rw [mul_sub, mul_sub, mc]
    rcases le_or_gt L (D / (2 * m)) with h2 | h2
    · rw [le_div_iff₀ (by positivity)] at h2
      have h3 : a / L ≤ a := div_le_self ha.le hL
      have h4 : K₁ / L ^ 2 ≤ K₁ := div_le_self hK.le (one_le_pow₀ hL)
      linarith
    · have h3 := far h2.le
      obtain ⟨s, hs⟩ : ∃ s, s = D - m * L := ⟨_, rfl⟩
      have h4 := key s hs
      rw [div_lt_iff₀ (by positivity)] at h2
      have s1 : c + m * (a / D) + m * (K / D ^ 2) ≤ s := by linarith
      have mp1 := mul_pos hm aD0
      have mp2 := mul_pos hm KD0
      have s0 : 0 < s := by linarith
      have h5 : a * s / (L * D) ≤ s * (2 * m * a / D ^ 2) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        calc a * s * D ^ 2 = a * s * D * D := by ring
          _ ≤ a * s * D * (L * (2 * m)) := by gcongr
          _ = _ := by ring
      have h6 : 2 * m * a / D ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have h7 : (s - (c + m * (a / D) + m * (K / D ^ 2))) * (1 - 2 * m * a / D ^ 2) ≥ 0 :=
        mul_nonneg (by linarith) (by linarith)
      have h8 : (c + m * (a / D) + m * (K / D ^ 2)) * (2 * m * a / D ^ 2) ≤
          (c + m * a + 1) * (2 * m * a / D ^ 2) := by gcongr
      have h9 : m * (K / D ^ 2) = (c + m * a + 1) * (2 * m * a / D ^ 2) + 4 * m ^ 2 * K₁ / D ^ 2 + m / D ^ 2 := by
        rw [hKdef]; field_simp
      have h10 : 0 < m / D ^ 2 := by positivity
      have h11 : a * m / D = m * (a / D) := by ring
      rw [h4, h11]
      linarith only [h3, h5, h7, h8, h9, h10, hs]
  · intro h
    have h1 : D - c - m * (a / D) + m * (K / D ^ 2) ≤ m * L := by
      calc _ = m * ((D - c) / m - a / D + K / D ^ 2) := by rw [mul_add, mul_sub, mc]
        _ ≤ m * L := by gcongr
    have mp1 : m * (a / D) ≤ m * a := by gcongr
    have mp2 := mul_pos hm KD0
    have h2 : D / (2 * m) ≤ L := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h3 := far h2
    obtain ⟨s, hs⟩ : ∃ s, s = D - m * L := ⟨_, rfl⟩
    have h4 := key s hs
    have h11 : a * m / D = m * (a / D) := by ring
    have h12 : 4 * m ^ 2 * K₁ / D ^ 2 ≤ m * (K / D ^ 2) := by
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [hKdef]
      have : 0 ≤ m * (2 * a * (c + m * a + 1) + 1) := by positivity
      linarith only [this]
    rw [h4, h11]
    rcases le_or_gt 0 s with s0 | s0
    · have : 0 ≤ a * s / (L * D) := by positivity
      linarith only [this, h3, h12, h1, hs]
    · have h13 : 4 * m ^ 2 * K₁ / D ^ 2 ≤ m * (a / D) := by
        have : 4 * m * K₁ / a ≤ D := by linarith
        rw [div_le_iff₀ ha] at this
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) D0]
        calc 4 * m ^ 2 * K₁ * D = m * (4 * m * K₁) * D := by ring
          _ ≤ m * (D * a) * D := by gcongr
          _ = _ := by ring
      have h14 : a / (L * D) ≤ 1 := by
        rw [div_le_one (by positivity)]
        rw [div_le_iff₀ (by positivity)] at h2
        have : 2 * m * a ≤ 2 * m * (L * D) := by
          calc 2 * m * a ≤ D * 1 := by linarith
            _ ≤ (L * (2 * m)) * D := by gcongr
            _ = _ := by ring
        exact le_of_mul_le_mul_left this (by positivity)
      have h15 : a * s / (L * D) = a / (L * D) * s := by ring
      have h16 : s ≤ a / (L * D) * s := by nlinarith
      rw [h15]
      linarith only [h16, h13, h3, hs, hc]

theorem exp_neg_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : Real.exp (-u) ≤ 1 - u / 2 := by
  have h2 := Real.add_one_le_exp u
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos u)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - u / 2) (by linarith : 0 ≤ Real.exp u - (u + 1))]

theorem counting (f : ℕ → ℝ) (V : ℝ → Set ℕ) (n₀ : ℕ) (h₀ : 1 ≤ n₀) (m c a : ℝ) (hm : 0 < m) (hc : 0 ≤ c)
    (ha : 0 < a) (hf : (fun N : ℕ => f N - (m * Lam N + c + a / Lam N)) =O[atTop] fun N : ℕ => 1 / Lam N ^ 2)
    (hV : ∀ D : ℝ, 3 < D → ∀ N, N ∈ V D ↔ n₀ ≤ N ∧ f N < D) :
    ∃ E₁ E₂ : ℝ → ℝ, (E₁ =O[atTop] fun D : ℝ => 1 / D ^ 2) ∧ (E₂ =O[atTop] fun D : ℝ => 1 / D ^ 2) ∧
      ∀ᶠ D : ℝ in atTop,
        ((V D).ncard : ℝ) = Real.exp ((D - c) / m - Real.eulerMascheroniConstant - a / D + E₁ D) ∧
        ((sSup (V D) : ℕ) : ℝ) = Real.exp ((D - c) / m - Real.eulerMascheroniConstant - a / D + E₂ D) := by
  obtain ⟨K₁, hK₁, hb⟩ := hf.exists_pos
  obtain ⟨K, K0, hcmp⟩ := level_compare m c a K₁ hm hc ha hK₁
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hb.bound.and (tendsto_Lam.eventually_ge_atTop 1))
  set P : ℝ → ℝ := fun D => (D - c) / m - Real.eulerMascheroniConstant - a / D with hP
  -- the main estimate for both quantities
  have main : ∀ᶠ D : ℝ in atTop,
      (Real.exp (P D - (K + 1) / D ^ 2) ≤ ((V D).ncard : ℝ) ∧ ((V D).ncard : ℝ) ≤ Real.exp (P D + K / D ^ 2)) ∧
      (Real.exp (P D - (K + 1) / D ^ 2) ≤ ((sSup (V D) : ℕ) : ℝ) ∧
        ((sSup (V D) : ℕ) : ℝ) ≤ Real.exp (P D + K / D ^ 2)) := by
    have grow : ∀ᶠ D : ℝ in atTop, (2 * m) ^ 2 * (2 * (n₀ + N₁ + 1)) * D ^ 2 ≤ (2 * m) ^ 2 * Real.exp (D / (2 * m)) := by
      have h1 := (Real.tendsto_exp_div_pow_atTop 2).comp
        (tendsto_id.atTop_div_const (by positivity : 0 < 2 * m))
      filter_upwards [h1.eventually_ge_atTop ((2 * m) ^ 2 * (2 * (n₀ + N₁ + 1))), eventually_gt_atTop 0] with D h2 D0
      simp only [Function.comp, id] at h2
      rw [le_div_iff₀ (by positivity)] at h2
      calc _ = (2 * m) ^ 2 * ((2 * m) ^ 2 * (2 * (n₀ + N₁ + 1)) * (D / (2 * m)) ^ 2) := by field_simp
        _ ≤ _ := by gcongr
    filter_upwards [hcmp, grow, eventually_gt_atTop 3,
      eventually_ge_atTop (2 * m * (c / m + Real.eulerMascheroniConstant + a + K)),
      eventually_gt_atTop (∑ N ∈ Finset.range N₁, |f N|)] with D hD hg D3 hDm hDf
    have D0 : 0 < D := by linarith
    have D1 : 1 ≤ D ^ 2 := one_le_pow₀ (by linarith)
    have hP1 : D / (2 * m) ≤ P D - K / D ^ 2 := by
      have e1 : K / D ^ 2 ≤ K := div_le_self K0.le D1
      have e2 : a / D ≤ a := div_le_self ha.le (by linarith)
      have e3 : (c / m + Real.eulerMascheroniConstant + a + K) ≤ D / (2 * m) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have e4 : (D - c) / m = D / (2 * m) + D / (2 * m) - c / m := by field_simp; ring
      rw [hP]; simp only; rw [e4]; linarith
    have hx : 2 * (n₀ + N₁ + 1) * D ^ 2 ≤ Real.exp (P D - K / D ^ 2) := by
      have : 2 * (n₀ + N₁ + 1) * D ^ 2 ≤ Real.exp (D / (2 * m)) := by
        have h0 : 0 < (2 * m) ^ 2 := by positivity
        refine le_of_mul_le_mul_left ?_ h0
        rw [← mul_assoc]; exact hg
      exact this.trans (Real.exp_le_exp.2 hP1)
    obtain ⟨x, hxdef⟩ : ∃ x, x = Real.exp (P D - K / D ^ 2) := ⟨_, rfl⟩
    obtain ⟨y, hydef⟩ : ∃ y, y = Real.exp (P D + K / D ^ 2) := ⟨_, rfl⟩
    have n0' : (0 : ℝ) ≤ n₀ := by positivity
    have N1' : (0 : ℝ) ≤ N₁ := by positivity
    rw [← hxdef] at hx
    have hx1 : 2 * ((n₀ : ℝ) + N₁ + 1) ≤ x := by nlinarith
    have hxy : x ≤ y := by
      rw [hxdef, hydef]; refine Real.exp_le_exp.2 ?_
      have : 0 < K / D ^ 2 := by positivity
      linarith
    have low : Real.exp (P D - (K + 1) / D ^ 2) ≤ x - n₀ := by
      have e1 : P D - (K + 1) / D ^ 2 = (P D - K / D ^ 2) + -(1 / D ^ 2) := by ring
      rw [e1, Real.exp_add, ← hxdef]
      have e2 := exp_neg_le (u := 1 / D ^ 2) (by positivity) (by rw [div_le_one (by positivity)]; exact D1)
      have x0 : 0 < x := by linarith
      have e3 : (n₀ : ℝ) ≤ x * (1 / D ^ 2 / 2) := by
        rw [div_div, mul_one_div, le_div_iff₀ (by positivity)]
        nlinarith
      calc x * Real.exp (-(1 / D ^ 2)) ≤ x * (1 - 1 / D ^ 2 / 2) := by gcongr
        _ ≤ _ := by linarith
    -- members and non-members
    have mem : ∀ N : ℕ, n₀ ≤ N → (N : ℝ) ≤ x → N ∈ V D := by
      intro N h1 h2
      rw [hV D D3]
      refine ⟨h1, ?_⟩
      rcases lt_or_ge N N₁ with h3 | h3
      · refine lt_of_le_of_lt ?_ hDf
        exact (le_abs_self _).trans (Finset.single_le_sum (f := fun N => |f N|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 h3))
      · obtain ⟨h4, h5⟩ := hN₁ N h3
        have L0 : 0 < Lam N := by linarith
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), mul_one_div] at h4
        have h6 : Lam N ≤ (D - c) / m - a / D - K / D ^ 2 := by
          have : Real.log N ≤ P D - K / D ^ 2 := by
            rw [Real.log_le_iff_le_exp (by exact_mod_cast (by omega : 0 < N)), ← hxdef]; exact h2
          rw [Lam]; simp only [hP] at this; linarith
        linarith [(hD _ h5).1 h6, (abs_le.1 h4).2]
    have nonmem : ∀ N : ℕ, N ∈ V D → (N : ℝ) ≤ y := by
      intro N h1
      rw [hV D D3] at h1
      by_contra h2
      rw [not_le] at h2
      have h3 : N₁ ≤ N := by
        have : (N₁ : ℝ) ≤ N := by linarith
        exact_mod_cast this
      obtain ⟨h4, h5⟩ := hN₁ N h3
      have L0 : 0 < Lam N := by linarith
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), mul_one_div] at h4
      have h6 : (D - c) / m - a / D + K / D ^ 2 ≤ Lam N := by
        have : P D + K / D ^ 2 ≤ Real.log N := by
          rw [Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < N)), ← hydef]; exact h2.le
        rw [Lam]; simp only [hP] at this; linarith
      linarith [(hD _ h5).2 h6, (abs_le.1 h4).1, h1.2]
    have x0 : 0 ≤ x := by linarith
    have y0 : 0 ≤ y := by linarith
    have fl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le x0
    have fl' : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    have n0f : n₀ ≤ ⌊x⌋₊ := Nat.le_floor (by linarith)
    have sub1 : (↑(Finset.Icc n₀ ⌊x⌋₊) : Set ℕ) ⊆ V D := fun N hN => by
      rw [Finset.coe_Icc, Set.mem_Icc] at hN
      exact mem N hN.1 (le_trans (by exact_mod_cast hN.2) fl)
    have sub2 : V D ⊆ ↑(Finset.Icc 1 ⌊y⌋₊) := fun N hN => by
      rw [Finset.coe_Icc, Set.mem_Icc]
      exact ⟨h₀.trans ((hV D D3 N).1 hN).1, Nat.le_floor (nonmem N hN)⟩
    have fin : (V D).Finite := (Finset.finite_toSet _).subset sub2
    rw [← hydef]
    refine ⟨⟨low.trans ?_, ?_⟩, ⟨low.trans ?_, ?_⟩⟩
    · have h1 := Set.ncard_le_ncard sub1 fin
      rw [Set.ncard_coe_finset, Nat.card_Icc] at h1
      have h2 : ⌊x⌋₊ + 1 ≤ (V D).ncard + n₀ := by omega
      have h3 : (⌊x⌋₊ : ℝ) + 1 ≤ (V D).ncard + n₀ := by exact_mod_cast h2
      linarith
    · have h1 := Set.ncard_le_ncard sub2 (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset, Nat.card_Icc] at h1
      have h2 : ((V D).ncard : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast (by omega : (V D).ncard ≤ ⌊y⌋₊)
      exact h2.trans (Nat.floor_le y0)
    · have h1 : ⌊x⌋₊ ≤ sSup (V D) := le_csSup fin.bddAbove (sub1 (by simp [n0f]))
      have h2 : (⌊x⌋₊ : ℝ) ≤ (sSup (V D) : ℕ) := by exact_mod_cast h1
      have h3 : (1 : ℝ) ≤ n₀ := by exact_mod_cast h₀
      linarith
    · exact nonmem _ (Nat.sSup_mem ⟨_, sub1 (by simp [n0f] : ⌊x⌋₊ ∈ _)⟩ fin.bddAbove)
  -- the error terms
  have fin : ∀ g : ℝ → ℝ, (∀ᶠ D : ℝ in atTop, Real.exp (P D - (K + 1) / D ^ 2) ≤ g D ∧ g D ≤ Real.exp (P D + K / D ^ 2)) →
      ((fun D => Real.log (g D) - P D) =O[atTop] fun D : ℝ => 1 / D ^ 2) ∧
        ∀ᶠ D : ℝ in atTop, g D = Real.exp (P D + (Real.log (g D) - P D)) := by
    intro g hg
    refine ⟨IsBigO.of_bound (K + 1) ?_, ?_⟩
    · filter_upwards [hg, eventually_gt_atTop 0] with D ⟨h1, h2⟩ D0
      have g0 : 0 < g D := (Real.exp_pos _).trans_le h1
      have h3 := (Real.le_log_iff_exp_le g0).2 h1
      have h4 := (Real.log_le_iff_le_exp g0).2 h2
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), mul_one_div, abs_le]
      have h5 : K / D ^ 2 ≤ (K + 1) / D ^ 2 := by gcongr; linarith
      constructor <;> linarith
    · filter_upwards [hg] with D ⟨h1, _⟩
      rw [add_sub_cancel, Real.exp_log ((Real.exp_pos _).trans_le h1)]
  obtain ⟨a1, a2⟩ := fin _ (main.mono fun D h => h.1)
  obtain ⟨b1, b2⟩ := fin _ (main.mono fun D h => h.2)
  exact ⟨_, _, a1, b1, a2.and b2⟩

end ClosedStringFourPointPositivity23
