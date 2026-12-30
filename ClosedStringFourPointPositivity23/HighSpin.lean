/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.Monotone
public import ClosedStringFourPointPositivity23.HighContour
public import ClosedStringFourPointPositivity23.HighSaddle

/-!
# High spins

Let `k ∈ {1, 2}`, `r ≥ 1`, and let `K ≥ 1` be a constant. There is a constant `M` such that for all
large `N` and every real index `0 < λ ≤ K Λ_N` the coefficients of all allowed spins `l ≥ M √N Λ_N`
are positive.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics MeasureTheory

theorem high_spin (k r : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r) (K : ℝ) (hK : 1 ≤ K) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ N : ℕ in atTop, ∀ lam : ℝ, 0 < lam → lam ≤ K * Lam N → ∀ l : ℕ,
      Allowed k r N l → M * √(N : ℝ) * Lam N ≤ l → 0 < waveCoeff k r N (2 * lam + 3) l := by
  obtain ⟨M, hM, hsad⟩ := contour_pos_saddle k r hk hr (K + 1) (by linarith)
  refine ⟨M, hM, ?_⟩
  have hLam : Tendsto Lam atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hsad, contour_pos_small k r hk hr (K + 1) (by linarith),
    hLam.eventually_ge_atTop 1] with N h1 h2 h3 lam hlam hlamK
  have hc1 : 1 ≤ ⌈lam⌉₊ := Nat.one_le_ceil_iff.2 hlam
  have hc2 : (⌈lam⌉₊ : ℝ) ≤ (K + 1) * Lam N := by
    have := Nat.ceil_lt_add_one hlam.le
    linarith
  refine waveCoeff_pos_descend k r N (by linarith) (D' := 2 * (⌈lam⌉₊ : ℝ) + 3)
    (by linarith [Nat.le_ceil lam]) (M * √(N : ℝ) * Lam N) fun l hl hlM => ?_
  refine waveCoeff_pos_of_contour k r N ⌈lam⌉₊ l hc1 hl fun j hj hjl => ?_
  have hjK : (j : ℝ) ≤ (K + 1) * Lam N := le_trans (by exact_mod_cast hjl) hc2
  rcases le_total (((k * (N + 1 - 2 * r) : ℕ) : ℝ) - l) (k * N / 80) with h | h
  · exact h2 j hj hjK l hl h
  · exact h1 j hj hjK l hl hlM h

end ClosedStringFourPointPositivity23
