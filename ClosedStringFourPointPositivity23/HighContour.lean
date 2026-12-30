/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.HighRecurrence

/-!
# High spins: reduction to contour integrals

For an integer index `lam ≥ 1` the coefficient of an allowed spin is positive as soon as for each
`j` with `1 ≤ j ≤ lam` the contour integral with the factor `(sinh w)^j` is positive on some
contour `Re w = u`, `u > 0`. Let `k ∈ {1, 2}`, `r ≥ 1`, and let `K ≥ 1` be a constant. For all
large `N`, all `1 ≤ j ≤ K Λ_N` and all allowed spins within `k N / 80` of the top spin these
integrals are positive on some contour.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics MeasureTheory

theorem waveCoeff_pos_of_contour (k r N lam l : ℕ) (hlam : 1 ≤ lam) (hl : Allowed k r N l)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ lam → ∃ u : ℝ, 0 < u ∧ 0 < contour k r N j l u) :
    0 < waveCoeff k r N (2 * lam + 3) l := by
  obtain ⟨n, rfl⟩ : ∃ n, lam = n + 1 := ⟨lam - 1, by omega⟩
  have hD : (3 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) + 3 := by
    push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨w, hw, hpos, hrep⟩ := exists_weights n
  have e : waveCoeff k r N (2 * ((n + 1 : ℕ) : ℝ) + 3) l =
      (gegBasis ((n : ℝ) + 1) hn).repr (Q N r ^ k) l := by
    rw [waveCoeff_eq_repr k r N hD]
    congr 3
    push_cast
    ring_nf
  have hd : ∀ j < n + 1, 0 < stepDiff^[j] (fun i => (gegBasis 1 one_pos).repr (Q N r ^ k) i) l := by
    intro j hj
    obtain ⟨u, -, hu⟩ := h (j + 1) (by omega) (by omega)
    rw [contour_eq_circleInt, circleInt_eq, Complex.ofReal_re] at hu
    have hp : 0 < Real.pi / 2 ^ j := by positivity
    exact (mul_pos_iff_of_pos_left hp).1 hu
  rw [e, hrep hn, Finset.sum_range_succ]
  refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j hj => ?_)
    (mul_pos (hpos l) (hd n (by omega)))
  rw [Finset.mem_range] at hj
  exact mul_nonneg ((hw j).nonneg l) (hd j (by omega)).le

theorem contour_pos_small (k r : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r) (K : ℝ) (hK : 1 ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K * Lam N → ∀ l : ℕ, Allowed k r N l →
      ((k * (N + 1 - 2 * r) : ℕ) : ℝ) - l ≤ k * N / 80 →
      ∃ u : ℝ, 0 < u ∧ 0 < contour k r N j l u := by
  have hlog : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) := by
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  have hinv : Tendsto (fun N : ℕ => (K * Real.eulerMascheroniConstant + 2 * r + 3) / (N : ℝ)) atTop
      (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hlim : Tendsto (fun N : ℕ => K * (Real.log N / N) +
      (K * Real.eulerMascheroniConstant + 2 * r + 3) / (N : ℝ)) atTop (𝓝 0) := by
    simpa using (hlog.const_mul K).add hinv
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12)),
    eventually_ge_atTop (2 * r + 1)] with N h1 hN j hj hjK l hl hlN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hjN : (j : ℝ) + 2 * r + 3 ≤ N / 12 := by
    have h2 := mul_lt_mul_of_pos_right h1 hN0
    have h3 : (K * (Real.log N / N) + (K * Real.eulerMascheroniConstant + 2 * r + 3) / (N : ℝ)) * N =
        K * (Real.log N + Real.eulerMascheroniConstant) + 2 * r + 3 := by
      field_simp
      ring
    rw [h3] at h2
    rw [Lam] at hjK
    linarith
  have hk1 : 1 ≤ k := by omega
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkN : (N : ℝ) ≤ k * N := le_mul_of_one_le_left hN0.le hk1'
  obtain ⟨hl1, hl2⟩ := hl
  obtain ⟨q, hq⟩ : ∃ q, k * (N + 1 - 2 * r) - l = 2 * q :=
    ⟨(k * (N + 1 - 2 * r) - l) / 2, by omega⟩
  have hqr : (q : ℝ) ≤ k * N / 160 := by
    have : ((k * (N + 1 - 2 * r) : ℕ) : ℝ) - l = 2 * q := by
      rw [← Nat.cast_sub hl1, hq]; push_cast; ring
    linarith
  refine ⟨1, one_pos, ?_⟩
  rw [contour_eq_coeff k r N j l hl1, hq]
  refine mul_pos (by positivity) ?_
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  exact (growth_of_recurrence (fun q => (topPoly k r N j).coeff (2 * q)) (topLog k r N j) (k * N)
    (topPoly_coeff_zero k r N j) (topLog_one_ge k r N j hk1 hr (by omega) hjN)
    (fun h _ => le_trans (by linarith) (topLog_ge k r N j h hr (by omega)))
    (topPoly_recurrence k r N j) (by positivity) q hqr).1

end ClosedStringFourPointPositivity23
