/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.LowDimension
public import ClosedStringFourPointPositivity23.Consequences

/-!
# The largest positive dimension of a level

`Dsup k r N` is the supremum of the `D > 3` in which level `N` is positive. For `k ∈ {1, 2}`, `r ≥ 1` and
every `N ≥ 2r + 1` it is attained and equal to `Dcrit k r N`, since every such level is positive in
dimension 5. So the asymptotic law and the full expansion hold for it too.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics

/-- **The largest positive dimension, all levels.** For `k ∈ {1, 2}`, `r ≥ 1` and every `N ≥ 2r + 1`
the supremum of the `D > 3` in which level `N` is positive is itself such a `D`, so it is the largest
one. It equals the critical dimension `D_N`, which is defined as an infimum, and it is at least 5. -/
theorem largest_dimension (k r N : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r) (hN : 2 * r + 1 ≤ N) :
    IsGreatest {D : ℝ | 3 < D ∧ LevelPos k r N D} (Dsup k r N) ∧
    Dsup k r N = Dcrit k r N ∧ 5 ≤ Dsup k r N := by
  have h := (critical_dimension k r N hk hr hN).2.2.2.2
    ⟨5, by norm_num, positive_up_to_five k r N hr hN 5 (by norm_num) le_rfl⟩
  have e : Dsup k r N = Dcrit k r N := h.csSup_eq
  rw [e]
  exact ⟨h, rfl, h.2 ⟨by norm_num, positive_up_to_five k r N hr hN 5 (by norm_num) le_rfl⟩⟩

/-- The two definitions agree at every level `N ≥ 2r + 1`, so an estimate as `N → ∞` passes from one to
the other. -/
theorem isBigO_Dsup (k r : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r) {f g : ℕ → ℝ}
    (h : (fun N : ℕ => Dcrit k r N - f N) =O[atTop] g) :
    (fun N : ℕ => Dsup k r N - f N) =O[atTop] g := by
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2 * r + 1)] with N hN
  rw [(largest_dimension k r N hk hr hN).2.1]

/-- **The largest positive dimension for Type II closed strings and open superstrings (`r = 1`).** The
largest `D > 3` in which level `N` is positive is `8 (log N + γ) + O(1/log N)` for Type II closed
strings (`k = 2`) and `2 (log N + γ) + 2 + O(1/log N)` for open superstrings (`k = 1`). Both have a full
expansion in inverse powers of `Λ_N = log N + γ`. In each fixed dimension `D > 3` only finitely many
levels `N ≥ 1` are not positive. -/
theorem largest_dimension_superstrings :
    (fun N : ℕ => Dsup 2 1 N - 8 * Lam N) =O[atTop] (fun N : ℕ => 1 / Real.log (N : ℝ)) ∧
    (fun N : ℕ => Dsup 1 1 N - (2 * Lam N + 2)) =O[atTop] (fun N : ℕ => 1 / Real.log (N : ℝ)) ∧
    (∃ a : ℕ → ℝ, ∀ J : ℕ,
      (fun N : ℕ => Dsup 2 1 N - (8 * Lam N + ∑ j ∈ Finset.range (J + 1), a j / Lam N ^ j))
        =O[atTop] (fun N : ℕ => 1 / Lam N ^ (J + 1))) ∧
    (∃ b : ℕ → ℝ, ∀ J : ℕ,
      (fun N : ℕ => Dsup 1 1 N - (2 * Lam N + ∑ j ∈ Finset.range (J + 1), b j / Lam N ^ j))
        =O[atTop] (fun N : ℕ => 1 / Lam N ^ (J + 1))) ∧
    (∀ k : ℕ, k = 1 ∨ k = 2 → ∀ D : ℝ, 3 < D → {N : ℕ | 1 ≤ N ∧ ¬ LevelPos k 1 N D}.Finite) := by
  obtain ⟨h1, h2, ⟨a, ha⟩, ⟨b, hb⟩, h5⟩ := per_level_critical_dimension
  exact ⟨isBigO_Dsup 2 1 (Or.inr rfl) le_rfl h1, isBigO_Dsup 1 1 (Or.inl rfl) le_rfl h2,
    ⟨a, fun J => isBigO_Dsup 2 1 (Or.inr rfl) le_rfl (ha J)⟩,
    ⟨b, fun J => isBigO_Dsup 1 1 (Or.inl rfl) le_rfl (hb J)⟩, h5⟩

/-- **The asymptotic law for the largest positive dimension.** For fixed `r ≥ 1`, as `N → ∞`, the
largest `D > 3` in which level `N` is positive, through the order `1 / Λ_N²`, with error
`O(1 / Λ_N³)`: first for closed strings (`k = 2`), then for open strings (`k = 1`). -/
theorem largest_dimension_asymptotic_law (r : ℕ) (hr : 1 ≤ r) :
    ((fun N : ℕ => Dsup 2 r N -
        (8 * r * Lam N + 4 * zetaVal 2 * r / Lam N +
          (4 * zetaVal 3 * r - 5 * zetaVal 4 * r ^ 2) / Lam N ^ 2))
      =O[atTop] fun N : ℕ => 1 / Lam N ^ 3) ∧
    ((fun N : ℕ => Dsup 1 r N -
        (2 * r * Lam N + 2 + 2 * (zetaVal 2 * r + zetaVal 3 * r ^ 2) / Lam N +
          (4 * zetaVal 3 * r + 5 * zetaVal 4 * r ^ 2 +
            2 * (3 * zetaVal 5 - zetaVal 2 * zetaVal 3) * r ^ 3) / Lam N ^ 2))
      =O[atTop] fun N : ℕ => 1 / Lam N ^ 3) := by
  obtain ⟨h2, h1⟩ := asymptotic_law r hr
  exact ⟨isBigO_Dsup 2 r (Or.inr rfl) hr h2, isBigO_Dsup 1 r (Or.inl rfl) hr h1⟩

/-- **The full expansion of the largest positive dimension.** There are polynomials `A_j` (closed
strings) and `B_j` (open strings) in `r`, with coefficients in the ring generated over `ℚ` by the zeta
values `ζ(2), ζ(3), …`, such that for fixed integers `r ≥ 1` and `J ≥ 0` the largest `D > 3` in which
level `N` is positive is, as `N → ∞`, `8 r Λ_N + ∑_{j=1}^{J} A_j(r) / Λ_N^j` (closed) and
`2 r Λ_N + 2 + ∑_{j=1}^{J} B_j(r) / Λ_N^j` (open), up to `O(1 / Λ_N^{J+1})`. -/
theorem largest_dimension_full_expansion :
    ∃ A B : ℕ → Polynomial ℝ,
      (∀ j i : ℕ, (A j).coeff i ∈ Algebra.adjoin ℚ {z : ℝ | ∃ s : ℕ, 2 ≤ s ∧ z = zetaVal s}) ∧
      (∀ j i : ℕ, (B j).coeff i ∈ Algebra.adjoin ℚ {z : ℝ | ∃ s : ℕ, 2 ≤ s ∧ z = zetaVal s}) ∧
      ∀ r : ℕ, 1 ≤ r → ∀ J : ℕ,
        ((fun N : ℕ => Dsup 2 r N -
            (8 * r * Lam N + ∑ j ∈ Finset.Icc 1 J, (A j).eval (r : ℝ) / Lam N ^ j))
          =O[atTop] fun N : ℕ => 1 / Lam N ^ (J + 1)) ∧
        ((fun N : ℕ => Dsup 1 r N -
            (2 * r * Lam N + 2 + ∑ j ∈ Finset.Icc 1 J, (B j).eval (r : ℝ) / Lam N ^ j))
          =O[atTop] fun N : ℕ => 1 / Lam N ^ (J + 1)) := by
  obtain ⟨A, B, hA, hB, H⟩ := full_expansion
  exact ⟨A, B, hA, hB, fun r hr J => ⟨isBigO_Dsup 2 r (Or.inr rfl) hr (H r hr J).1,
    isBigO_Dsup 1 r (Or.inl rfl) hr (H r hr J).2⟩⟩

end ClosedStringFourPointPositivity23
