/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.SignReal
public import ClosedStringFourPointPositivity23.SignTools
public import ClosedStringFourPointPositivity23.HighSpin
public import ClosedStringFourPointPositivity23.KeyExpansion
public import ClosedStringFourPointPositivity23.FormalExpansion

/-!
# Closed strings: the sign of every coefficient

Closed strings, `k = 2`, with `r ≥ 1` and `N` large. Let `z = 2Λ_N`, `b = λ + 1/2`, `Δ = 2rz - b`,
`t = b - Y/z - rz`, and assume `|Δ - 1| ≤ 1`. The coefficient of an allowed spin is positive unless
`l ≤ M √N Λ_N` and `|t| ≤ 4`. In that case a positive multiple of it differs from `(t - T)² + (Δ -
δ)` by at most `(t - T)²/2 + |Δ - δ|/4` plus a constant times `z^{-(I+1)}`, where `T`, `δ` are
approximate critical data of order `I`. So the critical dimension is `2 (2rz - δ) + 2` up to
`O(z^{-(I+1)})`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics


/-- The Taylor estimate at the approximate critical point. -/
theorem closed_quad (I : ℕ) (s : MvPolynomial (Fin 3) ℝ) (T δ : ℝ → ℝ) (hc : ClosedCrit I s T δ) :
    ∃ K E : ℝ, 0 < K ∧ 0 < E ∧ E ≤ 1 ∧ ∀ e : ℝ, 0 < e → e ≤ E → |T e| ≤ 2 ∧ |δ e - 1| ≤ 1 / 2 ∧
      ∀ t Δ : ℝ, |t| ≤ 4 → |Δ| ≤ 4 →
        |(t + 1) ^ 2 + Δ - 1 + e * MvPolynomial.eval ![t, Δ, e] s - ((t - T e) ^ 2 + (Δ - δ e))| ≤
          (t - T e) ^ 2 / 2 + |Δ - δ e| / 4 + K * e ^ (I + 1) := by
  obtain ⟨K₁, h₁, H₁⟩ := hc
  obtain ⟨K₂, h₂, H₂⟩ := eval_taylor 4 (by norm_num) s
  refine ⟨2 * K₁, min 1 (min (1 / (2 * K₁)) (1 / (4 * K₂))), by positivity, by positivity,
    min_le_left _ _, fun e e0 he => ?_⟩
  simp only [le_min_iff] at he
  obtain ⟨e1, e2, e3⟩ := he
  rw [le_div_iff₀ (by positivity)] at e2 e3
  obtain ⟨a1, a2, a3, a4⟩ := H₁ e e0 e1
  have hT : |T e| ≤ 2 := by
    rw [abs_le] at a1 ⊢; constructor <;> linarith [a1.1, a1.2]
  have hδ : |δ e - 1| ≤ 1 / 2 := by linarith
  refine ⟨hT, hδ, fun t Δ ht hΔ => ?_⟩
  obtain ⟨-, -, b3⟩ := H₂ t (T e) Δ (δ e) e ht (by linarith) hΔ
    (by rw [abs_le] at hδ ⊢; constructor <;> linarith [hδ.1, hδ.2]) (by rw [abs_of_pos e0]; linarith)
  generalize MvPolynomial.eval ![T e, δ e, e] s = S₀ at *
  generalize MvPolynomial.eval ![T e, δ e, e] (MvPolynomial.pderiv 0 s) = S₁ at *
  generalize MvPolynomial.eval ![t, Δ, e] s = S at *
  generalize T e = T₀ at *
  generalize δ e = δ₀ at *
  have key : (t + 1) ^ 2 + Δ - 1 + e * S - ((t - T₀) ^ 2 + (Δ - δ₀)) =
      ((T₀ + 1) ^ 2 + δ₀ - 1 + e * S₀) + (2 * (T₀ + 1) + e * S₁) * (t - T₀) +
        e * (S - S₀ - S₁ * (t - T₀)) := by ring
  rw [key]
  have c1 : |(2 * (T₀ + 1) + e * S₁) * (t - T₀)| ≤ K₁ * e ^ (I + 1) + (t - T₀) ^ 2 / 4 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((2 * (T₀ + 1) + e * S₁) - (t - T₀) / 2),
      sq_nonneg ((2 * (T₀ + 1) + e * S₁) + (t - T₀) / 2)]
  have c2 : |e * (S - S₀ - S₁ * (t - T₀))| ≤ ((t - T₀) ^ 2 + |Δ - δ₀|) / 4 := by
    rw [abs_mul, abs_of_pos e0]
    calc e * |S - S₀ - S₁ * (t - T₀)| ≤ e * (K₂ * ((t - T₀) ^ 2 + |Δ - δ₀|)) := by gcongr
      _ = (e * (4 * K₂)) * ((t - T₀) ^ 2 + |Δ - δ₀|) / 4 := by ring
      _ ≤ 1 * ((t - T₀) ^ 2 + |Δ - δ₀|) / 4 := by gcongr
      _ = _ := by ring
  refine (abs_add_le _ _).trans ?_
  have := abs_add_le ((T₀ + 1) ^ 2 + δ₀ - 1 + e * S₀) ((2 * (T₀ + 1) + e * S₁) * (t - T₀))
  linarith

/-- The coefficients of low spins near the critical one. -/
theorem closed_near (r : ℕ) (hr : 1 ≤ r) (M : ℝ) (hM : 0 < M) (I : ℕ) (s : MvPolynomial (Fin 3) ℝ)
    (T δ : ℝ → ℝ) (hs : ClosedPoly r I s) (hc : ClosedCrit I s T δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, |T (1 / (2 * Lam N))| ≤ 2 ∧ |δ (1 / (2 * Lam N)) - 1| ≤ 1 / 2 ∧
      ∀ lam : ℝ, |2 * r * (2 * Lam N) - (lam + 1 / 2) - 1| ≤ 1 → ∀ l : ℕ, Allowed 2 r N l →
        (l : ℝ) ≤ M * √(N : ℝ) * Lam N →
        |lam + 1 / 2 - bigY N lam l / (2 * Lam N) - r * (2 * Lam N)| ≤ 4 →
        ∃ κ : ℝ, 0 < κ ∧ |κ * waveCoeff 2 r N (2 * lam + 3) l -
          ((lam + 1 / 2 - bigY N lam l / (2 * Lam N) - r * (2 * Lam N) - T (1 / (2 * Lam N))) ^ 2 +
            (2 * r * (2 * Lam N) - (lam + 1 / 2) - δ (1 / (2 * Lam N))))| ≤
          (lam + 1 / 2 - bigY N lam l / (2 * Lam N) - r * (2 * Lam N) - T (1 / (2 * Lam N))) ^ 2 / 2 +
            |2 * r * (2 * Lam N) - (lam + 1 / 2) - δ (1 / (2 * Lam N))| / 4 +
            K * (1 / (2 * Lam N)) ^ (I + 1) := by
  obtain ⟨K₁, E, h₁, E0, E1, H₁⟩ := closed_quad I s T δ hc
  obtain ⟨K₂, h₂, H₂⟩ := key_expansion 2 r (Or.inr rfl) hr M hM (I + 3)
  refine ⟨K₁ + K₂ * 2 ^ (I + 3), by positivity, ?_⟩
  filter_upwards [H₂, tendsto_Lam.eventually_ge_atTop (max 4 (1 / (2 * E)))] with N H₂ hL
  have L4 : 4 ≤ Lam N := (le_max_left _ _).trans hL
  have L0 : 0 < Lam N := by linarith
  have eE : 1 / (2 * Lam N) ≤ E := by
    have := (le_max_right _ _).trans hL
    rw [div_le_iff₀ (by positivity)] at this ⊢; linarith
  obtain ⟨q1, q2, q3⟩ := H₁ (1 / (2 * Lam N)) (by positivity) eE
  refine ⟨q1, q2, fun lam hlam l hl hl2 ht => ?_⟩
  have z0 : 0 < 2 * Lam N := by positivity
  obtain ⟨κ, κ0, hκ⟩ := H₂ lam (by
    push_cast
    rw [abs_le] at hlam ⊢; constructor <;> linarith [hlam.1, hlam.2]) l hl hl2
  have h3 := hκ r (by
    push_cast
    have e1 : (r : ℝ) - ((lam + 1 / 2) / (2 * Lam N) - bigY N lam l / (2 * Lam N) ^ 2) =
      -((lam + 1 / 2 - bigY N lam l / (2 * Lam N) - r * (2 * Lam N)) / (2 * Lam N)) := by
        field_simp; ring
    rw [e1, abs_neg, abs_div, abs_of_pos z0]
    have h5 : √(Lam N) ^ 2 = Lam N := Real.sq_sqrt L0.le
    have h6 : 2 ≤ √(Lam N) := Real.le_sqrt_of_sq_le (by linarith)
    rw [div_le_div_iff₀ z0 (by positivity)]
    calc _ ≤ 4 * √(Lam N) := by gcongr
      _ ≤ _ := by nlinarith)
  have h4 := hs (lam + 1 / 2) (bigY N lam l) (2 * Lam N) z0
  have h5 := q3 (lam + 1 / 2 - bigY N lam l / (2 * Lam N) - r * (2 * Lam N))
    (2 * r * (2 * Lam N) - (lam + 1 / 2)) ht (by
      rw [abs_le] at hlam ⊢; constructor <;> linarith [hlam.1, hlam.2])
  simp only [Nat.cast_ofNat, sub_self] at h3
  rw [← h4] at h5
  refine ⟨(2 * Lam N) ^ 2 * κ, by positivity, ?_⟩
  set S := ∑ n ∈ Finset.range (2 * (I + 3)), gc 2 n 0 * mom (lam + 1 / 2) (bigY N lam l) r (2 * Lam N) n
  set w := waveCoeff 2 r N (2 * lam + 3) l
  have h6 : |(2 * Lam N) ^ 2 * κ * w - (2 * Lam N) ^ 2 * S| ≤ K₂ * 2 ^ (I + 3) * (1 / (2 * Lam N)) ^ (I + 1) := by
    rw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (2 * Lam N) ^ 2)]
    calc _ ≤ (2 * Lam N) ^ 2 * (K₂ / Lam N ^ (I + 3)) := by gcongr
      _ = _ := by
        rw [one_div, inv_pow, mul_pow 2 (Lam N) (I + 1)]
        field_simp
        ring
  have h7 := abs_sub_le ((2 * Lam N) ^ 2 * κ * w) ((2 * Lam N) ^ 2 * S)
    ((lam + 1 / 2 - bigY N lam l / (2 * Lam N) - r * (2 * Lam N) - T (1 / (2 * Lam N))) ^ 2 +
            (2 * r * (2 * Lam N) - (lam + 1 / 2) - δ (1 / (2 * Lam N))))
  rw [add_mul]
  linarith

/-- Away from the critical spin all allowed coefficients are positive. -/
theorem closed_alternative (r : ℕ) (hr : 1 ≤ r) :
    ∃ M : ℝ, 4 * r ≤ M ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lam : ℝ, |2 * r * (2 * Lam N) - (lam + 1 / 2) - 1| ≤ 1 → ∀ l : ℕ, Allowed 2 r N l →
        0 < waveCoeff 2 r N (2 * lam + 3) l ∨ ((l : ℝ) ≤ M * √(N : ℝ) * Lam N ∧
          |lam + 1 / 2 - bigY N lam l / (2 * Lam N) - r * (2 * Lam N)| ≤ 4) := by
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨M₀, h₀, H₀⟩ := high_spin 2 r (Or.inr rfl) hr (4 * r) (by linarith)
  set M : ℝ := M₀ + 4 * r with hM
  have M0 : 0 < M := by positivity
  obtain ⟨K, hK, H₁⟩ := key_expansion 2 r (Or.inr rfl) hr M M0 3
  set R : ℝ := 3 * r + 1 + (M + 1) ^ 2 with hR
  have R1 : 1 ≤ R := by rw [hR]; nlinarith [sq_nonneg (M + 1)]
  obtain ⟨Z, Z1, H₂⟩ := closed_far_sum r R R1 (K * 8) (by positivity)
  refine ⟨M, by linarith, ?_⟩
  filter_upwards [H₀, H₁, eventually_bigY_le (4 * r) M, tendsto_Lam.eventually_ge_atTop (max 1 Z)]
    with N H₀ H₁ H₃ hL lam hlam l hl
  have L1 : 1 ≤ Lam N := (le_max_left _ _).trans hL
  have LZ : Z ≤ Lam N := (le_max_right _ _).trans hL
  have L0 : 0 < Lam N := by linarith
  have hlam' := abs_le.1 hlam
  have rL : Lam N ≤ r * Lam N := by nlinarith
  have lam0 : 0 < lam := by linarith [hlam'.1, hlam'.2]
  have lam1 : lam ≤ 4 * r * Lam N := by linarith [hlam'.1, hlam'.2]
  by_cases hl2 : (l : ℝ) ≤ M * √(N : ℝ) * Lam N
  swap
  · left
    refine H₀ lam lam0 lam1 l hl (le_trans ?_ (not_le.1 hl2).le)
    gcongr; linarith
  by_cases ht : |lam + 1 / 2 - bigY N lam l / (2 * Lam N) - r * (2 * Lam N)| ≤ 4
  · exact Or.inr ⟨hl2, ht⟩
  left
  obtain ⟨Y0, Y1⟩ := H₃ lam l lam0.le lam1 hl2
  obtain ⟨κ, κ0, hκ⟩ := H₁ lam (by
    push_cast
    rw [abs_le]; constructor <;> linarith [hlam'.1, hlam'.2]) l hl hl2
  have h1 := hκ ((lam + 1 / 2) / (2 * Lam N) - bigY N lam l / (2 * Lam N) ^ 2) (by
    push_cast; rw [sub_self, abs_zero]; positivity)
  have h2 := H₂ (2 * Lam N) (by linarith) (lam + 1 / 2) (bigY N lam l) (by linarith [hlam'.1])
    (by linarith [hlam'.2]) (not_le.1 ht).le (by
      have e1 : 0 ≤ bigY N lam l / (2 * Lam N) ^ 2 := by positivity
      have e2 : bigY N lam l / (2 * Lam N) ^ 2 ≤ (M + 1) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [mul_pos (pow_pos (by linarith : 0 < M + 1) 2) (pow_pos L0 2)]
      have e3 : 0 ≤ (lam + 1 / 2) / (2 * Lam N) := by positivity
      have e4 : (lam + 1 / 2) / (2 * Lam N) ≤ 2 * r + 1 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      rw [abs_le, hR]
      constructor <;> linarith)
  simp only [Nat.cast_ofNat] at h1
  have e5 : K * 8 / (2 * Lam N) ^ 3 = K / Lam N ^ 3 := by field_simp; ring
  rw [e5] at h2
  exact pos_of_mul_pos_right (by linarith [(abs_le.1 h1).1] : 0 < κ * _) κ0.le

/-- An allowed spin whose `t` is close to a given `τ`; needed for a negative coefficient above the threshold. -/
theorem exists_even_spin (r : ℕ) (hr : 1 ≤ r) : ∀ᶠ N : ℕ in atTop,
    ∀ lam τ : ℝ, |2 * r * (2 * Lam N) - (lam + 1 / 2) - 1| ≤ 1 → |τ| ≤ 2 →
      ∃ l : ℕ, Allowed 2 r N l ∧ (l : ℝ) ≤ 4 * r * √(N : ℝ) * Lam N ∧
        |lam + 1 / 2 - bigY N lam l / (2 * Lam N) - r * (2 * Lam N) - τ| ≤ 8 * r / √(N : ℝ) := by
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  filter_upwards [tendsto_Lam.eventually_ge_atTop 4, eventually_mul_Lam_le (4 * r) (by positivity),
    eventually_ge_atTop (4 * r)] with N L4 hN1 hN2 lam τ hlam hτ
  have L0 : 0 < Lam N := by linarith
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have s0 : 0 < √(N : ℝ) := Real.sqrt_pos.2 N0
  have hlam' := abs_le.1 hlam
  have hτ' := abs_le.1 hτ
  have rL : Lam N ≤ r * Lam N := by nlinarith
  have lam0 : 0 < lam := by linarith [hlam'.1, hlam'.2]
  have lam1 : lam ≤ 4 * r * Lam N := by linarith [hlam'.1, hlam'.2]
  obtain ⟨z, hz⟩ : ∃ z, z = 2 * Lam N := ⟨_, rfl⟩
  rw [← hz] at hlam' ⊢
  have z8 : 8 ≤ z := by linarith
  have rz : z ≤ r * z := by nlinarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = z * (lam + 1 / 2 - r * z - τ) := ⟨_, rfl⟩
  have Y1 : 1 ≤ Y := by rw [hY]; nlinarith [hlam'.1, hlam'.2]
  have Y2 : Y ≤ (2 * r * z) ^ 2 := by
    have e1 : lam + 1 / 2 - r * z - τ ≤ 2 * (r * z) := by linarith [hlam'.1, hlam'.2]
    calc Y ≤ z * (2 * (r * z)) := by rw [hY]; gcongr
      _ ≤ (r * z) * (2 * (r * z)) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (r * z)]
  obtain ⟨q, hq⟩ : ∃ q, q = √(N * Y) := ⟨_, rfl⟩
  have q0 : 0 ≤ q := hq ▸ Real.sqrt_nonneg _
  have qq : q ^ 2 = N * Y := by rw [hq, Real.sq_sqrt (by positivity)]
  have q1 : √(N : ℝ) ≤ q := by rw [hq]; exact Real.sqrt_le_sqrt (by nlinarith)
  have q2 : q ≤ 2 * r * z * √(N : ℝ) := by
    rw [hq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt N0.le]; nlinarith
  have x0 : 0 ≤ q - lam := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = ⌊(q - lam) / 2⌋₊ := ⟨_, rfl⟩
  have m1 : (m : ℝ) ≤ (q - lam) / 2 := hm ▸ Nat.floor_le (by positivity)
  have m2 : (q - lam) / 2 < m + 1 := hm ▸ Nat.lt_floor_add_one _
  have hl : ((2 * m : ℕ) : ℝ) ≤ 4 * r * √(N : ℝ) * Lam N := by
    push_cast
    have : 2 * r * z * √(N : ℝ) = 4 * r * √(N : ℝ) * Lam N := by rw [hz]; ring
    linarith
  refine ⟨2 * m, ⟨?_, by omega⟩, hl, ?_⟩
  · have h1 : ((2 * m : ℕ) : ℝ) ≤ N := by
      refine hl.trans ?_
      calc 4 * r * √(N : ℝ) * Lam N = √(N : ℝ) * (4 * r * Lam N) := by ring
        _ ≤ √(N : ℝ) * √(N : ℝ) := by gcongr
        _ = N := Real.mul_self_sqrt N0.le
    have h2 : 2 * m ≤ N := by exact_mod_cast h1
    omega
  · have e1 : lam + 1 / 2 - bigY N lam (2 * m) / z - r * z - τ = (Y - bigY N lam (2 * m)) / z := by
      rw [hY]; field_simp; ring
    have e2 : Y - bigY N lam (2 * m) = (q ^ 2 - ((2 * m : ℕ) + lam) ^ 2) / N := by
      rw [qq, bigY]; field_simp
    push_cast at e2
    rw [e1, e2, div_div, abs_div, abs_of_pos (by positivity : 0 < N * z), div_le_div_iff₀ (by positivity) s0]
    have e3 : |q ^ 2 - (2 * m + lam) ^ 2| ≤ 4 * q := by
      have e4 : q ^ 2 - (2 * m + lam) ^ 2 = (q - (2 * m + lam)) * (q + (2 * m + lam)) := by ring
      rw [e4, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
      have : (q - (2 * m + lam)) * (q + (2 * m + lam)) ≤ 2 * (2 * q) := by gcongr <;> linarith
      linarith
    calc _ ≤ 4 * q * √(N : ℝ) := by gcongr
      _ ≤ 4 * (2 * r * z * √(N : ℝ)) * √(N : ℝ) := by gcongr
      _ = 8 * r * z * (√(N : ℝ) * √(N : ℝ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt N0.le]; ring

/-- The critical dimension up to a power of `1/Λ`. -/
theorem closed_threshold (r : ℕ) (hr : 1 ≤ r) (I : ℕ) (s : MvPolynomial (Fin 3) ℝ)
    (T δ : ℝ → ℝ) (hs : ClosedPoly r I s) (hc : ClosedCrit I s T δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      |Dcrit 2 r N - (2 * (2 * r * (2 * Lam N) - δ (1 / (2 * Lam N))) + 2)| ≤
        A * (1 / (2 * Lam N)) ^ (I + 1) := by
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨M, hM, H₁⟩ := closed_alternative r hr
  obtain ⟨K, K0, H₂⟩ := closed_near r hr M (by linarith) I s T δ hs hc
  have small : ∀ᶠ N : ℕ in atTop, 64 * r ^ 2 * 2 ^ (I + 1) * Lam N ^ (I + 1) ≤ (N : ℝ) :=
    eventually_Lam_pow_le (I + 1) (64 * r ^ 2 * 2 ^ (I + 1)) (by positivity)
  have tiny : Tendsto (fun N : ℕ => (4 * K + 4) * (1 / (2 * Lam N)) ^ (I + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => 1 / (2 * Lam N)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_Lam.const_mul_atTop (by norm_num))
    simpa using (h1.pow (I + 1)).const_mul (4 * K + 4)
  refine ⟨2 * (4 * K + 4), by positivity, ?_⟩
  filter_upwards [H₁, H₂, exists_even_spin r hr, small, tiny.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    tendsto_Lam.eventually_ge_atTop 4, eventually_ge_atTop (2 * r + 1)]
    with N H₁ ⟨T2, δ2, H₂⟩ H₃ hsm htiny L4 hN
  have L0 : 0 < Lam N := by linarith
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨-, cd1, cd2, -, -⟩ := critical_dimension 2 r N (Or.inr rfl) hr hN
  obtain ⟨p, hp⟩ : ∃ p, p = (1 / (2 * Lam N)) ^ (I + 1) := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; positivity
  have hsm' : 64 * r ^ 2 / (N : ℝ) ≤ p := by
    rw [hp, one_div, inv_pow, mul_pow, div_le_iff₀ N0, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  rw [← hp] at htiny H₂ ⊢
  have rL : Lam N ≤ r * Lam N := by nlinarith
  have δ' := abs_le.1 δ2
  generalize T (1 / (2 * Lam N)) = T₀ at *
  generalize δ (1 / (2 * Lam N)) = δ₀ at *
  obtain ⟨c, hc'⟩ : ∃ c, c = (4 * K + 4) * p := ⟨_, rfl⟩
  have Kp := mul_pos K0 p0
  have c1 : c = 4 * (K * p) + 4 * p := by rw [hc']; ring
  have c0 : 0 < c := by linarith
  have hA : 2 * (4 * K + 4) * p = 2 * c := by rw [hc']; ring
  rw [← hc'] at htiny
  rw [hA]
  clear hsm hA hc' tiny small
  have low : 2 * (2 * r * (2 * Lam N) - (δ₀ + c)) + 2 ≤ Dcrit 2 r N := by
    by_contra hcon
    refine cd1 _ (not_le.1 hcon) ?_
    obtain ⟨lam, hlam⟩ : ∃ lam, lam = 2 * r * (2 * Lam N) - (δ₀ + c) - 1 / 2 := ⟨_, rfl⟩
    have hD : 2 * (2 * r * (2 * Lam N) - (δ₀ + c)) + 2 = 2 * lam + 3 := by rw [hlam]; ring
    have hb : 2 * r * (2 * Lam N) - (lam + 1 / 2) = δ₀ + c := by rw [hlam]; ring
    have lam0 : 0 < lam := by linarith only [hlam, δ'.1, δ'.2, rL, L4, htiny]
    have h1 : |2 * r * (2 * Lam N) - (lam + 1 / 2) - 1| ≤ 1 := by
      rw [hb, abs_le]; constructor <;> linarith only [δ'.1, δ'.2, c0, htiny]
    rw [hD]
    refine ((partial_wave_expansion 2 r N _ (by linarith only [lam0])).2.2.2).2 fun l hl => ?_
    rcases H₁ lam h1 l hl with h2 | ⟨h2, h3⟩
    · exact h2.le
    · obtain ⟨κ, κ0, h4⟩ := H₂ lam h1 l hl h2 h3
      rw [hb, add_sub_cancel_left, abs_of_pos c0] at h4
      refine (pos_of_mul_pos_right (?_ : 0 < κ * _) κ0.le).le
      linarith only [(abs_le.1 h4).1, Kp, p0, c1,
        sq_nonneg (lam + 1 / 2 - bigY N lam l / (2 * Lam N) - r * (2 * Lam N) - T₀)]
  have high : Dcrit 2 r N ≤ 2 * (2 * r * (2 * Lam N) - (δ₀ - c)) + 2 := by
    by_contra hcon
    have h0 := cd2 (2 * (2 * r * (2 * Lam N) - (δ₀ - c)) + 2)
      (by linarith only [δ'.1, δ'.2, c0, rL, L4]) (not_le.1 hcon).le
    obtain ⟨lam, hlam⟩ : ∃ lam, lam = 2 * r * (2 * Lam N) - (δ₀ - c) - 1 / 2 := ⟨_, rfl⟩
    have hD : 2 * (2 * r * (2 * Lam N) - (δ₀ - c)) + 2 = 2 * lam + 3 := by rw [hlam]; ring
    have hb : 2 * r * (2 * Lam N) - (lam + 1 / 2) = δ₀ - c := by rw [hlam]; ring
    have lam0 : 0 < lam := by linarith only [hlam, δ'.1, δ'.2, rL, L4, c0]
    have h1 : |2 * r * (2 * Lam N) - (lam + 1 / 2) - 1| ≤ 1 := by
      rw [hb, abs_le]; constructor <;> linarith only [δ'.1, δ'.2, c0, htiny]
    rw [hD] at h0
    obtain ⟨l, hl, hl2, hl3⟩ := H₃ lam T₀ h1 T2
    have h5 : (lam + 1 / 2 - bigY N lam l / (2 * Lam N) - r * (2 * Lam N) - T₀) ^ 2 ≤ p := by
      refine le_trans ?_ hsm'
      rw [← sq_abs]
      calc _ ≤ (8 * r / √(N : ℝ)) ^ 2 := by gcongr
        _ = _ := by rw [div_pow, Real.sq_sqrt N0.le]; ring
    have w0 := ((partial_wave_expansion 2 r N _ (by linarith only [lam0])).2.2.2).1 h0 l hl
    have h2 : (l : ℝ) ≤ M * √(N : ℝ) * Lam N := hl2.trans (by gcongr)
    have h3 : |lam + 1 / 2 - bigY N lam l / (2 * Lam N) - r * (2 * Lam N)| ≤ 4 := by
      have h6 := abs_sub_abs_le_abs_sub (lam + 1 / 2 - bigY N lam l / (2 * Lam N) - r * (2 * Lam N)) T₀
      have h7 : |lam + 1 / 2 - bigY N lam l / (2 * Lam N) - r * (2 * Lam N) - T₀| ≤ 1 :=
        abs_le_one_iff_mul_self_le_one.2 (by linarith only [h5, c1, Kp, htiny])
      linarith only [h6, h7, T2]
    obtain ⟨κ, κ0, h4⟩ := H₂ lam h1 l hl h2 h3
    rw [hb, show δ₀ - c - δ₀ = -c by ring, abs_neg, abs_of_pos c0] at h4
    linarith only [(abs_le.1 h4).2, mul_nonneg κ0.le w0, h5, Kp, p0, c1]
  rw [abs_le]
  constructor <;> linarith only [low, high]

/-- At the critical dimension an allowed coefficient that vanishes has its spin near the critical
one. -/
theorem closed_zero (r : ℕ) (hr : 1 ≤ r) (I : ℕ) (s : MvPolynomial (Fin 3) ℝ)
    (T δ : ℝ → ℝ) (hs : ClosedPoly r I s) (hc : ClosedCrit I s T δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop, ∃ lam : ℝ, Dcrit 2 r N = 2 * lam + 3 ∧ 0 < lam ∧
      |2 * r * (2 * Lam N) - (lam + 1 / 2) - 1| ≤ 1 ∧
      |2 * r * (2 * Lam N) - (lam + 1 / 2) - δ (1 / (2 * Lam N))| ≤ A * (1 / (2 * Lam N)) ^ (I + 1) ∧
      ∀ l : ℕ, Allowed 2 r N l → waveCoeff 2 r N (2 * lam + 3) l = 0 →
        (lam + 1 / 2 - bigY N lam l / (2 * Lam N) - r * (2 * Lam N) - T (1 / (2 * Lam N))) ^ 2 ≤
          A * (1 / (2 * Lam N)) ^ (I + 1) := by
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨M, hM, H₁⟩ := closed_alternative r hr
  obtain ⟨K, K0, H₂⟩ := closed_near r hr M (by linarith) I s T δ hs hc
  obtain ⟨A, A0, H₃⟩ := closed_threshold r hr I s T δ hs hc
  have tiny : Tendsto (fun N : ℕ => A * (1 / (2 * Lam N)) ^ (I + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => 1 / (2 * Lam N)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_Lam.const_mul_atTop (by norm_num))
    simpa using (h1.pow (I + 1)).const_mul A
  refine ⟨3 * A + 2 * K, by positivity, ?_⟩
  filter_upwards [H₁, H₂, H₃, tiny.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    tendsto_Lam.eventually_ge_atTop 4] with N H₁ ⟨T2, δ2, H₂⟩ H₃ htiny L4
  have p0 : 0 < (1 / (2 * Lam N)) ^ (I + 1) := by
    have : 0 < Lam N := by linarith
    positivity
  have rL : Lam N ≤ r * Lam N := by nlinarith
  generalize (1 / (2 * Lam N)) ^ (I + 1) = p at *
  generalize T (1 / (2 * Lam N)) = T₀ at *
  generalize δ (1 / (2 * Lam N)) = δ₀ at *
  have δ' := abs_le.1 δ2
  have h3 := abs_le.1 H₃
  have Kp := mul_pos K0 p0
  have Ap := mul_pos A0 p0
  have h1 : |2 * r * (2 * Lam N) - ((Dcrit 2 r N - 3) / 2 + 1 / 2) - δ₀| ≤ A * p := by
    rw [abs_le]; constructor <;> linarith [h3.1, h3.2]
  have h1' := abs_le.1 h1
  have h2 : |2 * r * (2 * Lam N) - ((Dcrit 2 r N - 3) / 2 + 1 / 2) - 1| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [h1'.1, h1'.2, δ'.1, δ'.2]
  refine ⟨(Dcrit 2 r N - 3) / 2, by ring, by linarith [h1'.1, h1'.2, δ'.1, δ'.2], h2,
    h1.trans (by nlinarith), fun l hl hw => ?_⟩
  rcases H₁ _ h2 l hl with h4 | ⟨h4, h5⟩
  · rw [hw] at h4; exact absurd h4 (lt_irrefl _)
  · obtain ⟨κ, -, h6⟩ := H₂ _ h2 l hl h4 h5
    rw [hw, mul_zero, zero_sub, abs_neg] at h6
    have h7 := (le_abs_self _).trans h6
    have h8 := neg_abs_le (2 * r * (2 * Lam N) - ((Dcrit 2 r N - 3) / 2 + 1 / 2) - δ₀)
    nlinarith

end ClosedStringFourPointPositivity23
