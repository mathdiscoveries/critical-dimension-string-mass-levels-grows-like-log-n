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
# Open strings: the sign of every coefficient

Open strings, `k = 1`, with `r ≥ 1` and `N` large. Let `z = Λ_N`, `b = λ + 1/2`, `Δ = b - rz`, `X =
Y/z`. If `|Δ| ≤ 1/8`, the coefficient of an allowed spin is positive unless `l ≤ M √N Λ_N` and `X ≤
1`. If `l ≤ M √N Λ_N`, `X ≤ 1` and `|Δ| ≤ 1`, a positive multiple of it differs from `X - (Δ - δ)`
by at most `(X + |Δ - δ|)/4` plus a constant times `z^{-(I+1)}`, where `δ` is an approximate
critical value of order `I`. So the critical dimension is `2 (rz + δ) + 2` up to `O(z^{-(I+1)})`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics


/-- The Taylor estimate at the approximate critical value. -/
theorem open_quad (I : ℕ) (s : MvPolynomial (Fin 3) ℝ) (δ : ℝ → ℝ) (hc : OpenCrit I s δ) :
    ∃ K E : ℝ, 0 < K ∧ 0 < E ∧ E ≤ 1 ∧ ∀ e : ℝ, 0 < e → e ≤ E → |δ e| ≤ 1 / 16 ∧
      ∀ t Δ : ℝ, 0 ≤ t → t ≤ 1 → |Δ| ≤ 1 →
        |t - Δ + e * MvPolynomial.eval ![t, Δ, e] s - (t - (Δ - δ e))| ≤
          (t + |Δ - δ e|) / 4 + K * e ^ (I + 1) := by
  obtain ⟨K₁, h₁, H₁⟩ := hc
  obtain ⟨K₂, h₂, H₂⟩ := eval_taylor 1 le_rfl s
  refine ⟨K₁, min 1 (min (1 / (16 * K₁)) (1 / (8 * K₂))), h₁, by positivity,
    min_le_left _ _, fun e e0 he => ?_⟩
  simp only [le_min_iff] at he
  obtain ⟨e1, e2, e3⟩ := he
  rw [le_div_iff₀ (by positivity)] at e2 e3
  obtain ⟨a1, a2⟩ := H₁ e e0 e1
  have hδ : |δ e| ≤ 1 / 16 := by linarith
  refine ⟨hδ, fun t Δ t0 t1 hΔ => ?_⟩
  obtain ⟨-, b2, b3⟩ := H₂ t 0 Δ (δ e) e (by rwa [abs_of_nonneg t0]) (by simp) hΔ (by linarith)
    (by rwa [abs_of_pos e0])
  generalize MvPolynomial.eval ![0, δ e, e] s = S₀ at *
  generalize MvPolynomial.eval ![0, δ e, e] (MvPolynomial.pderiv 0 s) = S₁ at *
  generalize MvPolynomial.eval ![t, Δ, e] s = S at *
  generalize δ e = δ₀ at *
  rw [sub_zero] at b3
  have key : t - Δ + e * S - (t - (Δ - δ₀)) = (-δ₀ + e * S₀) + e * ((S - S₀ - S₁ * t) + S₁ * t) := by ring
  have c1 : |S₁ * t| ≤ K₂ * t := by rw [abs_mul, abs_of_nonneg t0]; gcongr
  have tt : t ^ 2 ≤ t := by nlinarith
  have c3 : K₂ * (t ^ 2 + |Δ - δ₀|) ≤ K₂ * (t + |Δ - δ₀|) := by gcongr
  have c4 : K₂ * t ≤ K₂ * (t + |Δ - δ₀|) := by gcongr; linarith [abs_nonneg (Δ - δ₀)]
  have c2 : |e * ((S - S₀ - S₁ * t) + S₁ * t)| ≤ (t + |Δ - δ₀|) / 4 := by
    rw [abs_mul, abs_of_pos e0]
    calc e * |(S - S₀ - S₁ * t) + S₁ * t| ≤ e * (2 * (K₂ * (t + |Δ - δ₀|))) := by
          gcongr; exact (abs_add_le _ _).trans (by linarith)
      _ = (e * (8 * K₂)) * (t + |Δ - δ₀|) / 4 := by ring
      _ ≤ 1 * (t + |Δ - δ₀|) / 4 := by gcongr
      _ = _ := by ring
  rw [key]
  exact (abs_add_le _ _).trans (by linarith)

/-- The coefficients of the lowest spins. -/
theorem open_near (r : ℕ) (hr : 1 ≤ r) (M : ℝ) (hM : 0 < M) (I : ℕ) (s : MvPolynomial (Fin 3) ℝ)
    (δ : ℝ → ℝ) (hs : OpenPoly r I s) (hc : OpenCrit I s δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, |δ (1 / Lam N)| ≤ 1 / 16 ∧
      ∀ lam : ℝ, 0 ≤ lam → |lam + 1 / 2 - r * Lam N| ≤ 1 → ∀ l : ℕ, Allowed 1 r N l →
        (l : ℝ) ≤ M * √(N : ℝ) * Lam N → bigY N lam l / Lam N ≤ 1 →
        ∃ κ : ℝ, 0 < κ ∧ |κ * waveCoeff 1 r N (2 * lam + 3) l -
          (bigY N lam l / Lam N - (lam + 1 / 2 - r * Lam N - δ (1 / Lam N)))| ≤
          (bigY N lam l / Lam N + |lam + 1 / 2 - r * Lam N - δ (1 / Lam N)|) / 4 +
            K * (1 / Lam N) ^ (I + 1) := by
  obtain ⟨K₁, E, h₁, E0, E1, H₁⟩ := open_quad I s δ hc
  obtain ⟨K₂, h₂, H₂⟩ := key_expansion 1 r (Or.inl rfl) hr M hM (I + 2)
  refine ⟨K₁ + K₂, by positivity, ?_⟩
  filter_upwards [H₂, tendsto_Lam.eventually_ge_atTop (max 4 (1 / E)), eventually_gt_atTop 0]
    with N H₂ hL N1
  have N0 : (0 : ℝ) < N := by exact_mod_cast N1
  have L4 : 4 ≤ Lam N := (le_max_left _ _).trans hL
  have L0 : 0 < Lam N := by linarith
  have eE : 1 / Lam N ≤ E := by
    have := (le_max_right _ _).trans hL
    rw [div_le_iff₀ (by positivity)] at this ⊢; linarith
  obtain ⟨q1, q3⟩ := H₁ (1 / Lam N) (by positivity) eE
  refine ⟨q1, fun lam lam0 hlam l hl hl2 ht => ?_⟩
  have Y0 : 0 ≤ bigY N lam l / Lam N := by rw [bigY]; positivity
  obtain ⟨κ, κ0, hκ⟩ := H₂ lam (by
    push_cast
    rw [abs_le] at hlam ⊢; constructor <;> linarith [hlam.1, hlam.2]) l hl hl2
  have h3 := hκ r (by
    push_cast
    have e1 : (r : ℝ) - ((lam + 1 / 2) / (1 * Lam N) - bigY N lam l / (1 * Lam N) ^ 2) =
      (bigY N lam l / Lam N - (lam + 1 / 2 - r * Lam N)) / Lam N := by
        field_simp; ring
    rw [e1, abs_div, abs_of_pos L0]
    have h5 : √(Lam N) ^ 2 = Lam N := Real.sq_sqrt L0.le
    have h6 : 2 ≤ √(Lam N) := Real.le_sqrt_of_sq_le (by linarith)
    rw [div_le_div_iff₀ L0 (by positivity)]
    calc _ ≤ 2 * √(Lam N) := by
          gcongr
          rw [abs_le] at hlam ⊢; constructor <;> linarith [hlam.1, hlam.2]
      _ ≤ _ := by nlinarith)
  have h4 := hs (lam + 1 / 2) (bigY N lam l) (Lam N) L0
  have h5 := q3 (bigY N lam l / Lam N) (lam + 1 / 2 - r * Lam N) Y0 ht hlam
  simp only [Nat.cast_one, sub_self, one_mul] at h3
  rw [← h4] at h5
  refine ⟨Lam N * κ, by positivity, ?_⟩
  set S := ∑ n ∈ Finset.range (2 * (I + 2)), gc 1 n 0 * mom (lam + 1 / 2) (bigY N lam l) r (Lam N) n
  set w := waveCoeff 1 r N (2 * lam + 3) l
  have h6 : |Lam N * κ * w - Lam N * S| ≤ K₂ * (1 / Lam N) ^ (I + 1) := by
    rw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos L0]
    calc _ ≤ Lam N * (K₂ / Lam N ^ (I + 2)) := by gcongr
      _ = _ := by
        rw [one_div, inv_pow]
        field_simp
        ring
  have h7 := abs_sub_le (Lam N * κ * w) (Lam N * S)
    (bigY N lam l / Lam N - (lam + 1 / 2 - r * Lam N - δ (1 / Lam N)))
  rw [add_mul]
  linarith

/-- Away from the lowest spins all allowed coefficients are positive. -/
theorem open_alternative (r : ℕ) (hr : 1 ≤ r) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lam : ℝ, |lam + 1 / 2 - r * Lam N| ≤ 1 / 8 → ∀ l : ℕ, Allowed 1 r N l →
        0 < waveCoeff 1 r N (2 * lam + 3) l ∨ ((l : ℝ) ≤ M * √(N : ℝ) * Lam N ∧
          bigY N lam l / Lam N ≤ 1) := by
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨M, h₀, H₀⟩ := high_spin 1 r (Or.inl rfl) hr r r1
  have M0 : 0 < M := by positivity
  obtain ⟨K, hK, H₁⟩ := key_expansion 1 r (Or.inl rfl) hr M M0 2
  set R : ℝ := 2 * r + 1 + (M + 1) ^ 2 with hR
  have R1 : 1 ≤ R := by rw [hR]; nlinarith [sq_nonneg (M + 1)]
  obtain ⟨Z, Z1, H₂⟩ := open_far_sum r R R1 K hK
  refine ⟨M, h₀, ?_⟩
  filter_upwards [H₀, H₁, eventually_bigY_le r M, tendsto_Lam.eventually_ge_atTop (max 1 Z)]
    with N H₀ H₁ H₃ hL lam hlam l hl
  have L1 : 1 ≤ Lam N := (le_max_left _ _).trans hL
  have LZ : Z ≤ Lam N := (le_max_right _ _).trans hL
  have L0 : 0 < Lam N := by linarith
  have hlam' := abs_le.1 hlam
  have rL : Lam N ≤ r * Lam N := by nlinarith
  have lam0 : 0 < lam := by linarith [hlam'.1, hlam'.2]
  have lam1 : lam ≤ r * Lam N := by linarith [hlam'.1, hlam'.2]
  by_cases hl2 : (l : ℝ) ≤ M * √(N : ℝ) * Lam N
  swap
  · exact Or.inl (H₀ lam lam0 lam1 l hl (not_le.1 hl2).le)
  by_cases ht : bigY N lam l / Lam N ≤ 1
  · exact Or.inr ⟨hl2, ht⟩
  left
  obtain ⟨Y0, Y1⟩ := H₃ lam l lam0.le lam1 hl2
  obtain ⟨κ, κ0, hκ⟩ := H₁ lam (by
    push_cast
    rw [abs_le]; constructor <;> linarith [hlam'.1, hlam'.2]) l hl hl2
  have h1 := hκ ((lam + 1 / 2) / Lam N - bigY N lam l / Lam N ^ 2) (by
    push_cast; rw [one_mul, sub_self, abs_zero]; positivity)
  have h2 := H₂ (Lam N) LZ (lam + 1 / 2) (bigY N lam l) hlam (not_le.1 ht).le (by
      have e1 : 0 ≤ bigY N lam l / Lam N ^ 2 := by positivity
      have e2 : bigY N lam l / Lam N ^ 2 ≤ (M + 1) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]; exact Y1
      have e3 : 0 ≤ (lam + 1 / 2) / Lam N := by positivity
      have e4 : (lam + 1 / 2) / Lam N ≤ r + 1 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      rw [abs_le, hR]
      constructor <;> linarith)
  simp only [Nat.cast_one, one_mul] at h1
  exact pos_of_mul_pos_right (by linarith [(abs_le.1 h1).1] : 0 < κ * _) κ0.le

/-- The critical dimension up to a power of `1/Λ`. -/
theorem open_threshold (r : ℕ) (hr : 1 ≤ r) (I : ℕ) (s : MvPolynomial (Fin 3) ℝ)
    (δ : ℝ → ℝ) (hs : OpenPoly r I s) (hc : OpenCrit I s δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ N : ℕ in atTop,
      |Dcrit 1 r N - (2 * (r * Lam N + δ (1 / Lam N)) + 2)| ≤ A * (1 / Lam N) ^ (I + 1) := by
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨M, hM, H₁⟩ := open_alternative r hr
  obtain ⟨K, K0, H₂⟩ := open_near r hr M (by linarith) I s δ hs hc
  have small : ∀ᶠ N : ℕ in atTop, 4 * r ^ 2 * Lam N ^ (I + 3) ≤ (N : ℝ) :=
    eventually_Lam_pow_le (I + 3) (4 * r ^ 2) (by positivity)
  have tiny : Tendsto (fun N : ℕ => (4 * K + 4) * (1 / Lam N) ^ (I + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => 1 / Lam N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_Lam
    simpa using (h1.pow (I + 1)).const_mul (4 * K + 4)
  refine ⟨2 * (4 * K + 4), by positivity, ?_⟩
  filter_upwards [H₁, H₂, small, tiny.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 16),
    tendsto_Lam.eventually_ge_atTop 4, eventually_ge_atTop (2 * r + 1)]
    with N H₁ ⟨δ2, H₂⟩ hsm htiny L4 hN
  have L0 : 0 < Lam N := by linarith
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨-, cd1, cd2, -, -⟩ := critical_dimension 1 r N (Or.inl rfl) hr hN
  obtain ⟨p, hp⟩ : ∃ p, p = (1 / Lam N) ^ (I + 1) := ⟨_, rfl⟩
  have p0 : 0 < p := by rw [hp]; positivity
  have hsm' : (2 * r * Lam N) ^ 2 / (N : ℝ) ≤ p := by
    rw [hp, one_div, inv_pow, div_le_iff₀ N0, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc _ = 4 * r ^ 2 * Lam N ^ (I + 3) := by ring
      _ ≤ _ := hsm
  rw [← hp] at htiny H₂ ⊢
  have rL : Lam N ≤ r * Lam N := by nlinarith
  have δ' := abs_le.1 δ2
  generalize δ (1 / Lam N) = δ₀ at *
  obtain ⟨c, hc'⟩ : ∃ c, c = (4 * K + 4) * p := ⟨_, rfl⟩
  have Kp := mul_pos K0 p0
  have c1 : c = 4 * (K * p) + 4 * p := by rw [hc']; ring
  have c0 : 0 < c := by linarith
  have hA : 2 * (4 * K + 4) * p = 2 * c := by rw [hc']; ring
  rw [← hc'] at htiny
  rw [hA]
  clear hsm hA hc' tiny small
  have low : 2 * (r * Lam N + (δ₀ - c)) + 2 ≤ Dcrit 1 r N := by
    by_contra hcon
    refine cd1 _ (not_le.1 hcon) ?_
    obtain ⟨lam, hlam⟩ : ∃ lam, lam = r * Lam N + (δ₀ - c) - 1 / 2 := ⟨_, rfl⟩
    have hD : 2 * (r * Lam N + (δ₀ - c)) + 2 = 2 * lam + 3 := by rw [hlam]; ring
    have hb : lam + 1 / 2 - r * Lam N = δ₀ - c := by rw [hlam]; ring
    have lam0 : 0 < lam := by linarith only [hlam, δ'.1, δ'.2, rL, L4, htiny]
    have h1 : |lam + 1 / 2 - r * Lam N| ≤ 1 / 8 := by
      rw [hb, abs_le]; constructor <;> linarith only [δ'.1, δ'.2, c0, htiny]
    rw [hD]
    refine ((partial_wave_expansion 1 r N _ (by linarith only [lam0])).2.2.2).2 fun l hl => ?_
    rcases H₁ lam h1 l hl with h2 | ⟨h2, h3⟩
    · exact h2.le
    · obtain ⟨κ, κ0, h4⟩ := H₂ lam lam0.le (h1.trans (by norm_num)) l hl h2 h3
      have X0 : 0 ≤ bigY N lam l / Lam N := by rw [bigY]; positivity
      rw [hb, show δ₀ - c - δ₀ = -c by ring, abs_neg, abs_of_pos c0] at h4
      refine (pos_of_mul_pos_right (?_ : 0 < κ * _) κ0.le).le
      linarith only [(abs_le.1 h4).1, Kp, p0, c1, X0]
  have high : Dcrit 1 r N ≤ 2 * (r * Lam N + (δ₀ + c)) + 2 := by
    by_contra hcon
    have h0 := cd2 (2 * (r * Lam N + (δ₀ + c)) + 2)
      (by linarith only [δ'.1, δ'.2, c0, rL, L4]) (not_le.1 hcon).le
    obtain ⟨lam, hlam⟩ : ∃ lam, lam = r * Lam N + (δ₀ + c) - 1 / 2 := ⟨_, rfl⟩
    have hD : 2 * (r * Lam N + (δ₀ + c)) + 2 = 2 * lam + 3 := by rw [hlam]; ring
    have hb : lam + 1 / 2 - r * Lam N = δ₀ + c := by rw [hlam]; ring
    have lam0 : 0 < lam := by linarith only [hlam, δ'.1, δ'.2, rL, L4, c0]
    have h1 : |lam + 1 / 2 - r * Lam N| ≤ 1 := by
      rw [hb, abs_le]; constructor <;> linarith only [δ'.1, δ'.2, c0, htiny]
    rw [hD] at h0
    obtain ⟨l, hl, hl2⟩ : ∃ l : ℕ, Allowed 1 r N l ∧ l ≤ 1 :=
      ⟨1 * (N + 1 - 2 * r) % 2, ⟨by omega, by omega⟩, by omega⟩
    have hl2' : (l : ℝ) ≤ 1 := by exact_mod_cast hl2
    have h5 : bigY N lam l / Lam N ≤ p := by
      refine le_trans ?_ hsm'
      rw [bigY, div_div]
      have h6 : (l : ℝ) + lam ≤ 2 * r * Lam N := by
        linarith only [hl2', hlam, δ'.2, htiny, rL, L4]
      have h7 : (N : ℝ) ≤ N * Lam N := by nlinarith
      gcongr
    have w0 := ((partial_wave_expansion 1 r N _ (by linarith only [lam0])).2.2.2).1 h0 l hl
    have h2 : (l : ℝ) ≤ M * √(N : ℝ) * Lam N := by
      have : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ N))
      calc (l : ℝ) ≤ 1 * 1 * 1 := by simpa using hl2'
        _ ≤ _ := by gcongr; linarith
    obtain ⟨κ, κ0, h4⟩ := H₂ lam lam0.le h1 l hl h2 (h5.trans (by linarith only [c1, Kp, htiny]))
    rw [hb, add_sub_cancel_left, abs_of_pos c0] at h4
    linarith only [(abs_le.1 h4).2, mul_nonneg κ0.le w0, h5, Kp, p0, c1]
  rw [abs_le]
  constructor <;> linarith only [low, high]

end ClosedStringFourPointPositivity23
