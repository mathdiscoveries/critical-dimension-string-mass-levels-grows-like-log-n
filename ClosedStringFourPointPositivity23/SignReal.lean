/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.LimitFunction
public import ClosedStringFourPointPositivity23.MomentAlgebra

/-!
# The sign away from the critical point

Let `y = b/z - Y/z² - r`, the signed difference between the mean `b/z - Y/z²` and `r`. Fix `R ≥ 1`,
assume `|y| ≤ R`, and let `z` be large. For closed strings, if `0 ≤ 2rz - b ≤ 2` and `|z y| ≥ 4`, the
first six terms of the moment expansion about the mean have a sum greater than a given constant times
`z^{-3}`. For open strings, if `|b - rz| ≤ 1/8` and `Y/z ≥ 1`, the first four terms have a sum greater
than a given constant times `z^{-2}`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics


/-- The cumulants for closed strings, with `b = 2rz - Δ` and `y = b/z - Y/z² - r`. -/
theorem cumul_closed {r b Y z : ℝ} (hz : 0 < z) (m : ℕ) :
    cumul b Y z m = m.factorial * ((1 - m) * r + m * (2 * r * z - b) * (1 / z) +
      (m + 1) * (b / z - Y / z ^ 2 - r)) * (1 / z) ^ m := by
  rw [cumul, Nat.factorial_succ]
  push_cast
  rw [one_div, inv_pow]
  field_simp
  ring

/-- The cumulants for open strings, with `b = rz + Δ` and `y = b/z - Y/z² - r`. -/
theorem cumul_open {r b Y z : ℝ} (hz : 0 < z) (m : ℕ) :
    cumul b Y z m = m.factorial * (r - m * (b - r * z) * (1 / z) +
      (m + 1) * (b / z - Y / z ^ 2 - r)) * (1 / z) ^ m := by
  rw [cumul, Nat.factorial_succ]
  push_cast
  rw [one_div, inv_pow]
  field_simp
  ring

/-- A bound for several coefficients of the limit function at once. -/
theorem abs_gc_le_all (k : ℕ) (R : ℝ) : ∃ G : ℝ, 1 ≤ G ∧ ∀ n < 6, ∀ y : ℝ, |y| ≤ R → |gc k n y| ≤ G := by
  choose G G0 hG using fun n => abs_gc_le k n R
  refine ⟨1 + ∑ n ∈ Finset.range 6, G n, ?_, fun n hn y hy => (hG n y hy).trans ?_⟩
  · linarith [Finset.sum_nonneg fun n (_ : n ∈ Finset.range 6) => (G0 n).le]
  · linarith [Finset.single_le_sum (f := G) (fun n _ => (G0 n).le) (Finset.mem_range.2 hn)]

theorem abs_mul_le_of {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- The terms of order 3 to 5 for closed strings, away from the origin. -/
theorem closed_tail {G C v k₂ k₃ k₄ k₅ g₃ g₄ g₅ : ℝ} (hG : 1 ≤ G) (hC : 1 ≤ C) (v0 : 0 < v)
    (v1 : v ≤ 1) (b₂ : |k₂| ≤ C * v) (b₃ : |k₃| ≤ C * v ^ 2) (b₄ : |k₄| ≤ C * v ^ 3)
    (b₅ : |k₅| ≤ C * v ^ 4) (h₃ : |g₃| ≤ G) (h₄ : |g₄| ≤ G) (h₅ : |g₅| ≤ G) :
    -(16 * (G * C ^ 2 * v ^ 2)) ≤ g₃ * k₃ + g₄ * (k₄ + 3 * k₂ ^ 2) + g₅ * (k₅ + 10 * k₃ * k₂) := by
  have GG : 0 < G := by linarith
  have CC : 0 < C := by linarith
  have CC2 : C ≤ C ^ 2 := by nlinarith
  have v3 : v ^ 3 ≤ v ^ 2 := pow_le_pow_of_le_one v0.le v1 (by norm_num)
  have v4 : v ^ 4 ≤ v ^ 2 := pow_le_pow_of_le_one v0.le v1 (by norm_num)
  have k22 : k₂ ^ 2 ≤ C ^ 2 * v ^ 2 := by rw [← sq_abs, ← mul_pow]; gcongr
  have t3 : |k₃ * k₂| ≤ C ^ 2 * v ^ 2 := by
    refine (abs_mul_le_of b₃ b₂).trans ?_
    calc C * v ^ 2 * (C * v) = C ^ 2 * v ^ 3 := by ring
      _ ≤ _ := by gcongr
  have h1 : C * v ^ 3 ≤ C ^ 2 * v ^ 2 := by gcongr
  have h2 : C * v ^ 4 ≤ C ^ 2 * v ^ 2 := by gcongr
  have h3 : C * v ^ 2 ≤ C ^ 2 * v ^ 2 := by gcongr
  have t4 : |k₄ + 3 * k₂ ^ 2| ≤ 4 * (C ^ 2 * v ^ 2) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 3 * k₂ ^ 2)]
    linarith
  have t5 : |k₅ + 10 * k₃ * k₂| ≤ 11 * (C ^ 2 * v ^ 2) := by
    refine (abs_add_le _ _).trans ?_
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    linarith
  have s3 := abs_mul_le_of h₃ (b₃.trans h3)
  have s4 := abs_mul_le_of h₄ t4
  have s5 := abs_mul_le_of h₅ t5
  linarith [neg_abs_le (g₃ * k₃), neg_abs_le (g₄ * (k₄ + 3 * k₂ ^ 2)),
    neg_abs_le (g₅ * (k₅ + 10 * k₃ * k₂))]

/-- Closed strings near the origin, but outside `|t| < 4`. -/
theorem closed_middle {G C K K₁ v y Δ k₂ k₃ k₄ k₅ g₀ g₂ g₃ g₄ g₅ : ℝ} (hG : 1 ≤ G) (hC : 1 ≤ C)
    (hK : 0 < K) (K₁0 : 0 < K₁) (v0 : 0 < v) (y1 : |y| ≤ 1) (ρK : K₁ * |y| ≤ 1 / 8)
    (hv : v * (8 * (2 * K₁ * C + 80 * G * C + K)) ≤ 1) (Δ0 : 0 ≤ Δ) (Δ2 : Δ ≤ 2) (hvy : 4 * v ≤ |y|)
    (hk₂ : k₂ = Δ * v ^ 2 + 2 * y * v)
    (b₂ : |k₂| ≤ C * v) (b₃ : |k₃| ≤ C * v ^ 2) (b₄ : |k₄| ≤ C * v ^ 3)
    (b₅ : |k₅| ≤ C * v ^ 4) (h₄ : |g₄| ≤ G) (h₅ : |g₅| ≤ G)
    (n0 : |g₀ - y ^ 2| ≤ K₁ * y ^ 4) (n2 : |g₂ - 1| ≤ K₁ * y ^ 2) (n3 : |g₃| ≤ K₁ * |y|) :
    K * v ^ 3 < g₀ + g₂ * k₂ + g₃ * k₃ + g₄ * (k₄ + 3 * k₂ ^ 2) + g₅ * (k₅ + 10 * k₃ * k₂) := by
  have GG : 0 < G := by linarith
  have CC : 0 < C := by linarith
  have ya : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have ya4 : y ^ 4 = |y| ^ 4 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, ya]; ring
  have yv : |y * v| = |y| * v := by rw [abs_mul, abs_of_pos v0]
  have yv1 := neg_abs_le (y * v)
  rw [yv] at yv1
  rw [ya4] at n0
  rw [ya] at n0 n2
  have a0 : 0 < |y| := by linarith
  have m1 : |y| ^ 2 / 2 ≤ |y| ^ 2 + k₂ := by
    rw [hk₂]; nlinarith [mul_nonneg Δ0 (sq_nonneg v), mul_le_mul_of_nonneg_left hvy a0.le]
  have hk : |k₂| ≤ 3 * |y| * v := by
    rw [hk₂]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ Δ * v ^ 2), mul_assoc, abs_mul, yv,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_right hvy v0.le, sq_nonneg v]
  generalize |y| = a at *
  have v1 : v ≤ 1 := by linarith
  have va : v ≤ a := by linarith
  have w2 : v ^ 2 ≤ a * v := by rw [pow_two]; gcongr
  have w3 : v ^ 3 ≤ a ^ 2 * v := by
    calc v ^ 3 = v ^ 2 * v := by ring
      _ ≤ a ^ 2 * v := by gcongr
  have w4 : v ^ 4 ≤ a ^ 2 * v := (pow_le_pow_of_le_one v0.le v1 (by norm_num)).trans w3
  have w5 : a ^ 2 * v ^ 2 ≤ a ^ 2 * v := by
    gcongr; exact (pow_le_pow_of_le_one v0.le v1 (by norm_num : 1 ≤ 2)).trans_eq (pow_one v)
  have P0 : 0 < a ^ 2 * v := by positivity
  have m4 : K₁ * a ^ 4 ≤ a ^ 2 / 8 := by
    calc K₁ * a ^ 4 = (K₁ * a) * a ^ 3 := by ring
      _ ≤ 1 / 8 * a ^ 2 := by gcongr ?_ * ?_; exact pow_le_pow_of_le_one a0.le y1 (by norm_num)
      _ = _ := by ring
  have m5 : |g₃ * k₃| ≤ K₁ * C * (a ^ 2 * v) := by
    refine (abs_mul_le_of n3 b₃).trans ?_
    calc K₁ * a * (C * v ^ 2) ≤ K₁ * a * (C * (a * v)) := by gcongr
      _ = _ := by ring
  have m3 : |(g₂ - 1) * k₂| ≤ K₁ * C * (a ^ 2 * v) := by
    refine (abs_mul_le_of n2 b₂).trans (le_of_eq ?_); ring
  have kk : k₂ ^ 2 ≤ 9 * (a ^ 2 * v) := by
    rw [← sq_abs]
    calc |k₂| ^ 2 ≤ (3 * a * v) ^ 2 := by gcongr
      _ = 9 * (a ^ 2 * v ^ 2) := by ring
      _ ≤ _ := by gcongr
  have PC : a ^ 2 * v ≤ C * (a ^ 2 * v) := le_mul_of_one_le_left P0.le hC
  have q4 : |k₄ + 3 * k₂ ^ 2| ≤ 28 * (C * (a ^ 2 * v)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 3 * k₂ ^ 2)]
    have h1 : C * v ^ 3 ≤ C * (a ^ 2 * v) := by gcongr
    linarith only [h1, b₄, kk, PC]
  have q5 : |k₅ + 10 * k₃ * k₂| ≤ 31 * (C * (a ^ 2 * v)) := by
    refine (abs_add_le _ _).trans ?_
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    have h1 : C * v ^ 4 ≤ C * (a ^ 2 * v) := by gcongr
    have h2 : |k₃ * k₂| ≤ 3 * (C * (a ^ 2 * v)) := by
      refine (abs_mul_le_of b₃ hk).trans ?_
      calc C * v ^ 2 * (3 * a * v) ≤ C * (a * v) * (3 * a * v) := by gcongr
        _ = 3 * (C * (a ^ 2 * v ^ 2)) := by ring
        _ ≤ _ := by gcongr
    linarith only [h1, h2, b₅]
  have r4 := abs_mul_le_of h₄ q4
  have r5 := abs_mul_le_of h₅ q5
  have e1 : K * v ^ 3 ≤ K * (a ^ 2 * v) := by gcongr
  have e2 : a ^ 2 * (v * (8 * (2 * K₁ * C + 80 * G * C + K))) ≤ a ^ 2 * 1 := by gcongr
  have e4 : 0 < G * (C * (a ^ 2 * v)) := by positivity
  have e5 : 0 < K₁ * C * (a ^ 2 * v) := by positivity
  have e3 : 0 < a ^ 2 := by positivity
  have e7 : a ^ 2 * (v * (8 * (2 * K₁ * C + 80 * G * C + K))) =
    16 * (K₁ * C * (a ^ 2 * v)) + 640 * (G * (C * (a ^ 2 * v))) + 8 * (K * (a ^ 2 * v)) := by ring
  rw [e7] at e2
  have e8 : g₂ * k₂ = (g₂ - 1) * k₂ + k₂ := by ring
  rw [e8]
  have f1 := (abs_le.1 n0).1
  have f2 := (abs_le.1 m3).1
  have f3 := (abs_le.1 m5).1
  have f4 := (abs_le.1 r4).1
  have f5 := (abs_le.1 r5).1
  linarith only [f1, f2, f3, f4, f5, e1, e2, e3, e4, e5, m1, m4]

/-- The real inequality behind `closed_far_sum`, in the variables `y` and `v = 1/z`. -/
theorem closed_far_real (R : ℝ) (C K : ℝ) (hC : 1 ≤ C) (hK : 0 < K) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ v₀ ≤ 1 ∧ ∀ v : ℝ, 0 < v → v ≤ v₀ → ∀ y Δ k₂ k₃ k₄ k₅ : ℝ, |y| ≤ R →
      0 ≤ Δ → Δ ≤ 2 → 4 * v ≤ |y| → k₂ = Δ * v ^ 2 + 2 * y * v → |k₂| ≤ C * v → |k₃| ≤ C * v ^ 2 →
      |k₄| ≤ C * v ^ 3 → |k₅| ≤ C * v ^ 4 →
      K * v ^ 3 < gc 2 0 y + gc 2 2 y * k₂ + gc 2 3 y * k₃ + gc 2 4 y * (k₄ + 3 * k₂ ^ 2) +
        gc 2 5 y * (k₅ + 10 * k₃ * k₂) := by
  obtain ⟨K₁, K₁0, near⟩ := gc_two_near
  obtain ⟨G, G1, hG⟩ := abs_gc_le_all 2 R
  obtain ⟨ρ, ρ0, ρ2, ρK⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ K₁ * ρ ≤ 1 / 8 := by
    refine ⟨1 / (2 + 8 * K₁), by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith), ?_⟩
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨c, c0, left⟩ := gc_zero_left 2 R ρ ρ0
  obtain ⟨c', ε, c'0, ε0, right⟩ := gc_two_right R ρ ρ0
  have GG : 0 < G := by linarith
  have CC : 0 < C := by linarith
  refine ⟨min 1 (min (c / (2 * (20 * (G * C ^ 2) + K))) (min (c' * ρ / (20 * (G * C ^ 2) + K))
    (min (1 / (8 * (2 * K₁ * C + 80 * G * C + K))) (ε / C)))), by positivity, min_le_left _ _, ?_⟩
  intro v v0 hv y Δ k₂ k₃ k₄ k₅ hy Δ0 Δ2 hvy hk₂ b₂ b₃ b₄ b₅
  simp only [le_min_iff] at hv
  obtain ⟨v1, hv1, hv2, hv3, hv4⟩ := hv
  rw [le_div_iff₀ (by positivity)] at hv1 hv2 hv3 hv4
  have v2 : v ^ 2 ≤ v := by nlinarith
  have tail := closed_tail G1 hC v0 v1 b₂ b₃ b₄ b₅ (hG 3 (by norm_num) y hy) (hG 4 (by norm_num) y hy)
    (hG 5 (by norm_num) y hy)
  have Kv : K * v ^ 3 ≤ K * v ^ 2 := by
    gcongr K * ?_; exact pow_le_pow_of_le_one v0.le v1 (by norm_num)
  have P0 : 0 < G * C ^ 2 := by positivity
  rcases le_or_gt y (-ρ) with h1 | h1
  · have g0 := left y (by linarith [neg_abs_le y]) h1
    have s2 := abs_mul_le_of (hG 2 (by norm_num) y hy) b₂
    have a2 := neg_abs_le (gc 2 2 y * k₂)
    have G2 : G * (C * v) ≤ G * C ^ 2 * v := by
      have : C ≤ C ^ 2 := by nlinarith
      calc G * (C * v) = G * C * v := by ring
        _ ≤ _ := by gcongr
    have h3 : G * C ^ 2 * v ^ 2 ≤ G * C ^ 2 * v := by gcongr
    have h4 : K * v ^ 2 ≤ K * v := by gcongr
    have h5 : 0 < G * C ^ 2 * v := by positivity
    linarith
  rcases le_or_gt ρ y with h2 | h2
  · have y0 : 0 < y := by linarith
    have k₂0 : 0 ≤ k₂ := by rw [hk₂]; positivity
    have g0 := right y h2 (le_of_abs_le hy) k₂ k₂0 ((le_of_abs_le b₂).trans (by linarith))
    have e1 : c' * (2 * ρ * v) ≤ c' * k₂ := by
      rw [hk₂]; gcongr; nlinarith [mul_nonneg Δ0 (sq_nonneg v), mul_le_mul_of_nonneg_right h2 v0.le]
    have e2 : v * (v * (20 * (G * C ^ 2) + K)) ≤ v * (c' * ρ) := by gcongr
    have e3 : 0 < v * (c' * ρ) := by positivity
    have e4 : 0 < G * C ^ 2 * v ^ 2 := by positivity
    linarith
  · have ay : |y| ≤ ρ := abs_le.2 ⟨h1.le, h2.le⟩
    obtain ⟨n0, n2, n3⟩ := near y (ay.trans ρ2)
    exact closed_middle G1 hC hK K₁0 v0 (by linarith)
      ((mul_le_mul_of_nonneg_left ay K₁0.le).trans ρK) hv3 Δ0 Δ2 hvy hk₂ b₂ b₃ b₄ b₅
      (hG 4 (by norm_num) y hy) (hG 5 (by norm_num) y hy) n0 n2 n3

/-- The real inequality behind `open_far_sum`, in the variables `y` and `v = 1/z`. -/
theorem open_far_real (R : ℝ) (C K : ℝ) (hC : 1 ≤ C) (hK : 0 < K) :
    ∃ v₀ : ℝ, 0 < v₀ ∧ v₀ ≤ 1 ∧ ∀ v : ℝ, 0 < v → v ≤ v₀ → ∀ y k₂ k₃ : ℝ, |y| ≤ R →
      y ≤ -(7 / 8 * v) → |k₂| ≤ C * v → |k₃| ≤ C * v ^ 2 →
      K * v ^ 2 < gc 1 0 y + gc 1 2 y * k₂ + gc 1 3 y * k₃ := by
  obtain ⟨K₁, K₁0, near⟩ := gc_one_near
  obtain ⟨G, G1, hG⟩ := abs_gc_le_all 1 R
  set ρ : ℝ := 1 / (2 + 8 * K₁) with hρ
  have ρ0 : 0 < ρ := by positivity
  have ρ2 : ρ ≤ 1 / 2 := by
    rw [hρ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ρK : K₁ * ρ ≤ 1 / 8 := by
    rw [hρ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨c, c0, left⟩ := gc_zero_left 1 R ρ ρ0
  set H : ℝ := 2 * G * C + K with hH
  set H' : ℝ := K₁ * C + 2 * G * C + 2 * K with hH'
  have GG : 0 < G := by linarith
  have CC : 0 < C := by linarith
  have H0 : 0 < H := by positivity
  have H'0 : 0 < H' := by positivity
  refine ⟨min 1 (min (c / (2 * H)) (1 / (4 * H'))), by positivity, min_le_left _ _, ?_⟩
  intro v v0 hv y k₂ k₃ hy hvy b₂ b₃
  simp only [le_min_iff] at hv
  obtain ⟨v1, hv1, hv2⟩ := hv
  rw [le_div_iff₀ (by positivity)] at hv1 hv2
  have v2 : v ^ 2 ≤ v := by nlinarith
  have s3 := abs_mul_le_of (hG 3 (by norm_num) y hy) b₃
  have a3 := neg_abs_le (gc 1 3 y * k₃)
  have a2 := neg_abs_le (gc 1 2 y * k₂)
  rcases le_or_gt y (-ρ) with h1 | h1
  · have g0 := left y (by linarith [neg_abs_le y]) h1
    have s2 := abs_mul_le_of (hG 2 (by norm_num) y hy) b₂
    have e1 : G * (C * v ^ 2) ≤ G * (C * v) := by gcongr
    have e2 : K * v ^ 2 ≤ K * v := by gcongr
    have e3 : v * (2 * H) = 4 * (G * (C * v)) + 2 * (K * v) := by rw [hH]; ring
    linarith
  · have yneg : y < 0 := by linarith
    have ay : |y| = -y := abs_of_neg yneg
    obtain ⟨n0, n2⟩ := near y (by rw [ay]; linarith)
    rw [ay] at n0 n2
    set a := -y with ha
    have ha' : y = -a := by rw [ha]; ring
    have a0 : 0 < a := by linarith
    have va : v ≤ 2 * a := by linarith
    have m2 := abs_le.1 n0
    have m4 : K₁ * a ^ 3 ≤ a / 8 := by
      have h1 : K₁ * a ≤ 1 / 8 := (by gcongr; linarith : K₁ * a ≤ K₁ * ρ).trans ρK
      have h2 : a ^ 2 ≤ a := by nlinarith
      calc K₁ * a ^ 3 = (K₁ * a) * a ^ 2 := by ring
        _ ≤ 1 / 8 * a := by gcongr
        _ = _ := by ring
    have s2 := abs_mul_le_of n2 b₂
    have e1 : G * (C * v ^ 2) ≤ 2 * (G * C * a * v) := by
      have : v * v ≤ 2 * a * v := by gcongr
      calc G * (C * v ^ 2) = G * C * (v * v) := by ring
        _ ≤ G * C * (2 * a * v) := by gcongr
        _ = _ := by ring
    have e2 : K * v ^ 2 ≤ 2 * (K * a * v) := by
      have : v * v ≤ 2 * a * v := by gcongr
      calc K * v ^ 2 = K * (v * v) := by ring
        _ ≤ K * (2 * a * v) := by gcongr
        _ = _ := by ring
    have e3 : a * (v * (4 * H')) ≤ a * 1 := by gcongr
    have e4 : a * (v * (4 * H')) = 4 * (K₁ * a * (C * v)) + 8 * (G * C * a * v) + 8 * (K * a * v) := by
      rw [hH']; ring
    rw [e4] at e3
    linarith [m2.1]

/-- Four cumulants at once for closed strings. -/
theorem cumul_closed_bounds (r : ℕ) (R : ℝ) (hR : 1 ≤ R) {b Y z : ℝ} (hz : 1 ≤ z)
    (h0 : 0 ≤ 2 * r * z - b) (h2 : 2 * r * z - b ≤ 2) (hy : |b / z - Y / z ^ 2 - r| ≤ R) :
    ∀ m : ℕ, 1 ≤ m → m ≤ 4 → |cumul b Y z m| ≤ 24 * (3 * r + 8 + 5 * R) * (1 / z) ^ m := by
  intro m m1 m4
  have z0 : 0 < z := by linarith
  have v1 : 1 / z ≤ 1 := by rw [div_le_one z0]; exact hz
  have v0 : 0 < 1 / z := by positivity
  rw [cumul_closed (r := r) z0 m, abs_mul, abs_of_pos (pow_pos v0 m), abs_mul, Nat.abs_cast]
  gcongr
  · have : m.factorial ≤ Nat.factorial 4 := Nat.factorial_le m4
    exact_mod_cast this
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast m1
    have hm4 : (m : ℝ) ≤ 4 := by exact_mod_cast m4
    have r0 : (0 : ℝ) ≤ r := by positivity
    have e1 : 0 ≤ (2 * r * z - b) * (1 / z) := by positivity
    have e2 : (2 * r * z - b) * (1 / z) ≤ 2 := by nlinarith
    set w := (2 * r * z - b) * (1 / z)
    set y := b / z - Y / z ^ 2 - r
    rw [abs_le] at hy ⊢
    rw [mul_assoc (m : ℝ) _ (1 / z)]
    constructor <;> nlinarith [mul_nonneg (by linarith : 0 ≤ (m : ℝ) - 1) r0, mul_nonneg (by linarith : 0 ≤ 4 - (m : ℝ)) r0]

/-- Two cumulants at once for open strings. -/
theorem cumul_open_bounds (r : ℕ) (R : ℝ) (hR : 1 ≤ R) {b Y z : ℝ} (hz : 1 ≤ z)
    (h0 : |b - r * z| ≤ 1) (hy : |b / z - Y / z ^ 2 - r| ≤ R) :
    ∀ m : ℕ, 1 ≤ m → m ≤ 2 → |cumul b Y z m| ≤ 2 * (r + 2 + 3 * R) * (1 / z) ^ m := by
  intro m m1 m4
  have z0 : 0 < z := by linarith
  have v1 : 1 / z ≤ 1 := by rw [div_le_one z0]; exact hz
  have v0 : 0 < 1 / z := by positivity
  rw [cumul_open (r := r) z0 m, abs_mul, abs_of_pos (pow_pos v0 m), abs_mul, Nat.abs_cast]
  gcongr
  · have : m.factorial ≤ Nat.factorial 2 := Nat.factorial_le m4
    exact_mod_cast this
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast m1
    have hm4 : (m : ℝ) ≤ 2 := by exact_mod_cast m4
    have r0 : (0 : ℝ) ≤ r := by positivity
    have e1 : |(b - r * z) * (1 / z)| ≤ 1 := by
      rw [abs_mul, abs_of_pos v0]; nlinarith [abs_nonneg (b - r * z)]
    set w := (b - r * z) * (1 / z)
    set y := b / z - Y / z ^ 2 - r
    rw [abs_le] at hy e1 ⊢
    rw [mul_assoc (m : ℝ) _ (1 / z)]
    constructor <;> nlinarith

/-- Closed strings, under the hypotheses below: the sum of the first six terms of the expansion
about the mean is positive when `|t| ≥ 4`. -/
theorem closed_far_sum (r : ℕ) (R : ℝ) (hR : 1 ≤ R) (K : ℝ) (hK : 0 < K) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ z : ℝ, Z ≤ z → ∀ b Y : ℝ, 0 ≤ 2 * r * z - b → 2 * r * z - b ≤ 2 →
      4 ≤ |b - Y / z - r * z| → |b / z - Y / z ^ 2 - r| ≤ R →
      K / z ^ 3 < ∑ n ∈ Finset.range 6, gc 2 n (b / z - Y / z ^ 2 - r) *
        mom b Y (b / z - Y / z ^ 2) z n := by
  obtain ⟨v₀, h0, h1, H⟩ := closed_far_real R (24 * (3 * r + 8 + 5 * R)) K (by
    have : (0 : ℝ) ≤ r := by positivity
    linarith) hK
  refine ⟨1 / v₀, by rw [le_div_iff₀ h0]; linarith, fun z hz b Y d0 d2 ht hy => ?_⟩
  have z1 : 1 ≤ z := le_trans (by rw [le_div_iff₀ h0]; linarith) hz
  have z0 : 0 < z := by linarith
  have cb := cumul_closed_bounds r R hR z1 d0 d2 hy
  have h := H (1 / z) (by positivity) (by rw [div_le_iff₀ z0]; rwa [div_le_iff₀ h0, mul_comm] at hz)
    (b / z - Y / z ^ 2 - r) (2 * r * z - b) (cumul b Y z 1) (cumul b Y z 2) (cumul b Y z 3)
    (cumul b Y z 4) hy d0 d2 (by
      have : b / z - Y / z ^ 2 - r = (b - Y / z - r * z) * (1 / z) := by field_simp
      rw [this, abs_mul, abs_of_pos (by positivity : 0 < 1 / z)]
      gcongr) (by rw [cumul_closed (r := r) z0 1]; simp; ring) (by simpa using cb 1 le_rfl (by norm_num))
    (cb 2 (by norm_num) (by norm_num)) (cb 3 (by norm_num) (by norm_num)) (cb 4 (by norm_num) le_rfl)
  obtain ⟨m0, m1, m2, m3, m4, m5, -⟩ := mom_cumul b Y (b / z - Y / z ^ 2) z0
  have c0 : cumul b Y z 0 - (b / z - Y / z ^ 2) = 0 := by simp [cumul]
  rw [c0] at m1 m2 m3 m4 m5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4, m5]
  calc K / z ^ 3 = K * (1 / z) ^ 3 := by rw [one_div, inv_pow]; rfl
    _ < _ := h
    _ = _ := by ring

/-- Open strings, under the hypotheses below: the sum of the first four terms of the expansion
about the mean is positive when `X ≥ 1`. -/
theorem open_far_sum (r : ℕ) (R : ℝ) (hR : 1 ≤ R) (K : ℝ) (hK : 0 < K) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ z : ℝ, Z ≤ z → ∀ b Y : ℝ, |b - r * z| ≤ 1 / 8 → 1 ≤ Y / z →
      |b / z - Y / z ^ 2 - r| ≤ R →
      K / z ^ 2 < ∑ n ∈ Finset.range 4, gc 1 n (b / z - Y / z ^ 2 - r) *
        mom b Y (b / z - Y / z ^ 2) z n := by
  obtain ⟨v₀, h0, h1, H⟩ := open_far_real R (2 * (r + 2 + 3 * R)) K (by
    have : (0 : ℝ) ≤ r := by positivity
    linarith) hK
  refine ⟨1 / v₀, by rw [le_div_iff₀ h0]; linarith, fun z hz b Y d ht hy => ?_⟩
  have z1 : 1 ≤ z := le_trans (by rw [le_div_iff₀ h0]; linarith) hz
  have z0 : 0 < z := by linarith
  have cb := cumul_open_bounds r R hR z1 (d.trans (by norm_num)) hy
  have h := H (1 / z) (by positivity) (by rw [div_le_iff₀ z0]; rwa [div_le_iff₀ h0, mul_comm] at hz)
    (b / z - Y / z ^ 2 - r) (cumul b Y z 1) (cumul b Y z 2) hy (by
      have : b / z - Y / z ^ 2 - r = (b - r * z - Y / z) * (1 / z) := by field_simp; ring
      rw [this, ← neg_mul]
      gcongr
      linarith [(abs_le.1 d).2]) (by simpa using cb 1 le_rfl (by norm_num))
    (cb 2 (by norm_num) (by norm_num))
  obtain ⟨m0, m1, m2, m3, -, -, -⟩ := mom_cumul b Y (b / z - Y / z ^ 2) z0
  have c0 : cumul b Y z 0 - (b / z - Y / z ^ 2) = 0 := by simp [cumul]
  rw [c0] at m1 m2 m3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3]
  calc K / z ^ 2 = K * (1 / z) ^ 2 := by rw [one_div, inv_pow]; rfl
    _ < _ := h
    _ = _ := by ring

end ClosedStringFourPointPositivity23
