/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import ClosedStringFourPointPositivity23.SaddleOuter

/-!
# High spins: positivity of the normalised integral

The central part of the integral, and its comparison with the outer part.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Complex MeasureTheory Filter Topology

theorem sinh_sq_div_le {u : ℝ} (hu : 0 < u) (hh : Real.cosh u ≤ 11) :
    Real.sinh u ^ 2 / 12 ≤ Real.cosh u - 1 := by
  have h1 := Real.cosh_sq u
  have h2 := one_lt_cosh_of_pos hu
  nlinarith

/-- The error in the exponent on the central segment. -/
theorem central_error {k r N : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 2) (hN : 4 * (r + 1) ≤ N)
    {b m u θ p : ℝ} (hu : 0 < u)
    (hh : Real.cosh u ≤ 11) (hb : 0 ≤ b) (hp1 : 231 * ((r : ℝ) + 1) ≤ p ^ 2)
    (hp : p ^ 6 = N * Real.sinh u ^ 2 * Tu u)
    (hm : (k * N : ℝ) * (Real.sinh u * Tu u) + b * (Real.cosh u / Real.sinh u) = m)
    (hn : 3072 * ((r : ℝ) + 1) ≤ N * Real.sinh u ^ 2)
    (hb1 : 22000 * b ≤ N * Real.sinh u ^ 2 * Tu u)
    (h0 : 0 ≤ θ) (h1 : θ ≤ Real.sinh u / (60 * p ^ 2)) (h2 : θ ≤ Real.pi / 2) :
    ‖expoG k N (r + 1) b m u θ + (curv (k * N) b u * θ ^ 2 / 2 : ℝ)‖ ≤ 1 / 4 := by
  have hs := Real.sinh_pos_iff.2 hu
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hkr : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have hp0 : 0 < p ^ 2 := by linarith
  have hT := (one_div_pos.2 (Real.cosh_pos u)).trans_le (Tu_pos hu)
  have hT11 : 1 / 11 ≤ Tu u := (one_div_le_one_div_of_le (Real.cosh_pos u) hh).trans (Tu_pos hu)
  have hsin : Real.sin θ ≤ θ := Real.sin_le h0
  have hτ : Real.sin θ / Real.sinh u ≤ 1 / (60 * p ^ 2) := by
    rw [div_le_iff₀ hs]; refine (hsin.trans h1).trans (le_of_eq (by ring))
  have hτ2 : 1 / (60 * p ^ 2) ≤ 1 / (13860 * ((r : ℝ) + 1)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hτ3 : 1 / (13860 * ((r : ℝ) + 1)) ≤ 1 / 13860 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsinle : Real.sin θ ≤ Real.sinh u := by
    have : Real.sin θ / Real.sinh u ≤ 1 := by linarith
    rwa [div_le_one hs] at this
  have hn0 : 0 < N * Real.sinh u ^ 2 := by linarith
  have a1 := Psi_taylor (a := k * N) (m := m) (by positivity) hb hu hh h0 h2 hsinle hm
  have a2 := norm_expErr_le hN hu hh h0 h2 (by linarith)
  have a3 : 8 / (N * (Real.cosh u - 1)) ≤ 1 / 32 := by
    have := mul_le_mul_of_nonneg_left (sinh_sq_div_le hu hh) (Nat.cast_nonneg (α := ℝ) N)
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have a4 : 432 * ((r : ℝ) + 1) * (Real.sin θ / Real.sinh u) ≤ 1 / 32 := by
    calc _ ≤ 432 * ((r : ℝ) + 1) * (1 / (13860 * ((r : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (hτ.trans hτ2) (by positivity)
      _ = 432 / 13860 := by field_simp
      _ ≤ 1 / 32 := by norm_num
  have a5 : 500 * (k * N / Real.sinh u + b / Real.sinh u ^ 3) * θ ^ 3 ≤ 1 / 16 := by
    calc _ ≤ 500 * (k * N / Real.sinh u + b / Real.sinh u ^ 3) *
          (Real.sinh u / (60 * p ^ 2)) ^ 3 := by gcongr
      _ = 500 * (k * (N * Real.sinh u ^ 2) + b) / (216000 * p ^ 6) := by field_simp; ring
      _ ≤ 1 / 16 := by
        have b1 : k * (N * Real.sinh u ^ 2) ≤ 2 * (N * Real.sinh u ^ 2) := by gcongr
        have b2 : N * Real.sinh u ^ 2 * (1 / 11) ≤ N * Real.sinh u ^ 2 * Tu u := by gcongr
        rw [hp, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
  have e : expoG k N (r + 1) b m u θ + (curv (k * N) b u * θ ^ 2 / 2 : ℝ) =
      (Psi (k * N) b m u θ - Psi (k * N) b m u 0 + (curv (k * N) b u * θ ^ 2 / 2 : ℝ)) +
        k * expErr N (r + 1) u θ := by rw [expoG]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_natCast]
  have : (k : ℝ) * ‖expErr N (r + 1) u θ‖ ≤ 2 * (1 / 32 + 1 / 32) := by gcongr; linarith
  linarith

theorem curv_le {k N : ℕ} (hk : k ≤ 2) {b u : ℝ} (hb : 0 ≤ b) (hu : 0 < u)
    (hh : Real.cosh u ≤ 11) : curv (k * N) b u ≤ 22 * (N * Tu u) := by
  have hkr : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have hT := (one_div_pos.2 (Real.cosh_pos u)).trans_le (Tu_pos hu)
  have h1 : 0 ≤ b / Real.sinh u ^ 2 := by positivity
  have h2 : (k * N : ℝ) * (Real.cosh u * Tu u) ≤ 2 * N * (11 * Tu u) := by gcongr
  have h3 : (0 : ℝ) ≤ k * N := by positivity
  rw [curv]; linarith

/-- The integrand on the outer segment. -/
theorem outer_bound {k r N : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 2) (hN : 4 * (r + 1) ≤ N)
    {b m u θ p : ℝ} (hu : 0 < u) (hh : Real.cosh u ≤ 11) (hb : 0 ≤ b) (hp0 : 0 < p)
    (hp : p ^ 6 = N * Real.sinh u ^ 2 * Tu u)
    (hn : 3072 * ((r : ℝ) + 1) ≤ N * Real.sinh u ^ 2)
    (hb1 : 22000 * b ≤ N * Real.sinh u ^ 2 * Tu u) (hb2 : 16 * b ≤ N * Real.sinh u)
    (h1 : Real.sinh u / (60 * p ^ 2) ≤ θ) (h2 : θ ≤ Real.pi / 2) :
    -(exp (expoG k N (r + 1) b m u θ)).re ≤ Real.exp (48 * (r + 1)) *
      (Real.exp (-(p ^ 2 / 1254528000)) * Real.exp (-(N * Tu u / 348480) * θ ^ 2) +
        Real.exp (-(N * Real.sinh u * Tu u / 16))) := by
  have hs := Real.sinh_pos_iff.2 hu
  have h0 : 0 ≤ θ := le_trans (by positivity) h1
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hkr : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hT := (one_div_pos.2 (Real.cosh_pos u)).trans_le (Tu_pos hu)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ((neg_le_abs _).trans (abs_re_le_norm _)).trans ?_
  rw [norm_exp]
  have a1 : (expoG k N (r + 1) b m u θ).re ≤ 48 * (r + 1) +
      (-(k * N * mth u θ) + b * (Real.log ‖es u θ‖ - Real.log (Real.sinh u))) := by
    have e := expErr_re_le hN hu hh (by
      have := mul_le_mul_of_nonneg_left (sinh_sq_div_le hu hh) hN0
      linarith) h0 h2
    rw [expoG, add_re, Psi_re_sub hu, ← ofReal_natCast, re_ofReal_mul]
    have : (k : ℝ) * (expErr N (r + 1) u θ).re ≤ 2 * (24 * (r + 1)) :=
      (mul_le_mul_of_nonneg_left e (by linarith)).trans (by gcongr)
    linarith
  refine (Real.exp_le_exp.2 a1).trans ?_
  rw [Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rcases outer_exponent (a := k * N) hN0 (by nlinarith) hb hu hh h0 h2 hb1 hb2 with h | h
  · refine (Real.exp_le_exp.2 h).trans ?_
    rw [← Real.exp_add]
    refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    have c1 : θ / 2 ≤ Real.sin θ := by
      have := Real.mul_le_sin h0 h2
      have hq := Real.pi_le_four
      have : θ / 2 ≤ 2 / Real.pi * θ := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ two_pos Real.pi_pos]; nlinarith
      linarith
    have c2 : N * Tu u * (θ / 2) ^ 2 ≤ N * Tu u * Real.sin θ ^ 2 := by gcongr
    have c3 : p ^ 2 / 3600 ≤ N * Tu u * θ ^ 2 := by
      calc p ^ 2 / 3600 = p ^ 6 / (3600 * p ^ 4) := by field_simp
        _ = N * Tu u * (Real.sinh u / (60 * p ^ 2)) ^ 2 := by rw [hp]; field_simp; ring
        _ ≤ _ := by gcongr
    linarith
  · refine (Real.exp_le_exp.2 h).trans ?_
    exact le_add_of_nonneg_left (by positivity)

theorem exists_large (r : ℕ) : ∃ p0 : ℝ, 12 ≤ p0 ∧ 231 * ((r : ℝ) + 1) ≤ p0 ∧ ∀ p, p0 ≤ p →
    Real.exp (48 * (r + 1)) * (1050 * Real.exp (-(p ^ 2 / 1254528000))) ≤ 1 / 100 ∧
    ∀ X, p / 11 ≤ X → Real.exp (48 * (r + 1)) * (2 * (X * Real.exp (-(X / 16)))) ≤ 1 / 100 := by
  set B := Real.exp (48 * ((r : ℝ) + 1))
  have t1 : Tendsto (fun p : ℝ => B * (1050 * Real.exp (-(p ^ 2 / 1254528000)))) atTop
      (𝓝 (B * (1050 * 0))) := by
    refine ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul _).const_mul _
    exact (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
  have t2 : Tendsto (fun X : ℝ => B * (2 * (16 * ((X / 16) ^ 1 * Real.exp (-(X / 16)))))) atTop
      (𝓝 (B * (2 * (16 * 0)))) := by
    refine ((((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ?_).const_mul _).const_mul
      _).const_mul _
    exact tendsto_id.atTop_div_const (by norm_num)
  simp only [mul_zero] at t1 t2
  obtain ⟨p1, h1⟩ := eventually_atTop.1 (t1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 100))
  obtain ⟨X1, h2⟩ := eventually_atTop.1 (t2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 100))
  refine ⟨max (max 12 (231 * ((r : ℝ) + 1))) (max p1 (11 * X1)),
    (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    fun p hp => ⟨h1 p (((le_max_left _ _).trans (le_max_right _ _)).trans hp), fun X hX => ?_⟩⟩
  have h3 : 11 * X1 ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hp
  refine le_trans (le_of_eq ?_) (h2 X (by linarith))
  rw [pow_one]; ring

theorem integral_expoG_pos (r : ℕ) : ∃ p0 : ℝ, 12 ≤ p0 ∧ ∀ (k N : ℕ) (b m u p : ℝ) (g : ℝ → ℝ),
    1 ≤ k → k ≤ 2 → 4 * (r + 1) ≤ N → 0 < u → Real.cosh u ≤ 11 → 0 ≤ b → p0 ≤ p →
    p ^ 6 = N * Real.sinh u ^ 2 * Tu u →
    (k * N : ℝ) * (Real.sinh u * Tu u) + b * (Real.cosh u / Real.sinh u) = m →
    3072 * ((r : ℝ) + 1) ≤ N * Real.sinh u ^ 2 →
    22000 * b ≤ N * Real.sinh u ^ 2 * Tu u → 16 * b ≤ N * Real.sinh u → Continuous g →
    (∀ θ ∈ Set.Icc 0 (Real.pi / 2), g θ = (exp (expoG k N (r + 1) b m u θ)).re) →
    0 < ∫ θ in (0 : ℝ)..(Real.pi / 2), g θ := by
  obtain ⟨p0, h12, hr0, hlarge⟩ := exists_large r
  refine ⟨p0, h12, ?_⟩
  intro k N b m u p g hk1 hk hN hu hh hb hp0 hp hm hn hb1 hb2 hg hgG
  obtain ⟨l1, l2⟩ := hlarge p hp0
  have hp12 : 12 ≤ p := h12.trans hp0
  have hppos : 0 < p := by linarith
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hs := Real.sinh_pos_iff.2 hu
  have hs11 : Real.sinh u ≤ 11 := (Real.sinh_lt_cosh u).le.trans hh
  have hT := (one_div_pos.2 (Real.cosh_pos u)).trans_le (Tu_pos hu)
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hπ := Real.pi_gt_three
  have hπ4 := Real.pi_le_four
  have hp2 : 144 ≤ p ^ 2 := by nlinarith
  have ht1 : Real.sinh u / (60 * p ^ 2) ≤ Real.pi / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hNT : (N * Tu u : ℝ) = p ^ 6 / Real.sinh u ^ 2 := by rw [hp]; field_simp
  have hcen : ∀ θ ∈ Set.Icc 0 (Real.sinh u / (60 * p ^ 2)),
      Real.exp (-(curv (k * N) b u * θ ^ 2 / 2)) / 2 ≤ g θ := by
    intro θ hθ
    rw [hgG θ ⟨hθ.1, hθ.2.trans ht1⟩]
    have := re_exp_ge (q := curv (k * N) b u * θ ^ 2 / 2)
      (central_error hk1 hk hN hu hh hb (by nlinarith) hp hm hn hb1 hθ.1 hθ.2 (hθ.2.trans ht1))
    refine this.trans (le_of_eq ?_)
    congr 2; push_cast; ring
  have ht21 : Real.sinh u / (5 * p ^ 3) ≤ Real.sinh u / (60 * p ^ 2) := by
    apply div_le_div_of_nonneg_left hs.le (by positivity)
    nlinarith [sq_nonneg p]
  refine integral_pos_of_bounds hg (t2 := Real.sinh u / (5 * p ^ 3)) (by positivity) ht21 ht1
    (by linarith) (β := N * Tu u / 348480) (by positivity) (Real.exp_pos (48 * ((r : ℝ) + 1))).le
    (Real.exp_pos (-(p ^ 2 / 1254528000))).le (Real.exp_pos (-(N * Real.sinh u * Tu u / 16))).le
    (fun θ hθ => (by positivity : (0 : ℝ) ≤ _).trans (hcen θ hθ)) ?_ ?_ ?_
  · intro θ hθ
    refine le_trans ?_ (hcen θ ⟨hθ.1, hθ.2.trans ht21⟩)
    have c1 : curv (k * N) b u * θ ^ 2 ≤ 22 / 25 := by
      calc _ ≤ 22 * (N * Tu u) * θ ^ 2 := by gcongr; exact curv_le hk hb hu hh
        _ ≤ 22 * (N * Tu u) * (Real.sinh u / (5 * p ^ 3)) ^ 2 := by
          have := hθ.1
          gcongr; exact hθ.2
        _ = 22 / 25 := by rw [hNT]; field_simp; norm_num
    linarith [Real.add_one_le_exp (-(curv (k * N) b u * θ ^ 2 / 2))]
  · intro θ hθ
    rw [hgG θ ⟨le_trans (by positivity) hθ.1, hθ.2⟩]
    exact outer_bound hk1 hk hN hu hh hb hppos hp hn hb1 hb2 hθ.1 hθ.2
  · set X := N * Real.sinh u * Tu u with hX
    have hXp : X * (Real.sinh u / p ^ 3) = p ^ 3 := by
      have : X * Real.sinh u = p ^ 6 := by rw [hp, hX]; ring
      rw [← mul_div_assoc, this]; field_simp
    have hX0 : 0 < X := by positivity
    have hX1 : p / 11 ≤ X := by
      have h6 : X * Real.sinh u = p ^ 6 := by rw [hp, hX]; ring
      have : p ≤ p ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    have hy : 0 < Real.sinh u / p ^ 3 := by positivity
    set y := Real.sinh u / p ^ 3 with hydef
    have l3 := l2 X hX1
    have hXy : 1 ≤ X * y := by rw [hXp]; exact one_le_pow₀ (by linarith)
    have hsq : √(Real.pi / (N * Tu u / 348480)) ≤ 1050 * y := by
      rw [Real.sqrt_le_left (by positivity), hNT, hydef]
      have := Real.pi_lt_d2
      calc _ = 348480 * Real.pi * (Real.sinh u / p ^ 3) ^ 2 := by field_simp
        _ ≤ 1050 ^ 2 * (Real.sinh u / p ^ 3) ^ 2 := by gcongr; linarith
        _ = _ := by ring
    have ht : Real.sinh u / (5 * p ^ 3) / 4 = y / 20 := by rw [hydef]; field_simp; norm_num
    rw [ht, mul_add]
    set B := Real.exp (48 * ((r : ℝ) + 1))
    have hB : 0 < B := Real.exp_pos _
    set E1 := Real.exp (-(p ^ 2 / 1254528000))
    have hE1 : 0 < E1 := Real.exp_pos _
    set E2 := Real.exp (-(X / 16))
    have hE2 : 0 < E2 := Real.exp_pos _
    have f1 : B * (E1 * √(Real.pi / (N * Tu u / 348480))) ≤ 1 / 100 * y := by
      calc _ ≤ B * (E1 * (1050 * y)) := by gcongr
        _ = B * (1050 * E1) * y := by ring
        _ ≤ _ := by gcongr
    have f2 : B * (2 * E2) ≤ 1 / 100 * y := by
      calc B * (2 * E2) ≤ B * (2 * E2) * (X * y) := le_mul_of_one_le_right (by positivity) hXy
        _ = B * (2 * (X * E2)) * y := by ring
        _ ≤ _ := by gcongr
    linarith

end ClosedStringFourPointPositivity23
