/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import ClosedStringFourPointPositivity23.Setup
public import ClosedStringFourPointPositivity23.SaddleExponent
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# High spins: choice of the saddle point

The abscissa of the contour comes from the intermediate value theorem, on an interval that keeps
the parameters of the saddle-point estimate large.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Filter Topology

/-- The saddle-point equation is `saddleF (k N) j u = l + j`. -/
def saddleF (a b u : ℝ) : ℝ :=
  a * (Real.sinh u * Tu u) + b * (Real.cosh u / Real.sinh u)

theorem continuousOn_saddleF (a b : ℝ) {c d : ℝ} (hc : 0 < c) :
    ContinuousOn (saddleF a b) (Set.Icc c d) := by
  have hs : ∀ x ∈ Set.Icc c d, Real.sinh x ≠ 0 := fun x hx =>
    (Real.sinh_pos_iff.2 (hc.trans_le hx.1)).ne'
  have hc' : ∀ x ∈ Set.Icc c d, Real.cosh x + 1 ≠ 0 := fun x _ => by
    have := Real.cosh_pos x; positivity
  have c1 := Real.continuous_sinh.continuousOn (s := Set.Icc c d)
  have c2 := Real.continuous_cosh.continuousOn (s := Set.Icc c d)
  exact (continuousOn_const.mul (c1.mul (((c2.add continuousOn_const).log hc').sub (c1.log hs)))).add
    (continuousOn_const.mul (c2.div c1 hs))

theorem exp_three_bounds : 19 ≤ Real.exp 3 ∧ Real.exp 3 ≤ 21 := by
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
  have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
  rw [e]
  norm_num at h1 h2 ⊢
  constructor <;> linarith

theorem cosh_three : Real.cosh 3 ≤ 11 ∧ 79 / 80 * Real.cosh 3 ≤ Real.sinh 3 := by
  obtain ⟨h1, h2⟩ := exp_three_bounds
  have h3 : Real.exp (-3) ≤ 1 / 19 := by
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) h1
  rw [Real.cosh_eq, Real.sinh_eq]
  constructor <;> linarith

theorem le_saddleF_three {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * (79 / 80) + b ≤ saddleF a b 3 := by
  have hs := Real.sinh_pos_iff.2 (by norm_num : (0 : ℝ) < 3)
  have hc := Real.cosh_pos 3
  have h1 : 79 / 80 ≤ Real.sinh 3 * Tu 3 := by
    calc (79 / 80 : ℝ) ≤ Real.sinh 3 * (1 / Real.cosh 3) := by
          rw [mul_one_div, le_div_iff₀ hc]; exact cosh_three.2
      _ ≤ _ := by gcongr; exact Tu_pos (by norm_num)
  have h2 : 1 ≤ Real.cosh 3 / Real.sinh 3 := by
    rw [one_le_div hs]; exact (Real.sinh_lt_cosh 3).le
  have := mul_le_mul_of_nonneg_left h1 ha
  have := mul_le_mul_of_nonneg_left h2 hb
  rw [saddleF]; linarith

/-- The lower bound for the large parameter of the saddle-point estimate. -/
theorem sigma_ge {N : ℕ} {u L P Q : ℝ} (hu : 0 < u) (hh : Real.cosh u ≤ 11)
    (hN : 1 ≤ Real.log N) (hL : L ≤ 2 * Real.log N) (hQ : 0 ≤ Q) (hP : 8 * Q ≤ P)
    (hsq : 11 * (Q * L) ≤ √(N : ℝ)) (hs1 : P ≤ N * Real.sinh u ^ 2) :
    Q * L ≤ N * Real.sinh u ^ 2 * Tu u := by
  have hs := Real.sinh_pos_iff.2 hu
  have hNr : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · norm_num at hN
    · exact_mod_cast h
  have hT11 : 1 / 11 ≤ Tu u := (one_div_le_one_div_of_le (Real.cosh_pos u) hh).trans (Tu_pos hu)
  have hn0 : 0 ≤ N * Real.sinh u ^ 2 := by positivity
  rcases le_total (N * Real.sinh u ^ 4) 1 with h | h
  · have h1 : Real.log N + 4 * Real.log (Real.sinh u) ≤ 0 := by
      have := Real.log_nonpos (by positivity) h
      rwa [Real.log_mul hNr.ne' (by positivity), Real.log_pow] at this
    have h2 : 0 ≤ Real.log (Real.cosh u + 1) := Real.log_nonneg (by linarith [Real.cosh_pos u])
    have h3 : Real.log N / 4 ≤ Tu u := by rw [Tu]; linarith
    calc Q * L ≤ Q * (2 * Real.log N) := by gcongr
      _ = 8 * Q * (Real.log N / 4) := by ring
      _ ≤ N * Real.sinh u ^ 2 * Tu u := mul_le_mul (hP.trans hs1) h3 (by linarith) hn0
  · have h1 : √(N : ℝ) ≤ N * Real.sinh u ^ 2 := by
      rw [Real.sqrt_le_left hn0]; nlinarith
    have := mul_le_mul h1 hT11 (by norm_num) hn0
    linarith

theorem saddleF_low {N : ℕ} {a b u L P K : ℝ} (hu : 0 < u) (ha2 : a ≤ 2 * N)
    (hb : 0 ≤ b) (hK : 0 ≤ K) (hbL : b ≤ K * L)
    (hN : 6 ≤ Real.log N) (hL : Real.log N ≤ L) (hP : 1 ≤ P)
    (hs1 : Real.sinh u ≤ 1) (hs2 : N * Real.sinh u ^ 2 = P) :
    saddleF a b u ≤ (2 * √P + 2 * K) * √(N : ℝ) * L + b := by
  have hs := Real.sinh_pos_iff.2 hu
  have hL0 : 0 ≤ L := by linarith
  have hNr : (1 : ℝ) ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · norm_num at hN
    · exact_mod_cast h
  have hc2 : Real.cosh u ≤ 2 := by
    have := Real.cosh_sq u
    nlinarith [Real.cosh_pos u]
  have hT0 := (one_div_pos.2 (Real.cosh_pos u)).trans_le (Tu_pos hu)
  have h1 : 0 ≤ Real.log N + 2 * Real.log (Real.sinh u) := by
    have := Real.log_nonneg (hs2 ▸ hP)
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
  have h2 : Real.log (Real.cosh u + 1) ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < Real.cosh u + 1 by positivity)
    linarith
  have hT : Tu u ≤ L := by rw [Tu]; linarith
  have h3 : N * Real.sinh u = √P * √(N : ℝ) := by
    rw [← hs2, Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
    nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ N)]
  have h4 : a * (Real.sinh u * Tu u) ≤ 2 * √P * √(N : ℝ) * L := by
    calc _ ≤ 2 * N * (Real.sinh u * L) := by gcongr
      _ = 2 * (N * Real.sinh u) * L := by ring
      _ = _ := by rw [h3]; ring
  have h5 : 1 ≤ √(N : ℝ) * Real.sinh u := by
    have h6 : (1 : ℝ) ≤ √P := Real.one_le_sqrt.2 hP
    have h7 : √(N : ℝ) * (√(N : ℝ) * Real.sinh u) = √(N : ℝ) * √P := by
      rw [← mul_assoc, Real.mul_self_sqrt (by positivity), h3]; ring
    have h8 : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by linarith)
    rw [mul_left_cancel₀ h8.ne' h7]; exact h6
  have h6 : b * (Real.cosh u / Real.sinh u) ≤ 2 * K * √(N : ℝ) * L := by
    calc _ ≤ K * L * (2 * √(N : ℝ)) := by
          gcongr
          rw [div_le_iff₀ hs]; linarith
      _ = _ := by ring
  rw [saddleF]; linarith

theorem eventually_large (C : ℝ) : ∀ᶠ N : ℕ in atTop,
    C ≤ Real.log N ∧ C ≤ N ∧ C * Lam N ≤ √(N : ℝ) := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 := (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop (max C 1)
  have h2 := hN.eventually_ge_atTop C
  have hc : 0 < 1 / (2 * (|C| + 1)) := by positivity
  have h3 := hN.eventually ((isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound hc)
  filter_upwards [h1, h2, h3] with N h1 h2 h3
  simp only [Function.comp_apply] at h1
  refine ⟨(le_max_left _ _).trans h1, h2, ?_⟩
  have hl : 1 ≤ Real.log N := (le_max_right _ _).trans h1
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity),
    one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h3
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hγ0 := Real.one_half_lt_eulerMascheroniConstant
  have hC := le_abs_self C
  have hL : Lam N ≤ 2 * Real.log N := by rw [Lam]; linarith
  have hL0 : 0 ≤ Lam N := by rw [Lam]; linarith
  calc C * Lam N ≤ (|C| + 1) * (2 * Real.log N) := by gcongr; linarith
    _ = Real.log N * (2 * (|C| + 1)) := by ring
    _ ≤ _ := h3

/-- The choice of the contour: a saddle point, with the parameters that the estimate of the integral needs. -/
theorem exists_saddle (k r : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 2) (hr : 1 ≤ r) (K C : ℝ) (hK : 1 ≤ K)
    (hC : 1 ≤ C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K * Lam N → ∀ l : ℕ,
      M * √(N : ℝ) * Lam N ≤ l →
      (k * N / 80 : ℝ) ≤ ((k * (N + 1 - 2 * r) : ℕ) : ℝ) - l →
      ∃ u : ℝ, 0 < u ∧ Real.cosh u ≤ 11 ∧ saddleF (k * N) j u = ((l + j : ℕ) : ℝ) ∧
        C ≤ N * Real.sinh u ^ 2 ∧ 22000 * (j : ℝ) ≤ N * Real.sinh u ^ 2 * Tu u ∧
        16 * (j : ℝ) ≤ N * Real.sinh u ∧ C ≤ N * Real.sinh u ^ 2 * Tu u := by
  set P : ℝ := 176000 * K + C with hP
  have hP1 : 1 ≤ P := by linarith
  refine ⟨2 * √P + 2 * K, by linarith [Real.sqrt_nonneg P], ?_⟩
  filter_upwards [eventually_large (242000 * K + P + C + 6)] with N hN j hj hjK l hl hld
  obtain ⟨n1, n2, n3⟩ := hN
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hγ0 := Real.one_half_lt_eulerMascheroniConstant
  have hLl : Real.log N ≤ Lam N := by rw [Lam]; linarith
  have hL2 : Lam N ≤ 2 * Real.log N := by rw [Lam]; linarith
  have hL0 : 0 ≤ Lam N := by linarith
  have hNr : (0 : ℝ) < N := by linarith
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkr : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hkN : (0 : ℝ) ≤ k * N := by positivity
  have hsq : 11 * (22000 * K * Lam N) ≤ √(N : ℝ) := by
    refine le_trans ?_ n3
    have : 0 ≤ (P + C + 6) * Lam N := by positivity
    linarith
  set s := √(P / N) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs1 : s ≤ 1 := by
    rw [hsdef, Real.sqrt_le_left zero_le_one, one_pow, div_le_one hNr]; linarith
  have hs2 : N * s ^ 2 = P := by rw [hsdef, Real.sq_sqrt (by positivity)]; field_simp
  have hu0 : 0 < Real.arsinh s := Real.arsinh_pos_iff.2 hs0
  have hu3 : Real.arsinh s ≤ 3 := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
    linarith [Real.self_le_sinh_iff.2 (by norm_num : (0 : ℝ) ≤ 3)]
  have low := saddleF_low (N := N) (a := k * N) (b := j) (L := Lam N) (P := P) (K := K) hu0
    (by gcongr) hj0 (by linarith) hjK (by linarith) hLl hP1 (by rwa [Real.sinh_arsinh])
    (by rwa [Real.sinh_arsinh])
  have high := le_saddleF_three (a := k * N) (b := j) hkN hj0
  have hd : ((k * (N + 1 - 2 * r) : ℕ) : ℝ) ≤ k * N := by
    exact_mod_cast Nat.mul_le_mul_left k (by omega)
  obtain ⟨u, ⟨hu1, hu2⟩, hu⟩ := intermediate_value_Icc hu3 (continuousOn_saddleF (k * N) j hu0)
    (show ((l + j : ℕ) : ℝ) ∈ _ from ⟨by push_cast; linarith, by push_cast; linarith⟩)
  have hupos : 0 < u := hu0.trans_le hu1
  have hcu : Real.cosh u ≤ 11 := by
    refine le_trans ?_ cosh_three.1
    rw [Real.cosh_le_cosh, abs_of_pos hupos, abs_of_pos (by norm_num)]; exact hu2
  have hsu : s ≤ Real.sinh u := by rw [← Real.sinh_arsinh s]; exact Real.sinh_le_sinh.2 hu1
  have hPn : P ≤ N * Real.sinh u ^ 2 := by rw [← hs2]; gcongr
  have hσ := sigma_ge (Q := 22000 * K) hupos hcu (by linarith) hL2 (by positivity) (by linarith)
    hsq hPn
  have hjσ : 22000 * (j : ℝ) ≤ 22000 * K * Lam N := by linarith
  refine ⟨u, hupos, hcu, hu, by linarith, hjσ.trans hσ, ?_, le_trans ?_ hσ⟩
  · have e1 : √(N : ℝ) ≤ N * s := by
      have : (N * s) = √P * √(N : ℝ) := by
        rw [hsdef, Real.sqrt_div (by positivity)]
        have := Real.mul_self_sqrt hNr.le
        field_simp
        linear_combination (-1 : ℝ) * this
      rw [this]
      exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (Real.one_le_sqrt.2 hP1)
    have e2 : N * s ≤ N * Real.sinh u := by gcongr
    linarith
  · have : C ≤ Lam N := by linarith
    have : Lam N ≤ 22000 * K * Lam N := le_mul_of_one_le_left hL0 (by linarith)
    linarith

end ClosedStringFourPointPositivity23
