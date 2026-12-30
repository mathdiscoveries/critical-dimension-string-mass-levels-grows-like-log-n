/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import ClosedStringFourPointPositivity23.SaddleSymmetry
public import ClosedStringFourPointPositivity23.SaddleChoice
public import ClosedStringFourPointPositivity23.SaddleIntegral

/-!
# High spins: the saddle point

Let `k ∈ {1, 2}`, `r ≥ 1`, and let `K ≥ 1` be a constant. There is a constant `M` such that for all
large `N` and all `1 ≤ j ≤ K Λ_N` the contour integral of an allowed spin `l` is positive on some
contour `Re w = u`, `u > 0`, provided that `l ≥ M √N Λ_N` and that `l` is at least `k N / 80` below
the top spin.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics MeasureTheory

/-- The integrand in exponential form, normalised by its value on the real axis. -/
theorem ctrF_eq (k r N j l : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ ∈ Set.Icc 0 (Real.pi / 2), ctrF k r N j l u θ =
      c * Complex.exp (expoG k N r j ((l + j : ℕ) : ℝ) u θ) := by
  have hs := Real.sinh_pos_iff.2 hu
  have hform : ∀ θ ∈ Set.Icc 0 (Real.pi / 2), ctrF k r N j l u θ =
      Complex.exp (Psi (k * N) j ((l + j : ℕ) : ℝ) u θ + k * rawErr N r u θ -
        ((l + j : ℕ) : ℂ) * u) := by
    intro θ hθ
    have h1 := aeval_Q_exp N r hu hθ.1 hθ.2
    rw [ctrF]
    change aeval (ec u θ) (Q N r) ^ k * es u θ ^ j * _ = _
    rw [h1, ← Complex.exp_nat_mul]
    nth_rw 1 [← Complex.exp_log (es_ne_zero hu θ)]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, Psi]
    congr 1; push_cast; ring
  have hπ := Real.pi_pos
  refine ⟨(aeval (Real.cosh u) (Q N r)) ^ k * Real.sinh u ^ j *
    Real.exp (-((l + j : ℕ) : ℝ) * u), ?_, fun θ hθ => ?_⟩
  · have : 0 < aeval (Real.cosh u) (Q N r) := by
      rw [Q, map_prod]
      refine Finset.prod_pos fun i _ => ?_
      rw [map_sub, aeval_X, aeval_C]
      have h1 := one_lt_cosh_of_pos hu
      have h2 : ((N : ℝ) - 2 * i) / N ≤ 1 := by
        refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg N)
        linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      change 0 < Real.cosh u - ((N : ℝ) - 2 * i) / N
      linarith
    positivity
  · have h0 := hform 0 ⟨le_rfl, by positivity⟩
    have e0 : ctrF k r N j l u 0 = (((aeval (Real.cosh u) (Q N r)) ^ k * Real.sinh u ^ j *
        Real.exp (-((l + j : ℕ) : ℝ) * u) : ℝ) : ℂ) := by
      have hq : aeval ((Real.cosh u : ℝ) : ℂ) (Q N r) =
          ((aeval (Real.cosh u) (Q N r) : ℝ) : ℂ) :=
        aeval_algHom_apply Complex.ofRealAm (Real.cosh u) (Q N r)
      rw [ctrF, Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_cosh, hq]
      push_cast; rfl
    rw [← e0, h0, hform θ hθ, ← Complex.exp_add, expoG, expErr]
    congr 1; ring

theorem contour_pos_saddle (k r : ℕ) (hk : k = 1 ∨ k = 2) (hr : 1 ≤ r) (K : ℝ) (hK : 1 ≤ K) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K * Lam N → ∀ l : ℕ,
      Allowed k r N l → M * √(N : ℝ) * Lam N ≤ l →
      (k * N / 80 : ℝ) ≤ ((k * (N + 1 - 2 * r) : ℕ) : ℝ) - l →
      ∃ u : ℝ, 0 < u ∧ 0 < contour k r N j l u := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 2 := by omega
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨p0, hp12, hint⟩ := integral_expoG_pos r
  set C := 3072 * ((r : ℝ) + 1) + p0 ^ 6 with hC
  have hp6 : 0 ≤ p0 ^ 6 := by positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨M, hM, hev⟩ := exists_saddle k (r + 1) hk1 hk2 hr K C hK (by linarith)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (4 * (r + 1))] with N hN hN4 j hj hjK l hl hlM hld
  obtain ⟨u, hu, hh, hsad, h1, h2, h3, h4⟩ := hN j hj hjK l hlM hld
  refine ⟨u, hu, ?_⟩
  obtain ⟨c, hc, hF⟩ := ctrF_eq k (r + 1) N j l hu
  have hσ : 0 ≤ N * Real.sinh u ^ 2 * Tu u := by linarith
  set p := (N * Real.sinh u ^ 2 * Tu u) ^ ((6 : ℕ) : ℝ)⁻¹ with hp
  have hp' : p ^ 6 = N * Real.sinh u ^ 2 * Tu u := Real.rpow_inv_natCast_pow hσ (by norm_num)
  have hpp : p0 ≤ p := le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (Real.rpow_nonneg hσ _)
    (by rw [hp']; linarith)
  have key := hint k N j ((l + j : ℕ) : ℝ) u p (fun θ => (ctrF k (r + 1) N j l u θ).re / c)
    hk1 hk2 hN4 hu hh (Nat.cast_nonneg j) hpp hp' hsad (by linarith) h2 h3
    ((Complex.continuous_re.comp (continuous_ctrF k (r + 1) N j l u)).div_const c)
    (fun θ hθ => by
      rw [hF θ hθ, Complex.re_ofReal_mul]; field_simp)
  rw [intervalIntegral.integral_div] at key
  rw [contour_eq hl]
  have := (div_pos_iff_of_pos_right hc).1 key
  linarith

end ClosedStringFourPointPositivity23
