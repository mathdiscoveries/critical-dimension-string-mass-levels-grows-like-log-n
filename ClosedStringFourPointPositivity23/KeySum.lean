/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.KeyMoments
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Low spins: the sum over the moments

Let `L ≥ 4`, `z ≥ L` and `λ ≥ 1`, and let `b = λ + 1/2` and `Y` be at most constants times `L` and
`L²`; in the application `L = Λ_N`. Suppose that `Sser` at `1/w` times `e^{Y/w}` is within `ε ≤ 1` of
1 for complex `w` with `|w| ≥ 3z/4`, and that the Taylor center `α` is within `1/√L` of `b/z - Y/z²`.
Then the moments `scMom` about `α` are small enough for the following. In a Taylor polynomial of
degree at most a constant times `L`, whose coefficients decrease geometrically at a sufficient rate,
the terms of order `2q` and higher add up to at most a constant times `L^{-q}` times the positive
factor `Phi0`. For each order `n < 2q` the quotient of `scMom` by `Phi0` differs from the explicit
polynomial value `mom b Y α z n` by at most a constant times `ε`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Filter Topology MeasureTheory Set

/-- The scaled moment. -/
def scMom (N : ℕ) (lam : ℝ) (l : ℕ) (α z₀ : ℝ) (n : ℕ) : ℂ :=
  (Real.exp (-(α * z₀)) : ℂ) * momInt N lam l α n z₀

/-- Bounds the coefficient of `R²` in the exponent of `moment_estimates`. -/
theorem exponent_le {b Y Kb KY z L : ℝ} (hL : 0 < L) (hLz : L ≤ z) (hb0 : 0 ≤ b) (hY0 : 0 ≤ Y)
    (hb : b ≤ Kb * L) (hY : Y ≤ KY * L ^ 2) :
    5 * b / z ^ 2 + 2 * Y / z ^ 3 ≤ (5 * Kb + 2 * KY) / L := by
  have hz : 0 < z := hL.trans_le hLz
  have h1 : 5 * b / z ^ 2 ≤ 5 * (Kb * L) / L ^ 2 := by gcongr; linarith
  have h2 : 2 * Y / z ^ 3 ≤ 2 * (KY * L ^ 2) / L ^ 3 := by gcongr; linarith
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  field_simp

/-- The size of the `n`-th moment for all `n` up to a multiple of `L`: the radius in Cauchy's
estimate is `√(max(n, 1) L) / (4 √C)`. -/
theorem moment_size (N : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (l : ℕ) {α z ε Kb KY C L : ℝ}
    (hL : 1 ≤ L) (hLz : L ≤ z) (hb : lam + 1 / 2 ≤ Kb * L) (hY : bigY N lam l ≤ KY * L ^ 2)
    (hKb : 0 ≤ Kb) (hKY : 0 ≤ KY) (hC : 1 ≤ C)
    (hε : ε ≤ 1) (hS : ∀ w : ℂ, 3 / 4 * z ≤ ‖w‖ →
      ‖Sser N lam l (1 / w) * Complex.exp (bigY N lam l * (1 / w)) - 1‖ ≤ ε)
    (hα : |α - ((lam + 1 / 2) / z - bigY N lam l / z ^ 2)| ≤ 1 / √L) {n : ℕ} (hn : n ≤ C * L) :
    ‖scMom N lam l α z n‖ ≤ 2 * Phi0 N lam l z * Real.exp (1 + (5 * Kb + 2 * KY)) *
      (Real.exp (1 + (5 * Kb + 2 * KY)) * (4 * √C) * √(n / L)) ^ n := by
  have hL0 : 0 < L := by linarith
  have hz : 0 < z := by linarith
  have hPhi := Phi0_pos N hlam l hz
  set D := 5 * Kb + 2 * KY with hD
  have hD0 : 0 ≤ D := by positivity
  set m : ℕ := max n 1 with hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_max_right n 1
  have hmC : (m : ℝ) ≤ C * L := by
    rw [hm, Nat.cast_max, max_le_iff]
    exact ⟨hn, by push_cast; nlinarith⟩
  have hsC : 1 ≤ √C := Real.one_le_sqrt.2 hC
  have hsC0 : 0 < √C := by linarith
  set R := √(m * L) / (4 * √C) with hR
  have hmL : 0 < (m : ℝ) * L := by positivity
  have hR0 : 0 < R := by positivity
  have hR4 : R ≤ z / 4 := by
    have h1 : √(m * L) ≤ √C * L := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith
    rw [hR, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hexp : |α - ((lam + 1 / 2) / z - bigY N lam l / z ^ 2)| * R +
      R ^ 2 * (5 * (lam + 1 / 2) / z ^ 2 + 2 * bigY N lam l / z ^ 3) ≤ (1 + D) * m := by
    have h1 : 1 / √L * R ≤ m := by
      have h2 : R ≤ √(m * L) := div_le_self (Real.sqrt_nonneg _) (by linarith)
      have h3 : √(m : ℝ) ≤ m := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      calc 1 / √L * R ≤ 1 / √L * √(m * L) := by gcongr
        _ = √(m : ℝ) := by
          rw [Real.sqrt_mul (by positivity)]
          have : √L ≠ 0 := (Real.sqrt_pos.2 hL0).ne'
          field_simp
        _ ≤ m := h3
    have h4 : R ^ 2 ≤ m * L := by
      calc R ^ 2 ≤ √(m * L) ^ 2 := by
            gcongr
            exact div_le_self (Real.sqrt_nonneg _) (by linarith)
        _ = _ := Real.sq_sqrt hmL.le
    have h5 := exponent_le hL0 hLz (by linarith) (bigY_nonneg N lam l) hb hY
    calc _ ≤ 1 / √L * R + (m * L) * (D / L) := by
          gcongr
          have := bigY_nonneg N lam l
          positivity
      _ ≤ m + (m * L) * (D / L) := by gcongr
      _ = _ := by field_simp
  have h := (moment_estimates N hlam l α hz hR0 hR4 hε hS n).1
  rw [scMom]
  refine h.trans ?_
  have hE : 1 ≤ Real.exp (1 + D) := Real.one_le_exp (by positivity)
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have hm' : (m : ℝ) = 1 := by simp [hm]
    rw [hm', mul_one] at hexp
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, div_one, mul_one]
    gcongr
  · have hmn : m = n := max_eq_left hn0
    rw [hmn] at hexp hR
    clear_value R
    have hn1 : (0 : ℝ) < n := by exact_mod_cast hn0
    have hf : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    have e1 : (n : ℝ) / R = 4 * √C * √(n / L) := by
      rw [hR, Real.sqrt_mul hn1.le, Real.sqrt_div hn1.le]
      have h6 : √L ≠ 0 := (Real.sqrt_pos.2 hL0).ne'
      have h7 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn1).ne'
      field_simp
      rw [Real.sq_sqrt hn1.le]
    calc _ ≤ (n : ℝ) ^ n * (2 * Phi0 N lam l z * Real.exp ((1 + D) * n)) / R ^ n := by gcongr
      _ = 2 * Phi0 N lam l z * 1 * (Real.exp (1 + D) * (n / R)) ^ n := by
          rw [mul_comm (1 + D) (n : ℝ), Real.exp_nat_mul, mul_pow, div_pow]; ring
      _ ≤ 2 * Phi0 N lam l z * Real.exp (1 + D) * (Real.exp (1 + D) * (n / R)) ^ n := by
          gcongr
      _ = _ := by rw [e1]; ring

/-- The sum of `n ^ q / 2 ^ n`, which bounds the discarded terms. -/
def tailSum (q : ℕ) : ℝ := ∑' n : ℕ, (n : ℝ) ^ q * (1 / 2) ^ n

theorem summable_tailSum (q : ℕ) : Summable fun n : ℕ => (n : ℝ) ^ q * (1 / 2) ^ n :=
  summable_pow_mul_geometric_of_norm_lt_one q (by norm_num)

/-- An upper bound for the sum of the terms with `2q ≤ n < T`, which `key_expansion` discards. -/
theorem discarded_terms {Φ E C L Kp ρ : ℝ} (hΦ : 0 ≤ Φ) (hE : 1 ≤ E) (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hKp : 0 ≤ Kp) (hρ : 2 * (E * (4 * √C) * √C) ≤ ρ) {p J : ℕ → ℂ} (q T : ℕ)
    (hp : ∀ n, ‖p n‖ ≤ Kp / ρ ^ n)
    (hJ : ∀ n < T, ‖J n‖ ≤ 2 * Φ * E * (E * (4 * √C) * √(n / L)) ^ n)
    (hT : ∀ n < T, (n : ℝ) ≤ C * L) :
    ‖∑ n ∈ Finset.Ico (2 * q) T, p n * J n‖ ≤ Φ * (2 * Kp * E * tailSum q / L ^ q) := by
  have hL0 : 0 < L := by linarith
  have hsC : 1 ≤ √C := Real.one_le_sqrt.2 hC
  have hE0 : 0 < E := by linarith
  have hsC0 : 0 < √C := by linarith
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have key : ∀ n ∈ Finset.Ico (2 * q) T, ‖p n * J n‖ ≤
      Φ * (2 * Kp * E / L ^ q) * ((n : ℝ) ^ q * (1 / 2) ^ n) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.1 hn
    have h1 : √(n / L) ≤ √C := Real.sqrt_le_sqrt (by rw [div_le_iff₀ hL0]; exact hT n hn2)
    have h2 : √(n / L) ^ n ≤ (n / L) ^ q * √C ^ n := by
      calc √(n / L) ^ n = √(n / L) ^ (2 * q) * √(n / L) ^ (n - 2 * q) := by
            rw [← pow_add]; congr 1; omega
        _ = (n / L) ^ q * √(n / L) ^ (n - 2 * q) := by
            rw [pow_mul, Real.sq_sqrt (by positivity)]
        _ ≤ (n / L) ^ q * √C ^ (n - 2 * q) := by gcongr
        _ ≤ _ := by
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hsC (Nat.sub_le _ _))
              (by positivity)
    rw [norm_mul]
    calc _ ≤ Kp / ρ ^ n * (2 * Φ * E * (E * (4 * √C) * √(n / L)) ^ n) := by
          gcongr
          · exact hp n
          · exact hJ n hn2
      _ = Kp / ρ ^ n * (2 * Φ * E * ((E * (4 * √C)) ^ n * √(n / L) ^ n)) := by
          rw [mul_pow (E * (4 * √C))]
      _ ≤ Kp / ρ ^ n * (2 * Φ * E * ((E * (4 * √C)) ^ n * ((n / L) ^ q * √C ^ n))) := by gcongr
      _ = Φ * (2 * Kp * E / L ^ q) * ((n : ℝ) ^ q * ((E * (4 * √C) * √C) / ρ) ^ n) := by
          rw [div_pow (n : ℝ), div_pow _ ρ, mul_pow (E * (4 * √C))]; ring
      _ ≤ _ := by
          have h8 : E * (4 * √C) * √C / ρ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hρ0 (by norm_num)]
            linarith
          have h9 := pow_le_pow_left₀ (by positivity) h8 n
          gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum key).trans ?_)
  rw [← Finset.mul_sum]
  have h3 : ∑ n ∈ Finset.Ico (2 * q) T, (n : ℝ) ^ q * (1 / 2) ^ n ≤ tailSum q :=
    (summable_tailSum q).sum_le_tsum _ fun n _ => by positivity
  calc _ ≤ Φ * (2 * Kp * E / L ^ q) * tailSum q := by gcongr
    _ = _ := by ring

/-- The terms with `n < 2q`: each moment is replaced by its explicit value and each Taylor
coefficient by that of the limit function. -/
theorem kept_terms {Φ E ε δ Kp : ℝ} (hΦ : 0 ≤ Φ) (hE : 0 ≤ E) (hε : ε ≤ 1)
    (hKp : 0 ≤ Kp) {p J : ℕ → ℂ} {g m : ℕ → ℝ} (Q : ℕ) (hp : ∀ n, ‖p n‖ ≤ Kp)
    (hg : ∀ n, ‖p n - g n‖ ≤ δ) (hJ : ∀ n, ‖J n‖ ≤ n.factorial * (2 * Φ * E))
    (hJm : ∀ n, ‖J n - (Φ * m n : ℝ)‖ ≤ n.factorial * (ε * Φ * E)) :
    ‖∑ n ∈ Finset.range Q, p n * J n - (Φ * ∑ n ∈ Finset.range Q, g n * m n : ℝ)‖ ≤
      Φ * ((∑ n ∈ Finset.range Q, (n.factorial : ℝ)) * E * (Kp * ε + 3 * δ)) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hg 0)
  have e : ∑ n ∈ Finset.range Q, p n * J n - (Φ * ∑ n ∈ Finset.range Q, g n * m n : ℝ) =
      ∑ n ∈ Finset.range Q, (p n * (J n - (Φ * m n : ℝ)) + (p n - g n) * (Φ * m n : ℝ)) := by
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have key : ∀ n ∈ Finset.range Q, ‖p n * (J n - (Φ * m n : ℝ)) + (p n - g n) * (Φ * m n : ℝ)‖ ≤
      (n.factorial : ℝ) * (Φ * (E * (Kp * ε + 3 * δ))) := by
    intro n _
    have h1 : ‖((Φ * m n : ℝ) : ℂ)‖ ≤ n.factorial * (3 * Φ * E) := by
      have : ((Φ * m n : ℝ) : ℂ) = J n - (J n - (Φ * m n : ℝ)) := by ring
      rw [this]
      refine (norm_sub_le _ _).trans ((add_le_add (hJ n) (hJm n)).trans ?_)
      rw [← mul_add]
      gcongr
      nlinarith [mul_nonneg hΦ hE]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc _ ≤ Kp * (n.factorial * (ε * Φ * E)) + δ * (n.factorial * (3 * Φ * E)) := by
          gcongr
          · exact hp n
          · exact hJm n
          · exact hg n
      _ = _ := by ring
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]; ring

/-- The moments at a fixed radius, for the terms that are kept. -/
theorem moment_fixed (N : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (l : ℕ) {α z ε Kb KY L : ℝ}
    (hL : 4 ≤ L) (hLz : L ≤ z) (hb : lam + 1 / 2 ≤ Kb * L) (hY : bigY N lam l ≤ KY * L ^ 2)
    (hKb : 0 ≤ Kb) (hKY : 0 ≤ KY) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1) (hS : ∀ w : ℂ, 3 / 4 * z ≤ ‖w‖ →
      ‖Sser N lam l (1 / w) * Complex.exp (bigY N lam l * (1 / w)) - 1‖ ≤ ε)
    (hα : |α - ((lam + 1 / 2) / z - bigY N lam l / z ^ 2)| ≤ 1 / √L) (n : ℕ) :
    ‖scMom N lam l α z n‖ ≤
        n.factorial * (2 * Phi0 N lam l z * Real.exp (1 + (5 * Kb + 2 * KY))) ∧
      ‖scMom N lam l α z n -
          (Phi0 N lam l z * mom (lam + 1 / 2) (bigY N lam l) α z n : ℝ)‖ ≤
        n.factorial * (ε * Phi0 N lam l z * Real.exp (1 + (5 * Kb + 2 * KY))) := by
  have hL0 : 0 < L := by linarith
  have hz : 0 < z := by linarith
  have hPhi := Phi0_pos N hlam l hz
  have h5 := exponent_le hL0 hLz (by linarith) (bigY_nonneg N lam l) hb hY
  have h6 : (5 * Kb + 2 * KY) / L ≤ 5 * Kb + 2 * KY := div_le_self (by positivity) (by linarith)
  have h7 : 1 / √L ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.2 hL0)]; exact Real.one_le_sqrt.2 (by linarith)
  have hexp : |α - ((lam + 1 / 2) / z - bigY N lam l / z ^ 2)| * 1 +
      1 ^ 2 * (5 * (lam + 1 / 2) / z ^ 2 + 2 * bigY N lam l / z ^ 3) ≤
      1 + (5 * Kb + 2 * KY) := by linarith
  have h := moment_estimates N hlam l α hz one_pos (by linarith) hε hS n
  rw [one_pow n, div_one, div_one] at h
  exact ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩

end ClosedStringFourPointPositivity23
