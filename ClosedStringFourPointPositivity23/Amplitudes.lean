/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Residues of the four string amplitudes

The residues of the four amplitudes of `Challenge.lean` at the poles `s = N`, `N ≥ 3`, of the
superstrings and `s = N - 4`, `N ≥ 5`, of the bosonic strings, for complex `t` that is not an
integer. With the sign convention of the theorem each residue is a positive multiple of `Q_{N,r}(1
+ 2t/N)^k`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics MeasureTheory

/-- The residue of the Gamma function at `-m`. -/
theorem tendsto_mul_Gamma (m : ℕ) :
    Tendsto (fun z : ℂ => (z + m) * Complex.Gamma z) (𝓝[≠] (-(m : ℂ)))
      (𝓝 ((-1) ^ m / (m.factorial : ℂ))) := by
  induction m with
  | zero => simpa using Complex.tendsto_self_mul_Gamma_nhds_zero
  | succ m ih =>
    have hne : (-((m + 1 : ℕ) : ℂ)) ≠ 0 := neg_ne_zero.2 (by exact_mod_cast Nat.succ_ne_zero m)
    have hshift : Tendsto (fun z : ℂ => z + 1) (𝓝[≠] (-((m + 1 : ℕ) : ℂ))) (𝓝[≠] (-(m : ℂ))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun z : ℂ => z + 1) (𝓝 (-((m + 1 : ℕ) : ℂ))) (𝓝 (-((m + 1 : ℕ) : ℂ) + 1)) :=
          (continuous_id.add continuous_const).tendsto _
        rw [show -((m + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) by push_cast; ring] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz h
        refine hz ?_
        have h : z + 1 = -(m : ℂ) := h
        change z = _
        push_cast
        linear_combination h
    have hinv : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] (-((m + 1 : ℕ) : ℂ))) (𝓝 (-((m + 1 : ℕ) : ℂ))⁻¹) :=
      (tendsto_inv₀ hne).mono_left nhdsWithin_le_nhds
    have h := (ih.comp hshift).mul hinv
    have hval : (-1 : ℂ) ^ m / (m.factorial : ℂ) * (-((m + 1 : ℕ) : ℂ))⁻¹ =
        (-1) ^ (m + 1) / ((m + 1).factorial : ℂ) := by
      have h1 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      have h2 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne)] with z hz
    have hz : z ≠ 0 := hz
    simp only [Function.comp_apply]
    rw [Complex.Gamma_add_one z hz]
    push_cast
    field_simp
    ring

theorem Gamma_add_nat (z : ℂ) (hz : ∀ m : ℤ, z ≠ m) (n : ℕ) :
    Complex.Gamma (z + n) = (∏ i ∈ Finset.range n, (z + i)) * Complex.Gamma z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : z + n ≠ 0 := fun h => hz (-(n : ℤ)) (by push_cast; linear_combination h)
    rw [Finset.prod_range_succ, show z + ((n + 1 : ℕ) : ℂ) = z + n + 1 by push_cast; ring,
      Complex.Gamma_add_one _ h, ih]
    ring

theorem Gamma_ne_zero_of_not_int {z : ℂ} (hz : ∀ m : ℤ, z ≠ m) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero fun m h => hz (-(m : ℤ)) (by push_cast; exact h)

/-- The quotient of the Gamma functions of `u` and `t` in the closed-string amplitudes, at the pole in `s`. -/
theorem Gamma_ratio_up (r N : ℕ) (hN : 2 * r ≤ N) (t : ℂ) (ht : ∀ m : ℤ, t ≠ m) :
    Complex.Gamma (t + r + (N + 1 - 2 * r : ℕ)) / Complex.Gamma (t + r) =
      ∏ j ∈ Finset.Icc r (N - r), (t + j) := by
  have h : ∀ m : ℤ, t + r ≠ m := fun m hm => ht (m - r) (by push_cast; linear_combination hm)
  rw [Gamma_add_nat _ h, mul_div_cancel_right₀ _ (Gamma_ne_zero_of_not_int h)]
  refine Finset.prod_nbij' (fun i => r + i) (fun j => j - r) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
  · intro i _; omega
  · intro j hj; rw [Finset.mem_Icc] at hj; omega
  · intro i _; push_cast; ring

/-- The quotient of Gamma functions of `t` that occurs in all four amplitudes. -/
theorem Gamma_ratio_down (r N : ℕ) (hN : 2 * r ≤ N) (t : ℂ) (ht : ∀ m : ℤ, t ≠ m) :
    Complex.Gamma (1 - r - t) / Complex.Gamma (1 - r - t - (N + 1 - 2 * r : ℕ)) =
      (-1) ^ (N + 1 - 2 * r) * ∏ j ∈ Finset.Icc r (N - r), (t + j) := by
  set n := N + 1 - 2 * r with hn
  have h : ∀ m : ℤ, 1 - (r : ℂ) - t - n ≠ m := fun m hm =>
    ht (1 - r - n - m) (by push_cast; linear_combination -hm)
  have e : Complex.Gamma (1 - r - t) = Complex.Gamma ((1 - r - t - n) + n) := by ring_nf
  rw [e, Gamma_add_nat _ h, mul_div_cancel_right₀ _ (Gamma_ne_zero_of_not_int h)]
  have hc : (Finset.Icc r (N - r)).card = n := by rw [Nat.card_Icc]; omega
  rw [← hc, ← Finset.prod_const, ← Finset.prod_mul_distrib, hc]
  refine Finset.prod_nbij' (fun i => N - r - i) (fun j => N - r - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
  · intro i hi; rw [Finset.mem_range] at hi; omega
  · intro j hj; rw [Finset.mem_Icc] at hj; omega
  · intro i hi
    rw [Finset.mem_range] at hi
    have h1 : ((N - r - i : ℕ) : ℂ) = N - r - i := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have h2 : (n : ℂ) = N + 1 - 2 * r := by
      rw [hn, Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1, h2]
    ring

/-- The substitution `t = N (x - 1) / 2` in the residue polynomial. -/
theorem aeval_Q (r N : ℕ) (hN : 1 ≤ N) (hr : 2 * r ≤ N) (t : ℂ) :
    ((N / 2 : ℝ) : ℂ) ^ (N + 1 - 2 * r) * aeval (1 + 2 * t / N) (Q N r) =
      ∏ j ∈ Finset.Icc r (N - r), (t + j) := by
  have hc : (Finset.Icc r (N - r)).card = N + 1 - 2 * r := by rw [Nat.card_Icc]; omega
  have hN0 : (N : ℂ) ≠ 0 := by
    have : N ≠ 0 := by omega
    exact_mod_cast this
  rw [Q, map_prod, ← hc, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_sub, aeval_X, aeval_C]
  simp only [Complex.coe_algebraMap]
  push_cast
  field_simp
  ring

theorem tendsto_inv_Gamma {f : ℂ → ℂ} (hf : Continuous f) (p : ℂ) :
    Tendsto (fun s : ℂ => (Complex.Gamma (f s))⁻¹) (𝓝[≠] p) (𝓝 (Complex.Gamma (f p))⁻¹) :=
  ((Complex.differentiable_one_div_Gamma.continuous.comp hf).tendsto p).mono_left
    nhdsWithin_le_nhds

/-- The singular factor `Γ(-c - s)` of the amplitudes at its pole. -/
theorem tendsto_pole (c p : ℂ) (m : ℕ) (hp : c + p = m) :
    Tendsto (fun s : ℂ => (p - s) * Complex.Gamma (-c - s)) (𝓝[≠] p)
      (𝓝 ((-1) ^ m / (m.factorial : ℂ))) := by
  have hshift : Tendsto (fun s : ℂ => -c - s) (𝓝[≠] p) (𝓝[≠] (-(m : ℂ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℂ => -c - s) (𝓝 p) (𝓝 (-c - p)) :=
        (continuous_const.sub continuous_id).tendsto _
      rw [show -c - p = -(m : ℂ) by linear_combination -hp] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs h
      have h : -c - s = -(m : ℂ) := h
      refine hs ?_
      change s = p
      linear_combination -h - hp
  refine ((tendsto_mul_Gamma m).comp hshift).congr fun s => ?_
  simp only [Function.comp_apply]
  rw [← hp]
  ring

theorem tendsto_Gamma {f : ℂ → ℂ} (hf : Continuous f) (p : ℂ) (hp : ∀ m : ℤ, f p ≠ m) :
    Tendsto (fun s : ℂ => Complex.Gamma (f s)) (𝓝[≠] p) (𝓝 (Complex.Gamma (f p))) :=
  ((Complex.differentiableAt_Gamma _ fun m h => hp (-(m : ℤ)) (by push_cast; exact h)
    ).continuousAt.tendsto.comp (hf.tendsto p)).mono_left nhdsWithin_le_nhds

theorem neg_one_pow_mul_self (m : ℕ) : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by
  rw [← mul_pow]; simp

/-- **Residues.** Up to a positive constant and a sign, `Q_{N,r}^k` with `t = N (x - 1)/2` is the
residue at a massive pole of the string amplitudes: `r = 1` for the superstrings, with pole `s = N`
for `N ≥ 3`, and `r = 2` for the bosonic strings, with pole `s = N - 4` for `N ≥ 5`; `k = 1` for open
and `k = 2` for closed strings. Here `t` is any complex number that is not an integer, and the
constant `κ` does not depend on `t`. For the superstrings the limit is that of `(s - N) A(s, t)`, for
the bosonic strings that of `(N - 4 - s) A(s, t)`. -/
theorem amplitude_residues :
    (∀ N : ℕ, 3 ≤ N → ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℂ, (∀ m : ℤ, t ≠ m) →
      Tendsto (fun s : ℂ => (s - N) * openSuperstring s t) (𝓝[≠] (N : ℂ))
        (𝓝 (κ * aeval (1 + 2 * t / N) (Q N 1)))) ∧
    (∀ N : ℕ, 5 ≤ N → ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℂ, (∀ m : ℤ, t ≠ m) →
      Tendsto (fun s : ℂ => ((N : ℂ) - 4 - s) * openBosonic s t) (𝓝[≠] ((N : ℂ) - 4))
        (𝓝 (κ * aeval (1 + 2 * t / N) (Q N 2)))) ∧
    (∀ N : ℕ, 3 ≤ N → ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℂ, (∀ m : ℤ, t ≠ m) →
      Tendsto (fun s : ℂ => (s - N) * closedTypeII s t) (𝓝[≠] (N : ℂ))
        (𝓝 (κ * aeval (1 + 2 * t / N) ((Q N 1) ^ 2)))) ∧
    (∀ N : ℕ, 5 ≤ N → ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℂ, (∀ m : ℤ, t ≠ m) →
      Tendsto (fun s : ℂ => ((N : ℂ) - 4 - s) * closedBosonic s t) (𝓝[≠] ((N : ℂ) - 4))
        (𝓝 (κ * aeval (1 + 2 * t / N) ((Q N 2) ^ 2)))) := by
  refine ⟨fun N hN => ⟨(N / 2 : ℝ) ^ (N + 1 - 2 * 1) / N.factorial, by positivity, fun t ht => ?_⟩,
    fun N hN => ⟨(N / 2 : ℝ) ^ (N + 1 - 2 * 2) / (N - 3).factorial, by positivity, fun t ht => ?_⟩,
    fun N hN => ⟨((N / 2 : ℝ) ^ (N + 1 - 2 * 1) / N.factorial) ^ 2, by positivity, fun t ht => ?_⟩,
    fun N hN => ⟨((N / 2 : ℝ) ^ (N + 1 - 2 * 2) / (N - 3).factorial) ^ 2, by positivity,
      fun t ht => ?_⟩⟩
  · -- open superstring
    have h1 := tendsto_pole 0 N N (by ring)
    have h2 := tendsto_inv_Gamma (f := fun s => 1 - s - t) (by fun_prop) (N : ℂ)
    have h3 := Gamma_ratio_down 1 N (by omega) t ht
    have h4 := aeval_Q 1 N (by omega) (by omega) t
    have hf : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast N.factorial_ne_zero
    have hs := neg_one_pow_mul_self (N + 1 - 2 * 1)
    have e1 : (-1 : ℂ) ^ N = -(-1) ^ (N + 1 - 2 * 1) := by
      conv_lhs => rw [show N = (N + 1 - 2 * 1) + 1 by omega]
      rw [pow_succ]; ring
    have e2 : 1 - (N : ℂ) - t = 1 - ((1 : ℕ) : ℂ) - t - ((N + 1 - 2 * 1 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h := ((h1.mul h2).mul_const (Complex.Gamma (-t))).neg
    convert h using 2
    · rw [openSuperstring]; simp only [neg_zero, zero_sub]; ring
    · have h3' : Complex.Gamma (-t) * (Complex.Gamma (1 - (N : ℂ) - t))⁻¹ =
          (-1) ^ (N + 1 - 2 * 1) * ∏ j ∈ Finset.Icc 1 (N - 1), (t + j) := by
        rw [← h3, div_eq_mul_inv, e2]; congr 2; push_cast; ring
      push_cast at h4 ⊢
      rw [e1]
      linear_combination (1 / (N.factorial : ℂ)) * h4 -
        ((-1) ^ (N + 1 - 2 * 1) / (N.factorial : ℂ)) * h3' -
        (∏ j ∈ Finset.Icc 1 (N - 1), (t + j)) / (N.factorial : ℂ) * hs
  · -- open bosonic string
    have hp : (1 : ℂ) + ((N : ℂ) - 4) = ((N - 3 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h1 := tendsto_pole 1 ((N : ℂ) - 4) (N - 3) hp
    have h2 := tendsto_inv_Gamma (f := fun s => -2 - s - t) (by fun_prop) ((N : ℂ) - 4)
    have h3 := Gamma_ratio_down 2 N (by omega) t ht
    have h4 := aeval_Q 2 N (by omega) (by omega) t
    have hf : ((N - 3).factorial : ℂ) ≠ 0 := by exact_mod_cast (N - 3).factorial_ne_zero
    have hn : N + 1 - 2 * 2 = N - 3 := by omega
    rw [hn] at h3 h4 ⊢
    have hs := neg_one_pow_mul_self (N - 3)
    have e2 : -2 - ((N : ℂ) - 4) - t = 1 - ((2 : ℕ) : ℂ) - t - ((N - 3 : ℕ) : ℂ) := by
      rw [← hp]; push_cast; ring
    have h := (h1.mul h2).mul_const (Complex.Gamma (-1 - t))
    convert h using 2
    · rw [openBosonic]; ring
    · have h3' : Complex.Gamma (-1 - t) * (Complex.Gamma (-2 - ((N : ℂ) - 4) - t))⁻¹ =
          (-1) ^ (N - 3) * ∏ j ∈ Finset.Icc 2 (N - 2), (t + j) := by
        rw [← h3, div_eq_mul_inv, e2]; congr 2; push_cast; ring
      push_cast at h4 ⊢
      linear_combination (1 / ((N - 3).factorial : ℂ)) * h4 -
        ((-1) ^ (N - 3) / ((N - 3).factorial : ℂ)) * h3' -
        (∏ j ∈ Finset.Icc 2 (N - 2), (t + j)) / ((N - 3).factorial : ℂ) * hs
  · -- Type II closed string
    have h1 := tendsto_pole 0 N N (by ring)
    have h2 := tendsto_inv_Gamma (f := fun s => 1 + (-s - t)) (by fun_prop) (N : ℂ)
    have h2' := tendsto_inv_Gamma (f := fun s => 1 + s) (by fun_prop) (N : ℂ)
    have h2'' := tendsto_Gamma (f := fun s => -(-s - t)) (by fun_prop) (N : ℂ)
      (fun m hm => ht (m - N) (by push_cast; linear_combination hm))
    have h3 := Gamma_ratio_down 1 N (by omega) t ht
    have h5 := Gamma_ratio_up 1 N (by omega) t ht
    have h4 := aeval_Q 1 N (by omega) (by omega) t
    have hn : N + 1 - 2 * 1 = N - 1 := by omega
    rw [hn] at h3 h4 h5 ⊢
    have hs := neg_one_pow_mul_self (N - 1)
    have e1 : (-1 : ℂ) ^ N = -(-1) ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [pow_succ]; ring
    have hc : ((N - 1 : ℕ) : ℂ) = N - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hc] at h3 h5
    have e6 : Complex.Gamma (1 + (N : ℂ)) = (N.factorial : ℂ) := by
      rw [add_comm]; exact Complex.Gamma_nat_eq_factorial N
    have h := (((h1.mul h2').mul (h2''.mul h2)).mul_const
      (Complex.Gamma (-t) / Complex.Gamma (1 + t))).neg
    convert h using 2
    · rw [closedTypeII]; simp only [neg_zero, zero_sub]; ring
    · have h3' : Complex.Gamma (-t) * (Complex.Gamma (1 + (-(N : ℂ) - t)))⁻¹ =
          (-1) ^ (N - 1) * ∏ j ∈ Finset.Icc 1 (N - 1), (t + j) := by
        rw [← h3, div_eq_mul_inv]; congr 2 <;> push_cast <;> ring_nf
      have h5' : Complex.Gamma (-(-(N : ℂ) - t)) * (Complex.Gamma (1 + t))⁻¹ =
          ∏ j ∈ Finset.Icc 1 (N - 1), (t + j) := by
        rw [← h5, div_eq_mul_inv]; congr 2 <;> push_cast <;> ring_nf
      rw [map_pow, e1, e6]
      push_cast at h4 ⊢
      generalize ∏ j ∈ Finset.Icc 1 (N - 1), (t + (j : ℂ)) = P at h3' h4 h5'
      generalize (-1 : ℂ) ^ (N - 1) = σ at h3' hs
      have h6 : Complex.Gamma (-(-(N : ℂ) - t)) * (Complex.Gamma (1 + (-(N : ℂ) - t)))⁻¹ *
          (Complex.Gamma (-t) / Complex.Gamma (1 + t)) = σ * P * P := by
        linear_combination (Complex.Gamma (-(-(N : ℂ) - t)) * (Complex.Gamma (1 + t))⁻¹) * h3' +
          σ * P * h5'
      linear_combination (((N : ℂ) / 2) ^ (N - 1) * aeval (1 + 2 * t / N) (Q N 1) + P) /
          (N.factorial : ℂ) ^ 2 * h4 - σ / (N.factorial : ℂ) ^ 2 * h6 -
        P ^ 2 / (N.factorial : ℂ) ^ 2 * hs
  · -- bosonic closed string
    have hp : (1 : ℂ) + ((N : ℂ) - 4) = ((N - 3 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h1 := tendsto_pole 1 ((N : ℂ) - 4) (N - 3) hp
    have h2 := tendsto_inv_Gamma (f := fun s => 2 + (-4 - s - t)) (by fun_prop) ((N : ℂ) - 4)
    have h2' := tendsto_inv_Gamma (f := fun s => 2 + s) (by fun_prop) ((N : ℂ) - 4)
    have h2'' := tendsto_Gamma (f := fun s => -1 - (-4 - s - t)) (by fun_prop) ((N : ℂ) - 4)
      (fun m hm => ht (m - N + 1) (by push_cast; linear_combination hm))
    have h3 := Gamma_ratio_down 2 N (by omega) t ht
    have h5 := Gamma_ratio_up 2 N (by omega) t ht
    have h4 := aeval_Q 2 N (by omega) (by omega) t
    have hn : N + 1 - 2 * 2 = N - 3 := by omega
    rw [hn] at h3 h4 h5 ⊢
    have hs := neg_one_pow_mul_self (N - 3)
    rw [← hp] at h3 h5
    have e6 : Complex.Gamma (2 + ((N : ℂ) - 4)) = ((N - 3).factorial : ℂ) := by
      rw [← Complex.Gamma_nat_eq_factorial, ← hp]; ring_nf
    have h := ((h1.mul h2').mul (h2''.mul h2)).mul_const
      (Complex.Gamma (-1 - t) / Complex.Gamma (2 + t))
    convert h using 2
    · rw [closedBosonic]; ring
    · have h3' : Complex.Gamma (-1 - t) * (Complex.Gamma (2 + (-4 - ((N : ℂ) - 4) - t)))⁻¹ =
          (-1) ^ (N - 3) * ∏ j ∈ Finset.Icc 2 (N - 2), (t + j) := by
        rw [← h3, div_eq_mul_inv]; congr 2 <;> push_cast <;> ring_nf
      have h5' : Complex.Gamma (-1 - (-4 - ((N : ℂ) - 4) - t)) * (Complex.Gamma (2 + t))⁻¹ =
          ∏ j ∈ Finset.Icc 2 (N - 2), (t + j) := by
        rw [← h5, div_eq_mul_inv]; congr 2 <;> push_cast <;> ring_nf
      rw [map_pow, e6]
      push_cast at h4 ⊢
      generalize ∏ j ∈ Finset.Icc 2 (N - 2), (t + (j : ℂ)) = P at h3' h4 h5'
      generalize (-1 : ℂ) ^ (N - 3) = σ at h3' hs
      have h6 : Complex.Gamma (-1 - (-4 - ((N : ℂ) - 4) - t)) *
          (Complex.Gamma (2 + (-4 - ((N : ℂ) - 4) - t)))⁻¹ *
          (Complex.Gamma (-1 - t) / Complex.Gamma (2 + t)) = σ * P * P := by
        linear_combination (Complex.Gamma (-1 - (-4 - ((N : ℂ) - 4) - t)) *
          (Complex.Gamma (2 + t))⁻¹) * h3' + σ * P * h5'
      linear_combination (((N : ℂ) / 2) ^ (N - 3) * aeval (1 + 2 * t / N) (Q N 2) + P) /
          ((N - 3).factorial : ℂ) ^ 2 * h4 - σ / ((N - 3).factorial : ℂ) ^ 2 * h6 -
        P ^ 2 / ((N - 3).factorial : ℂ) ^ 2 * hs

end ClosedStringFourPointPositivity23
