/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.Monotone

/-!
# Every level is positive in the dimensions up to five

For `N ≥ 1`, `r ≥ 1` and `d = max(0, N + 1 - 2r)` the polynomial `Q_{N,r}` is the last member `q_d`
of the sequence `q_0 = 1`, `q_1 = x`, `q_{n+1} = x q_n - γ_n q_{n-1}` with `γ_n = n (d - n) / N²`.
(Up to scaling these are Krawtchouk polynomials.) In dimension 5 the Gegenbauer polynomials are the
Chebyshev polynomials of the second kind, with `x U_m = (U_{m+1} + U_{m-1}) / 2`. Since `γ_n ≤ 1/4`,
multiplication by `q_n` keeps the coefficients in this basis nonnegative. So `Q_{N,r}^k` has
nonnegative coefficients in dimension 5 for every `k`, and `levelPos_descend` gives the dimensions
`3 < D < 5`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial

/-! ## 1. The recurrence of the residue polynomial -/

/-- The sequence `a_0 = 1`, `a_1 = t`, `a_{n+1} = t a_n - n (d - n) a_{n-1}` of real numbers. -/
def krawVal (d t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | (n + 2) => t * krawVal d t (n + 1) - ((n : ℝ) + 1) * (d - ((n : ℝ) + 1)) * krawVal d t n

/-- The step from `d` to `d + 1`, which moves all zeros of the last member by one. -/
theorem krawVal_shift (d t : ℝ) (n : ℕ) :
    krawVal (d + 1) (t + 1) (n + 1) = krawVal d t (n + 1) + ((n : ℝ) + 1) * krawVal d t n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [krawVal]
  | one => simp only [krawVal]; push_cast; ring
  | more n h1 h2 =>
    have e : krawVal (d + 1) (t + 1) (n + 3) = (t + 1) * krawVal (d + 1) (t + 1) (n + 2) -
        (((n + 1 : ℕ) : ℝ) + 1) * (d + 1 - (((n + 1 : ℕ) : ℝ) + 1)) *
          krawVal (d + 1) (t + 1) (n + 1) := rfl
    have e' : krawVal d t (n + 3) = t * krawVal d t (n + 2) -
        (((n + 1 : ℕ) : ℝ) + 1) * (d - (((n + 1 : ℕ) : ℝ) + 1)) * krawVal d t (n + 1) := rfl
    have e'' : krawVal d t (n + 2) = t * krawVal d t (n + 1) -
        ((n : ℝ) + 1) * (d - ((n : ℝ) + 1)) * krawVal d t n := rfl
    rw [show n + 2 + 1 = n + 3 from rfl, e, e', h1, h2]
    push_cast
    linear_combination (-(n : ℝ) - 2) * e''

theorem krawVal_last (d : ℕ) (t : ℝ) :
    krawVal d t d = ∏ i ∈ Finset.range d, (t - ((d : ℝ) - 1 - 2 * i)) := by
  induction d generalizing t with
  | zero => simp [krawVal]
  | succ d ih =>
    have h := krawVal_shift d (t - 1) d
    have h0 : krawVal d (t - 1) (d + 1) = (t - 1) * krawVal d (t - 1) d := by
      rcases d with _ | d
      · simp [krawVal]
      · simp only [krawVal]; push_cast; ring
    rw [sub_add_cancel, h0, ih] at h
    rw [Finset.prod_range_succ, show ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 by push_cast; ring, h]
    have e : ∏ i ∈ Finset.range d, (t - 1 - ((d : ℝ) - 1 - 2 * i)) =
        ∏ i ∈ Finset.range d, (t - ((d : ℝ) + 1 - 1 - 2 * i)) :=
      Finset.prod_congr rfl fun i _ => by ring
    rw [e]
    ring

/-- The polynomials `q_0 = 1`, `q_1 = x`, `q_{n+1} = x q_n - γ_n q_{n-1}`. -/
def recPoly (γ : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | (n + 2) => X * recPoly γ (n + 1) - C (γ (n + 1)) * recPoly γ n

theorem eval_recPoly (d N x : ℝ) (hN : N ≠ 0) (n : ℕ) :
    N ^ n * (recPoly (fun n => (n : ℝ) * (d - n) / N ^ 2) n).eval x = krawVal d (N * x) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [krawVal, recPoly]
  | one => simp [krawVal, recPoly]
  | more n h1 h2 =>
    simp only [krawVal, recPoly, eval_sub, eval_mul, eval_X, eval_C, ← h1, ← h2]
    push_cast
    field_simp
    ring

/-- The residue polynomial is the last member of its sequence. -/
theorem Q_eq_recPoly (N r : ℕ) (hN : 1 ≤ N) :
    Q N r = recPoly (fun n => (n : ℝ) * (((N + 1 - 2 * r : ℕ) : ℝ) - n) / (N : ℝ) ^ 2)
      (N + 1 - 2 * r) := by
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  refine Polynomial.funext fun x => mul_left_cancel₀ (pow_ne_zero (N + 1 - 2 * r) N0) ?_
  rw [eval_recPoly _ _ _ N0, krawVal_last, Q, eval_prod, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.prod_Ico_eq_prod_range, show N - r + 1 - r = N + 1 - 2 * r by omega]
  conv_lhs => rw [← Finset.card_range (N + 1 - 2 * r), ← Finset.prod_const, Finset.card_range]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have h : ((N + 1 - 2 * r : ℕ) : ℝ) = (N : ℝ) + 1 - 2 * r := by
    rw [Nat.cast_sub (by have := Finset.mem_range.1 hi; omega)]; push_cast; ring
  simp only [eval_sub, eval_X, eval_C, h]
  push_cast
  field_simp
  ring

/-! ## 2. Multiplication keeps the coefficients in dimension 5 nonnegative -/

theorem repr_X_mul_one (p : ℝ[X]) (m : ℕ) :
    (gegBasis 1 one_pos).repr (X * p) m =
      ((if m = 0 then 0 else (gegBasis 1 one_pos).repr p (m - 1)) +
        (gegBasis 1 one_pos).repr p (m + 1)) / 2 := by
  rw [repr_X_mul]
  rcases m with _ | m
  · norm_num
    ring
  · have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 1 + 1 + 1 ≠ 0 := by positivity
    have h3 : (m : ℝ) + 1 + 2 ≠ 0 := by positivity
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring

/-- The last inequality compares neighbouring coefficients of `q_{n+1} p` and `q_n p`. It is what
makes the induction on `n` work. -/
theorem repr_recPoly_mul_nonneg (γ : ℕ → ℝ) (hγ : ∀ n, γ n ≤ 1 / 4) (p : ℝ[X])
    (hp : ∀ m, 0 ≤ (gegBasis 1 one_pos).repr p m) (n : ℕ) :
    (∀ m, 0 ≤ (gegBasis 1 one_pos).repr (recPoly γ n * p) m) ∧
    (∀ m, 0 ≤ (gegBasis 1 one_pos).repr (recPoly γ (n + 1) * p) m) ∧
    ∀ m, (gegBasis 1 one_pos).repr (recPoly γ n * p) m ≤
      2 * (gegBasis 1 one_pos).repr (recPoly γ (n + 1) * p) (m + 1) := by
  induction n with
  | zero =>
    have h0 : recPoly γ 0 * p = p := by simp [recPoly]
    have h1 : recPoly γ (0 + 1) * p = X * p := by simp [recPoly]
    rw [h0, h1]
    refine ⟨hp, fun m => ?_, fun m => ?_⟩
    · rw [repr_X_mul_one]
      have := hp (m + 1)
      split_ifs
      · linarith
      · linarith [hp (m - 1)]
    · rw [repr_X_mul_one]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      linarith [hp (m + 1 + 1)]
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih
    have e : ∀ m, (gegBasis 1 one_pos).repr (recPoly γ (n + 1 + 1) * p) m =
        ((if m = 0 then 0 else (gegBasis 1 one_pos).repr (recPoly γ (n + 1) * p) (m - 1)) +
          (gegBasis 1 one_pos).repr (recPoly γ (n + 1) * p) (m + 1)) / 2 -
        γ (n + 1) * (gegBasis 1 one_pos).repr (recPoly γ n * p) m := by
      intro m
      have h : recPoly γ (n + 1 + 1) * p =
          X * (recPoly γ (n + 1) * p) - γ (n + 1) • (recPoly γ n * p) := by
        rw [smul_eq_C_mul]; simp only [recPoly]; ring
      rw [h, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, repr_X_mul_one]
    have g : ∀ m, γ (n + 1) * (gegBasis 1 one_pos).repr (recPoly γ n * p) m ≤
        1 / 4 * (gegBasis 1 one_pos).repr (recPoly γ n * p) m := fun m =>
      mul_le_mul_of_nonneg_right (hγ _) (a m)
    have k : ∀ m, (gegBasis 1 one_pos).repr (recPoly γ (n + 1) * p) m ≤
        2 * (gegBasis 1 one_pos).repr (recPoly γ (n + 1 + 1) * p) (m + 1) := by
      intro m
      rw [e]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      linarith [g (m + 1), c (m + 1)]
    refine ⟨b, fun m => ?_, k⟩
    rcases m with _ | m
    · rw [e]
      simp only [ite_true, zero_add]
      linarith [g 0, c 0]
    · linarith [k m, b m]

theorem repr_Q_pow_nonneg (k r N : ℕ) (hr : 1 ≤ r) (hN : 1 ≤ N) (m : ℕ) :
    0 ≤ (gegBasis 1 one_pos).repr ((Q N r) ^ k) m := by
  induction k generalizing m with
  | zero =>
    have h : (1 : ℝ[X]) = gegBasis 1 one_pos 0 := by rw [gegBasis_apply, geg]
    rw [pow_zero, h, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ']
    nth_rewrite 1 [Q_eq_recPoly N r hN]
    refine (repr_recPoly_mul_nonneg _ (fun n => ?_) _ ih _).1 m
    have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hd : ((N + 1 - 2 * r : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : N + 1 - 2 * r ≤ N)
    have hd0 : (0 : ℝ) ≤ ((N + 1 - 2 * r : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (((N + 1 - 2 * r : ℕ) : ℝ) - 2 * n)]

/-! ## 3. The levels -/

/-- **Low dimensions.** For every `r ≥ 1`, every `N ≥ 2r + 1` and every power `k`, level `N` is
positive in every dimension `3 < D ≤ 5`. So every such level has a positive dimension. -/
theorem positive_up_to_five (k r N : ℕ) (hr : 1 ≤ r) (hN : 2 * r + 1 ≤ N) (D : ℝ) (hD : 3 < D)
    (hD5 : D ≤ 5) : LevelPos k r N D := by
  have h5 : (3 : ℝ) < 5 := by norm_num
  refine levelPos_descend k r N hD hD5 ((partial_wave_expansion k r N 5 h5).2.2.2.2 fun l _ => ?_)
  rw [waveCoeff_eq_repr k r N h5]
  have key : ∀ (lam : ℝ) (h : 0 < lam), lam = 1 →
      0 ≤ (gegBasis lam h).repr ((Q N r) ^ k) l := by
    rintro lam h rfl
    exact repr_Q_pow_nonneg k r N hr (by omega) l
  exact key _ _ (by norm_num)

end ClosedStringFourPointPositivity23
