/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.Expansion

/-!
# High spins: raising the index by one

For an integer index `lam ≥ 1` the Gegenbauer coefficients of a polynomial are obtained from those for
index 1 by `lam - 1` steps. The result is a combination of iterated differences of the coefficients for
index 1, with nonnegative weights.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial

/-! ## 1. Completely monotone sequences -/

/-- The difference `f(l) - f(l + 2)`. -/
def stepDiff (f : ℕ → ℝ) : ℕ → ℝ := fun l => f l - f (l + 2)

/-- All iterated differences `stepDiff` of the sequence are nonnegative. -/
def CompMono (f : ℕ → ℝ) : Prop := ∀ m l : ℕ, 0 ≤ stepDiff^[m] f l

theorem stepDiff_iterate_add (f g : ℕ → ℝ) (m : ℕ) :
    stepDiff^[m] (fun l => f l + g l) = fun l => stepDiff^[m] f l + stepDiff^[m] g l := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext l
    simp only [stepDiff]
    ring

theorem stepDiff_iterate_shift (f : ℕ → ℝ) (m : ℕ) :
    stepDiff^[m] (fun l => f (l + 2)) = fun l => stepDiff^[m] f (l + 2) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    rfl

theorem stepDiff_iterate_mul_left (c : ℝ) (f : ℕ → ℝ) (m : ℕ) :
    stepDiff^[m] (fun l => c * f l) = fun l => c * stepDiff^[m] f l := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext l
    simp only [stepDiff]
    ring

theorem CompMono.nonneg {f : ℕ → ℝ} (h : CompMono f) (l : ℕ) : 0 ≤ f l := h 0 l

theorem CompMono.stepDiff {f : ℕ → ℝ} (h : CompMono f) : CompMono (stepDiff f) := fun m l => by
  rw [← Function.iterate_succ_apply]
  exact h (m + 1) l

theorem CompMono.shift {f : ℕ → ℝ} (h : CompMono f) : CompMono fun l => f (l + 2) := fun m l => by
  rw [stepDiff_iterate_shift]
  exact h m (l + 2)

theorem CompMono.const_mul {f : ℕ → ℝ} (h : CompMono f) {c : ℝ} (hc : 0 ≤ c) :
    CompMono fun l => c * f l := fun m l => by
  rw [stepDiff_iterate_mul_left]
  exact mul_nonneg hc (h m l)

theorem CompMono.add {f g : ℕ → ℝ} (hf : CompMono f) (hg : CompMono g) :
    CompMono fun l => f l + g l := fun m l => by
  rw [stepDiff_iterate_add]
  exact add_nonneg (hf m l) (hg m l)

theorem compMono_const {c : ℝ} (hc : 0 ≤ c) : CompMono fun _ => c := by
  have h0 : ∀ m : ℕ, ∀ l, stepDiff^[m + 1] (fun _ => c) l = 0 := by
    intro m
    induction m with
    | zero => intro l; simp [ClosedStringFourPointPositivity23.stepDiff]
    | succ m ih =>
      intro l
      rw [Function.iterate_succ_apply', ClosedStringFourPointPositivity23.stepDiff, ih, ih, sub_zero]
  intro m l
  cases m with
  | zero => exact hc
  | succ m => exact (h0 m l).ge

theorem CompMono.mul {f g : ℕ → ℝ} (hf : CompMono f) (hg : CompMono g) :
    CompMono fun l => f l * g l := by
  intro m
  induction m generalizing f g with
  | zero => exact fun l => mul_nonneg (hf.nonneg l) (hg.nonneg l)
  | succ m ih =>
    intro l
    have e : ClosedStringFourPointPositivity23.stepDiff (fun l => f l * g l) = fun l =>
        ClosedStringFourPointPositivity23.stepDiff f l * g l +
          f (l + 2) * ClosedStringFourPointPositivity23.stepDiff g l := by
      funext l
      simp only [ClosedStringFourPointPositivity23.stepDiff]
      ring
    rw [Function.iterate_succ_apply, e, stepDiff_iterate_add]
    exact add_nonneg (ih hf.stepDiff hg l) (ih hf.shift hg.stepDiff l)

theorem compMono_inv {c : ℝ} (hc : 0 < c) : CompMono fun l => ((l : ℝ) + c)⁻¹ := by
  have key : ∀ m l : ℕ, stepDiff^[m] (fun l : ℕ => ((l : ℝ) + c)⁻¹) l =
      2 ^ m * (m.factorial : ℝ) / ∏ i ∈ Finset.range (m + 1), ((l : ℝ) + c + 2 * i) := by
    intro m
    induction m with
    | zero => intro l; simp
    | succ m ih =>
      intro l
      rw [Function.iterate_succ_apply', stepDiff, ih, ih]
      have hp : ∀ i : ℕ, (0 : ℝ) < (l : ℝ) + c + 2 * i := fun i => by positivity
      have h1 : ∏ i ∈ Finset.range (m + 1), (((l + 2 : ℕ) : ℝ) + c + 2 * i) =
          ∏ i ∈ Finset.range (m + 1), ((l : ℝ) + c + 2 * (i + 1 : ℕ)) :=
        Finset.prod_congr rfl fun i _ => by push_cast; ring
      have h2 : ∏ i ∈ Finset.range (m + 2), ((l : ℝ) + c + 2 * i) =
          (∏ i ∈ Finset.range (m + 1), ((l : ℝ) + c + 2 * (i + 1 : ℕ))) * ((l : ℝ) + c) := by
        rw [Finset.prod_range_succ']; simp
      have h3 : ∏ i ∈ Finset.range (m + 2), ((l : ℝ) + c + 2 * i) =
          (∏ i ∈ Finset.range (m + 1), ((l : ℝ) + c + 2 * i)) * ((l : ℝ) + c + 2 * (m + 1 : ℕ)) := by
        rw [Finset.prod_range_succ]
      have hA : 0 < ∏ i ∈ Finset.range (m + 1), ((l : ℝ) + c + 2 * i) :=
        Finset.prod_pos fun i _ => hp i
      have hB : 0 < ∏ i ∈ Finset.range (m + 1), ((l : ℝ) + c + 2 * (i + 1 : ℕ)) :=
        Finset.prod_pos fun i _ => hp (i + 1)
      have hC : 0 < ∏ i ∈ Finset.range (m + 2), ((l : ℝ) + c + 2 * i) :=
        Finset.prod_pos fun i _ => hp i
      rw [h1, div_sub_div _ _ hA.ne' hB.ne', div_eq_div_iff (mul_pos hA hB).ne' hC.ne']
      have h4 := h2.symm.trans h3
      rw [h3, Nat.factorial_succ]
      push_cast at h4 ⊢
      generalize ∏ i ∈ Finset.range (m + 1), ((l : ℝ) + c + 2 * i) = A at *
      generalize ∏ i ∈ Finset.range (m + 1), ((l : ℝ) + c + 2 * ((i : ℝ) + 1)) = B at *
      have h5 : (B - A) * ((l : ℝ) + c) = A * (2 * (m + 1)) := by linear_combination h4
      have hlc : (l : ℝ) + c ≠ 0 := by positivity
      have h6 : B - A = A * (2 * (m + 1)) / ((l : ℝ) + c) := by
        rw [eq_div_iff hlc]; exact h5
      have h7 : B = A * ((l : ℝ) + c + 2 * (m + 1)) / ((l : ℝ) + c) := by
        rw [eq_div_iff hlc]; linear_combination h4
      have e : 2 ^ m * (m.factorial : ℝ) * B - A * (2 ^ m * (m.factorial : ℝ)) =
          2 ^ m * (m.factorial : ℝ) * (B - A) := by ring
      rw [e, h6, h7, pow_succ]
      field_simp
  intro m l
  rw [key]
  exact div_nonneg (by positivity) (Finset.prod_nonneg fun i _ => by positivity)

/-! ## 2. Raising the index -/

theorem geg_raise {lam : ℝ} (h : 0 < lam) (n : ℕ) :
    C ((n : ℝ) + 2 + lam) * geg lam (n + 2) =
      C lam * (geg (lam + 1) (n + 2) - geg (lam + 1) n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      refine Polynomial.funext fun x => ?_
      simp [geg]
      ring
    | 1 =>
      refine Polynomial.funext fun x => ?_
      simp [geg]
      field_simp
      ring
    | n + 2 =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      refine Polynomial.funext fun x => ?_
      have e1 := congrArg (eval x) h1
      have e0 := congrArg (eval x) h0
      have r1 : eval x (geg lam (n + 2 + 2)) =
          2 * (((n + 2 : ℕ) : ℝ) + 1 + lam) / (((n + 2 : ℕ) : ℝ) + 2) * x * eval x (geg lam (n + 3))
          - (((n + 2 : ℕ) : ℝ) + 2 * lam) / (((n + 2 : ℕ) : ℝ) + 2) * eval x (geg lam (n + 2)) := by
        rw [geg]; simp only [eval_sub, eval_mul, eval_C, eval_X]
      have r2 : eval x (geg (lam + 1) (n + 2 + 2)) =
          2 * (((n + 2 : ℕ) : ℝ) + 1 + (lam + 1)) / (((n + 2 : ℕ) : ℝ) + 2) * x *
            eval x (geg (lam + 1) (n + 3))
          - (((n + 2 : ℕ) : ℝ) + 2 * (lam + 1)) / (((n + 2 : ℕ) : ℝ) + 2) *
            eval x (geg (lam + 1) (n + 2)) := by
        rw [geg]; simp only [eval_sub, eval_mul, eval_C, eval_X]
      have r3 : eval x (geg (lam + 1) (n + 2)) =
          2 * ((n : ℝ) + 1 + (lam + 1)) / ((n : ℝ) + 2) * x * eval x (geg (lam + 1) (n + 1))
          - ((n : ℝ) + 2 * (lam + 1)) / ((n : ℝ) + 2) * eval x (geg (lam + 1) n) := by
        rw [geg]; simp only [eval_sub, eval_mul, eval_C, eval_X]
      simp only [eval_sub, eval_mul, eval_C] at e1 e0 ⊢
      rw [show n + 1 + 2 = n + 3 by ring] at e1
      push_cast at e1 r1 r2 ⊢
      generalize eval x (geg lam (n + 3)) = a3 at *
      generalize eval x (geg lam (n + 2)) = a2 at *
      generalize eval x (geg (lam + 1) (n + 3)) = b3 at *
      generalize eval x (geg (lam + 1) (n + 2 + 2)) = b4 at *
      generalize eval x (geg (lam + 1) (n + 2)) = b2 at *
      generalize eval x (geg (lam + 1) (n + 1)) = b1 at *
      generalize eval x (geg (lam + 1) n) = b0 at *
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have p1 : (n : ℝ) + 1 + 2 + lam ≠ 0 := by positivity
      have p2 : (n : ℝ) + 2 + lam ≠ 0 := by positivity
      have p3 : (n : ℝ) + 2 + 2 ≠ 0 := by positivity
      have p4 : (n : ℝ) + 2 ≠ 0 := by positivity
      have a3' : a3 = lam * (b3 - b1) / ((n : ℝ) + 1 + 2 + lam) := by
        rw [eq_div_iff p1]; linear_combination e1
      have a2' : a2 = lam * (b2 - b0) / ((n : ℝ) + 2 + lam) := by
        rw [eq_div_iff p2]; linear_combination e0
      have q : 2 * x * b1 = (((n : ℝ) + 2) * b2 + ((n : ℝ) + 2 * (lam + 1)) * b0) /
          ((n : ℝ) + 2 + lam) := by
        rw [eq_div_iff p2, r3]; field_simp; ring
      have q3 : 2 * x * b3 = (((n : ℝ) + 2 + 2) * b4 + ((n : ℝ) + 2 + 2 * (lam + 1)) * b2) /
          ((n : ℝ) + 2 + 2 + lam) := by
        have : (n : ℝ) + 2 + 2 + lam ≠ 0 := by positivity
        rw [eq_div_iff this, r2]; field_simp; ring
      have p5 : (n : ℝ) + 2 + 2 + lam ≠ 0 := by positivity
      rw [r1, a2']
      have s : 2 * ((n : ℝ) + 2 + 1 + lam) / ((n : ℝ) + 2 + 2) * x * a3 =
          lam / ((n : ℝ) + 2 + 2) * (2 * x * b3 - 2 * x * b1) := by
        rw [a3']; field_simp; ring
      rw [s, q, q3]
      field_simp
      ring

theorem repr_raise {lam : ℝ} (h : 0 < lam) (h' : 0 < lam + 1) (p : ℝ[X]) (l : ℕ) :
    (gegBasis (lam + 1) h').repr p l =
      lam * ((gegBasis lam h).repr p l / ((l : ℝ) + lam) -
        (gegBasis lam h).repr p (l + 2) / (((l + 2 : ℕ) : ℝ) + lam)) := by
  obtain ⟨c, rfl⟩ := (gegBasis lam h).repr.symm.surjective p
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add, Finsupp.add_apply, hp, hq]
    ring
  | single i a =>
    have hs : ∀ m : ℕ, (gegBasis (lam + 1) h').repr (geg (lam + 1) m) l = if m = l then 1 else 0 := by
      intro m
      rw [← gegBasis_apply (lam + 1) h', Module.Basis.repr_self, Finsupp.single_apply]
    have hi : ∀ m : ℕ, (0 : ℝ) < (m : ℝ) + lam := fun m => by positivity
    rw [Module.Basis.repr_symm_single, map_smul, map_smul, Module.Basis.repr_self, gegBasis_apply]
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    match i with
    | 0 =>
      have e : geg lam 0 = geg (lam + 1) 0 := by simp [geg]
      rw [e, hs]
      by_cases hl : 0 = l
      · subst hl; simp; field_simp
      · simp [hl]
    | 1 =>
      have e : geg lam 1 = (lam / (lam + 1)) • geg (lam + 1) 1 := by
        refine Polynomial.funext fun x => ?_
        simp [geg]; field_simp
      rw [e, map_smul, Finsupp.smul_apply, hs, smul_eq_mul]
      by_cases hl : 1 = l
      · subst hl; simp; ring
      · simp [hl]
    | m + 2 =>
      have e : geg lam (m + 2) = (lam / ((m : ℝ) + 2 + lam)) •
          (geg (lam + 1) (m + 2) - geg (lam + 1) m) := by
        have hm : (m : ℝ) + 2 + lam ≠ 0 := by positivity
        have := geg_raise h m
        refine Polynomial.funext fun x => ?_
        have := congrArg (eval x) this
        simp only [eval_mul, eval_C, eval_sub, eval_smul, smul_eq_mul] at this ⊢
        rw [div_mul_eq_mul_div, eq_div_iff hm]
        linear_combination this
      rw [e, map_smul, map_sub, Finsupp.smul_apply, Finsupp.sub_apply, hs, hs, smul_eq_mul]
      have e3 : ((l + 2 : ℕ) : ℝ) = (l : ℝ) + 2 := by push_cast; ring
      by_cases h1 : m + 2 = l
      · subst h1
        have h2 : ¬ m = m + 2 := by omega
        have h3 : ¬ m + 2 = m + 2 + 2 := by omega
        simp only [h2, h3, ite_true, ite_false]
        push_cast
        ring
      · by_cases h2 : m = l
        · subst h2
          simp only [h1, ite_true, ite_false]
          push_cast
          ring
        · have h3 : ¬ m + 2 = l + 2 := by omega
          simp only [h1, h2, h3, ite_false]
          ring

/-- Iterates `repr_raise`. In the written proof this is the step from index 1 to an integer index. -/
theorem exists_weights (n : ℕ) : ∃ w : ℕ → ℕ → ℝ, (∀ j, CompMono (w j)) ∧ (∀ l, 0 < w n l) ∧
    ∀ (h : (0 : ℝ) < (n : ℝ) + 1) (p : ℝ[X]) (l : ℕ), (gegBasis ((n : ℝ) + 1) h).repr p l =
      ∑ j ∈ Finset.range (n + 1), w j l * stepDiff^[j] (fun i => (gegBasis 1 one_pos).repr p i) l := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => 1, fun _ => compMono_const zero_le_one, fun _ => one_pos, fun h p l => ?_⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Function.iterate_zero, id, one_mul,
      zero_add]
    congr 3
    simp
  | succ n ih =>
    obtain ⟨w, hw, hpos, hrep⟩ := ih
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set f : ℕ → ℝ := fun l => ((l : ℝ) + ((n : ℝ) + 1))⁻¹ with hf
    have hfm : CompMono f := compMono_inv hn
    have hfw : ∀ j, CompMono fun l => f l * w j l := fun j => hfm.mul (hw j)
    refine ⟨fun j l => ((n : ℝ) + 1) * ((if j ≤ n then stepDiff (fun l => f l * w j l) l else 0) +
      (if j = 0 ∨ n + 1 < j then 0 else f (l + 2) * w (j - 1) (l + 2))), ?_, ?_, ?_⟩
    · intro j
      refine CompMono.const_mul (CompMono.add ?_ ?_) hn.le
      · split_ifs
        · exact (hfw j).stepDiff
        · exact compMono_const le_rfl
      · split_ifs
        · exact compMono_const le_rfl
        · exact (hfw (j - 1)).shift
    · intro l
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel, zero_add]
      have := hpos (l + 2)
      have : 0 < f (l + 2) := by simp only [hf]; positivity
      positivity
    · intro h p l
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      have e0 : (gegBasis (((n + 1 : ℕ) : ℝ) + 1) h).repr p l =
          (gegBasis ((n : ℝ) + 1 + 1) (by positivity)).repr p l := by
        congr 3; simp
      rw [e0, repr_raise hn (by positivity), hrep hn, hrep hn]
      set g : ℕ → ℝ := fun i => (gegBasis 1 one_pos).repr p i with hg
      have hA : ∀ j, f l * (w j l * stepDiff^[j] g l) - f (l + 2) * (w j (l + 2) * stepDiff^[j] g (l + 2))
          = stepDiff (fun l => f l * w j l) l * stepDiff^[j] g l +
            f (l + 2) * w j (l + 2) * stepDiff^[j + 1] g l := by
        intro j
        rw [Function.iterate_succ_apply']
        simp only [stepDiff]
        ring
      have hL : (∑ j ∈ Finset.range (n + 1), w j l * stepDiff^[j] g l) / ((l : ℝ) + ((n : ℝ) + 1)) -
          (∑ j ∈ Finset.range (n + 1), w j (l + 2) * stepDiff^[j] g (l + 2)) /
            (((l + 2 : ℕ) : ℝ) + ((n : ℝ) + 1)) =
          ∑ j ∈ Finset.range (n + 1), (stepDiff (fun l => f l * w j l) l * stepDiff^[j] g l +
            f (l + 2) * w j (l + 2) * stepDiff^[j + 1] g l) := by
        rw [div_eq_inv_mul, div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => hA j
      rw [hL]
      clear hL hA e0 hrep hpos hw hfw hfm hcast
      clear_value g f
      generalize (n : ℝ) + 1 = c
      have hs : ∀ (x y z : ℝ), c * (x + y) * z = c * (x * z) + c * (y * z) := fun x y z => by ring
      simp only [hs]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add]
      congr 1
      · rw [Finset.sum_range_succ _ (n + 1), ite_eq_right (by omega), zero_mul, mul_zero, add_zero,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [ite_eq_left (by omega)]
      · rw [Finset.sum_range_succ' _ (n + 1), ite_eq_left (by omega), zero_mul, mul_zero, add_zero,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [ite_eq_right (by omega), Nat.add_sub_cancel]

end ClosedStringFourPointPositivity23
