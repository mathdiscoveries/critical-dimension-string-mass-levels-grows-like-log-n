/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.SignClosed
public import ClosedStringFourPointPositivity23.SignOpen
public import ClosedStringFourPointPositivity23.SecondOrder

/-!
# The asymptotic laws

The full expansion of the critical dimension in powers of `1/Λ_N`, its explicit terms through
`1/Λ_N²`, and the leading law. Expansions of different orders agree because an asymptotic expansion is
unique.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics


/-- `f` has the expansion `∑_{j ≤ J} c_j u^j` in `u = 1/Λ`, with error `O(u^{J+1})`. -/
def HasExp (f : ℕ → ℝ) (c : ℕ → ℝ) (J : ℕ) : Prop :=
  (fun N : ℕ => f N - ∑ j ∈ Finset.range (J + 1), c j * (1 / Lam N) ^ j) =O[atTop]
    fun N : ℕ => (1 / Lam N) ^ (J + 1)

theorem tendsto_one_div_Lam : Tendsto (fun N : ℕ => 1 / Lam N) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_Lam

theorem eventually_one_div_Lam_pos : ∀ᶠ N : ℕ in atTop, 0 < 1 / Lam N := by
  filter_upwards [tendsto_Lam.eventually_gt_atTop 0] with N hN using by positivity

theorem pow_isBigO {m n : ℕ} (h : m ≤ n) :
    (fun N : ℕ => (1 / Lam N) ^ n) =O[atTop] fun N : ℕ => (1 / Lam N) ^ m := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_one_div_Lam_pos, tendsto_one_div_Lam.eventually_le_const one_pos] with N h0 h1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  exact pow_le_pow_of_le_one h0.le h1 h

/-- An expansion can be cut at a lower order. -/
theorem HasExp.mono {f c} {J J' : ℕ} (h : HasExp f c J') (hJ : J ≤ J') : HasExp f c J := by
  induction J' , hJ using Nat.le_induction with
  | base => exact h
  | succ n hn ih =>
    refine ih ?_
    have h1 : (fun N : ℕ => c (n + 1) * (1 / Lam N) ^ (n + 1)) =O[atTop] fun N : ℕ => (1 / Lam N) ^ (n + 1) :=
      (isBigO_refl _ _).const_mul_left _
    refine ((h.trans (pow_isBigO (by omega))).add h1).congr_left fun N => ?_
    rw [Finset.sum_range_succ _ (n + 1)]
    ring

/-- A constant times `u^j` that is `O(u^{j+1})` vanishes. -/
theorem eq_zero_of_isBigO {c : ℝ} {j : ℕ}
    (h : (fun N : ℕ => c * (1 / Lam N) ^ j) =O[atTop] fun N : ℕ => (1 / Lam N) ^ (j + 1)) : c = 0 := by
  obtain ⟨K, hK⟩ := h.bound
  have h1 : Tendsto (fun N : ℕ => K * (1 / Lam N)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_Lam.const_mul K
  have h2 : ∀ᶠ N : ℕ in atTop, ‖c‖ ≤ K * (1 / Lam N) := by
    filter_upwards [hK, eventually_one_div_Lam_pos] with N h h0
    rw [norm_mul, Real.norm_of_nonneg (pow_pos h0 j).le, Real.norm_of_nonneg (pow_pos h0 (j + 1)).le,
      pow_succ' _ j, ← mul_assoc] at h
    exact le_of_mul_le_mul_right h (pow_pos h0 j)
  exact norm_le_zero_iff.1 (ge_of_tendsto h1 h2)

/-- Asymptotic expansions are unique. -/
theorem HasExp.unique {f c c'} {J : ℕ} (h : HasExp f c J) (h' : HasExp f c' J) :
    ∀ j ≤ J, c j = c' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have h1 := h.mono hj
    have h2 := h'.mono hj
    refine sub_eq_zero.1 (eq_zero_of_isBigO (j := j) ?_)
    refine (h2.sub h1).congr_left fun N => ?_
    have h3 : ∑ i ∈ Finset.range j, c i * (1 / Lam N) ^ i = ∑ i ∈ Finset.range j, c' i * (1 / Lam N) ^ i :=
      Finset.sum_congr rfl fun i hi => by
        rw [ih i (Finset.mem_range.1 hi) ((Finset.mem_range.1 hi).le.trans hj)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h3]
    ring

/-- A polynomial in `u` differs from its first terms by a higher power of `u`. -/
theorem hasExp_eval (p : ℝ[X]) (J : ℕ) : HasExp (fun N => p.eval (1 / Lam N)) p.coeff J := by
  have h : ∀ n ≥ J, HasExp (fun N => ∑ j ∈ Finset.range (n + 1), p.coeff j * (1 / Lam N) ^ j) p.coeff J :=
    fun n hn => HasExp.mono (J' := n) (by
      unfold HasExp
      simp only [sub_self]
      exact isBigO_zero _ _) hn
  refine (h (max J p.natDegree) (le_max_left _ _)).congr_left fun N => ?_
  beta_reduce
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right J p.natDegree))]

/-- An eventual bound gives an expansion. -/
theorem HasExp.of_bound {f g : ℕ → ℝ} {c : ℕ → ℝ} {J : ℕ} {A : ℝ} (hg : HasExp g c J)
    (h : ∀ᶠ N : ℕ in atTop, |f N - g N| ≤ A * (1 / Lam N) ^ (J + 1)) : HasExp f c J := by
  have h1 : (fun N => f N - g N) =O[atTop] fun N : ℕ => (1 / Lam N) ^ (J + 1) := by
    refine IsBigO.of_bound A ?_
    filter_upwards [h, eventually_one_div_Lam_pos] with N h h0
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (pow_pos h0 _).le]
  refine (h1.add hg).congr_left fun N => ?_
  ring

/-- The coefficients for closed strings at a given order, as polynomials in `r`. -/
theorem closed_expansion (J : ℕ) : ∃ a : ℕ → ZetaPoly, a 0 = 0 ∧ ∀ r : ℕ, 1 ≤ r →
    HasExp (fun N => Dcrit 2 r N - 8 * r * Lam N) (fun j => evR r (a j)) J := by
  obtain ⟨δ, h0, H⟩ := closed_formal J
  obtain ⟨h, hh⟩ := zetaRing_half
  refine ⟨fun j => (if j = 0 then 2 else 0) - 2 * h ^ j * δ.coeff j, by simp [h0], fun r hr => ?_⟩
  obtain ⟨s, q, T, hs, -, hc⟩ := H r
  obtain ⟨A, -, hA⟩ := closed_threshold r hr J s T _ hs hc
  have hh' : evR r h = 1 / 2 := by
    have := congrArg (evR r) hh
    rw [map_mul, map_ofNat, map_one] at this
    linarith
  have h1 := hasExp_eval (2 - 2 * (δ.map (evR r)).comp (C (1 / 2) * X)) J
  have h2 : HasExp (fun N => Dcrit 2 r N - 8 * r * Lam N)
      (2 - 2 * (δ.map (evR r)).comp (C (1 / 2) * X)).coeff J := by
    refine h1.of_bound (A := A * (1 / 2) ^ (J + 1)) ?_
    filter_upwards [hA] with N hN
    have e1 : evE r (1 / (2 * Lam N)) δ = (δ.map (evR r)).eval (1 / 2 * (1 / Lam N)) := by
      rw [evE_eq_eval]; congr 1; rw [one_div_mul_one_div]
    rw [e1] at hN
    simp only [eval_sub, eval_mul, eval_comp, eval_C, eval_X, eval_ofNat]
    refine le_trans (le_of_eq ?_) (hN.trans (le_of_eq ?_))
    · congr 1; ring
    · rw [mul_assoc, ← mul_pow, one_div_mul_one_div]
  refine h2.congr_left fun N => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have e2 : (2 : ℝ[X]) = C 2 := (map_ofNat C 2).symm
  have e3 : evR r ((if j = 0 then 2 else 0) - 2 * h ^ j * δ.coeff j) =
      evR r (if j = 0 then 2 else 0) - evR r (2 * h ^ j * δ.coeff j) := RingHom.map_sub _ _ _
  beta_reduce
  rw [e3, map_mul, map_mul, map_pow, hh', map_ofNat, e2, coeff_sub, coeff_C_mul, comp_C_mul_X_coeff, coeff_map,
    coeff_C]
  have e4 : evR r 2 = 2 := map_ofNat _ 2
  split_ifs <;> simp [e4] <;> ring

/-- The coefficients for open strings at a given order, as polynomials in `r`. -/
theorem open_expansion (J : ℕ) : ∃ a : ℕ → ZetaPoly, a 0 = 2 ∧ ∀ r : ℕ, 1 ≤ r →
    HasExp (fun N => Dcrit 1 r N - 2 * r * Lam N) (fun j => evR r (a j)) J := by
  obtain ⟨δ, h0, H⟩ := open_formal J
  refine ⟨fun j => (if j = 0 then 2 else 0) + 2 * δ.coeff j, by simp [h0], fun r hr => ?_⟩
  obtain ⟨s, hs, hc⟩ := H r
  obtain ⟨A, -, hA⟩ := open_threshold r hr J s _ hs hc
  have h1 := hasExp_eval (2 + 2 * (δ.map (evR r))) J
  have h2 : HasExp (fun N => Dcrit 1 r N - 2 * r * Lam N) (2 + 2 * (δ.map (evR r))).coeff J := by
    refine h1.of_bound (A := A) ?_
    filter_upwards [hA] with N hN
    rw [evE_eq_eval] at hN
    simp only [eval_add, eval_mul, eval_ofNat]
    refine le_trans (le_of_eq ?_) hN
    congr 1; ring
  refine h2.congr_left fun N => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have e2 : (2 : ℝ[X]) = C 2 := (map_ofNat C 2).symm
  beta_reduce
  rw [map_add, map_mul, map_ofNat, e2, coeff_add, coeff_C_mul, coeff_map, coeff_C]
  have e4 : evR r 2 = 2 := map_ofNat _ 2
  split_ifs <;> simp [e4]

/-- One family of polynomials serves all orders. -/
theorem diagonal {f : ℕ → ℕ → ℝ} {a : ℕ → ℕ → ZetaPoly}
    (h : ∀ J r : ℕ, 1 ≤ r → HasExp (f r) (fun j => evR r (a J j)) J) {r : ℕ} (hr : 1 ≤ r) (J : ℕ) :
    HasExp (f r) (fun j => evR r (a j j)) J := by
  refine (h J r hr).congr_left fun N => ?_
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  exact congrArg (· * (1 / Lam N) ^ j) (((h J r hr).mono hj).unique (h j r hr) j le_rfl)

theorem evR_eq_eval (r : ℕ) (p : ZetaPoly) :
    evR r p = (p.map (zetaRing.val : zetaRing →+* ℝ)).eval (r : ℝ) := by
  rw [evR, coe_eval₂RingHom, eval_map]

theorem sum_range_eq_Icc (c : ℕ → ℝ) (u : ℝ) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), c j * (1 / u) ^ j = c 0 + ∑ j ∈ Finset.Icc 1 J, c j / u ^ j := by
  rw [Finset.sum_range_succ', add_comm, pow_zero, mul_one]
  congr 1
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm 1 j, one_div_pow, mul_one_div]

/-- **Part 3, full expansion.** There are polynomials `A_j` (closed strings) and `B_j` (open strings)
in `r`, with coefficients in the ring generated over `ℚ` by the zeta values `ζ(2), ζ(3), …`, such that
for fixed integers `r ≥ 1` and `J ≥ 0` the critical dimension of level `N` is, as `N → ∞`,
`8 r Λ_N + ∑_{j=1}^{J} A_j(r) / Λ_N^j` (closed) and `2 r Λ_N + 2 + ∑_{j=1}^{J} B_j(r) / Λ_N^j` (open),
up to `O(1 / Λ_N^{J+1})`. -/
theorem full_expansion :
    ∃ A B : ℕ → Polynomial ℝ,
      (∀ j i : ℕ, (A j).coeff i ∈ Algebra.adjoin ℚ {z : ℝ | ∃ s : ℕ, 2 ≤ s ∧ z = zetaVal s}) ∧
      (∀ j i : ℕ, (B j).coeff i ∈ Algebra.adjoin ℚ {z : ℝ | ∃ s : ℕ, 2 ≤ s ∧ z = zetaVal s}) ∧
      ∀ r : ℕ, 1 ≤ r → ∀ J : ℕ,
        ((fun N : ℕ => Dcrit 2 r N -
            (8 * r * Lam N + ∑ j ∈ Finset.Icc 1 J, (A j).eval (r : ℝ) / Lam N ^ j))
          =O[atTop] fun N : ℕ => 1 / Lam N ^ (J + 1)) ∧
        ((fun N : ℕ => Dcrit 1 r N -
            (2 * r * Lam N + 2 + ∑ j ∈ Finset.Icc 1 J, (B j).eval (r : ℝ) / Lam N ^ j))
          =O[atTop] fun N : ℕ => 1 / Lam N ^ (J + 1)) := by
  choose a ha0 ha using closed_expansion
  choose b hb0 hb using open_expansion
  refine ⟨fun j => (a j j).map (zetaRing.val : zetaRing →+* ℝ),
    fun j => (b j j).map (zetaRing.val : zetaRing →+* ℝ), fun j i => ?_, fun j i => ?_, fun r hr J => ⟨?_, ?_⟩⟩
  · rw [coeff_map]; exact ((a j j).coeff i).2
  · rw [coeff_map]; exact ((b j j).coeff i).2
  · have h := diagonal (f := fun r N => Dcrit 2 r N - 8 * r * Lam N) ha hr J
    refine h.congr (fun N => ?_) fun N => one_div_pow _ _
    rw [sum_range_eq_Icc (fun j => evR r (a j j)), ha0, map_zero]
    simp only [evR_eq_eval]
    ring
  · have h := diagonal (f := fun r N => Dcrit 1 r N - 2 * r * Lam N) hb hr J
    refine h.congr (fun N => ?_) fun N => one_div_pow _ _
    rw [sum_range_eq_Icc (fun j => evR r (b j j)), hb0, map_ofNat]
    simp only [evR_eq_eval]
    ring

/-- **Part 2, asymptotic law.** For fixed `r ≥ 1`, as `N → ∞`, the critical dimension of level `N`
through the order `1 / Λ_N²`, with error `O(1 / Λ_N³)`: first for closed strings (`k = 2`), then for
open strings (`k = 1`). -/
theorem asymptotic_law (r : ℕ) (hr : 1 ≤ r) :
    ((fun N : ℕ => Dcrit 2 r N -
        (8 * r * Lam N + 4 * zetaVal 2 * r / Lam N +
          (4 * zetaVal 3 * r - 5 * zetaVal 4 * r ^ 2) / Lam N ^ 2))
      =O[atTop] fun N : ℕ => 1 / Lam N ^ 3) ∧
    ((fun N : ℕ => Dcrit 1 r N -
        (2 * r * Lam N + 2 + 2 * (zetaVal 2 * r + zetaVal 3 * r ^ 2) / Lam N +
          (4 * zetaVal 3 * r + 5 * zetaVal 4 * r ^ 2 +
            2 * (3 * zetaVal 5 - zetaVal 2 * zetaVal 3) * r ^ 3) / Lam N ^ 2))
      =O[atTop] fun N : ℕ => 1 / Lam N ^ 3) := by
  constructor
  · obtain ⟨δ, -, H⟩ := closed_formal 2
    obtain ⟨s, q, T, hs, hq, -⟩ := H r
    obtain ⟨A, -, hA⟩ := closed_threshold r hr 2 s _ _ hs (closed_crit_two r s q hs hq)
    refine IsBigO.of_bound A ?_
    filter_upwards [hA, tendsto_Lam.eventually_ge_atTop 1] with N hN L1
    have L0 : 0 < Lam N := by linarith
    have A0 : 0 ≤ A := by
      by_contra h
      have : A * (1 / (2 * Lam N)) ^ (2 + 1) < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (by positivity)
      linarith [abs_nonneg (Dcrit 2 r N - (2 * (2 * r * (2 * Lam N) - closedD r (1 / (2 * Lam N))) + 2))]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    refine le_trans (le_of_eq ?_) (hN.trans ?_)
    · congr 1
      rw [closedD, zetaVal_four]
      field_simp
      ring
    · rw [one_div_pow]
      gcongr
      linarith
  · obtain ⟨δ, -, H⟩ := open_formal 2
    obtain ⟨s, hs, -⟩ := H r
    obtain ⟨A, -, hA⟩ := open_threshold r hr 2 s _ hs (open_crit_two r s hs)
    refine IsBigO.of_bound A ?_
    filter_upwards [hA, tendsto_Lam.eventually_ge_atTop 1] with N hN L1
    have L0 : 0 < Lam N := by linarith
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    refine le_trans (le_of_eq ?_) (hN.trans (le_of_eq ?_))
    · congr 1
      rw [openD, openD₁, openD₂, zetaVal_four]
      field_simp
      ring
    · rw [one_div_pow]

theorem zetaVal_three_nonneg : 0 ≤ zetaVal 3 := by
  have h1 : zetaVal 3 = ∑' n : ℕ, 1 / (n : ℝ) ^ 3 := by
    rw [zetaVal, zeta_nat_eq_tsum_of_gt_one (by norm_num : 1 < 3)]
    have : (∑' n : ℕ, 1 / (n : ℂ) ^ 3) = ((∑' n : ℕ, 1 / (n : ℝ) ^ 3 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [h1]
  exact tsum_nonneg fun n => by positivity

theorem Lam_equivalent : Lam ~[atTop] fun N : ℕ => Real.log N := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h : (fun N : ℕ => Lam N - Real.log N) =o[atTop] fun N : ℕ => Real.log N := by
    simp only [Lam, add_sub_cancel_left]
    exact isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp hlog))
  exact h

/-- The exact order `1/log N` of a remainder whose first coefficient is not zero. -/
theorem theta_of_expansion {f : ℕ → ℝ} {c d : ℝ} (hc : c ≠ 0)
    (h : (fun N : ℕ => f N - (c / Lam N + d / Lam N ^ 2)) =O[atTop] fun N : ℕ => 1 / Lam N ^ 3) :
    f =Θ[atTop] fun N : ℕ => 1 / Real.log N := by
  have h1 : Tendsto (fun N : ℕ => Lam N * f N) atTop (𝓝 c) := by
    have a1 : (fun N : ℕ => Lam N * (f N - (c / Lam N + d / Lam N ^ 2))) =O[atTop]
        fun N : ℕ => Lam N * (1 / Lam N ^ 3) := (isBigO_refl _ _).mul h
    have a2 : Tendsto (fun N : ℕ => Lam N * (1 / Lam N ^ 3)) atTop (𝓝 0) := by
      have a3 := tendsto_one_div_Lam.pow 2
      rw [zero_pow (by norm_num)] at a3
      refine a3.congr' ?_
      filter_upwards [tendsto_Lam.eventually_gt_atTop 0] with N hN
      field_simp
    have a4 := a1.trans_tendsto a2
    have a5 := (a4.add (tendsto_const_nhds (x := c))).add (tendsto_one_div_Lam.const_mul d)
    rw [mul_zero, zero_add, add_zero] at a5
    refine a5.congr' ?_
    filter_upwards [tendsto_Lam.eventually_gt_atTop 0] with N hN
    field_simp
    ring
  have h2 : f =Θ[atTop] fun N : ℕ => 1 / Lam N := by
    refine (isTheta_of_div_tendsto_nhds_ne_zero (f := fun N : ℕ => 1 / Lam N) (g := f) (c := c)
      (h1.congr fun N => ?_) hc).symm
    rw [mul_comm]; simp [div_eq_mul_inv]
  have h3 : (fun N : ℕ => 1 / Lam N) =Θ[atTop] fun N : ℕ => 1 / Real.log N := by
    simp only [one_div]
    exact Lam_equivalent.isTheta.inv
  exact h2.trans h3

/-- **The leading law.** For fixed `r ≥ 1`, as `N → ∞`: `D_N - 8 r (log N + γ)` (closed strings) and
`D_N - 2 r (log N + γ) - 2` (open strings) are of the exact order `1 / log N`; the ratio of the closed
to the open critical dimension tends to 4; and the two are asymptotic to `8 r log N` and
`2 r log N`. -/
theorem leading_law (r : ℕ) (hr : 1 ≤ r) :
    ((fun N : ℕ => Dcrit 2 r N - 8 * r * (Real.log N + Real.eulerMascheroniConstant))
      =Θ[atTop] fun N : ℕ => 1 / Real.log N) ∧
    ((fun N : ℕ => Dcrit 1 r N - (2 * r * (Real.log N + Real.eulerMascheroniConstant) + 2))
      =Θ[atTop] fun N : ℕ => 1 / Real.log N) ∧
    Tendsto (fun N : ℕ => Dcrit 2 r N / Dcrit 1 r N) atTop (𝓝 4) ∧
    (fun N : ℕ => Dcrit 2 r N) ~[atTop] (fun N : ℕ => 8 * r * Real.log N) ∧
    (fun N : ℕ => Dcrit 1 r N) ~[atTop] (fun N : ℕ => 2 * r * Real.log N) := by
  obtain ⟨h2, h1⟩ := asymptotic_law r hr
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have z2 := zetaVal_two_pos
  have z3 := zetaVal_three_nonneg
  have t2 : (fun N : ℕ => Dcrit 2 r N - 8 * r * (Real.log N + Real.eulerMascheroniConstant))
      =Θ[atTop] fun N : ℕ => 1 / Real.log N := by
    refine theta_of_expansion (c := 4 * zetaVal 2 * r) (d := 4 * zetaVal 3 * r - 5 * zetaVal 4 * r ^ 2)
      (by positivity) (h2.congr_left fun N => ?_)
    rw [Lam]; ring
  have t1 : (fun N : ℕ => Dcrit 1 r N - (2 * r * (Real.log N + Real.eulerMascheroniConstant) + 2))
      =Θ[atTop] fun N : ℕ => 1 / Real.log N := by
    refine theta_of_expansion (c := 2 * (zetaVal 2 * r + zetaVal 3 * r ^ 2))
      (d := 4 * zetaVal 3 * r + 5 * zetaVal 4 * r ^ 2 + 2 * (3 * zetaVal 5 - zetaVal 2 * zetaVal 3) * r ^ 3)
      (by positivity) (h1.congr_left fun N => ?_)
    rw [Lam]; ring
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => 1 / Real.log N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  have eqv : ∀ (f : ℕ → ℝ) (m c : ℝ), 0 < m →
      (fun N : ℕ => f N - (m * (Real.log N + Real.eulerMascheroniConstant) + c)) =O[atTop]
        (fun N : ℕ => 1 / Real.log N) → f ~[atTop] fun N : ℕ => m * Real.log N := by
    intro f m c hm h
    have h3 : (fun N : ℕ => f N - m * Real.log N) =O[atTop] fun _ : ℕ => (1 : ℝ) := by
      have h4 := (h.trans (hinv.isBigO_one ℝ)).add
        (isBigO_const_const (m * Real.eulerMascheroniConstant + c) (one_ne_zero (α := ℝ)) (atTop : Filter ℕ))
      refine h4.congr_left fun N => ?_
      ring
    refine h3.trans_isLittleO ?_
    exact isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp (hlog.const_mul_atTop hm)))
  have e2 : (fun N : ℕ => Dcrit 2 r N) ~[atTop] (fun N : ℕ => 8 * r * Real.log N) :=
    eqv _ (8 * r) 0 (by positivity) (t2.1.congr_left fun N => by ring)
  have e1 : (fun N : ℕ => Dcrit 1 r N) ~[atTop] (fun N : ℕ => 2 * r * Real.log N) :=
    eqv _ (2 * r) 2 (by positivity) t1.1
  refine ⟨t2, t1, ?_, e2, e1⟩
  refine (e2.div e1).tendsto_nhds_iff.2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [hlog.eventually_gt_atTop 0] with N hN
  simp only [Pi.div_apply]
  field_simp
  norm_num

end ClosedStringFourPointPositivity23
