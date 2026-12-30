/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.FormalMoments
public import ClosedStringFourPointPositivity23.LimitFunction
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.Compact

/-!
# The approximate critical point and the critical value

The approximate critical point and critical value of the written proof, Sections 4.1 and 4.3, are found
by iterating a contraction in the `e`-adic sense. This is done over the ring of polynomials in `r` with
coefficients in `ℚ[ζ(2), ζ(3), …]`, and then evaluated at natural numbers `r`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics

/-! ## 1. The contraction -/

section Contraction

variable {A : Type*} [CommRing A]

theorem dvd_aeval_sub (s : MvPolynomial (Fin 3) A) (m : ℕ) {T T' δ δ' : A[X]}
    (h1 : X ^ m ∣ T - T') (h2 : X ^ m ∣ δ - δ') :
    X ^ m ∣ MvPolynomial.aeval ![T, δ, X] s - MvPolynomial.aeval ![T', δ', X] s := by
  induction s using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    have hi : X ^ m ∣ (![T, δ, X] : Fin 3 → A[X]) i - (![T', δ', X] : Fin 3 → A[X]) i := by
      fin_cases i
      · simpa using h1
      · simpa using h2
      · simp
    have e : ∀ a a' x x' : A[X], a * x - a' * x' = (a - a') * x + a' * (x - x') := by
      intro a a' x x'; ring
    rw [e]
    exact dvd_add (hp.mul_right _) (hi.mul_left _)

/-- One step of the iteration for closed strings. -/
def closedStep (h : A) (s : MvPolynomial (Fin 3) A) (v : A[X] × A[X]) : A[X] × A[X] :=
  let T := -1 - C h * X * MvPolynomial.aeval ![v.1, v.2, X] (MvPolynomial.pderiv 0 s)
  (T, 1 - (T + 1) ^ 2 - X * MvPolynomial.aeval ![v.1, v.2, X] s)

theorem closedStep_congr (h : A) (s : MvPolynomial (Fin 3) A) (m : ℕ) {v w : A[X] × A[X]}
    (h1 : X ^ m ∣ v.1 - w.1) (h2 : X ^ m ∣ v.2 - w.2) :
    X ^ (m + 1) ∣ (closedStep h s v).1 - (closedStep h s w).1 ∧
      X ^ (m + 1) ∣ (closedStep h s v).2 - (closedStep h s w).2 := by
  obtain ⟨p, hp⟩ := dvd_aeval_sub s m h1 h2
  obtain ⟨q, hq⟩ := dvd_aeval_sub (MvPolynomial.pderiv 0 s) m h1 h2
  have a1 : (closedStep h s v).1 - (closedStep h s w).1 = X ^ (m + 1) * (-C h * q) := by
    simp only [closedStep]
    linear_combination (-C h * X) * hq
  refine ⟨⟨_, a1⟩, ⟨-(-C h * q) * ((closedStep h s v).1 + (closedStep h s w).1 + 2) - p, ?_⟩⟩
  have a2 : ∀ v, (closedStep h s v).2 = 1 - ((closedStep h s v).1 + 1) ^ 2 -
    X * MvPolynomial.aeval ![v.1, v.2, X] s := fun v => rfl
  rw [a2, a2]
  linear_combination (-((closedStep h s v).1 + (closedStep h s w).1 + 2)) * a1 - X * hp

theorem closed_iterate (h : A) (h2 : 2 * h = 1) (s : MvPolynomial (Fin 3) A) (I : ℕ) :
    ∃ T δ : A[X], X ∣ T + 1 ∧ X ∣ δ - 1 ∧
      X ^ I ∣ (T + 1) ^ 2 + δ - 1 + X * MvPolynomial.aeval ![T, δ, X] s ∧
      X ^ I ∣ 2 * (T + 1) + X * MvPolynomial.aeval ![T, δ, X] (MvPolynomial.pderiv 0 s) := by
  have base : ∀ v, X ∣ (closedStep h s v).1 + 1 ∧ X ∣ (closedStep h s v).2 - 1 := fun v => by
    constructor
    · exact ⟨-C h * MvPolynomial.aeval ![v.1, v.2, X] (MvPolynomial.pderiv 0 s), by
        simp only [closedStep]; ring⟩
    · exact ⟨-(C h ^ 2 * X * MvPolynomial.aeval ![v.1, v.2, X] (MvPolynomial.pderiv 0 s) ^ 2) -
        MvPolynomial.aeval ![v.1, v.2, X] s, by simp only [closedStep]; ring⟩
  have key : ∀ I : ℕ, ∃ v, X ^ I ∣ (closedStep h s v).1 - v.1 ∧ X ^ I ∣ (closedStep h s v).2 - v.2 := by
    intro I
    induction I with
    | zero => exact ⟨(0, 0), by simp, by simp⟩
    | succ I ih =>
      obtain ⟨v, h3, h4⟩ := ih
      exact ⟨closedStep h s v, closedStep_congr h s I h3 h4⟩
  obtain ⟨v, h3, h4⟩ := key I
  obtain ⟨p, hp⟩ := dvd_aeval_sub s I h3 h4
  obtain ⟨q, hq⟩ := dvd_aeval_sub (MvPolynomial.pderiv 0 s) I h3 h4
  have hC : 2 * C h = (1 : A[X]) := by rw [← C_ofNat, ← C_mul, h2, C_1]
  refine ⟨(closedStep h s v).1, (closedStep h s v).2, (base v).1, (base v).2, ⟨X * p, ?_⟩,
    ⟨X * q, ?_⟩⟩
  · have a2 : (closedStep h s v).2 = 1 - ((closedStep h s v).1 + 1) ^ 2 -
      X * MvPolynomial.aeval ![v.1, v.2, X] s := rfl
    linear_combination a2 + X * hp
  · have a1 : (closedStep h s v).1 = -1 - C h * X *
      MvPolynomial.aeval ![v.1, v.2, X] (MvPolynomial.pderiv 0 s) := rfl
    linear_combination 2 * a1 + X * hq -
      X * MvPolynomial.aeval ![v.1, v.2, X] (MvPolynomial.pderiv 0 s) * hC

theorem open_iterate (s : MvPolynomial (Fin 3) A) (I : ℕ) :
    ∃ δ : A[X], X ∣ δ ∧ X ^ I ∣ -δ + X * MvPolynomial.aeval ![0, δ, X] s := by
  have key : ∀ I : ℕ, ∃ δ : A[X], X ^ I ∣ X * MvPolynomial.aeval ![0, δ, X] s - δ := by
    intro I
    induction I with
    | zero => exact ⟨0, by simp⟩
    | succ I ih =>
      obtain ⟨δ, h⟩ := ih
      obtain ⟨p, hp⟩ := dvd_aeval_sub s I (T := 0) (T' := 0) (by simp) h
      refine ⟨X * MvPolynomial.aeval ![0, δ, X] s, p, ?_⟩
      linear_combination X * hp
  obtain ⟨δ, h⟩ := key I
  obtain ⟨p, hp⟩ := dvd_aeval_sub s I (T := 0) (T' := 0) (by simp) h
  refine ⟨X * MvPolynomial.aeval ![0, δ, X] s, Dvd.intro _ rfl, X * p, ?_⟩
  linear_combination X * hp

end Contraction

/-! ## 2. Evaluation at real numbers -/

/-- Polynomials in `r` with coefficients in `ℚ[ζ(2), ζ(3), …]`. -/
abbrev ZetaPoly : Type := Polynomial zetaRing

/-- Evaluation of the coefficients at a natural number `r`. -/
def evR (r : ℕ) : ZetaPoly →+* ℝ := eval₂RingHom (zetaRing.val : zetaRing →+* ℝ) (r : ℝ)

theorem evR_X (r : ℕ) : evR r X = r := by simp [evR]

/-- Evaluation of a polynomial in `e` over `ZetaPoly` at `r` and at a real `e`. -/
def evE (r : ℕ) (e : ℝ) : ZetaPoly[X] →+* ℝ := eval₂RingHom (evR r) e

theorem evE_X (r : ℕ) (e : ℝ) : evE r e X = e := by simp [evE]

theorem evE_sub (r : ℕ) (e : ℝ) (p q : ZetaPoly[X]) :
    evE r e (p - q) = evE r e p - evE r e q :=
  RingHom.map_sub (evE r e) p q

theorem evE_neg (r : ℕ) (e : ℝ) (p : ZetaPoly[X]) : evE r e (-p) = -evE r e p :=
  RingHom.map_neg (evE r e) p

theorem evE_aeval (r : ℕ) (e : ℝ) (T δ : ZetaPoly[X]) (s : MvPolynomial (Fin 3) ZetaPoly) :
    evE r e (MvPolynomial.aeval ![T, δ, X] s) =
      MvPolynomial.eval ![evE r e T, evE r e δ, e] (MvPolynomial.map (evR r) s) := by
  induction s using MvPolynomial.induction_on with
  | C a => simp [evE]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.map_X, MvPolynomial.eval_X]
    congr 1
    fin_cases i <;> simp [evE]

theorem evE_eq_eval (r : ℕ) (e : ℝ) (p : ZetaPoly[X]) : evE r e p = (p.map (evR r)).eval e := by
  simp [evE, eval_map]

theorem abs_evE_le (r : ℕ) (I : ℕ) {p : ZetaPoly[X]} (hp : X ^ I ∣ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → |evE r e p| ≤ K * e ^ I := by
  obtain ⟨q, rfl⟩ := hp
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    ((q.map (evR r)).continuous.continuousOn)
  refine ⟨|K| + 1, by positivity, fun e h0 h1 => ?_⟩
  rw [map_mul, map_pow, evE_X, evE_eq_eval, abs_mul, abs_of_pos (pow_pos h0 I), mul_comm]
  have := hK e ⟨h0.le, h1⟩
  rw [Real.norm_eq_abs] at this
  exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (by positivity)

/-! ## 3. The data for the sign analysis -/

/-- `s` is the remainder polynomial for closed strings at order `I`. -/
def ClosedPoly (r I : ℕ) (s : MvPolynomial (Fin 3) ℝ) : Prop :=
  ∀ b Y z : ℝ, 0 < z → z ^ 2 * ∑ n ∈ Finset.range (2 * (I + 3)), gc 2 n 0 * mom b Y r z n =
    (b - Y / z - r * z + 1) ^ 2 + (2 * r * z - b) - 1 +
      1 / z * MvPolynomial.eval ![b - Y / z - r * z, 2 * r * z - b, 1 / z] s

/-- `T` and `δ` are an approximate critical point and critical value: for `0 < e ≤ 1` they are
within `O(e)` of `-1` and `1`, and the value residual and the square of the derivative residual
are `O(e^{I+1})`. -/
def ClosedCrit (I : ℕ) (s : MvPolynomial (Fin 3) ℝ) (T δ : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → |T e + 1| ≤ K * e ∧ |δ e - 1| ≤ K * e ∧
    |(T e + 1) ^ 2 + δ e - 1 + e * MvPolynomial.eval ![T e, δ e, e] s| ≤ K * e ^ (I + 1) ∧
    (2 * (T e + 1) + e * MvPolynomial.eval ![T e, δ e, e] (MvPolynomial.pderiv 0 s)) ^ 2 ≤
      K * e ^ (I + 1)

/-- `s` is the remainder polynomial for open strings at order `I`. -/
def OpenPoly (r I : ℕ) (s : MvPolynomial (Fin 3) ℝ) : Prop :=
  ∀ b Y z : ℝ, 0 < z → z * ∑ n ∈ Finset.range (2 * (I + 2)), gc 1 n 0 * mom b Y r z n =
    Y / z - (b - r * z) + 1 / z * MvPolynomial.eval ![Y / z, b - r * z, 1 / z] s

/-- `δ` is an approximate zero of the leading function at `X = 0`, up to the order `e^{I+1}`. -/
def OpenCrit (I : ℕ) (s : MvPolynomial (Fin 3) ℝ) (δ : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → |δ e| ≤ K * e ∧
    |-δ e + e * MvPolynomial.eval ![0, δ e, e] s| ≤ K * e ^ (I + 1)

/-- The Taylor coefficients of the limit function at the origin, as constant polynomials in `r`. -/
def gcPoly (k n : ℕ) : ZetaPoly := C ⟨gc k n 0, gc_mem_zetaRing k n⟩

theorem evR_gcPoly (r k n : ℕ) : evR r (gcPoly k n) = gc k n 0 := by simp [evR, gcPoly]

theorem zetaRing_half : ∃ h : ZetaPoly, 2 * h = 1 := by
  refine ⟨algebraMap ℚ ZetaPoly (1 / 2), ?_⟩
  rw [← map_ofNat (algebraMap ℚ ZetaPoly) 2, ← map_mul]
  norm_num

theorem closed_formal (I : ℕ) : ∃ δ : ZetaPoly[X], δ.coeff 0 = 1 ∧ ∀ r : ℕ,
    ∃ (s q : MvPolynomial (Fin 3) ℝ) (T : ℝ → ℝ), ClosedPoly r I s ∧
      s = MvPolynomial.C (4 * r * zetaVal 2) * (3 + 2 * MvPolynomial.X 0) + MvPolynomial.X 2 * q ∧
      ClosedCrit I s T fun e => evE r e δ := by
  obtain ⟨g0, g1, g2, g3, g4, -, -⟩ := gc_two_values
  have cz : ∀ n (x : zetaRing), gc 2 n 0 = x → gcPoly 2 n = C x := fun n x h => by
    rw [gcPoly]; congr 1; exact Subtype.ext h
  obtain ⟨q, hq⟩ := closedSum_eq (X : ZetaPoly) (gcPoly 2) (by rw [cz 0 0 (by simpa using g0), C_0])
    (by rw [cz 1 0 (by simpa using g1), C_0]) (by rw [cz 2 1 (by simpa using g2), C_1])
    (by rw [cz 3 0 (by simpa using g3), C_0]) (2 * I + 1)
  set s : MvPolynomial (Fin 3) ZetaPoly :=
    MvPolynomial.C (-4 * X * gcPoly 2 4) * (3 + 2 * MvPolynomial.X 0) + MvPolynomial.X 2 * q with hs
  obtain ⟨h, hh⟩ := zetaRing_half
  obtain ⟨T, δ, hT, hδ, h3, h4⟩ := closed_iterate h hh s (I + 1)
  refine ⟨δ, ?_, fun r => ⟨MvPolynomial.map (evR r) s, MvPolynomial.map (evR r) q,
    fun e => evE r e T, ?_, ?_, ?_⟩⟩
  · have := X_dvd_iff.1 hδ
    rw [coeff_sub, coeff_one_zero, sub_eq_zero] at this
    exact this
  · intro b Y z hz
    have e1 := congrArg (MvPolynomial.eval₂ (evR r) ![b - Y / z - r * z, 2 * r * z - b, 1 / z]) hq
    have e2 : ∀ n, mom b Y r z n = (closedMom (X : ZetaPoly) n).eval₂ (evR r)
        ![b - Y / z - r * z, 2 * r * z - b, 1 / z] := fun n => by
      have := mom_eq_closedMom (evR r) X b Y n z hz
      rwa [evR_X] at this
    rw [MvPolynomial.eval₂_sum, show 2 * I + 1 + 5 = 2 * (I + 3) by ring] at e1
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, evR_gcPoly, ← e2] at e1
    rw [e1, MvPolynomial.eval_map]
    simp only [← MvPolynomial.coe_eval₂Hom, map_add, map_sub, map_mul, map_pow, map_one,
      MvPolynomial.eval₂Hom_X', Matrix.cons_val]
    field_simp
  · rw [hs]
    simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, evR_gcPoly, evR_X, map_neg,
      map_ofNat, g4]
    ring
  · obtain ⟨K1, k1, b1⟩ := abs_evE_le r 1 (p := T + 1) (by simpa using hT)
    obtain ⟨K2, k2, b2⟩ := abs_evE_le r 1 (p := δ - 1) (by simpa using hδ)
    obtain ⟨K3, k3, b3⟩ := abs_evE_le r (I + 1) h3
    obtain ⟨K4, k4, b4⟩ := abs_evE_le r (I + 1) h4
    refine ⟨K1 + K2 + K3 + K4 ^ 2, by positivity, fun e e0 e1 => ?_⟩
    have ee : ∀ (K : ℝ) (J : ℕ), K ≤ K1 + K2 + K3 + K4 ^ 2 →
        K * e ^ J ≤ (K1 + K2 + K3 + K4 ^ 2) * e ^ J := fun K J hK =>
      mul_le_mul_of_nonneg_right hK (by positivity)
    have c1 := b1 e e0 e1
    have c2 := b2 e e0 e1
    have c3 := b3 e e0 e1
    have c4 := b4 e e0 e1
    rw [map_add, map_one] at c1
    rw [evE_sub, map_one] at c2
    simp only [map_add, evE_sub, map_mul, map_pow, map_one, map_ofNat, evE_X, evE_aeval] at c3 c4
    have k4' := sq_nonneg K4
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := ee K1 1 (by linarith); rw [pow_one] at this c1; exact c1.trans this
    · have := ee K2 1 (by linarith); rw [pow_one] at this c2; exact c2.trans this
    · exact c3.trans (ee K3 _ (by linarith))
    · rw [MvPolynomial.pderiv_map]
      refine le_trans ?_ (ee (K4 ^ 2) _ (by linarith))
      have c5 : e ^ (I + 1) ≤ 1 := pow_le_one₀ e0.le e1
      have c6 : 0 < e ^ (I + 1) := by positivity
      calc _ ≤ (K4 * e ^ (I + 1)) ^ 2 := sq_le_sq' (by linarith [abs_le.1 c4]) (abs_le.1 c4).2
        _ = K4 ^ 2 * e ^ (I + 1) * e ^ (I + 1) := by ring
        _ ≤ K4 ^ 2 * e ^ (I + 1) * 1 := by gcongr
        _ = _ := by ring

theorem open_formal (I : ℕ) : ∃ δ : ZetaPoly[X], δ.coeff 0 = 0 ∧ ∀ r : ℕ,
    ∃ s : MvPolynomial (Fin 3) ℝ, OpenPoly r I s ∧ OpenCrit I s fun e => evE r e δ := by
  obtain ⟨g0, g1, g2, -, -, -, -⟩ := gc_one_values
  have cz : ∀ n (x : zetaRing), gc 1 n 0 = x → gcPoly 1 n = C x := fun n x h => by
    rw [gcPoly]; congr 1; exact Subtype.ext h
  obtain ⟨s, hs⟩ := openSum_eq (X : ZetaPoly) (gcPoly 1) (by rw [cz 0 0 (by simpa using g0), C_0])
    (by rw [cz 1 (-1) (by simpa using g1), C_neg, C_1])
    (by rw [cz 2 0 (by simpa using g2), C_0]) (2 * I + 1)
  obtain ⟨δ, hδ, h3⟩ := open_iterate s (I + 1)
  refine ⟨δ, X_dvd_iff.1 hδ, fun r => ⟨MvPolynomial.map (evR r) s, ?_, ?_⟩⟩
  · intro b Y z hz
    have e1 := congrArg (MvPolynomial.eval₂ (evR r) ![Y / z, b - r * z, 1 / z]) hs
    have e2 : ∀ n, mom b Y r z n = (openMom (X : ZetaPoly) n).eval₂ (evR r)
        ![Y / z, b - r * z, 1 / z] := fun n => by
      have := mom_eq_openMom (evR r) X b Y n z hz
      rwa [evR_X] at this
    rw [MvPolynomial.eval₂_sum, show 2 * I + 1 + 3 = 2 * (I + 2) by ring] at e1
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, evR_gcPoly, ← e2] at e1
    rw [e1, MvPolynomial.eval_map]
    simp only [← MvPolynomial.coe_eval₂Hom, map_add, map_sub, map_mul,
      MvPolynomial.eval₂Hom_X', Matrix.cons_val]
    field_simp
  · obtain ⟨K1, k1, b1⟩ := abs_evE_le r 1 (p := δ) (by simpa using hδ)
    obtain ⟨K3, k3, b3⟩ := abs_evE_le r (I + 1) h3
    refine ⟨K1 + K3, by positivity, fun e e0 e1 => ?_⟩
    have c1 := b1 e e0 e1
    have c3 := b3 e e0 e1
    simp only [map_add, evE_neg, map_mul, evE_X, evE_aeval, map_zero] at c3
    have c4 : 0 < e ^ (I + 1) := by positivity
    rw [pow_one] at c1
    exact ⟨c1.trans (by nlinarith), c3.trans (by nlinarith)⟩

end ClosedStringFourPointPositivity23
