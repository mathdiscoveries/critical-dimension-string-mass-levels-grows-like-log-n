/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClosedStringFourPointPositivity23.Expansion
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Functions used in the proof

Objects of the proof that do not occur in the statements: the contour integrals of the high spins,
and for the low spins the variable `a = N (1 - x) / 2`, the level function, its limit, and the moments
of the function `z ↦ z^{-b} e^{-Y/z}`.
-/

@[expose] public section

noncomputable section

namespace ClosedStringFourPointPositivity23

open Polynomial Filter Topology Asymptotics MeasureTheory

/-- The real part of the integral over `w = u + iθ`, `-π ≤ θ ≤ π`, with respect to `θ`, of
`Q_{N,r}(cosh w)^k (sinh w)^j e^{-(l+j) w}`. -/
def contour (k r N j l : ℕ) (u : ℝ) : ℝ :=
  (∫ θ in (-Real.pi)..Real.pi,
    (aeval (Complex.cosh (u + θ * Complex.I)) (Q N r)) ^ k *
      Complex.sinh (u + θ * Complex.I) ^ j *
      Complex.exp (-((l + j : ℕ) : ℂ) * (u + θ * Complex.I))).re

/-- `Y = (l + λ)² / N`. -/
def bigY (N : ℕ) (lam : ℝ) (l : ℕ) : ℝ := ((l : ℝ) + lam) ^ 2 / N

/-- For `λ > 0` and `N ≥ 1` this is the normalised Gegenbauer polynomial
`C_l^{(λ)}(1 - 2a/N) / C_l^{(λ)}(1)`, as a polynomial in `a`. -/
def cbar (N : ℕ) (lam : ℝ) (l : ℕ) (a : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (l + 1), (∏ m ∈ Finset.range i, -(bigY N lam l - (lam + m) ^ 2 / N)) * a ^ i /
    ((∏ m ∈ Finset.range i, (lam + 1 / 2 + m)) * (i.factorial : ℝ))

/-- For `λ ≥ 1`, `b = λ + 1/2` and `Re z > 0`, the value at `u = 1/z` is the finite sum that
remains when `Γ(b) z^{-b}` is taken out of the Laplace transform of `a^{b-1} cbar(a)`. -/
def Sser (N : ℕ) (lam : ℝ) (l : ℕ) (u : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (l + 1),
    ((∏ m ∈ Finset.range i, -(bigY N lam l - (lam + m) ^ 2 / N) : ℝ) : ℂ) * u ^ i /
      (i.factorial : ℂ)

/-- `∏_{i=r}^{N-r} (1 - a/i)`. For `r ≥ 1` and `N ≥ 1` this is a positive multiple of
`Q_{N,r}(1 - 2a/N)`. -/
def levelProd (r N : ℕ) (a : ℝ) : ℝ := ∏ i ∈ Finset.Icc r (N - r), (1 - a / (i : ℝ))

/-- The level function in the variable `y = a - r`, with the exponential decay removed. -/
def Flevel (k r N : ℕ) (y : ℂ) : ℂ :=
  (-y * Complex.exp (Lam N * y) * ∏ i ∈ Finset.Icc 1 (N - 2 * r), (1 - y / (i : ℂ))) ^ k

/-- `E(y) = e^{γ y} / Γ(1 - y)`. -/
def Efun (y : ℂ) : ℂ := Complex.exp (Real.eulerMascheroniConstant * y) * (Complex.Gamma (1 - y))⁻¹

/-- The limit `(-y E(y))^k` of the level functions. -/
def Gfun (k : ℕ) (y : ℂ) : ℂ := (-y * Efun y) ^ k

/-- The `n`-th Taylor coefficient of `Gfun k` at a real point `y`. -/
def gc (k n : ℕ) (y : ℝ) : ℝ := (iteratedDeriv n (Gfun k) (y : ℂ) / (n.factorial : ℂ)).re

/-- The moment `(-d/dz - α)^n φ / φ` of `φ(z) = z^{-b} e^{-Y/z}` as a polynomial in `1/z`. -/
def momPoly (b Y α : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => X ^ 2 * derivative (momPoly b Y α n) + (C b * X - C Y * X ^ 2 - C α) * momPoly b Y α n

/-- The value of `momPoly` at `1/z`. -/
def mom (b Y α z : ℝ) (n : ℕ) : ℝ := (momPoly b Y α n).eval (1 / z)

/-- The ring `ℚ[ζ(2), ζ(3), …]`. -/
def zetaRing : Subalgebra ℚ ℝ := Algebra.adjoin ℚ {z : ℝ | ∃ s : ℕ, 2 ≤ s ∧ z = zetaVal s}

end ClosedStringFourPointPositivity23
