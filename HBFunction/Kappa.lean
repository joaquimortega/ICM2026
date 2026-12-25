/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.FunctionalEq
public import HBFunction.Spectrum

/-!
# The condition that determines `𝒞₁` and `L_τ(1)`
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {φ : ℂ → ℂ} {τ : ℕ → ℝ}

/-- Let `a, b > 0` and let `f` be an eigenfunction of `𝓛_{a,b}` whose zeros are
real and simple. If the constants of its functional equation satisfy
`κ₊ e^{iπ/4} + κ₋ e^{-iπ/4} = 0`, then `ab = π/(4 𝒞₁)`, the eigenvalue is `-L_τ(1)/(2 𝒞₁)`, and `f`
is a multiple of `Φ(2bz/π)`. The papers say that the condition is equivalent to `ab = π/(4 𝒞₁)`;
the converse is not true: see the notebook. -/
theorem kappa_condition (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {ev : ℂ} {f : ℂ → ℂ} (hf : IsEigenfunction a b ev f)
    (hz : ∀ z, f z = 0 → z.im = 0 ∧ deriv f z ≠ 0) {κp κm : ℂ}
    (hκ : ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * f z = κp * exp (-(I * b * z)) * f (I * a / (2 * b * z)) +
        κm * exp (I * b * z) * f (-(I * a / (2 * b * z))))
    (h : κp * exp (I * Real.pi / 4) + κm * exp (-(I * Real.pi / 4)) = 0) :
    a * b = Real.pi / (4 * C₁) ∧ ev = -altSum τ / (2 * C₁) ∧
      ∀ z, f z = f 0 * twistedProd τ (2 * b / Real.pi * z) := by
  sorry

/-- The function `Φ` satisfies the condition, for `a = 1/(2 𝒞₁)` and `b = π/2`. -/
theorem kappa_condition_twistedProd (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {κp κm : ℂ}
    (hκ : ∀ z : ℂ, z ≠ 0 → z * exp (1 / (2 * C₁) / (2 * z)) * twistedProd τ z =
      κp * exp (-(I * (Real.pi / 2) * z)) *
          twistedProd τ (I * (1 / (2 * C₁)) / (2 * (Real.pi / 2) * z)) +
        κm * exp (I * (Real.pi / 2) * z) *
          twistedProd τ (-(I * (1 / (2 * C₁)) / (2 * (Real.pi / 2) * z)))) :
    κp * exp (I * Real.pi / 4) + κm * exp (-(I * Real.pi / 4)) = 0 := by
  sorry

/-- The condition in terms of the density: if `f(z) = ∫_{-1}^{1} g(ξ) e^{iξz} dξ` with `g` of class
`C²`, then the condition is `g(1) = i g(-1)`. The Fourier transform of `f` is `2π g`. -/
theorem kappa_condition_iff_density {a : ℂ} (ha : a ≠ 0) {ev : ℂ} {f : ℂ → ℂ} {g : ℝ → ℂ}
    (hf : IsEigenfunction a 1 ev f) (hg : ContDiffOn ℝ 2 g (Icc (-1) 1))
    (hfg : ∀ z, f z = ∫ ξ in (-1 : ℝ)..1, g ξ * exp (I * ξ * z)) {κp κm : ℂ}
    (hκ : ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * f z = κp * exp (-(I * z)) * f (I * a / (2 * z)) +
        κm * exp (I * z) * f (-(I * a / (2 * z)))) :
    κp * exp (I * Real.pi / 4) + κm * exp (-(I * Real.pi / 4)) = 0 ↔ g 1 = I * g (-1) := by
  sorry

/-- The condition in terms of the Legendre coefficients `x_n` of the Fourier transform of `f`:
`∑ (-1)^⌊(n-1)/2⌋ x_n = 0`. The exponent is written here as `(n + 1)/2 + 1`, with the same
parity. -/
theorem kappa_condition_iff_series {a : ℂ} (ha : a ≠ 0) {ev : ℂ} {f : ℂ → ℂ} {x : ℕ → ℂ}
    (hf : IsEigenfunction a 1 ev f) (hx : Memℓp x 2) (hT : ∀ m, triMul a x m = ev * x m)
    (hfx : ∀ z, f z =
      ∫ ξ in (-1 : ℝ)..1, (∑' m, I ^ m * x m * legendreP m ξ) * exp (I * ξ * z)) {κp κm : ℂ}
    (hκ : ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * f z = κp * exp (-(I * z)) * f (I * a / (2 * z)) +
        κm * exp (I * z) * f (-(I * a / (2 * z)))) :
    κp * exp (I * Real.pi / 4) + κm * exp (-(I * Real.pi / 4)) = 0 ↔
      ∑' n : ℕ, (-1) ^ ((n + 1) / 2 + 1) * x n = 0 := by
  sorry

end HBFunction
