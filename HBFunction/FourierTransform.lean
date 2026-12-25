/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.FunctionalEq

/-!
# The Fourier transform of `φ₁`
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {φ : ℂ → ℂ} {τ : ℕ → ℝ}

/-- The square of the functional equation:
`-4π 𝒞₁ z² φ₁(z) = e^{iπz} Φ²(1/(2πi 𝒞₁ z)) + e^{-iπz} Φ²(-1/(2πi 𝒞₁ z))`. -/
theorem square_functionalEq (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : z ≠ 0) :
    -(4 * Real.pi * C₁ * z ^ 2) * φ z =
      exp (I * Real.pi * z) * twistedProd τ (1 / (2 * Real.pi * I * C₁ * z)) ^ 2 +
        exp (-(I * Real.pi * z)) * twistedProd τ (-(1 / (2 * Real.pi * I * C₁ * z))) ^ 2 := by
  sorry

/-- The integral of `e^{-i l z} z^{-(n+2)}` on a horizontal line of the upper half-plane. -/
theorem integral_exp_div_pow {l Y : ℝ} (hY : 0 < Y) (n : ℕ) :
    ∫ x : ℝ, exp (-(I * l * (x + Y * I))) / ((x : ℂ) + Y * I) ^ (n + 2) =
      if 0 < l then -(2 * Real.pi * I) * (-(I * l)) ^ (n + 1) / (n + 1).factorial else 0 := by
  sorry

/-- The power series of `h` converges on `ℂ`. -/
theorem summable_fourierSeries (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (z : ℂ) :
    Summable fun n : ℕ ↦ iteratedDeriv n (fun w ↦ twistedProd τ w ^ 2) 0 /
      (n.factorial * (n + 1).factorial) * ((1 - z) / (2 * C₁)) ^ (n + 1) := by
  sorry

/-- The function `h` is entire. -/
theorem differentiable_fourierSeries (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    Differentiable ℂ (fourierSeries (twistedProd τ)) := by
  sorry

/-- `φ̂₁(π ξ) = h(ξ)` for `-1 ≤ ξ ≤ 1`, where `f̂(ξ) = ∫ f(x) e^{-iξx} dx`. -/
theorem fourier_extremal (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {ξ : ℝ}
    (hξ : ξ ∈ Icc (-1 : ℝ) 1) :
    ∫ x : ℝ, φ x * exp (-(I * (Real.pi * ξ) * x)) = fourierSeries (twistedProd τ) ξ := by
  sorry

/-- The order of the entire function `h` is `1/2`. -/
theorem order_fourierSeries (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    (∀ r : ℝ, 1 / 2 < r → ∃ K : ℝ, ∀ z : ℂ,
      ‖fourierSeries (twistedProd τ) z‖ ≤ K * Real.exp (‖z‖ ^ r)) ∧
    ∀ r : ℝ, r < 1 / 2 → ¬ ∃ K : ℝ, ∀ z : ℂ,
      ‖fourierSeries (twistedProd τ) z‖ ≤ K * Real.exp (‖z‖ ^ r) := by
  sorry

end HBFunction
