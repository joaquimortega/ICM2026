/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Characterization
public import HBFunction.Commutation

/-!
# The differential equations of `Φ` and `φ₁`, and the Taylor coefficients
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {φ : ℂ → ℂ} {τ : ℕ → ℝ}

/-- `Φ` is a solution of the differential equation `SolvesDiffEq`. -/
theorem solvesDiffEq_twistedProd (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    SolvesDiffEq τ (twistedProd τ) := by
  sorry

/-- `Φ` is an eigenfunction of `𝓛_{a,b}` for `a = 1/(2 𝒞₁)`, `b = π/2`, with the eigenvalue
`-L_τ(1)/(2 𝒞₁)`. -/
theorem isEigenfunction_twistedProd (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    IsEigenfunction (1 / (2 * C₁)) (Real.pi / 2) (-altSum τ / (2 * C₁)) (twistedProd τ) := by
  sorry

/-- An entire solution of `SolvesDiffEq` is a multiple of `Φ`. -/
theorem SolvesDiffEq.eq_mul (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h : SolvesDiffEq τ f) : ∃ k : ℂ, ∀ z, f z = k * twistedProd τ z := by
  sorry

/-- The third order differential equation of `φ₁`. -/
theorem thirdOrder (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : z ≠ 0) :
    iteratedDeriv 3 φ z + 6 / z * iteratedDeriv 2 φ z +
      (Real.pi ^ 2 + (6 * C₁ + 2 * altSum τ) / (C₁ * z ^ 2) - 1 / (4 * C₁ ^ 2 * z ^ 4)) *
        deriv φ z +
      (2 * Real.pi ^ 2 / z + 2 * altSum τ / (C₁ * z ^ 3)) * φ z = 0 := by
  sorry

/-- The first Taylor coefficients of `Φ`. -/
theorem taylor_twistedProd (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    twistedProd τ 0 = 1 ∧ deriv (twistedProd τ) 0 = altSum τ ∧
      iteratedDeriv 2 (twistedProd τ) 0 / 2 = altSum τ ^ 2 / 2 + 2 * altSum τ * C₁ ∧
      iteratedDeriv 3 (twistedProd τ) 0 / 6 = altSum τ ^ 3 / 6 + 8 / 3 * altSum τ ^ 2 * C₁ +
        8 * altSum τ * C₁ ^ 2 + Real.pi ^ 2 * C₁ / 6 := by
  sorry

/-- The first Taylor coefficients of `φ₁`; the odd ones are zero. -/
theorem taylor_extremal (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    φ 0 = 1 ∧ (∀ n, Odd n → iteratedDeriv n φ 0 = 0) ∧
      iteratedDeriv 2 φ 0 / 2 = 4 * C₁ * altSum τ ∧
      iteratedDeriv 4 φ 0 / 24 =
        96 * altSum τ * C₁ ^ 3 + (24 * altSum τ ^ 2 + 2 * Real.pi ^ 2) * C₁ ^ 2 := by
  sorry

/-- The Taylor coefficients of `Φ` and `φ₁` are polynomials in `π`, `𝒞₁` and `L_τ(1)` with rational
coefficients, which do not depend on anything else. -/
theorem exists_polynomial_taylor : ∃ P Q : ℕ → MvPolynomial (Fin 3) ℚ,
    ∀ (φ : ℂ → ℂ) (τ : ℕ → ℝ), IsExtremal 1 φ → IsZeroSeq φ τ → ∀ n,
      iteratedDeriv n (twistedProd τ) 0 / n.factorial =
        MvPolynomial.aeval ![(Real.pi : ℂ), (C₁ : ℂ), (altSum τ : ℂ)] (P n) ∧
      iteratedDeriv n φ 0 / n.factorial =
        MvPolynomial.aeval ![(Real.pi : ℂ), (C₁ : ℂ), (altSum τ : ℂ)] (Q n) := by
  sorry

end HBFunction
