/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Kappa
public import HBFunction.ConstantFormula
public import HBFunction.FourierTransform

/-!
# Sections 5 and 6 of the survey, in its numbering

The proofs are in the library `HBFunction`. Here `φ` is the extremal function `φ₁` and `τ` is the
sequence of its positive zeros.
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB HBFunction

namespace FourierExtremal

variable {φ : ℂ → ℂ} {τ t : ℕ → ℝ}

/-- **Theorem 5.1.** Let `Φ(z) = ∏ (1 + (-1)^n z/τ_n)`. Then `Φ` satisfies the differential equation
(5.1) and the functional equation (5.2), and each entire solution of (5.1) or of (5.2) is a multiple
of `Φ`. -/
theorem theorem5_1 (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    Differentiable ℂ (twistedProd τ) ∧ SolvesDiffEq τ (twistedProd τ) ∧
      SolvesFunctionalEq (twistedProd τ) ∧
      ∀ f : ℂ → ℂ, Differentiable ℂ f → SolvesDiffEq τ f ∨ SolvesFunctionalEq f →
        ∃ k : ℂ, ∀ z, f z = k * twistedProd τ z :=
  mainTheorem hφ hτ

/-- **Lemma 5.2.** Let `t` be an admissible sequence. Then `t = τ` if and only if
`∑ (-1)^n sin(t_n ξ) = -ξ/(4 𝒞₁)` for `-π < ξ < π` in the sense of distributions. -/
theorem lemma5_2 (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (ht : IsAdmissible t) :
    t = τ ↔ ∀ g : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ Ioo (-Real.pi) Real.pi →
        HasSum (fun n ↦ (-1) ^ (n + 1) * ∫ ξ : ℝ, (Real.sin (t n * ξ) : ℂ) * g ξ)
          (∫ ξ : ℝ, ((-(ξ / (4 * C₁)) : ℝ) : ℂ) * g ξ) :=
  eq_iff_sineFormula hφ hτ ht

/-- **Corollary 5.3.** Let `t` be an admissible sequence. Then `t = τ` if and only if
`A_t'(z) A_t(-z) + A_t'(-z) A_t(z) = -1/(2 𝒞₁ z²)`. -/
theorem corollary5_3 (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (ht : IsAdmissible t) :
    t = τ ↔ ∀ z : ℂ, z ≠ 0 →
      deriv (expProd t) z * expProd t (-z) + deriv (expProd t) (-z) * expProd t z =
        -1 / (2 * C₁ * z ^ 2) :=
  eq_iff_quadratic hφ hτ ht

/-- **Theorem 5.4.** `n + 1/2 - τ_n = ρ(1/(n + 1/2))`, where `ρ(z) = ∑ a_m z^m` is an odd power
series with `a_m ≥ 0` that converges exactly for `|z| ≤ 2`. -/
theorem theorem5_4 (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    ∃ a : ℕ → ℝ, (∀ m, 0 ≤ a m) ∧ (∀ m, Even m → a m = 0) ∧
      (∀ z : ℂ, (Summable fun m ↦ (a m : ℂ) * z ^ m) ↔ ‖z‖ ≤ 2) ∧
      ∀ n : ℕ, HasSum (fun m ↦ a m * (1 / node n) ^ m) (node n - τ n) :=
  zeroExpansion hφ hτ

/-- **Corollary 5.5.** The third order differential equation of `φ₁`. -/
theorem corollary5_5 (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : z ≠ 0) :
    iteratedDeriv 3 φ z + 6 / z * iteratedDeriv 2 φ z +
      (Real.pi ^ 2 + (6 * C₁ + 2 * altSum τ) / (C₁ * z ^ 2) - 1 / (4 * C₁ ^ 2 * z ^ 4)) *
        deriv φ z +
      (2 * Real.pi ^ 2 / z + 2 * altSum τ / (C₁ * z ^ 3)) * φ z = 0 :=
  thirdOrder hφ hτ hz

/-- **Section 6.1.** `φ̂₁(π ξ) = h(ξ)` for `-1 ≤ ξ ≤ 1`, where `h` is an entire function of order
`1/2`. -/
theorem section6 (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    (∀ ξ ∈ Icc (-1 : ℝ) 1,
      ∫ x : ℝ, φ x * exp (-(I * (Real.pi * ξ) * x)) = fourierSeries (twistedProd τ) ξ) ∧
    Differentiable ℂ (fourierSeries (twistedProd τ)) ∧
    (∀ r : ℝ, 1 / 2 < r → ∃ K : ℝ, ∀ z : ℂ,
      ‖fourierSeries (twistedProd τ) z‖ ≤ K * Real.exp (‖z‖ ^ r)) ∧
    ∀ r : ℝ, r < 1 / 2 → ¬ ∃ K : ℝ, ∀ z : ℂ,
      ‖fourierSeries (twistedProd τ) z‖ ≤ K * Real.exp (‖z‖ ^ r) :=
  ⟨fun _ hξ ↦ fourier_extremal hφ hτ hξ, differentiable_fourierSeries hφ hτ,
    order_fourierSeries hφ hτ⟩

end FourierExtremal
