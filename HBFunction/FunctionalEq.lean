/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.DiffEq

/-!
# The functional equation of `Φ`
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {φ : ℂ → ℂ} {τ : ℕ → ℝ}

/-- `Φ` is a solution of the functional equation `SolvesFunctionalEq`. -/
theorem solvesFunctionalEq_twistedProd (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    SolvesFunctionalEq (twistedProd τ) := by
  sorry

/-- An entire solution of `SolvesFunctionalEq` is a multiple of `Φ`. -/
theorem SolvesFunctionalEq.eq_mul (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (h : SolvesFunctionalEq F) :
    ∃ k : ℂ, ∀ z, F z = k * twistedProd τ z := by
  sorry

/-- Let `τ` be the positive zeros of `φ₁` and `Φ(z) = ∏ (1 + (-1)^n z/τ_n)`. Then `Φ` satisfies the
differential equation `SolvesDiffEq` and the functional equation `SolvesFunctionalEq`, and each
entire solution of one of the two equations is a multiple of `Φ`. -/
theorem mainTheorem (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    Differentiable ℂ (twistedProd τ) ∧ SolvesDiffEq τ (twistedProd τ) ∧
      SolvesFunctionalEq (twistedProd τ) ∧
      ∀ f : ℂ → ℂ, Differentiable ℂ f → SolvesDiffEq τ f ∨ SolvesFunctionalEq f →
        ∃ k : ℂ, ∀ z, f z = k * twistedProd τ z := by
  sorry

end HBFunction
