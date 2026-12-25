/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.ZeroExpansion

/-!
# The formula `1/𝒞₁ = 2 + 4 ∑ (-1)^n (n + 1/2 - τ_n)`
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {φ : ℂ → ℂ} {τ : ℕ → ℝ}

/-- `1/𝒞₁ = 2 + 4 ∑ (-1)^n (n + 1/2 - τ_n)`; the series converges in the order of `ℕ`. -/
theorem one_div_C₁_eq (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    Summable (fun n ↦ (-1) ^ (n + 1) * (node n - τ n)) (conditional ℕ) ∧
      1 / C₁ = 2 + 4 * ∑'[conditional ℕ] n, (-1) ^ (n + 1) * (node n - τ n) := by
  sorry

end HBFunction
