/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.TwistedProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# The logarithmic derivative of `Φ`, compared with the cotangent

For the nodes `n + 1/2` the logarithmic derivative is an explicit cotangent. For an admissible
sequence the difference is an absolutely convergent series, which tends to zero on the imaginary
axis.
-/

@[expose] public section

open Complex Filter Set SummationFilter Topology
open PointEval HB

namespace HBFunction

/-- The logarithmic derivative of the product `Φ` of the numbers `n + 1/2`. -/
theorem hasSum_inv_sub_node {z : ℂ} (hz : (z + 1 / 2) / 2 ∈ Complex.integerComplement) :
    HasSum (fun n ↦ 1 / (z - (-1) ^ n * node n))
      (Real.pi / 2 * cot (Real.pi * ((z + 1 / 2) / 2)) - 1 / (z + 1 / 2)) (conditional ℕ) := by
  sorry

/-- `Φ'(iy)/Φ(iy) → -iπ/2` for `y → +∞`, for each admissible sequence. -/
theorem IsAdmissible.tendsto_logDeriv_twistedProd {t : ℕ → ℝ} (ht : IsAdmissible t) :
    Tendsto (fun y : ℝ ↦ deriv (twistedProd t) (I * y) / twistedProd t (I * y)) atTop
      (𝓝 (-(I * Real.pi / 2))) := by
  sorry

end HBFunction
