/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.SmallP
public import HormanderBernhardsson.Defs

/-!
# The constant of Theorem 3.2: `1.139 ≤ c₀`

The lower bound of Theorem 7.6 of the paper on point evaluation, for `γ = 93/100`, with rational
arithmetic.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open PointEval HB

namespace FourierExtremal

/-- The value of the bound of Theorem 7.6 for `γ = 93/100`. -/
theorem smallP_lower_sharp :
    (93 / 100 : ℝ) * ((∫ x in Ioo (0 : ℝ) 1,
        ((1 - x) ^ ((93 / 100 : ℝ) * (1 - x)) * (1 + x) ^ ((93 / 100 : ℝ) * (1 + x)))⁻¹) +
      ∫ x in Ioi (1 : ℝ),
        ((x - 1) ^ ((93 / 100 : ℝ) * (1 - x)) * (1 + x) ^ ((93 / 100 : ℝ) * (1 + x)))⁻¹) ≤
      (1.139 : ℝ)⁻¹ := by
  sorry

/-- The numerical bounds of Theorem 3.2. -/
theorem smallPConst_mem_Icc_sharp : smallPConst ∈ Icc (1.139 : ℝ) 1.149 := by
  sorry

end FourierExtremal
