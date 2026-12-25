/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.FunctionalEq
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-!
# The phase function `H` of the functional equation

`H(z) = z + (2/π) ∑ (-1)^{n+1} arctan(1/(2π 𝒞₁ z τ_n))`. By the functional equation,
`H(τ_n) = n + 1/2`, and `e^{iπ H(w)}` is a Cayley transform of `e^{iπ H(z)}` for `w = i/(2π 𝒞₁ z)`.
In the half-plane `Re z ≥ 1/2` the function `H` is a small perturbation of the identity.
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

/-- The constant `2π 𝒞₁` of the inversion `z ↦ 1/(2π 𝒞₁ z)`. -/
noncomputable def invConst : ℝ := 2 * Real.pi * C₁

/-- The series `∑ (-1)^{n+1} arctan(1/(2π 𝒞₁ z τ_n))` (index `n ≥ 1`). -/
noncomputable def phaseSum (τ : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑'[conditional ℕ] n, (-1) ^ n * arctan (1 / (invConst * z * τ n))

/-- The phase function `H(z) = z + (2/π) ∑ (-1)^{n+1} arctan(1/(2π 𝒞₁ z τ_n))`. -/
noncomputable def phase (τ : ℕ → ℝ) (z : ℂ) : ℂ := z + 2 / Real.pi * phaseSum τ z

/-- The plane without the segment of the imaginary axis between `±i/(2π 𝒞₁ τ_1)`. -/
def phaseDomain (τ : ℕ → ℝ) : Set ℂ := {z | z.re ≠ 0 ∨ 1 / (invConst * τ 0) < |z.im|}

theorem half_le_C₁ : 1 / 2 ≤ C₁ := by
  sorry

theorem isOpen_phaseDomain (τ : ℕ → ℝ) : IsOpen (phaseDomain τ) := by
  sorry

section

variable {φ : ℂ → ℂ} {τ : ℕ → ℝ}

theorem hasSum_phaseSum (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z : ℂ}
    (hz : z ∈ phaseDomain τ) :
    HasSum (fun n ↦ (-1) ^ n * arctan (1 / (invConst * z * τ n))) (phaseSum τ z)
      (conditional ℕ) := by
  sorry

theorem differentiableOn_phase (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    DifferentiableOn ℂ (phase τ) (phaseDomain τ) := by
  sorry

/-- `H` is odd. On the segment removed from `phaseDomain` this fails, because `arctan` is not odd
on its cut. -/
theorem phase_neg (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : z ∈ phaseDomain τ) :
    phase τ (-z) = -phase τ z := by
  sorry

theorem phase_conj (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : z ∈ phaseDomain τ) :
    phase τ (starRingEnd ℂ z) = starRingEnd ℂ (phase τ z) := by
  sorry

/-- `e^{iπ H(z)} = e^{iπ z} Φ(-i/(kz)) / Φ(i/(kz))`, `k = 2π 𝒞₁`. -/
theorem exp_phase (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : z ∈ phaseDomain τ) :
    twistedProd τ (I / (invConst * z)) ≠ 0 ∧ twistedProd τ (-(I / (invConst * z))) ≠ 0 ∧
      exp (I * Real.pi * phase τ z) = exp (I * Real.pi * z) *
        twistedProd τ (-(I / (invConst * z))) / twistedProd τ (I / (invConst * z)) := by
  sorry

/-- The functional equation in terms of `u = e^{iπ H(w)}`. -/
theorem twistedProd_mul_exp_eq (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {w : ℂ}
    (hw : w ∈ phaseDomain τ) :
    2 * √(Real.pi * C₁) * w * exp (1 / (4 * C₁ * w)) * twistedProd τ w =
      exp (I * Real.pi / 4 - I * Real.pi / 2 * w) * twistedProd τ (I / (invConst * w)) *
        (1 - I * exp (I * Real.pi * phase τ w)) ∧
    -(2 * √(Real.pi * C₁) * w * exp (-(1 / (4 * C₁ * w)))) * twistedProd τ (-w) =
      exp (-(I * Real.pi / 4) - I * Real.pi / 2 * w) * twistedProd τ (I / (invConst * w)) *
        (1 + I * exp (I * Real.pi * phase τ w)) := by
  sorry

/-- **The Cayley transform.** If `z` and `w = i/(kz)` are in `phaseDomain τ`, then
`e^{iπ H(z)} (1 - i u) = i (1 + i u)` with `u = e^{iπ H(w)}`. -/
theorem exp_phase_mul (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z : ℂ}
    (hz : z ∈ phaseDomain τ) (hw : I / (invConst * z) ∈ phaseDomain τ) :
    exp (I * Real.pi * phase τ z) * (1 - I * exp (I * Real.pi * phase τ (I / (invConst * z)))) =
      I * (1 + I * exp (I * Real.pi * phase τ (I / (invConst * z)))) := by
  sorry

/-- For `Re z > 0` the real part of the perturbation is positive and less than the one of its first
term, which decreases in `|Im z|`. -/
theorem phaseSum_re_mem (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : 0 < z.re) :
    (phaseSum τ z).re ∈ Ioo 0 (Real.arctan (1 / (invConst * τ 0 * z.re))) := by
  sorry

theorem phase_re_pos (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : 0 < z.re) :
    z.re < (phase τ z).re := by
  sorry

/-- `Re H(z) < 1` for `0 < Re z ≤ 1/2`. -/
theorem phase_re_lt_one (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : 0 < z.re)
    (hz' : z.re ≤ 1 / 2) : (phase τ z).re < 1 := by
  sorry

/-- `Re (H(z) - z) < 1/2` for `Re z ≥ 1/2`. -/
theorem phase_re_lt_add (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    (phase τ z).re < z.re + 1 / 2 := by
  sorry

/-- `H(τ_n) = n + 1/2`. -/
theorem phase_zero (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (n : ℕ) :
    phase τ (τ n) = node n := by
  sorry

/-- For `w > 0`, `H(w)` is a real number larger than `1/2`. -/
theorem phase_ofReal (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {w : ℝ} (hw : 0 < w) :
    ∃ s : ℝ, phase τ w = s ∧ 1 / 2 < s := by
  sorry

/-- `H(w) → 1/2` when `w → 0`, `w > 0`. -/
theorem tendsto_phase_zero (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    Tendsto (fun w : ℝ ↦ (phase τ w).re) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  sorry

/-- `H(z) - z → 0` when `|z| → ∞`. -/
theorem tendsto_phase_sub (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    Tendsto (fun z ↦ phase τ z - z) (Bornology.cobounded ℂ) (𝓝 0) := by
  sorry

/-- `H - id` is a contraction on the half-plane `Re z ≥ 1/2`. -/
theorem norm_phase_sub_le (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z w : ℂ}
    (hz : 1 / 2 ≤ z.re) (hw : 1 / 2 ≤ w.re) :
    ‖(phase τ z - z) - (phase τ w - w)‖ ≤ 9 / 10 * ‖z - w‖ := by
  sorry

/-- The curve `Re H = 1`: for each real `y` there is a point `ν(y)` with `H(ν(y)) = 1 + iy`, it is
the only one in the right half-plane, and it depends continuously on `y`. -/
theorem exists_curve (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    ∃ ν : ℝ → ℂ, Continuous ν ∧ (∀ y, 1 / 2 < (ν y).re ∧ (ν y).re < 1 ∧
      phase τ (ν y) = 1 + y * I) ∧ (∀ z : ℂ, 0 < z.re → ∀ y : ℝ, phase τ z = 1 + y * I → z = ν y) ∧
      (∀ y, ν (-y) = starRingEnd ℂ (ν y)) := by
  sorry

end

end HBFunction
