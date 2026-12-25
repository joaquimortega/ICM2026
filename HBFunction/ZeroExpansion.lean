/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.ZeroPhase

/-!
# The power series of the zeros of `φ₁`

The inverse of the phase function `H` has a Herglotz representation
`E(s) = s - (1/π) ∫_{-1/2}^{1/2} m(x)/(s - x) dx` with `m > 0`, and `τ_n = E(n + 1/2)`. The
coefficients of `ρ` are the moments of `m`.
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

/-- `m` is a *boundary density*: continuous, even, positive on `(-1/2, 1/2)` and zero outside. -/
structure IsBoundaryDensity (m : ℝ → ℝ) : Prop where
  continuous : Continuous m
  even : ∀ x, m (-x) = m x
  pos : ∀ x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), 0 < m x
  eq_zero : ∀ x, 1 / 2 ≤ |x| → m x = 0

/-- The function `E(s) = s - (1/π) ∫ m(x)/(s - x) dx`. -/
noncomputable def herglotz (m : ℝ → ℝ) (s : ℂ) : ℂ :=
  s - 1 / Real.pi * ∫ x in (-(1 / 2) : ℝ)..(1 / 2), (m x : ℂ) / (s - x)

/-- A maximum principle: if `q` is holomorphic on the open set `Ω` and `Im q` tends to `0` at each
point of the boundary and at infinity, then `Im q = 0`. -/
theorem im_eq_zero_of_tendsto_frontier {Ω : Set ℂ} (hΩ : IsOpen Ω) {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q Ω)
    (hb : ∀ w ∈ frontier Ω, Tendsto (fun z ↦ (q z).im) (𝓝[Ω] w) (𝓝 0))
    (hi : Tendsto (fun z ↦ (q z).im) (Bornology.cobounded ℂ ⊓ 𝓟 Ω) (𝓝 0)) {z : ℂ} (hz : z ∈ Ω) :
    (q z).im = 0 := by
  sorry

/-- The boundary values of the Poisson integral of a boundary density. -/
theorem IsBoundaryDensity.tendsto_im {m : ℝ → ℝ} (hm : IsBoundaryDensity m) (x : ℝ) :
    Tendsto (fun s : ℂ ↦ (1 / Real.pi * ∫ y in (-(1 / 2) : ℝ)..(1 / 2), (m y : ℂ) / (s - y)).im)
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (-m x)) := by
  sorry

section

variable {φ : ℂ → ℂ} {τ : ℕ → ℝ}

/-- The density given by the curve `Re H = 1`, and the inversion formula on the positive half
line. -/
theorem exists_boundaryDensity (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    ∃ m : ℝ → ℝ, IsBoundaryDensity m ∧ ∀ w : ℝ, 0 < w → herglotz m (phase τ w) = w := by
  sorry

/-- `n + 1/2 - τ_n = ρ(1/(n + 1/2))`, where `ρ(z) = ∑ a_m z^m` is an odd power
series with `a_m ≥ 0` that converges exactly for `|z| ≤ 2`. -/
theorem zeroExpansion (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    ∃ a : ℕ → ℝ, (∀ m, 0 ≤ a m) ∧ (∀ m, Even m → a m = 0) ∧
      (∀ z : ℂ, (Summable fun m ↦ (a m : ℂ) * z ^ m) ↔ ‖z‖ ≤ 2) ∧
      ∀ n : ℕ, HasSum (fun m ↦ a m * (1 / node n) ^ m) (node n - τ n) := by
  sorry

/-- The differences `n + 1/2 - τ_n` are positive and decrease, and they are `O(1/n)`. -/
theorem node_sub_zero (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    (∀ n, 0 < node n - τ n) ∧ StrictAnti (fun n ↦ node n - τ n) ∧
      ∃ K : ℝ, (∀ n, node n - τ n ≤ K / node n) ∧
        ∀ n, (node n - τ n) - (node (n + 1) - τ (n + 1)) ≤ K / node n ^ 2 := by
  sorry

end

end HBFunction
