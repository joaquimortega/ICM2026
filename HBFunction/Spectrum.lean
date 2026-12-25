/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Commutation

/-!
# The spectrum of `𝓛_{a,b}`
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology
open PointEval HB

namespace HBFunction

variable {a b ev : ℂ}

/-- The operator `𝓛_{a,1}` on the Fourier side is `L_a g = ((ξ² - 1) g')' - i a ξ g`. -/
theorem diffOp_integral_exp {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (a z : ℂ) :
    diffOp a 1 (fun w ↦ ∫ ξ in (-1 : ℝ)..1, g ξ * exp (I * ξ * w)) z =
      ∫ ξ in (-1 : ℝ)..1, (deriv (fun η : ℝ ↦ ((η : ℂ) ^ 2 - 1) * deriv g η) ξ - I * a * ξ * g ξ) *
        exp (I * ξ * z) := by
  sorry

/-- The eigenvalues of `𝓛_{a,1}` are the eigenvalues of the tridiagonal matrix in `ℓ²`. -/
theorem mem_spectrumOp_iff (ha : a ≠ 0) : ev ∈ spectrumOp a 1 ↔
    ∃ x : lp (fun _ : ℕ ↦ ℂ) 2, x ≠ 0 ∧ ∀ m, triMul a x m = ev * x m := by
  sorry

/-- The set of eigenvalues of `𝓛_{a,b}` is infinite, closed, and finite in each
disc. -/
theorem spectrumOp_infinite_discrete (ha : a ≠ 0) (hb : b ≠ 0) :
    (spectrumOp a b).Infinite ∧ IsClosed (spectrumOp a b) ∧
      ∀ R : ℝ, (spectrumOp a b ∩ Metric.closedBall 0 R).Finite := by
  sorry

/-- The large eigenvalues can be labelled `λ_n`, `n ≥ N`, with
`λ_n = n (n + 1) + O(1/n)`. -/
theorem spectrumOp_asymptotic (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (N : ℕ) (K R : ℝ) (e : ℕ → ℂ), 0 < N ∧
      (∀ n, N ≤ n → e n ∈ spectrumOp a b ∧ ‖e n - n * (n + 1)‖ ≤ K / n) ∧ InjOn e (Ici N) ∧
      ∀ ev ∈ spectrumOp a b, R ≤ ‖ev‖ → ∃ n, N ≤ n ∧ ev = e n := by
  sorry

end HBFunction
