/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Commutation
public import HBFunction.Legendre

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

/-- An eigenvector of the tridiagonal matrix decreases faster than each geometric sequence. -/
theorem summable_of_triMul_eq {x : ℕ → ℂ} (hx : Memℓp x 2) (h : ∀ m, triMul a x m = ev * x m)
    (r : ℝ) : Summable fun m ↦ ‖x m‖ * r ^ m := by
  sorry

/-- An eigenvector `x` of the tridiagonal matrix gives an eigenfunction of `𝓛_{a,1}`: the function
with the density `∑ i^m x_m P_m` on `(-1, 1)`. -/
theorem isEigenfunction_of_triMul_eq (ha : a ≠ 0) {x : ℕ → ℂ} (hx : Memℓp x 2) (h0 : x ≠ 0)
    (h : ∀ m, triMul a x m = ev * x m) :
    ContDiffOn ℝ 2 (fun ξ : ℝ ↦ ∑' m, I ^ m * x m * legendreP m ξ) (Icc (-1) 1) ∧
      IsEigenfunction a 1 ev fun z ↦
        ∫ ξ in (-1 : ℝ)..1, (∑' m, I ^ m * x m * legendreP m ξ) * exp (I * ξ * z) := by
  sorry

/-- **The Legendre series of the Fourier transform of an eigenfunction** of `𝓛_{a,1}`: the
coefficients are an eigenvector of the tridiagonal matrix. -/
theorem IsEigenfunction.exists_legendre (ha : a ≠ 0) {f : ℂ → ℂ} (hf : IsEigenfunction a 1 ev f) :
    ∃ x : ℕ → ℂ, Memℓp x 2 ∧ x ≠ 0 ∧ (∀ m, triMul a x m = ev * x m) ∧
      ∀ z, f z = ∫ ξ in (-1 : ℝ)..1, (∑' m, I ^ m * x m * legendreP m ξ) * exp (I * ξ * z) := by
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
