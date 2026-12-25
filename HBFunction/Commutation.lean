/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Defs

/-!
# The operators `𝓛_{a,b}`: commutation and the functional equation of the eigenfunctions
-/

@[expose] public section

open Complex Filter Set Topology
open PointEval HB

namespace HBFunction

variable {a b ev : ℂ} {f g : ℂ → ℂ}

/-- `U₊` commutes with `𝓛_{a,b}` on the functions holomorphic in `ℂ ∖ {0}`. -/
theorem diffOp_opUPlus (ha : a ≠ 0) (hb : b ≠ 0) (hf : DifferentiableOn ℂ f {0}ᶜ) {z : ℂ}
    (hz : z ≠ 0) : diffOp a b (opUPlus a b f) z = opUPlus a b (diffOp a b f) z := by
  sorry

/-- `U₋` commutes with `𝓛_{a,b}` on the functions holomorphic in `ℂ ∖ {0}`. -/
theorem diffOp_opUMinus (ha : a ≠ 0) (hb : b ≠ 0) (hf : DifferentiableOn ℂ f {0}ᶜ) {z : ℂ}
    (hz : z ≠ 0) : diffOp a b (opUMinus a b f) z = opUMinus a b (diffOp a b f) z := by
  sorry

/-- The recursion for the Taylor coefficients `α_n = f^{(n)}(0)/n!` of an eigenfunction. -/
theorem IsEigenfunction.taylor_recursion (hf : IsEigenfunction a b ev f) :
    a * deriv f 0 = -ev * f 0 ∧ a * iteratedDeriv 2 f 0 = (2 - ev) * deriv f 0 ∧
      ∀ n : ℕ, a * (n + 3) * (iteratedDeriv (n + 3) f 0 / (n + 3).factorial) =
        ((n + 2) * (n + 3) - ev) * (iteratedDeriv (n + 2) f 0 / (n + 2).factorial) +
          b ^ 2 * (iteratedDeriv n f 0 / n.factorial) := by
  sorry

/-- An eigenfunction does not vanish at `0`. -/
theorem IsEigenfunction.apply_zero_ne_zero (ha : a ≠ 0) (hf : IsEigenfunction a b ev f) :
    f 0 ≠ 0 := by
  sorry

/-- The eigenspaces have dimension one. -/
theorem IsEigenfunction.eq_mul (ha : a ≠ 0) (hf : IsEigenfunction a b ev f)
    (hg : IsEigenfunction a b ev g) (z : ℂ) : g z = g 0 / f 0 * f z := by
  sorry

/-- The Wronskian of `e^{a/(2z)} f(z)` and `e^{-a/(2z)} f(-z)` is `-a f(0)² / z²`. -/
theorem IsEigenfunction.quadratic (hf : IsEigenfunction a b ev f) (z : ℂ) :
    z ^ 2 * (deriv f z * f (-z) + deriv f (-z) * f z) = a * (f z * f (-z) - f 0 ^ 2) := by
  sorry

/-- **The functional equation of the eigenfunctions**, with the relation between the two
constants. -/
theorem IsEigenfunction.functionalEq (ha : a ≠ 0) (hb : b ≠ 0) (hf : IsEigenfunction a b ev f) :
    ∃ κp κm : ℂ, κp ≠ 0 ∧ κm ≠ 0 ∧ κp ^ 2 - κm ^ 2 = I * a / (2 * b) ∧ ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * f z = κp * exp (-(I * b * z)) * f (I * a / (2 * b * z)) +
        κm * exp (I * b * z) * f (-(I * a / (2 * b * z))) := by
  sorry

/-- **The functional equation determines the eigenfunction**, up to a factor. The entire solutions
of the equation with the constants `κ₊`, `κ₋` of `f` are the multiples of `f`, and the only entire
solution with the constants `-κ₊`, `-κ₋` is zero. -/
theorem IsEigenfunction.eq_mul_of_functionalEq (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : IsEigenfunction a b ev f) {κp κm σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hκ : ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * f z = κp * exp (-(I * b * z)) * f (I * a / (2 * b * z)) +
        κm * exp (I * b * z) * f (-(I * a / (2 * b * z))))
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h : ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * F z = σ * (κp * exp (-(I * b * z)) * F (I * a / (2 * b * z)) +
        κm * exp (I * b * z) * F (-(I * a / (2 * b * z))))) :
    (∃ k : ℂ, ∀ z, F z = k * f z) ∧ (σ = -1 → ∀ z, F z = 0) := by
  sorry

/-- The third order differential equation of `f(z) f(-z)`, for an eigenfunction `f`. -/
theorem IsEigenfunction.thirdOrder (hf : IsEigenfunction a b ev f) {z : ℂ} (hz : z ≠ 0) :
    iteratedDeriv 3 (fun w ↦ f w * f (-w)) z +
      6 / z * iteratedDeriv 2 (fun w ↦ f w * f (-w)) z +
      (4 * b ^ 2 + (6 - 4 * ev) / z ^ 2 - a ^ 2 / z ^ 4) * deriv (fun w ↦ f w * f (-w)) z +
      (8 * b ^ 2 / z - 4 * ev / z ^ 3) * (f z * f (-z)) = 0 := by
  sorry

/-- The constants of the functional equation are determined by the eigenfunction. -/
theorem IsEigenfunction.kappa_unique (ha : a ≠ 0) (hb : b ≠ 0) (hf : IsEigenfunction a b ev f)
    {κp κm κp' κm' : ℂ} (h : ∀ z : ℂ, z ≠ 0 →
      κp * exp (-(I * b * z)) * f (I * a / (2 * b * z)) +
        κm * exp (I * b * z) * f (-(I * a / (2 * b * z))) =
      κp' * exp (-(I * b * z)) * f (I * a / (2 * b * z)) +
        κm' * exp (I * b * z) * f (-(I * a / (2 * b * z)))) : κp = κp' ∧ κm = κm' := by
  sorry

/-- The operator `𝓛_{a,b}` is conjugate to `𝓛_{a/k,kb}`, `k ≠ 0`. -/
theorem IsEigenfunction.comp_mul {k : ℂ} (hk : k ≠ 0) (hf : IsEigenfunction a b ev f) :
    IsEigenfunction (a / k) (b * k) ev (fun z ↦ f (k * z)) := by
  sorry

/-- `𝓛_{a,b}` and `𝓛_{ab,1}` have the same eigenvalues. -/
theorem spectrumOp_eq (hb : b ≠ 0) : spectrumOp a b = spectrumOp (a * b) 1 := by
  sorry

end HBFunction
