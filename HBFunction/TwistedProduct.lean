/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Defs
public import HormanderBernhardsson.Product

/-!
# The products `Φ` and `ψ_t` of an admissible sequence

Convergence of the conditional series and products, zeros, logarithmic derivative, and the size of
`ψ_t`: an upper bound on the real line (so `ψ_t ∈ PW¹`) and a lower bound on the circles `|z| = N`.
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {t : ℕ → ℝ}

theorem IsAdmissible.pos (ht : IsAdmissible t) (n : ℕ) : 0 < t n := by
  sorry

theorem IsAdmissible.tendsto_atTop (ht : IsAdmissible t) : Tendsto t atTop atTop := by
  sorry

/-- An admissible sequence grows at least linearly. -/
theorem IsAdmissible.exists_mul_le (ht : IsAdmissible t) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (n + 1) ≤ t n := by
  sorry

/-- The series `L_t(1) = ∑ (-1)^n / t_n` converges in the order of `ℕ`. -/
theorem IsAdmissible.hasSum_altSum (ht : IsAdmissible t) :
    HasSum (fun n ↦ (-1) ^ (n + 1) / t n) (altSum t) (conditional ℕ) := by
  sorry

/-- The product `Φ` converges in the order of `ℕ`. -/
theorem IsAdmissible.hasProd_twistedProd (ht : IsAdmissible t) (z : ℂ) :
    HasProd (fun n ↦ 1 + (-1) ^ (n + 1) * z / t n) (twistedProd t z) (conditional ℕ) := by
  sorry

theorem IsAdmissible.differentiable_twistedProd (ht : IsAdmissible t) :
    Differentiable ℂ (twistedProd t) := by
  sorry

@[simp]
theorem twistedProd_zero (t : ℕ → ℝ) : twistedProd t 0 = 1 := by
  sorry

/-- `Φ'(0) = L_t(1)`. -/
theorem IsAdmissible.deriv_twistedProd_zero (ht : IsAdmissible t) :
    deriv (twistedProd t) 0 = altSum t := by
  sorry

/-- `Φ` is real on the real line. -/
theorem IsAdmissible.conj_twistedProd (ht : IsAdmissible t) (z : ℂ) :
    twistedProd t (starRingEnd ℂ z) = starRingEnd ℂ (twistedProd t z) := by
  sorry

/-- The zeros of `Φ` are `t_1, -t_2, t_3, …`. -/
theorem IsAdmissible.twistedProd_eq_zero_iff (ht : IsAdmissible t) (z : ℂ) :
    twistedProd t z = 0 ↔ ∃ n : ℕ, z = (-1) ^ n * t n := by
  sorry

/-- The zeros of `Φ` are simple. -/
theorem IsAdmissible.deriv_twistedProd_ne_zero (ht : IsAdmissible t) {z : ℂ}
    (hz : twistedProd t z = 0) : deriv (twistedProd t) z ≠ 0 := by
  sorry

/-- `ψ_t(z) = Φ(z) Φ(-z)`. -/
theorem IsAdmissible.zeroProd_eq (ht : IsAdmissible t) (z : ℂ) :
    zeroProd t z = twistedProd t z * twistedProd t (-z) := by
  sorry

theorem IsAdmissible.hasForm_zeroProd (ht : IsAdmissible t) : HasForm (zeroProd t) t := by
  sorry

theorem IsAdmissible.isZeroSeq_zeroProd (ht : IsAdmissible t) : IsZeroSeq (zeroProd t) t := by
  sorry

/-- `ψ_t(z) = A_t(z) A_t(-z)`. -/
theorem IsAdmissible.zeroProd_eq_expProd_mul (ht : IsAdmissible t) (z : ℂ) :
    zeroProd t z = expProd t z * expProd t (-z) := by
  sorry

/-- The logarithmic derivative of `Φ`. -/
theorem IsAdmissible.hasSum_logDeriv_twistedProd (ht : IsAdmissible t) {z : ℂ}
    (hz : twistedProd t z ≠ 0) :
    HasSum (fun n ↦ 1 / (z - (-1) ^ n * t n)) (deriv (twistedProd t) z / twistedProd t z)
      (conditional ℕ) := by
  sorry

/-- The series in the definition of `Θ_t` converges. -/
theorem IsAdmissible.hasSum_theta (ht : IsAdmissible t) {z : ℂ} (hz : zeroProd t z ≠ 0) :
    HasSum (fun n ↦ (-1) ^ (n + 1) * (1 / (t n - z) + 1 / (t n + z)))
      (∑'[conditional ℕ] n, (-1) ^ (n + 1) * (1 / (t n - z) + 1 / (t n + z)))
      (conditional ℕ) := by
  sorry

/-- `Θ_t(z) = (z/2) (A_t'(z)/A_t(z) + A_t'(-z)/A_t(-z))`. -/
theorem IsAdmissible.theta_eq (ht : IsAdmissible t) {z : ℂ} (h0 : z ≠ 0) (hz : zeroProd t z ≠ 0) :
    theta t z = z / 2 * (deriv (expProd t) z / expProd t z +
      deriv (expProd t) (-z) / expProd t (-z)) := by
  sorry

/-- `ψ_t(x) = O(1/(1 + x²))` on the real line. -/
theorem IsAdmissible.exists_norm_zeroProd_le (ht : IsAdmissible t) :
    ∃ C : ℝ, ∀ x : ℝ, ‖zeroProd t x‖ ≤ C / (1 + x ^ 2) := by
  sorry

/-- For an admissible sequence the product `ψ_t` is in `PW¹`. -/
theorem IsAdmissible.zeroProd_mem_PW (ht : IsAdmissible t) : zeroProd t ∈ PW 1 := by
  sorry

/-- The lower bound of `ψ_t` on the circles `|z| = N`. -/
theorem IsAdmissible.exists_le_norm_zeroProd (ht : IsAdmissible t) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z : ℂ, ‖z‖ = N →
      c * Real.exp (Real.pi * |z.im|) / N ^ 2 ≤ ‖zeroProd t z‖ := by
  sorry

end HBFunction
