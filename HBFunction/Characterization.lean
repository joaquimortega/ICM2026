/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.TwistedProduct
public import AnalysisToolkit.PaleyWiener.Zeros
public import HormanderBernhardsson.Main

/-!
# The characterization of the zeros of `φ₁`

Three properties of an admissible sequence `t` and a real number `c`: the formula for
`∫ f sgn ψ_t` on `PW¹` (`SignFormula`), the series of sines in the sense of distributions
(`SineFormula`) and the quadratic differential equation (`QuadraticEq`). They are equivalent, and
they hold only for the zeros of `φ₁`, with `c = 1/𝒞₁`.
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {t : ℕ → ℝ} {c : ℝ}

/-- `c f(0) = ∫ f sgn ψ_t` for all `f` in `PW¹`. -/
def SignFormula (t : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ f ∈ PW 1, ∫ x : ℝ, f x * ((SignType.sign (zeroProd t x).re : ℝ) : ℂ) = c * f 0

/-- `∑ (-1)^n sin(t_n ξ) = -c ξ / 4` for `-π < ξ < π` in the sense of distributions: for every
smooth function `g` with compact support in `(-π, π)` the series of the integrals against `g`
converges absolutely, to the integral of `-c ξ / 4` against `g`. -/
def SineFormula (t : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ g : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
    tsupport g ⊆ Ioo (-Real.pi) Real.pi →
      HasSum (fun n ↦ (-1) ^ (n + 1) * ∫ ξ : ℝ, (Real.sin (t n * ξ) : ℂ) * g ξ)
        (∫ ξ : ℝ, ((-(c * ξ / 4) : ℝ) : ℂ) * g ξ)

/-- The quadratic differential equation, for `Φ = twistedProd t`:
`z² (Φ'(z) Φ(-z) + Φ'(-z) Φ(z)) = (c/2) (Φ(z) Φ(-z) - 1)`. -/
def QuadraticEq (t : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ z : ℂ, z ^ 2 * (deriv (twistedProd t) z * twistedProd t (-z) +
    deriv (twistedProd t) (-z) * twistedProd t z) =
      c / 2 * (twistedProd t z * twistedProd t (-z) - 1)

/-- The zeros of `φ₁` are an admissible sequence (Theorem 4.2). -/
theorem isAdmissible_of_isExtremal {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hφ : IsExtremal 1 φ)
    (hτ : IsZeroSeq φ τ) : IsAdmissible τ := by
  sorry

theorem zeroProd_eq_of_isExtremal {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hφ : IsExtremal 1 φ)
    (hτ : IsZeroSeq φ τ) : zeroProd τ = φ := by
  sorry

theorem C₁_pos : 0 < C₁ := by
  sorry

/-- Integration by parts against `sgn ψ_t`. -/
theorem IsAdmissible.hasSum_integral_deriv_mul_sign (ht : IsAdmissible t) {F : ℝ → ℂ}
    (hF : ContDiff ℝ 1 F) (hi : Integrable (deriv F)) (h0 : Tendsto F (cocompact ℝ) (𝓝 0)) :
    HasSum (fun n ↦ 2 * (-1) ^ n * (F (t n) - F (-t n)))
      (∫ x : ℝ, deriv F x * ((SignType.sign (zeroProd t x).re : ℝ) : ℂ)) (conditional ℕ) := by
  sorry

theorem signFormula_of_isExtremal (ht : IsAdmissible t) (h : IsExtremal 1 (zeroProd t)) :
    SignFormula t (1 / C₁) := by
  sorry

theorem SignFormula.isExtremal (ht : IsAdmissible t) (h : SignFormula t c) :
    c = 1 / C₁ ∧ IsExtremal 1 (zeroProd t) := by
  sorry

theorem SignFormula.sineFormula (ht : IsAdmissible t) (h : SignFormula t c) : SineFormula t c := by
  sorry

theorem SineFormula.signFormula (ht : IsAdmissible t) (h : SineFormula t c) : SignFormula t c := by
  sorry

theorem SignFormula.quadraticEq (ht : IsAdmissible t) (h : SignFormula t c) : QuadraticEq t c := by
  sorry

theorem QuadraticEq.sineFormula (ht : IsAdmissible t) (h : QuadraticEq t c) : SineFormula t c := by
  sorry

/-- The quadratic equation in terms of `A_t`, for `c = 1/𝒞₁`. -/
theorem IsAdmissible.quadraticEq_iff_expProd (ht : IsAdmissible t) :
    QuadraticEq t (1 / C₁) ↔ ∀ z : ℂ, z ≠ 0 →
      deriv (expProd t) z * expProd t (-z) + deriv (expProd t) (-z) * expProd t z =
        -1 / (2 * C₁ * z ^ 2) := by
  sorry

/-- The quadratic equation in terms of `Θ_t`, for `c = 1/𝒞₁`. -/
theorem IsAdmissible.quadraticEq_iff_theta (ht : IsAdmissible t) :
    QuadraticEq t (1 / C₁) ↔ ∀ z : ℂ, z ≠ 0 → zeroProd t z ≠ 0 →
      zeroProd t z * theta t z = -1 / (4 * C₁ * z) := by
  sorry

section Main

variable {φ : ℂ → ℂ} {τ : ℕ → ℝ}

/-- The zeros of `φ₁` satisfy the quadratic equation. -/
theorem quadraticEq_of_isExtremal (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    QuadraticEq τ (1 / C₁) := by
  sorry

/-- Let `t` be an admissible sequence. Then `t = τ` if and only if
`∑ (-1)^n sin(t_n ξ) = -ξ/(4 𝒞₁)` for `-π < ξ < π` in the sense of distributions. -/
theorem eq_iff_sineFormula (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (ht : IsAdmissible t) :
    t = τ ↔ ∀ g : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ Ioo (-Real.pi) Real.pi →
        HasSum (fun n ↦ (-1) ^ (n + 1) * ∫ ξ : ℝ, (Real.sin (t n * ξ) : ℂ) * g ξ)
          (∫ ξ : ℝ, ((-(ξ / (4 * C₁)) : ℝ) : ℂ) * g ξ) := by
  sorry

/-- `eq_iff_sineFormula` is false without the condition that `t` increases, for positive `t_n` with
`(n + 1/2 - t_n)` in `ℓ²`: exchange `τ_1` and `τ_3`. The functions `Φ`, `ψ_t`, `Θ_t`, `A_t` do not
change, so the other two characterizations are false too. -/
theorem exists_sineFormula_not_strictMono (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Memℓp (fun n ↦ node n - t n) 2 ∧ t ≠ τ ∧
      SineFormula t (1 / C₁) ∧ twistedProd t = twistedProd τ := by
  sorry

/-- `t = τ` if and only if `ψ_t(z) Θ_t(z) = -1/(4 𝒞₁ z)`. -/
theorem eq_iff_zeroProd_mul_theta (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ)
    (ht : IsAdmissible t) : t = τ ↔ ∀ z : ℂ, z ≠ 0 → zeroProd t z ≠ 0 →
      zeroProd t z * theta t z = -1 / (4 * C₁ * z) := by
  sorry

/-- `t = τ` if and only if
`A_t'(z) A_t(-z) + A_t'(-z) A_t(z) = -1/(2 𝒞₁ z²)`. -/
theorem eq_iff_quadratic (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (ht : IsAdmissible t) :
    t = τ ↔ ∀ z : ℂ, z ≠ 0 →
      deriv (expProd t) z * expProd t (-z) + deriv (expProd t) (-z) * expProd t z =
        -1 / (2 * C₁ * z ^ 2) := by
  sorry

end Main

end HBFunction
