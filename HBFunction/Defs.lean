/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HormanderBernhardsson.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Definitions for the Hörmander–Bernhardsson extremal function

The spaces `PW^p`, the constants `𝒞_p` (`PointEval.pointConst`), the extremal functions
(`PointEval.IsExtremal`) and the sequence of positive zeros (`PointEval.IsZeroSeq`) are in
`PointEvaluation.Defs`; the numbers `n + 1/2` (`HB.node`) and the product `ψ_t` (`HB.zeroProd`) are
in `HormanderBernhardsson.Defs`.

The sequences of the paper are `t_1, t_2, …`; here they are functions on `ℕ`, and the index `n`
stands for the index `n + 1` of the paper. So the sign `(-1)^n` of the paper is `(-1) ^ (n + 1)`.

The series `∑ (-1)^n / t_n`, the product `Φ` and the series in `Θ_t` converge only conditionally:
they are the limits of the partial sums and products in the order of `ℕ`
(`SummationFilter.conditional ℕ`).
-/

@[expose] public section

open Complex SummationFilter

namespace HBFunction

/-- The constant `𝒞₁`: the smallest `C` with `|f(0)| ≤ C ‖f‖₁` on `PW¹`. -/
noncomputable def C₁ : ℝ := PointEval.pointConst 1

/-- `t` is an *admissible sequence*: positive, strictly increasing, with `(n + 1/2 - t_n)` in `ℓ²`.
The characterizations of the zeros of `φ₁` are false without "strictly increasing"
(`exists_sineFormula_not_strictMono`). -/
def IsAdmissible (t : ℕ → ℝ) : Prop :=
  StrictMono t ∧ 0 < t 0 ∧ Memℓp (fun n ↦ HB.node n - t n) 2

/-- The number `L_t(1) = ∑ (-1)^n / t_n`. -/
noncomputable def altSum (t : ℕ → ℝ) : ℝ := ∑'[conditional ℕ] n, (-1) ^ (n + 1) / t n

/-- The product `∏ (1 + (-1)^n z / t_n)`; for the zeros `τ_n` of `φ₁` it is the function `Φ`. -/
noncomputable def twistedProd (t : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∏'[conditional ℕ] n, (1 + (-1) ^ (n + 1) * z / t n)

/-- The function `Θ_t(z) = -1/(4 𝒞₁ z) + (z/2) ∑ (-1)^n (1/(t_n - z) + 1/(t_n + z))`. -/
noncomputable def theta (t : ℕ → ℝ) (z : ℂ) : ℂ :=
  -1 / (4 * C₁ * z) +
    z / 2 * ∑'[conditional ℕ] n, (-1) ^ (n + 1) * (1 / (t n - z) + 1 / (t n + z))

/-- The function `A_t(z) = exp(1/(4 𝒞₁ z)) ∏ (1 + (-1)^n z / t_n)`. -/
noncomputable def expProd (t : ℕ → ℝ) (z : ℂ) : ℂ := exp (1 / (4 * C₁ * z)) * twistedProd t z

/-- The differential operator `𝓛_{a,b} f = z² f'' + (2 z - a) f' + b² z² f`. -/
noncomputable def diffOp (a b : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * deriv (deriv f) z + (2 * z - a) * deriv f z + b ^ 2 * z ^ 2 * f z

/-- `f` is an *eigenfunction* of `𝓛_{a,b}` for the eigenvalue `ev`: a nonzero entire function with
`𝓛_{a,b} f = ev f`. -/
def IsEigenfunction (a b ev : ℂ) (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ f ≠ 0 ∧ ∀ z, diffOp a b f z = ev * f z

/-- The set of eigenvalues of `𝓛_{a,b}`. -/
def spectrumOp (a b : ℂ) : Set ℂ := {ev | ∃ f, IsEigenfunction a b ev f}

/-- The operator `U₊ f(z) = z⁻¹ e^{-ibz - a/(2z)} f(ia/(2bz))`. -/
noncomputable def opUPlus (a b : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z⁻¹ * exp (-(I * b * z) - a / (2 * z)) * f (I * a / (2 * b * z))

/-- The operator `U₋ f(z) = z⁻¹ e^{ibz - a/(2z)} f(-ia/(2bz))`. -/
noncomputable def opUMinus (a b : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z⁻¹ * exp (I * b * z - a / (2 * z)) * f (-(I * a / (2 * b * z)))

/-- The differential equation of `Φ`, for the zeros `t`. -/
def SolvesDiffEq (t : ℕ → ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, z ^ 2 * deriv (deriv f) z + (2 * z - 1 / (2 * C₁)) * deriv f z +
    (Real.pi ^ 2 / 4 * z ^ 2 + altSum t / (2 * C₁)) * f z = 0

/-- The functional equation of `Φ`. -/
def SolvesFunctionalEq (F : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, z ≠ 0 → F z * exp (1 / (4 * C₁ * z)) =
    (exp (-(I * Real.pi / 4) + I * Real.pi / 2 * z) * F (1 / (2 * Real.pi * I * C₁ * z)) +
      exp (I * Real.pi / 4 - I * Real.pi / 2 * z) * F (-(1 / (2 * Real.pi * I * C₁ * z)))) /
      (2 * √(Real.pi * C₁) * z)

/-- The entire function `h`, which is the Fourier transform of `φ₁` on `[-1, 1]`:
`h(z) = π ∑_{n ≥ 1} (Φ²)^{(n-1)}(0) / ((n-1)! n!) ((1 - z) / (2 𝒞₁))^n`. -/
noncomputable def fourierSeries (Φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  Real.pi * ∑' n : ℕ, iteratedDeriv n (fun w ↦ Φ w ^ 2) 0 / (n.factorial * (n + 1).factorial) *
    ((1 - z) / (2 * C₁)) ^ (n + 1)

/-- The infinite tridiagonal matrix with the eigenvalues of `𝓛_{a,1}`: on the row `m` the entries
are `-a m / (2m - 1)`, `m (m + 1)`, `a (m + 1) / (2m + 3)`. This is its product with the vector
`x`. -/
noncomputable def triMul (a : ℂ) (x : ℕ → ℂ) (m : ℕ) : ℂ :=
  -a * (m / (2 * m - 1)) * (if m = 0 then 0 else x (m - 1)) + m * (m + 1) * x m +
    a * ((m + 1) / (2 * m + 3)) * x (m + 1)

end HBFunction
