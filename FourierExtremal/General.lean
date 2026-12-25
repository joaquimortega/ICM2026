/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FourierExtremal.SmallPSharp
public import PointEvaluation.Convex
public import PointEvaluation.LargeP
public import PointEvaluation.PowerFormula

/-!
# Sections 1 to 3 of the survey

The statements of the survey, deduced from the formalization of the paper on point evaluation in
Paley–Wiener spaces (`PointEvaluation`).
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology
open PointEval HB

namespace FourierExtremal

variable {p q : ℝ} {φ f : ℂ → ℂ}

/-- (1.1): `𝒞_p` is a constant in the inequality `|f(0)|^p ≤ C ‖f‖_p^p`, and the smallest one. -/
theorem isLeast_pointConst (hp : 0 < p) :
    IsLeast {C : ℝ | ∀ f ∈ PW p, ‖f 0‖ ^ p ≤ C * normPow p f} (pointConst p) := by
  sorry

/-- (1.2): `1/𝒞_p` is the minimum of `‖f‖_p^p` for `f ∈ PW^p` with `f(0) = 1`. -/
theorem isLeast_one_div_pointConst (hp : 0 < p) :
    IsLeast {r : ℝ | ∃ f ∈ PW p, f 0 = 1 ∧ normPow p f = r} (1 / pointConst p) := by
  sorry

/-- p. 719: a real translation of `f ∈ PW^p` is in `PW^p`, with the same norm. -/
theorem comp_sub_mem_PW (hf : f ∈ PW p) (x : ℝ) :
    (fun z ↦ f (z - x)) ∈ PW p ∧ normPow p (fun z ↦ f (z - x)) = normPow p f := by
  sorry

/-- p. 719: `𝒞₂ = 1`, the extremal function is `sinc(πz)`, and `f(0) = ∫ f(x) sinc(πx) dx` on
`PW²`. -/
theorem case_two : pointConst 2 = 1 ∧
    (IsExtremal 2 φ ↔ Differentiable ℂ φ ∧ ∀ x : ℝ, φ x = (Real.sinc (Real.pi * x) : ℂ)) ∧
    ∀ f ∈ PW 2, f 0 = ∫ x : ℝ, f x * (Real.sinc (Real.pi * x) : ℂ) := by
  sorry

/-- Section 2: for `p ≥ 1` the extremal function exists and is unique, even, and real on `ℝ`. -/
theorem extremal_basic (hp : 1 ≤ p) : ∃ φ, IsExtremal p φ ∧ (∀ ψ, IsExtremal p ψ → ψ = φ) ∧
    (∀ z, φ (-z) = φ z) ∧ ∀ x : ℝ, (φ x).im = 0 := by
  sorry

/-- **Theorem 2.1.** Let `1 ≤ p < ∞` and `φ ∈ PW^p` with `φ(0) = 1`. Then `φ = φ_p` if and only if
`f(0) = ∫ f Φ` for all `f ∈ PW^p`, where `Φ = |φ|^{p-2} φ / ‖φ‖_p^p`. -/
theorem theorem2_1 (hp : 1 ≤ p) (hφ : φ ∈ PW p) (h0 : φ 0 = 1) :
    IsExtremal p φ ↔ ∀ f ∈ PW p, Integrable (fun x : ℝ ↦ f x * dualFun p φ x) ∧
      f 0 = ∫ x : ℝ, f x * dualFun p φ x := by
  sorry

/-- After Theorem 2.1: `f(0)/𝒞₁ = ∫ f sgn φ₁` on `PW¹`. -/
theorem apply_zero_div_pointConst (hφ : IsExtremal 1 φ) (hf : f ∈ PW 1) :
    f 0 / pointConst 1 = ∫ x : ℝ, f x * ((SignType.sign (φ x).re : ℝ) : ℂ) := by
  sorry

/-- **Proposition 2.2.** For `p ≥ 1` the zeros of `φ_p` are real and simple, and
`φ_p(z) = ∏ (1 - z²/τ_n²)` for a strictly increasing sequence of positive numbers `τ_n`. -/
theorem proposition2_2 (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    (∀ z, φ z = 0 → z.im = 0 ∧ deriv φ z ≠ 0) ∧ ∃ τ : ℕ → ℝ, IsZeroSeq φ τ ∧
      ∀ z : ℂ, HasProd (fun n ↦ 1 - z ^ 2 / (τ n : ℂ) ^ 2) (φ z) := by
  sorry

/-- **Theorem 3.1.** The behaviour of `𝒞_p` for `p → ∞`. -/
theorem theorem3_1 : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ p : ℝ in atTop,
    pointConst p ∈ Icc (√(Real.pi * p / 2) - A * (Real.log p / √p))
      (√(Real.pi * p / 2) - B * (Real.log p / √p)) := by
  sorry

/-- **Theorem 3.2.** `(2/p) 𝒞_p → c₀` for `p → 0⁺`, with `1.139 ≤ c₀ ≤ 1.149`. -/
theorem theorem3_2 : ∃ c₀ ∈ Icc (1.139 : ℝ) 1.149,
    Tendsto (fun p : ℝ ↦ 2 / p * pointConst p) (𝓝[>] 0) (𝓝 c₀) := by
  sorry

/-- p. 722, the power trick: `𝒞_{kp}/(kp) ≤ 𝒞_p/p` for the integers `k ≥ 1`. -/
theorem power_trick (hp : 0 < p) {k : ℕ} (hk : 0 < k) :
    pointConst (k * p) / (k * p) ≤ pointConst p / p := by
  sorry

/-- **Lemma 3.3.** Let `f ∈ PW^p` have only real zeros, and let `s_0 < s_1 < …` be the positive ones
and `-r_0 > -r_1 > …` the negative ones, all of them simple. Then for `q > 0`
`|f(0)|^q = ∑_n ∫_{-r_n}^{-r_{n-1}} |f|^q sin(πq(x + n))/(πx) dx`
`+ ∑_n ∫_{s_{n-1}}^{s_n} |f|^q sin(πq(x - n))/(πx) dx`, with `r_{-1} = s_{-1} = 0`. The two series
are written here as one. -/
theorem lemma3_3 (hp : 0 < p) (hq : 0 < q) (hf : f ∈ PW p) {s r : ℕ → ℝ} (hs : StrictMono s)
    (hr : StrictMono r) (hs0 : s 0 = 0) (hr0 : r 0 = 0) (h0 : f 0 ≠ 0)
    (hz : ∀ z : ℂ, f z = 0 ↔ ∃ n : ℕ, z = s (n + 1) ∨ z = -r (n + 1))
    (hd : ∀ z, f z = 0 → deriv f z ≠ 0) :
    HasSum (fun n : ℕ ↦
      (∫ x in (-r (n + 1))..(-r n),
        ‖f x‖ ^ q * (Real.sin (Real.pi * q * (x + n)) / (Real.pi * x))) +
      ∫ x in (s n)..(s (n + 1)),
        ‖f x‖ ^ q * (Real.sin (Real.pi * q * (x - n)) / (Real.pi * x))) (‖f 0‖ ^ q) := by
  sorry

/-- The statement of **Conjecture 3.4**: the function `p ↦ 𝒞_p/p` is strictly decreasing. It is a
theorem of J. Ortega-Cerdà, D. Radchenko and K. Seip (2026), with a formal proof in
<https://github.com/joaquimortega/PaleyWienerExtremals> (`PWExtremals.theorem12`). -/
def Conjecture3_4 : Prop := StrictAntiOn (fun p ↦ pointConst p / p) (Ioi 0)

end FourierExtremal
