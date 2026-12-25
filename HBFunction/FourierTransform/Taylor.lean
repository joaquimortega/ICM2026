/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Taylor coefficients at the origin

Lemmas on the Taylor series of an entire function, used for the Fourier transform of `φ₁`.
-/

@[expose] public section

open Complex Filter Set Topology

namespace HBFunction

/-- The `n`-th Taylor coefficient at `0`. -/
noncomputable def taylorCoeff0 (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / n.factorial

/-- The Taylor series at `0` of an entire function. -/
lemma hasSum_taylorCoeff0 {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun n ↦ taylorCoeff0 f n * z ^ n) (f z) := by
  refine (Complex.hasSum_taylorSeries_of_entire hf 0 z).congr_fun fun n ↦ ?_
  simp only [taylorCoeff0, sub_zero, smul_eq_mul]
  ring

/-- Cauchy's estimate for the Taylor coefficients at `0`. -/
lemma norm_taylorCoeff0_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R C : ℝ} (hR : 0 < R)
    (hC : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ C) (n : ℕ) : ‖taylorCoeff0 f n‖ ≤ C / R ^ n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (f := f) n hR
    hf.diffContOnCl fun z hz ↦ hC z (by simpa using hz)
  rw [taylorCoeff0, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

/-- The Taylor series of an entire function converges absolutely. -/
lemma summable_norm_taylorCoeff0 {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n ↦ ‖taylorCoeff0 f n‖ * R ^ n := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (2 * R + 1)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hR' : (0 : ℝ) < 2 * R + 1 := by linarith
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simpa using hR'.le))
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (summable_geometric_two.mul_left C)
  have h := norm_taylorCoeff0_le hf hR' (fun z hz ↦ hC z (by simp [hz])) n
  calc ‖taylorCoeff0 f n‖ * R ^ n ≤ C / (2 * R + 1) ^ n * R ^ n := by gcongr
    _ = C * (R / (2 * R + 1)) ^ n := by rw [div_pow]; ring
    _ ≤ C * (1 / 2) ^ n := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) hC0
      rw [div_le_iff₀ hR']
      linarith

/-- The series `∑ a_n w^(n+1) / (n+1)!` converges absolutely. -/
lemma summable_norm_taylorCoeff0_succ {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ}
    (hR : 0 ≤ R) : Summable fun n ↦ ‖taylorCoeff0 f n‖ / (n + 1).factorial * R ^ (n + 1) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((summable_norm_taylorCoeff0 hf hR).mul_right R)
  calc ‖taylorCoeff0 f n‖ / (n + 1).factorial * R ^ (n + 1)
      ≤ ‖taylorCoeff0 f n‖ / 1 * R ^ (n + 1) := by
        gcongr
        exact_mod_cast Nat.factorial_pos (n + 1)
    _ = ‖taylorCoeff0 f n‖ * R ^ n * R := by rw [pow_succ]; ring

/-- The series `∑ a_n w^(n+1) / (n+1)!` of the Taylor coefficients `a_n` is entire. -/
lemma differentiable_tsum_taylorCoeff0 {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ fun w ↦ ∑' n : ℕ, taylorCoeff0 f n / (n + 1).factorial * w ^ (n + 1) := by
  intro w
  have h : DifferentiableOn ℂ
      (fun w ↦ ∑' n : ℕ, taylorCoeff0 f n / (n + 1).factorial * w ^ (n + 1))
      (Metric.ball 0 (‖w‖ + 1)) := by
    refine differentiableOn_tsum_of_summable_norm
      (summable_norm_taylorCoeff0_succ hf (R := ‖w‖ + 1) (by positivity)) (fun n ↦ by fun_prop)
      Metric.isOpen_ball fun n v hv ↦ ?_
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    gcongr
    exact (mem_ball_zero_iff.1 hv).le
  exact h.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

/-- The coefficients of a power series that converges everywhere are its Taylor coefficients. -/
lemma taylorCoeff0_eq_of_hasSum {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℕ → ℂ}
    (h : ∀ z, HasSum (fun n ↦ c n * z ^ n) (f z)) : taylorCoeff0 f = c := by
  have key : ∀ d : ℕ → ℂ, (∀ z, HasSum (fun n ↦ d n * z ^ n) (f z)) →
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ d) 0 := by
    intro d hd
    rw [hasFPowerSeriesAt_iff]
    refine Eventually.of_forall fun z ↦ ?_
    simpa [mul_comm] using hd z
  exact FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((key _ (hasSum_taylorCoeff0 hf)).eq_formalMultilinearSeries (key _ h))

/-- `∑ x^n / (n!)^2 ≤ e^(2 √x)`. -/
lemma tsum_pow_div_sq_factorial_le {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ) ^ 2) ∧
      ∑' n : ℕ, x ^ n / (n.factorial : ℝ) ^ 2 ≤ Real.exp (2 * √x) := by
  have h : HasSum (fun n : ℕ ↦ √x ^ n / n.factorial) (Real.exp √x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp √x
  have hle : ∀ n : ℕ, x ^ n / (n.factorial : ℝ) ^ 2 ≤
      Real.exp √x * (√x ^ n / n.factorial) := by
    intro n
    have e : x ^ n / (n.factorial : ℝ) ^ 2 = (√x ^ n / n.factorial) * (√x ^ n / n.factorial) := by
      rw [← sq, div_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hx]
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp _ (Real.sqrt_nonneg _) n)
      (by positivity)
  have hs : Summable fun n : ℕ ↦ x ^ n / (n.factorial : ℝ) ^ 2 :=
    Summable.of_nonneg_of_le (fun n ↦ by positivity) hle (h.summable.mul_left _)
  refine ⟨hs, (hs.tsum_le_tsum hle (h.summable.mul_left _)).trans_eq ?_⟩
  rw [tsum_mul_left, h.tsum_eq, two_mul, Real.exp_add]

end HBFunction
