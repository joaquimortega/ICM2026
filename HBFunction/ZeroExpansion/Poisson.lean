/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.Basic

/-!
# The Poisson integral of a density on `[-1/2, 1/2]`

For a continuous `m ≥ 0` supported in `[-1/2, 1/2]`: the Poisson integral `P` of `m` is continuous
in the whole plane and equals `m` on the real line, `-P` is the imaginary part of the Cauchy
integral `(1/π) ∫ m(x)/(s - x) dx` in the upper half plane, and this integral is holomorphic off the
segment and `O(1/|s|)`. Used for the power series of the zeros of `φ₁` (Theorem 5.4 of the paper).

Module document: `blueprint/M08_ZeroExpansion.md`.
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology

namespace HBFunction

/-- The Poisson integral of `m` in the variables of the upper half plane. -/
noncomputable def poisson (m : ℝ → ℝ) (s : ℂ) : ℝ :=
  1 / Real.pi * ∫ t : ℝ, m (s.re + t * s.im) * (1 + t ^ 2)⁻¹

/-- What is used of a boundary density in the estimates of its Poisson integral. -/
structure IsDensity (m : ℝ → ℝ) : Prop where
  continuous : Continuous m
  nonneg : ∀ x, 0 ≤ m x
  eq_zero : ∀ x, 1 / 2 ≤ |x| → m x = 0

namespace IsDensity

variable {m : ℝ → ℝ} (hm : IsDensity m)
include hm

private theorem support_subset : Function.support m ⊆ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  intro x hx
  by_contra h
  exact hx (hm.eq_zero x (not_lt.1 fun h' ↦ h (abs_lt.1 h')))

/-- A density is bounded. -/
theorem exists_le : ∃ M : ℝ, ∀ x, m x ≤ M := by
  have hc : HasCompactSupport m :=
    HasCompactSupport.of_support_subset_isCompact (K := Icc (-(1 / 2)) (1 / 2))
      isCompact_Icc (hm.support_subset.trans Ioo_subset_Icc_self)
  obtain ⟨M, hM⟩ := hm.continuous.bounded_above_of_compact_support hc
  exact ⟨M, fun x ↦ (le_abs_self _).trans (hM x)⟩

/-- The Poisson integral is continuous in the whole plane. -/
theorem continuous_poisson : Continuous (poisson m) := by
  obtain ⟨M, hM⟩ := hm.exists_le
  refine continuous_const.mul (continuous_of_dominated
    (bound := fun t ↦ M * (1 + t ^ 2)⁻¹) (fun s ↦ ?_) (fun s ↦ ?_) ?_ ?_)
  · have := hm.continuous
    exact (Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop)
      fun t ↦ by positivity)).aestronglyMeasurable
  · refine ae_of_all _ fun t ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hm.nonneg _) (by positivity))]
    exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  · exact integrable_inv_one_add_sq.const_mul M
  · refine ae_of_all _ fun t ↦ ?_
    have := hm.continuous
    fun_prop

omit hm in
/-- On the real line the Poisson integral is the density. -/
theorem poisson_ofReal (x : ℝ) : poisson m x = m x := by
  simp only [poisson, ofReal_re, ofReal_im, mul_zero, add_zero]
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  field_simp

/-- The Cauchy kernel against a density is integrable off the segment. -/
theorem intervalIntegrable_div {s : ℂ} (hs : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), s ≠ x) :
    IntervalIntegrable (fun x : ℝ ↦ (m x : ℂ) / (s - x)) volume (-(1 / 2)) (1 / 2) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by norm_num)]
  have := hm.continuous
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ sub_ne_zero.2 (hs x hx)

/-- In the upper half plane the Cauchy integral has imaginary part `-P`. -/
theorem im_eq_neg_poisson {s : ℂ} (hs : 0 < s.im) :
    (1 / Real.pi * ∫ y in (-(1 / 2) : ℝ)..(1 / 2), (m y : ℂ) / (s - y)).im = -poisson m s := by
  have hne : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), s ≠ x := fun x _ h ↦ by
    simp [h] at hs
  have h1 : (∫ y in (-(1 / 2) : ℝ)..(1 / 2), (m y : ℂ) / (s - y)).im =
      ∫ y in (-(1 / 2) : ℝ)..(1 / 2), ((m y : ℂ) / (s - y)).im :=
    (Complex.imCLM.intervalIntegral_comp_comm (hm.intervalIntegrable_div hne)).symm
  have h5 : ∀ y : ℝ, ((m y : ℂ) / (s - y)).im =
      -(s.im⁻¹ * (m y * (1 + ((y - s.re) / s.im) ^ 2)⁻¹)) := by
    intro y
    have h4 : s.im ^ 2 + (y - s.re) ^ 2 ≠ 0 := by positivity
    have h3 : 1 + ((y - s.re) / s.im) ^ 2 = (s.im ^ 2 + (y - s.re) ^ 2) / s.im ^ 2 := by
      field_simp
    have h9 : normSq (s - y) = s.im ^ 2 + (y - s.re) ^ 2 := by
      rw [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
      ring
    rw [Complex.div_im, h9, h3]
    simp only [ofReal_im, zero_mul, zero_div, ofReal_re, sub_im, sub_zero, zero_sub]
    field_simp
  have h6 : ∫ t : ℝ, m (s.re + t * s.im) * (1 + t ^ 2)⁻¹ =
      s.im⁻¹ * ∫ y : ℝ, m y * (1 + ((y - s.re) / s.im) ^ 2)⁻¹ := by
    have e1 := Measure.integral_comp_mul_right
      (fun u : ℝ ↦ m (s.re + u) * (1 + (u / s.im) ^ 2)⁻¹) s.im
    simp only [mul_div_cancel_right₀ _ hs.ne', smul_eq_mul] at e1
    rw [e1, abs_of_pos (inv_pos.2 hs),
      ← integral_add_left_eq_self (fun y : ℝ ↦ m y * (1 + ((y - s.re) / s.im) ^ 2)⁻¹) s.re]
    simp only [add_sub_cancel_left]
  have h7 : ∫ y in (-(1 / 2) : ℝ)..(1 / 2), m y * (1 + ((y - s.re) / s.im) ^ 2)⁻¹ =
      ∫ y : ℝ, m y * (1 + ((y - s.re) / s.im) ^ 2)⁻¹ :=
    intervalIntegral.integral_eq_integral_of_support_subset
      (((Function.support_mul_subset_left _ _).trans hm.support_subset).trans Ioo_subset_Ioc_self)
  have h8 : (1 / (Real.pi : ℂ)) = ((1 / Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [h8, im_ofReal_mul, h1]
  simp only [h5]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, h7, poisson, h6]
  ring

/-- The Cauchy integral of a density is `O(1/|s|)`. -/
theorem norm_integral_le :
    ∃ B : ℝ, ∀ s : ℂ, 1 ≤ ‖s‖ →
      ‖1 / (Real.pi : ℂ) * ∫ x in (-(1 / 2) : ℝ)..(1 / 2), (m x : ℂ) / (s - x)‖ ≤
        B / (‖s‖ - 1 / 2) := by
  obtain ⟨M, hM⟩ := hm.exists_le
  refine ⟨M / Real.pi, fun s hs ↦ ?_⟩
  have hd : (0 : ℝ) < ‖s‖ - 1 / 2 := by linarith
  have hb : ‖∫ x in (-(1 / 2) : ℝ)..(1 / 2), (m x : ℂ) / (s - x)‖ ≤
      M / (‖s‖ - 1 / 2) * |1 / 2 - -(1 / 2)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [uIoc_of_le (by norm_num)] at hx
    have hx' : |x| ≤ 1 / 2 := abs_le.2 ⟨hx.1.le, hx.2⟩
    have h1 : ‖s‖ - 1 / 2 ≤ ‖s - x‖ := by
      have := norm_sub_norm_le s (x : ℂ)
      rw [norm_real, Real.norm_eq_abs] at this
      linarith
    rw [norm_div, norm_real, Real.norm_of_nonneg (hm.nonneg x)]
    exact div_le_div₀ ((hm.nonneg x).trans (hM x)) (hM x) hd h1
  have h2 : |(1 : ℝ) / 2 - -(1 / 2)| = 1 := by norm_num
  rw [h2, mul_one] at hb
  rw [norm_mul, norm_div, norm_one, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  calc _ ≤ 1 / Real.pi * (M / (‖s‖ - 1 / 2)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

omit hm in
/-- `B/(|s| - 1/2)` tends to zero at infinity. -/
theorem tendsto_div_norm_sub (B : ℝ) :
    Tendsto (fun s : ℂ ↦ B / (‖s‖ - 1 / 2)) (Bornology.cobounded ℂ) (𝓝 0) := by
  have h : Tendsto (fun s : ℂ ↦ ‖s‖ - 1 / 2) (Bornology.cobounded ℂ) atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop
  exact h.const_div_atTop B

/-- The level sets of the Poisson integral in the closed upper half plane are compact. -/
theorem isCompact_le_poisson {ε : ℝ} (hε : 0 < ε) :
    IsCompact {s : ℂ | ε ≤ poisson m s ∧ 0 ≤ s.im} := by
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const hm.continuous_poisson).inter
      (isClosed_le continuous_const Complex.continuous_im)) ?_
  obtain ⟨B, hB⟩ := hm.norm_integral_le
  rw [Bornology.isBounded_def]
  filter_upwards [(tendsto_div_norm_sub B).eventually_lt_const hε,
    tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with s hs hs1
  rintro ⟨hp, him⟩
  have hs : B / (‖s‖ - 1 / 2) < ε := hs
  rcases him.lt_or_eq with him | him
  · have h1 := hm.im_eq_neg_poisson him
    have h2 := (Complex.abs_im_le_norm _).trans (hB s hs1)
    rw [h1, abs_neg] at h2
    have := le_abs_self (poisson m s)
    linarith
  · have h1 : (s.re : ℂ) = s := Complex.ext (by simp) (by simpa using him)
    rw [← h1, poisson_ofReal, hm.eq_zero] at hp
    · linarith
    · have h2 : |s.re| = ‖s‖ := by
        conv_rhs => rw [← h1]
        rw [norm_real, Real.norm_eq_abs]
      linarith

/-- The Cauchy integral of a density is holomorphic off the segment. -/
theorem differentiableAt_integral {s : ℂ}
    (hs : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), s ≠ x) : DifferentiableAt ℂ
      (fun z ↦ ∫ x in (-(1 / 2) : ℝ)..(1 / 2), (m x : ℂ) / (z - x)) s := by
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_Icc (a := (-(1 / 2) : ℝ)) (b := 1 / 2)).exists_isMinOn
    (nonempty_Icc.2 (by norm_num)) (f := fun x : ℝ ↦ ‖s - x‖) (by fun_prop)
  set δ := ‖s - x₀‖
  have hδ0 : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 (hs x₀ hx₀))
  have hfar : ∀ z ∈ Metric.ball s (δ / 2), ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), δ / 2 ≤ ‖z - x‖ := by
    intro z hz x hx
    have h1 : δ ≤ ‖s - x‖ := hmin hx
    have h2 : ‖s - x‖ ≤ ‖z - x‖ + ‖s - z‖ := by
      rw [add_comm]
      exact norm_sub_le_norm_sub_add_norm_sub s z x
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz
    linarith
  have hsub : uIoc (-(1 / 2) : ℝ) (1 / 2) ⊆ Icc (-(1 / 2)) (1 / 2) := by
    rw [uIoc_of_le (by norm_num)]
    exact Ioc_subset_Icc_self
  have hne : ∀ z ∈ Metric.ball s (δ / 2), ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), z - (x : ℂ) ≠ 0 :=
    fun z hz x hx ↦ norm_pos_iff.1 ((half_pos hδ0).trans_le (hfar z hz x hx))
  have hcont := hm.continuous
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x ↦ (m x : ℂ) / (z - x)) (F' := fun z x ↦ -(m x : ℂ) / (z - x) ^ 2)
    (bound := fun x ↦ m x / (δ / 2) ^ 2) (Metric.ball_mem_nhds s (half_pos hδ0))
    (Eventually.of_forall fun z ↦ ?_) (hm.intervalIntegrable_div hs) ?_ ?_ ?_ ?_).2
      |>.differentiableAt
  · exact ((continuous_ofReal.comp hcont).measurable.div
      (measurable_const.sub continuous_ofReal.measurable)).aestronglyMeasurable
  · exact ((continuous_ofReal.comp hcont).measurable.neg.div
      ((measurable_const.sub continuous_ofReal.measurable).pow_const 2)).aestronglyMeasurable
  · refine ae_of_all _ fun x hx z hz ↦ ?_
    rw [norm_div, norm_neg, norm_pow, norm_real, Real.norm_of_nonneg (hm.nonneg x)]
    exact div_le_div_of_nonneg_left (hm.nonneg x) (by positivity)
      (pow_le_pow_left₀ (by positivity) (hfar z hz x (hsub hx)) 2)
  · exact (hcont.div_const _).intervalIntegrable _ _
  · refine ae_of_all _ fun x hx z hz ↦ ?_
    refine ((hasDerivAt_const z (m x : ℂ)).fun_div ((hasDerivAt_id z).sub_const (x : ℂ))
      (hne z hz x (hsub hx))).congr_deriv ?_
    simp

/-- The Poisson integral of a density is nonnegative. -/
theorem poisson_nonneg (s : ℂ) : 0 ≤ poisson m s :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ mul_nonneg (hm.nonneg _) (by positivity))

end IsDensity

end HBFunction
