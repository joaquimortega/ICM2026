/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.Defs
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Fourier–Laplace transforms of test functions

The class `IsTest` of the smooth functions with compact support in `(-π, π)`, and the entire
functions `fourierLaplace g z = ∫ g(ξ) e^{-izξ} dξ`. They are used as test functions in the
characterizations of the zeros of `φ₁`.
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology FourierTransform SchwartzMap
open PointEval

namespace HBFunction

/-- A smooth function with compact support in `(-π, π)`. -/
def IsTest (g : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ioo (-Real.pi) Real.pi

/-- The function `z ↦ ∫ g(ξ) e^{-izξ} dξ`. -/
noncomputable def fourierLaplace (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ ξ : ℝ, cexp (-(I * z * ξ)) * g ξ

variable {g h : ℝ → ℂ}

namespace IsTest

theorem continuous (hg : IsTest g) : Continuous g := hg.1.continuous

theorem integrable (hg : IsTest g) : Integrable g :=
  hg.continuous.integrable_of_hasCompactSupport hg.2.1

theorem eq_zero (hg : IsTest g) {ξ : ℝ} (hξ : Real.pi ≤ |ξ|) : g ξ = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
  exact (abs_lt.2 (hg.2.2 h)).not_ge hξ

theorem deriv (hg : IsTest g) : IsTest (deriv g) :=
  ⟨(contDiff_infty_iff_deriv.1 hg.1).2, hg.2.1.deriv,
    (tsupport_deriv_subset (𝕜 := ℝ) (f := g)).trans hg.2.2⟩

theorem mul_left (hg : IsTest g) (hh : ContDiff ℝ (⊤ : ℕ∞) h) : IsTest (fun ξ ↦ h ξ * g ξ) :=
  ⟨hh.mul hg.1, hg.2.1.mul_left, (tsupport_mul_subset_right (f := h) (g := g)).trans hg.2.2⟩

theorem mul_I (hg : IsTest g) : IsTest (fun ξ ↦ -(I * ξ) * g ξ) :=
  hg.mul_left ((contDiff_const.mul ofRealCLM.contDiff).neg)

theorem integrable_exp_mul (hg : IsTest g) (z : ℂ) :
    Integrable (fun ξ : ℝ ↦ cexp (-(I * z * ξ)) * g ξ) := by
  have := hg.continuous
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) hg.2.1.mul_left

theorem norm_exp_mul_le (hg : IsTest g) (z : ℂ) (ξ : ℝ) :
    ‖cexp (-(I * z * ξ)) * g ξ‖ ≤ Real.exp (Real.pi * |z.im|) * ‖g ξ‖ := by
  rcases le_or_gt Real.pi |ξ| with hξ | hξ
  · simp [hg.eq_zero hξ]
  rw [norm_mul, norm_exp]
  gcongr
  have : (-(I * z * ξ)).re = z.im * ξ := by simp
  rw [this, mul_comm Real.pi]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  gcongr

theorem norm_fourierLaplace_le (hg : IsTest g) (z : ℂ) :
    ‖fourierLaplace g z‖ ≤ Real.exp (Real.pi * |z.im|) * ∫ ξ, ‖g ξ‖ := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hg.integrable.norm.const_mul _)
    (.of_forall (hg.norm_exp_mul_le z))

theorem hasDerivAt_fourierLaplace (hg : IsTest g) (z : ℂ) :
    HasDerivAt (fourierLaplace g) (fourierLaplace (fun ξ ↦ -(I * ξ) * g ξ) z) z := by
  have hg' := hg.mul_I
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w (ξ : ℝ) ↦ cexp (-(I * w * ξ)) * g ξ)
    (F' := fun w (ξ : ℝ) ↦ cexp (-(I * w * ξ)) * (-(I * ξ) * g ξ))
    (bound := fun ξ ↦ Real.exp (Real.pi * (|z.im| + 1)) * ‖-(I * ξ) * g ξ‖)
    (Metric.ball_mem_nhds z one_pos)
    (.of_forall fun w ↦ (hg.integrable_exp_mul w).aestronglyMeasurable)
    (hg.integrable_exp_mul z) (hg'.integrable_exp_mul z).aestronglyMeasurable
    (.of_forall fun ξ w hw ↦ ?_) (hg'.integrable.norm.const_mul _)
    (.of_forall fun ξ w _ ↦ ?_)).2
  · refine (hg'.norm_exp_mul_le w ξ).trans ?_
    gcongr
    have h1 : |w.im - z.im| ≤ 1 := by
      rw [← sub_im]
      exact (abs_im_le_norm _).trans (by simpa [dist_eq_norm] using (Metric.mem_ball.1 hw).le)
    linarith [abs_sub_abs_le_abs_sub w.im z.im]
  · have h1 : HasDerivAt (fun w : ℂ ↦ -(I * w * ξ)) (-(I * ξ)) w := by
      simpa using (((hasDerivAt_id w).const_mul I).mul_const (ξ : ℂ)).fun_neg
    convert h1.cexp.mul_const (g ξ) using 1
    ring

theorem differentiable_fourierLaplace (hg : IsTest g) : Differentiable ℂ (fourierLaplace g) :=
  fun z ↦ (hg.hasDerivAt_fourierLaplace z).differentiableAt

theorem deriv_fourierLaplace (hg : IsTest g) :
    _root_.deriv (fourierLaplace g) = fourierLaplace (fun ξ ↦ -(I * ξ) * g ξ) :=
  funext fun z ↦ (hg.hasDerivAt_fourierLaplace z).deriv

/-- Integration by parts. -/
theorem fourierLaplace_deriv (hg : IsTest g) (z : ℂ) :
    fourierLaplace (_root_.deriv g) z = I * z * fourierLaplace g z := by
  have hd : ∀ ξ : ℝ, HasDerivAt (fun ξ : ℝ ↦ cexp (-(I * z * ξ)) * g ξ)
      (-(I * z) * (cexp (-(I * z * ξ)) * g ξ) + cexp (-(I * z * ξ)) * _root_.deriv g ξ) ξ := by
    intro ξ
    have h1 : HasDerivAt (fun ξ : ℝ ↦ -(I * z * ξ)) (-(I * z)) ξ := by
      simpa using (((hasDerivAt_id ξ).ofReal_comp).const_mul (I * z)).fun_neg
    have h2 : HasDerivAt g (_root_.deriv g ξ) ξ :=
      (hg.1.differentiable (by simp) ξ).hasDerivAt
    convert h1.cexp.mul h2 using 1
    ring
  have h1 := (hg.integrable_exp_mul z).const_mul (-(I * z))
  have h2 := hg.deriv.integrable_exp_mul z
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (h1.add h2) (hg.integrable_exp_mul z)
  rw [integral_add h1 h2, integral_const_mul] at h
  unfold fourierLaplace
  linear_combination h

theorem norm_fourierLaplace_mul_sq_le (hg : IsTest g) (z : ℂ) :
    ‖fourierLaplace g z‖ * ‖z‖ ^ 2 ≤
      Real.exp (Real.pi * |z.im|) * ∫ ξ, ‖_root_.deriv (_root_.deriv g) ξ‖ := by
  have h := hg.deriv.deriv.norm_fourierLaplace_le z
  rw [hg.deriv.fourierLaplace_deriv, hg.fourierLaplace_deriv] at h
  simp only [norm_mul, norm_I, one_mul] at h
  exact le_of_eq_of_le (by ring) h

/-- Decay on the real line. -/
theorem exists_norm_fourierLaplace_le (hg : IsTest g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, ‖fourierLaplace g x‖ ≤ K / (1 + x ^ 2) := by
  refine ⟨(∫ ξ, ‖g ξ‖) + ∫ ξ, ‖_root_.deriv (_root_.deriv g) ξ‖,
    add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _),
    fun x ↦ ?_⟩
  have h1 := hg.norm_fourierLaplace_le x
  have h2 := hg.norm_fourierLaplace_mul_sq_le x
  simp only [ofReal_im, abs_zero, mul_zero, Real.exp_zero, one_mul, norm_real,
    Real.norm_eq_abs, sq_abs] at h1 h2
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem fourierLaplace_mem_PW (hg : IsTest g) : fourierLaplace g ∈ PW 1 := by
  refine ⟨hg.differentiable_fourierLaplace,
    AnalysisToolkit.isExpTypeLE_of_norm_le_im (C := ∫ ξ, ‖g ξ‖) Real.pi_nonneg fun z ↦ ?_, ?_⟩
  · exact (hg.norm_fourierLaplace_le z).trans_eq (mul_comm _ _)
  · rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    obtain ⟨K, -, hK⟩ := hg.exists_norm_fourierLaplace_le
    refine (integrable_inv_one_add_sq.const_mul K).mono'
      (hg.differentiable_fourierLaplace.continuous.comp continuous_ofReal).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    exact (hK x).trans_eq (div_eq_mul_inv _ _)

/-- The difference of `F` at `t` and `-t` is an integral against `sin (t ξ)`. -/
theorem fourierLaplace_sub_neg (hg : IsTest g) (t : ℝ) :
    fourierLaplace g t - fourierLaplace g (-t) =
      -(2 * I) * ∫ ξ : ℝ, (Real.sin (t * ξ) : ℂ) * g ξ := by
  unfold fourierLaplace
  rw [← integral_sub (hg.integrable_exp_mul _) (hg.integrable_exp_mul _), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have h1 : -(I * (t : ℂ) * ξ) = -((t * ξ : ℝ) : ℂ) * I := by push_cast; ring
  have h2 : -(I * -(t : ℂ) * ξ) = ((t * ξ : ℝ) : ℂ) * I := by push_cast; ring
  simp only [h1, h2, ofReal_sin, exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

/-- The value of the derivative at `0`. -/
theorem deriv_fourierLaplace_zero (hg : IsTest g) :
    _root_.deriv (fourierLaplace g) 0 = -I * ∫ ξ : ℝ, (ξ : ℂ) * g ξ := by
  rw [hg.deriv_fourierLaplace, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
  ring

/-- A dilation of the density. -/
theorem comp_div (hg : IsTest g) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsTest (fun ξ ↦ g (ξ / ε)) := by
  have hsub : tsupport (fun ξ ↦ g (ξ / ε)) ⊆ (fun ξ ↦ ε * ξ) '' tsupport g := by
    have hc : IsClosed ((fun ξ ↦ ε * ξ) '' tsupport g) :=
      (hg.2.1.image (continuous_const_mul ε)).isClosed
    refine closure_minimal (fun ξ hξ ↦ ?_) hc
    exact ⟨ξ / ε, subset_tsupport g hξ, by field_simp⟩
  refine ⟨hg.1.comp (contDiff_id.div_const ε), ?_, hsub.trans ?_⟩
  · exact IsCompact.of_isClosed_subset (hg.2.1.image (continuous_const_mul ε))
      (isClosed_tsupport _) hsub
  · rintro _ ⟨x, hx, rfl⟩
    have h := abs_lt.2 (hg.2.2 hx)
    refine abs_lt.1 ?_
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_of_le_one_left (abs_nonneg x) hε1).trans_lt h

theorem fourierLaplace_comp_div {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    fourierLaplace (fun ξ ↦ g (ξ / ε)) z = ε * fourierLaplace g (ε * z) := by
  unfold fourierLaplace
  have h := Measure.integral_comp_div (fun η : ℝ ↦ cexp (-(I * (ε * z) * η)) * g η) ε
  rw [abs_of_pos hε, real_smul] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε.ne'
  have : I * (ε * z) * ((ξ / ε : ℝ) : ℂ) = I * z * ξ := by
    push_cast
    field_simp
  simp only [this]

theorem sub (hg : IsTest g) (hh : IsTest h) : IsTest (g - h) := by
  refine ⟨hg.1.sub hh.1, hg.2.1.sub hh.2.1, ?_⟩
  refine (closure_mono (Function.support_sub g h)).trans ?_
  rw [closure_union]
  exact union_subset hg.2.2 hh.2.2

theorem fourierLaplace_sub (hg : IsTest g) (hh : IsTest h) (z : ℂ) :
    fourierLaplace (g - h) z = fourierLaplace g z - fourierLaplace h z := by
  unfold fourierLaplace
  rw [← integral_sub (hg.integrable_exp_mul z) (hh.integrable_exp_mul z)]
  simp only [Pi.sub_apply, mul_sub]

end IsTest

/-- The average `∫₀¹ F(sξ) ds` of a smooth function is smooth (used for Hadamard's lemma). -/
private theorem contDiff_integral_comp_mul {F : ℝ → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (fun ξ : ℝ ↦ ∫ s in (0 : ℝ)..1, F (s * ξ)) := by
  set H : ℕ → ℝ → ℂ := fun n ξ ↦ ∫ s in (0 : ℝ)..1, (s : ℂ) ^ n * iteratedDeriv n F (s * ξ)
  have hc : ∀ n : ℕ, Continuous (iteratedDeriv n F) := fun n ↦
    hF.continuous_iteratedDeriv n (WithTop.coe_le_coe.2 le_top)
  have hd : ∀ (n : ℕ) (x : ℝ), HasDerivAt (iteratedDeriv n F) (iteratedDeriv (n + 1) F x) x := by
    intro n x
    rw [iteratedDeriv_succ]
    exact ((hF.differentiable_iteratedDeriv n
      (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top n))) x).hasDerivAt
  have hH : ∀ (n : ℕ) (x : ℝ), HasDerivAt (H n) (H (n + 1) x) x := by
    intro n x
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(|x| + 1)) (b := |x| + 1)).exists_bound_of_continuousOn
      (hc (n + 1)).continuousOn
    have hcont : ∀ (m : ℕ) (y : ℝ),
        Continuous fun s : ℝ ↦ (s : ℂ) ^ m * iteratedDeriv m F (s * y) := fun m y ↦
      (continuous_ofReal.pow m).mul ((hc m).comp (continuous_mul_const y))
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y s ↦ (s : ℂ) ^ n * iteratedDeriv n F (s * y))
      (F' := fun y s ↦ (s : ℂ) ^ (n + 1) * iteratedDeriv (n + 1) F (s * y))
      (bound := fun _ ↦ M) (Metric.ball_mem_nhds x one_pos)
      (.of_forall fun y ↦ (hcont n y).aestronglyMeasurable) ((hcont n x).intervalIntegrable _ _)
      (hcont (n + 1) x).aestronglyMeasurable (.of_forall fun s hs y hy ↦ ?_)
      intervalIntegrable_const (.of_forall fun s _ y _ ↦ ?_)).2
    · rw [uIoc_of_le zero_le_one] at hs
      have hs1 : |s| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2
      have hy1 : |y| ≤ |x| + 1 := by
        have : |y - x| < 1 := by simpa [Real.dist_eq] using hy
        linarith [abs_sub_abs_le_abs_sub y x]
      have hsy : s * y ∈ Icc (-(|x| + 1)) (|x| + 1) := by
        refine abs_le.1 ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans hy1
      rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hs1)).trans
        (hM _ hsy)
    · have h1 : HasDerivAt (fun y : ℝ ↦ s * y) s y := by
        simpa using (hasDerivAt_id y).const_mul s
      have h2 := ((hd n (s * y)).scomp y h1).const_mul ((s : ℂ) ^ n)
      refine h2.congr_deriv ?_
      rw [real_smul]
      ring
  have key : ∀ (m n : ℕ), ContDiff ℝ m (H n) := by
    intro m
    induction m with
    | zero =>
      intro n
      exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x ↦ (hH n x).continuousAt)
    | succ m ih =>
      intro n
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hH n x).differentiableAt, by simp, ?_⟩
      rw [show deriv (H n) = H (n + 1) from funext fun x ↦ (hH n x).deriv]
      exact ih (n + 1)
  have h0 : H 0 = fun ξ : ℝ ↦ ∫ s in (0 : ℝ)..1, F (s * ξ) := by
    funext ξ
    simp [H]
  rw [← h0]
  exact contDiff_infty.2 fun m ↦ key m 0

/-- A test function which vanishes at `0` is `-iξ` times a test function. -/
theorem IsTest.exists_eq_mul (hg : IsTest g) (h0 : g 0 = 0) :
    ∃ k : ℝ → ℂ, IsTest k ∧ (fun ξ : ℝ ↦ -(I * ξ) * k ξ) = g := by
  set k : ℝ → ℂ := fun ξ ↦ I * ∫ s in (0 : ℝ)..1, _root_.deriv g (s * ξ) with hk
  have hmul : (fun ξ : ℝ ↦ -(I * ξ) * k ξ) = g := by
    funext ξ
    have h1 : ∫ s in (0 : ℝ)..1, (ξ : ℂ) * _root_.deriv g (s * ξ) = g ξ := by
      have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ g (s * ξ))
          ((ξ : ℂ) * _root_.deriv g (s * ξ)) s := by
        intro s
        have h2 : HasDerivAt (fun s : ℝ ↦ s * ξ) ξ s := by
          simpa using (hasDerivAt_id s).mul_const ξ
        exact ((hg.1.differentiable (by simp) (s * ξ)).hasDerivAt).scomp s h2
      have hc : Continuous fun s : ℝ ↦ (ξ : ℂ) * _root_.deriv g (s * ξ) :=
        continuous_const.mul (hg.deriv.continuous.comp (continuous_mul_const ξ))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (hc.intervalIntegrable _ _)]
      simp [h0]
    rw [intervalIntegral.integral_const_mul] at h1
    simp only [hk]
    linear_combination h1 - (ξ : ℂ) * (∫ s in (0 : ℝ)..1, _root_.deriv g (s * ξ)) * I_mul_I
  have hsub : tsupport k ⊆ insert 0 (tsupport g) := by
    refine closure_minimal (fun ξ hξ ↦ ?_) ?_
    · rcases eq_or_ne ξ 0 with rfl | hξ0
      · exact mem_insert _ _
      refine mem_insert_of_mem _ (subset_tsupport g ?_)
      intro h
      rw [← hmul] at h
      have : -(I * (ξ : ℂ)) ≠ 0 := by simp [hξ0]
      exact hξ ((mul_eq_zero.1 h).resolve_left this)
    · rw [insert_eq]
      exact isClosed_singleton.union (isClosed_tsupport g)
  refine ⟨k, ⟨contDiff_const.mul (contDiff_integral_comp_mul hg.deriv.1), ?_, ?_⟩, hmul⟩
  · exact IsCompact.of_isClosed_subset (hg.2.1.insert 0) (isClosed_tsupport _) hsub
  · exact hsub.trans (insert_subset ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩ hg.2.2)

/-- A Schwartz function with spectrum in `(-1/2, 1/2)` is the transform of a test function. -/
theorem exists_isTest_fourierLaplace_eq (s : 𝓢(ℝ, ℂ))
    (hs : tsupport (𝓕 (s : ℝ → ℂ)) ⊆ Ioo (-(1 / 2)) (1 / 2)) :
    ∃ g : ℝ → ℂ, IsTest g ∧ ∀ x : ℝ, fourierLaplace g x = s x := by
  have := Real.pi_pos
  set c : ℝ := -(2 * Real.pi)⁻¹ with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact neg_ne_zero.2 (inv_ne_zero (by positivity))
  set S : ℝ → ℂ := 𝓕 (s : ℝ → ℂ)
  have hSs : ContDiff ℝ (⊤ : ℕ∞) S := by
    have : S = ((𝓕 s : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := (fourier_coe s).symm ▸ rfl
    rw [this]
    exact (𝓕 s : 𝓢(ℝ, ℂ)).smooth _
  have hScs : HasCompactSupport S :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
      (hs.trans Ioo_subset_Icc_self)
  set g : ℝ → ℂ := fun ξ ↦ ((2 * Real.pi)⁻¹ : ℝ) * S (c * ξ) with hg
  have hsub : tsupport g ⊆ (fun ξ ↦ c * ξ) ⁻¹' tsupport S :=
    (tsupport_mul_subset_right (f := fun _ : ℝ ↦ (((2 * Real.pi)⁻¹ : ℝ) : ℂ))).trans
      (tsupport_comp_subset_preimage S (continuous_const_mul c))
  have hgt : IsTest g := by
    refine ⟨contDiff_const.mul (hSs.comp (contDiff_const.mul contDiff_id)), ?_, hsub.trans ?_⟩
    · exact (hScs.comp_homeomorph (Homeomorph.mulLeft₀ c hc0)).mul_left
    · intro ξ hξ
      have h := abs_lt.2 (hs hξ)
      rw [abs_mul, hc, abs_neg, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        inv_mul_lt_iff₀ (by positivity)] at h
      exact abs_lt.1 (h.trans_eq (by ring))
  refine ⟨g, hgt, fun x ↦ ?_⟩
  have hinv : 𝓕⁻ S x = s x := by
    have hi : Integrable S := hSs.continuous.integrable_of_hasCompactSupport hScs
    exact congrFun (s.continuous.fourierInv_fourier_eq s.integrable hi) x
  rw [← hinv, Real.fourierInv_eq']
  have h := Measure.integral_comp_mul_left
    (fun η : ℝ ↦ cexp (((2 * Real.pi * inner ℝ η x : ℝ) : ℂ) * I) * S η) c
  have habs : |c⁻¹| = 2 * Real.pi := by
    rw [hc, inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity)]
  rw [habs, real_smul] at h
  have h2 : fourierLaplace g x = ((2 * Real.pi)⁻¹ : ℝ) *
      ∫ ξ : ℝ, cexp (((2 * Real.pi * inner ℝ (c * ξ) x : ℝ) : ℂ) * I) * S (c * ξ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    have e : (2 * Real.pi * inner ℝ (c * ξ) x : ℝ) = -(x * ξ) := by
      rw [RCLike.inner_apply, conj_trivial, hc]
      field_simp
    have e' : ((-(x * ξ) : ℝ) : ℂ) * I = -(I * x * ξ) := by push_cast; ring
    simp only [hg, e, e']
    ring
  have e1 : ∀ v : ℝ, cexp (((2 * Real.pi * inner ℝ v x : ℝ) : ℂ) * I) • S v =
      cexp (((2 * Real.pi * inner ℝ v x : ℝ) : ℂ) * I) * S v := fun _ ↦ smul_eq_mul _ _
  simp only [e1]
  rw [h2, h, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ (by positivity), ofReal_one, one_mul]

end HBFunction
