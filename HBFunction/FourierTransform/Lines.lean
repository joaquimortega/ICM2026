/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Fourier.Inversion

/-!
# Integrals on horizontal lines

The integrals on horizontal lines used for the Fourier transform of `φ₁`.
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology

namespace HBFunction

/-- A continuous function which is `O(1/(1+x²))` is integrable. -/
lemma integrable_of_norm_le_inv_one_add_sq {g : ℝ → ℂ} {C : ℝ} (hg : Continuous g)
    (h : ∀ x, ‖g x‖ ≤ C / (1 + x ^ 2)) : Integrable g :=
  (integrable_inv_one_add_sq.const_mul C).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (h x).trans_eq (div_eq_mul_inv _ _))

/-- Cauchy's theorem: the line of integration of an entire function with decay in a strip
can be moved. -/
lemma integral_horizontal_eq_of_bound {G : ℂ → ℂ} {C Y : ℝ} (hG : Differentiable ℂ G)
    (hY : 0 ≤ Y) (h : ∀ x y : ℝ, y ∈ Icc 0 Y → ‖G (x + y * I)‖ ≤ C / (1 + x ^ 2)) :
    ∫ x : ℝ, G (x + Y * I) = ∫ x : ℝ, G x := by
  have hc : ∀ y : ℝ, Continuous fun x : ℝ ↦ G (x + y * I) := fun y ↦
    hG.continuous.comp (by fun_prop)
  have hi : ∀ y ∈ Icc 0 Y, Integrable fun x : ℝ ↦ G (x + y * I) := fun y hy ↦
    integrable_of_norm_le_inv_one_add_sq (hc y) fun x ↦ h x y hy
  have h0 := hi 0 ⟨le_rfl, hY⟩
  have hY' := hi Y ⟨hY, le_rfl⟩
  simp only [ofReal_zero, zero_mul, add_zero] at h0
  -- the vertical sides
  have hv : ∀ s : ℝ → ℝ, (∀ T, s T ^ 2 = T ^ 2) →
      Tendsto (fun T : ℝ ↦ ∫ y in (0 : ℝ)..Y, G (s T + y * I)) atTop (𝓝 0) := by
    intro s hs
    refine squeeze_zero_norm (a := fun T : ℝ ↦ C / (1 + T ^ 2) * |Y - 0|) (fun T ↦ ?_) ?_
    · refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [uIoc_of_le hY] at hy
      exact (h (s T) y ⟨hy.1.le, hy.2⟩).trans_eq (by rw [hs])
    · have : Tendsto (fun T : ℝ ↦ 1 + T ^ 2) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
      simpa using (this.const_div_atTop C).mul_const |Y - 0|
  have hrect : ∀ T : ℝ, (∫ x in (-T)..T, G (x + Y * I)) = (∫ x in (-T)..T, G x) +
      I • (∫ y in (0 : ℝ)..Y, G (T + y * I)) -
      I • (∫ y in (0 : ℝ)..Y, G ((-T : ℝ) + y * I)) := by
    intro T
    have := integral_boundary_rect_eq_zero_of_differentiableOn G ((-T : ℝ) : ℂ) (T + Y * I)
      hG.differentiableOn
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, ofReal_zero, zero_mul] at this
    linear_combination (norm := abel) -this
  have h1 := intervalIntegral_tendsto_integral hY' tendsto_neg_atTop_atBot tendsto_id
  have h2 := intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id
  have h3 := (h2.add ((hv (fun T ↦ T) fun _ ↦ rfl).const_smul I)).sub
    ((hv (fun T ↦ -T) fun T ↦ by ring).const_smul I)
  simp only [smul_zero, add_zero, sub_zero, id] at h3
  exact tendsto_nhds_unique h1 (h3.congr fun T ↦ (hrect T).symm)

/-! ### The integrals on a horizontal line -/

/-- `∫_0^∞ s^n e^(-ws) ds = n!/w^(n+1)` for `Re w > 0`. -/
lemma integral_pow_mul_exp_Ioi {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ n * cexp (-(w * s))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ n * cexp (-(w * s)) = n.factorial / w ^ (n + 1) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hint : ∀ n : ℕ, IntegrableOn (fun s : ℝ ↦ (s : ℂ) ^ n * cexp (-(w * s))) (Ioi 0) := by
    intro n
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := n) (p := 1) (b := w.re)
      (by have := n.cast_nonneg (α := ℝ); linarith) one_pos hw
    refine Integrable.mono' h (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (le_of_lt hs), norm_exp,
      Real.rpow_natCast, Real.rpow_one]
    simp
  refine ⟨hint n, ?_⟩
  induction n with
  | zero =>
    have := integral_exp_mul_complex_Ioi (a := -w) (by simpa using hw) 0
    simp only [neg_mul, ofReal_zero, mul_zero, exp_zero] at this
    simp [this, neg_div_neg_eq]
  | succ n ih =>
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (n + 1))
        ((n + 1) * (s : ℂ) ^ n) s := fun s ↦ by
      simpa using (hasDerivAt_pow (n + 1) (s : ℂ)).comp_ofReal
    have he : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ -cexp (-(w * s)) / w) (cexp (-(w * s))) s := by
      intro s
      have := (((hasDerivAt_id (s : ℂ)).const_mul w).neg.cexp.neg.div_const w).comp_ofReal
      simp only [id, mul_one, Pi.neg_apply] at this
      refine this.congr_deriv ?_
      field_simp
    have h0 : Tendsto (fun s : ℝ ↦ (s : ℂ) ^ (n + 1) * (-cexp (-(w * s)) / w))
        (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun s : ℝ ↦ (s : ℂ) ^ (n + 1) * (-cexp (-(w * s)) / w) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have hinf : Tendsto (fun s : ℝ ↦ (s : ℂ) ^ (n + 1) * (-cexp (-(w * s)) / w))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n + 1 : ℕ) w.re hw).div_const ‖w‖
      rw [zero_div] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with s hs
      rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hs, norm_div, norm_neg, norm_exp,
        Real.rpow_natCast, mul_div_assoc]
      simp
    have hp := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ))
      (u := fun s : ℝ ↦ (s : ℂ) ^ (n + 1)) (v := fun s : ℝ ↦ -cexp (-(w * s)) / w)
      (u' := fun s : ℝ ↦ (n + 1) * (s : ℂ) ^ n) (v' := fun s : ℝ ↦ cexp (-(w * s)))
      (fun s _ ↦ hd s) (fun s _ ↦ he s) (hint (n + 1))
      (IntegrableOn.congr_fun ((hint n).const_mul (-(n + 1) / w))
        (fun s _ ↦ by simp only [Pi.mul_apply]; ring) measurableSet_Ioi) h0 hinf
    have heq : ∀ s : ℝ, (n + 1) * (s : ℂ) ^ n * (-cexp (-(w * s)) / w) =
        -(n + 1) / w * ((s : ℂ) ^ n * cexp (-(w * s))) := fun s ↦ by ring
    simp only [heq, integral_const_mul, ih, sub_zero, zero_sub] at hp
    rw [hp, Nat.factorial_succ]
    push_cast
    field_simp
    ring

private lemma one_add_sq_le_norm_pow {Y : ℝ} (hY : 0 < Y) (n : ℕ) (x : ℝ) :
    Y ^ n * min 1 (Y ^ 2) * (1 + x ^ 2) ≤ ‖(x : ℂ) + Y * I‖ ^ (n + 2) := by
  have h2 : ‖(x : ℂ) + Y * I‖ ^ 2 = x ^ 2 + Y ^ 2 := by
    rw [Complex.sq_norm, normSq_add_mul_I]
  have hYle : Y ≤ ‖(x : ℂ) + Y * I‖ := by
    have := abs_im_le_norm ((x : ℂ) + Y * I)
    simpa [abs_of_pos hY] using this
  rw [pow_add, h2, mul_assoc]
  refine mul_le_mul (pow_le_pow_left₀ hY.le hYle n) ?_ (by positivity) (by positivity)
  have h1 := min_le_left 1 (Y ^ 2)
  have h3 := min_le_right 1 (Y ^ 2)
  nlinarith [sq_nonneg x]

/-- A point of the upper half-plane is not zero. -/
lemma add_mul_I_ne_zero {Y : ℝ} (hY : 0 < Y) (x : ℝ) : (x : ℂ) + Y * I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [hY.ne'] at this

/-- A bound for `|z|^(-(n+2))` on a horizontal line. -/
lemma norm_inv_pow_le {Y : ℝ} (hY : 0 < Y) (n : ℕ) (x : ℝ) :
    (‖(x : ℂ) + Y * I‖ ^ (n + 2))⁻¹ ≤ (min 1 (Y ^ 2))⁻¹ / (1 + x ^ 2) * (Y ^ n)⁻¹ := by
  have : 0 < min 1 (Y ^ 2) := lt_min one_pos (by positivity)
  refine (inv_anti₀ (by positivity) (one_add_sq_le_norm_pow hY n x)).trans_eq ?_
  rw [mul_inv, mul_inv]
  ring

/-- `e^(-ilz) / z^(n+2)` is integrable on a horizontal line of the upper half-plane. -/
lemma integrable_exp_div_pow {l Y : ℝ} (hY : 0 < Y) (n : ℕ) :
    Integrable fun x : ℝ ↦ cexp (-(I * l * (x + Y * I))) / ((x : ℂ) + Y * I) ^ (n + 2) := by
  refine integrable_of_norm_le_inv_one_add_sq
    (C := Real.exp (l * Y) * (min 1 (Y ^ 2))⁻¹ * (Y ^ n)⁻¹) ?_ fun x ↦ ?_
  · exact Continuous.div (by fun_prop) (by fun_prop)
      fun x ↦ pow_ne_zero _ (add_mul_I_ne_zero hY x)
  · rw [norm_div, norm_pow, norm_exp, div_eq_mul_inv]
    have hre : (-(I * l * (x + Y * I))).re = l * Y := by simp
    rw [hre]
    refine (mul_le_mul_of_nonneg_left (norm_inv_pow_le hY n x) (Real.exp_pos _).le).trans_eq ?_
    ring

end HBFunction
