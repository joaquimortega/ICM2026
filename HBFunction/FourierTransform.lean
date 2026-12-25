/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.FunctionalEq
public import HBFunction.FourierTransform.Taylor
public import HBFunction.FourierTransform.Lines

/-!
# The Fourier transform of `φ₁`

The square of the functional equation of `Φ` writes `φ₁` on a horizontal line as the sum of two
series, whose integrals are computed term by term. This gives `φ̂₁(πξ) = h(ξ)` on `[-1, 1]`,
where `h` is an entire function of order `1/2`.
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open scoped FourierTransform
open PointEval HB

namespace HBFunction

variable {φ : ℂ → ℂ} {τ : ℕ → ℝ}

/-- The square of the functional equation:
`-4π 𝒞₁ z² φ₁(z) = e^{iπz} Φ²(1/(2πi 𝒞₁ z)) + e^{-iπz} Φ²(-1/(2πi 𝒞₁ z))`. -/
theorem square_functionalEq (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : z ≠ 0) :
    -(4 * Real.pi * C₁ * z ^ 2) * φ z =
      exp (I * Real.pi * z) * twistedProd τ (1 / (2 * Real.pi * I * C₁ * z)) ^ 2 +
        exp (-(I * Real.pi * z)) * twistedProd τ (-(1 / (2 * Real.pi * I * C₁ * z))) ^ 2 := by
  have ha := isAdmissible_of_isExtremal hφ hτ
  have hF := solvesFunctionalEq_twistedProd hφ hτ
  have h1 := hF z hz
  have h2 := hF (-z) (neg_ne_zero.2 hz)
  have hneg : 1 / (2 * Real.pi * I * C₁ * -z) = -(1 / (2 * Real.pi * I * C₁ * z)) := by
    rw [mul_neg, div_neg]
  rw [hneg, neg_neg] at h2
  rw [← zeroProd_eq_of_isExtremal hφ hτ, ha.zeroProd_eq]
  set X := twistedProd τ (1 / (2 * Real.pi * I * C₁ * z))
  set Y := twistedProd τ (-(1 / (2 * Real.pi * I * C₁ * z)))
  set a := exp (I * Real.pi / 2 * z) with haa
  set w := exp (I * Real.pi / 4) with hw
  have hC : 0 < C₁ := C₁_pos
  have hsq : ((√(Real.pi * C₁) : ℝ) : ℂ) ^ 2 = Real.pi * C₁ := by
    rw [← ofReal_pow, Real.sq_sqrt (mul_nonneg Real.pi_pos.le hC.le), ofReal_mul]
  have hs0 : ((√(Real.pi * C₁) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (mul_pos Real.pi_pos hC))
  have ha0 : a ≠ 0 := exp_ne_zero _
  have hw0 : w ≠ 0 := exp_ne_zero _
  have hw2 : w ^ 2 = I := by
    rw [hw, ← Complex.exp_natCast_mul]
    convert exp_pi_div_two_mul_I using 2
    push_cast
    ring
  have e1 : exp (-(I * Real.pi / 4) + I * Real.pi / 2 * z) = w⁻¹ * a := by
    rw [Complex.exp_add, Complex.exp_neg]
  have e2 : exp (I * Real.pi / 4 - I * Real.pi / 2 * z) = w * a⁻¹ := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg]
  have e3 : exp (-(I * Real.pi / 4) + I * Real.pi / 2 * -z) = w⁻¹ * a⁻¹ := by
    rw [mul_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_neg]
  have e4 : exp (I * Real.pi / 4 - I * Real.pi / 2 * -z) = w * a := by
    rw [mul_neg, sub_neg_eq_add, Complex.exp_add]
  have e5 : exp (I * Real.pi * z) = a ^ 2 := by
    rw [haa, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have e6 : exp (1 / (4 * C₁ * -z)) = (exp (1 / (4 * C₁ * z)))⁻¹ := by
    rw [mul_neg, div_neg, Complex.exp_neg]
  rw [e1, e2] at h1
  rw [e3, e4, e6] at h2
  have hprod := congrArg₂ (· * ·) h1 h2
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (exp_ne_zero _), mul_one] at hprod
  rw [hprod, Complex.exp_neg, e5]
  field_simp
  rw [hsq, hw2]
  ring_nf
  rw [I_sq]
  ring

/-- The integral of `e^{-i l z} z^{-(n+2)}` on a horizontal line of the upper half-plane. -/
theorem integral_exp_div_pow {l Y : ℝ} (hY : 0 < Y) (n : ℕ) :
    ∫ x : ℝ, exp (-(I * l * (x + Y * I))) / ((x : ℂ) + Y * I) ^ (n + 2) =
      if 0 < l then -(2 * Real.pi * I) * (-(I * l)) ^ (n + 1) / (n + 1).factorial else 0 := by
  have hπ := Real.pi_pos
  set g : ℝ → ℂ := fun s ↦ ((max s 0 : ℝ) : ℂ) ^ (n + 1) * cexp (-(Y * s)) with hg
  have hgc : Continuous g := by fun_prop
  have hg0 : ∀ s ∉ Ioi (0 : ℝ), g s = 0 := fun s hs ↦ by
    simp [hg, max_eq_right (not_lt.mp hs)]
  have hgpos : ∀ s ∈ Ioi (0 : ℝ), g s = (s : ℂ) ^ (n + 1) * cexp (-(Y * s)) := fun s hs ↦ by
    simp [hg, max_eq_left (le_of_lt hs)]
  have hgi : Integrable g := by
    have h := (integral_pow_mul_exp_Ioi (w := Y) (by simpa using hY) (n + 1)).1
    exact (h.congr_fun (fun s hs ↦ (hgpos s hs).symm) measurableSet_Ioi)
      |>.integrable_of_forall_notMem_eq_zero hg0
  have hF : ∀ ξ : ℝ, 𝓕 g ξ = (n + 1).factorial / ((Y : ℂ) + 2 * Real.pi * ξ * I) ^ (n + 2) := by
    intro ξ
    have hw : 0 < ((Y : ℂ) + 2 * Real.pi * ξ * I).re := by simpa using hY
    rw [Real.fourier_real_eq_integral_exp_smul,
      ← (integral_pow_mul_exp_Ioi hw (n + 1)).2,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
        fun s hs ↦ by rw [hg0 s hs, smul_zero]]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    simp only [hgpos s hs, smul_eq_mul]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hsub : ∀ x : ℝ, (x : ℂ) + Y * I =
      I * ((Y : ℂ) + 2 * Real.pi * ((-(2 * Real.pi)⁻¹ * x : ℝ) : ℂ) * I) := by
    intro x
    have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    push_cast
    field_simp
    linear_combination x * I_sq
  have hFi : Integrable (𝓕 g) := by
    have h := (integrable_exp_div_pow (l := 0) hY n).norm.comp_mul_left'
      (R := -(2 * Real.pi)) (neg_ne_zero.2 (by positivity))
    refine (h.const_mul ((n + 1).factorial : ℝ)).mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
    · rw [funext hF]
      refine (Continuous.div (by fun_prop) (by fun_prop) fun ξ ↦ pow_ne_zero _ ?_
        ).aestronglyMeasurable
      intro h0
      have := congrArg Complex.re h0
      simp [hY.ne'] at this
    · have e : -(2 * Real.pi)⁻¹ * (-(2 * Real.pi) * ξ) = ξ := by field_simp
      rw [hF, hsub, e]
      simp [div_eq_mul_inv]
  have hinv := congrFun (hgc.fourierInv_fourier_eq hgi hFi) l
  rw [Real.fourierInv_eq'] at hinv
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, hF] at hinv
  have hcv := Measure.integral_comp_mul_left
    (fun ξ : ℝ ↦ cexp (↑(2 * Real.pi * (l * ξ)) * I) *
      ((n + 1).factorial / ((Y : ℂ) + 2 * Real.pi * ξ * I) ^ (n + 2))) (-(2 * Real.pi)⁻¹)
  rw [hinv, inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
    Complex.real_smul] at hcv
  have hJ : ∫ x : ℝ, exp (-(I * l * (x + Y * I))) / ((x : ℂ) + Y * I) ^ (n + 2) =
      cexp (l * Y) / I ^ (n + 2) / (n + 1).factorial * (((2 * Real.pi : ℝ) : ℂ) * g l) := by
    rw [← hcv, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hexp : cexp (-(I * l * (x + Y * I))) =
        cexp (l * Y) * cexp (↑(2 * Real.pi * (l * (-(2 * Real.pi)⁻¹ * x))) * I) := by
      rw [← Complex.exp_add]
      congr 1
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
      push_cast
      field_simp
      linear_combination -(l * Y : ℂ) * I_sq
    have hfac : ((n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    simp only
    rw [hexp, hsub x, mul_pow]
    field_simp
  rw [hJ]
  split_ifs with hl
  · rw [hgpos l hl]
    have hI : (I ^ (n + 2))⁻¹ = (-I) ^ (n + 1) * -I := by rw [← inv_pow, inv_I, pow_succ]
    have hexp : cexp (l * Y) * cexp (-(Y * l)) = 1 := by
      rw [← Complex.exp_add, mul_comm (Y : ℂ), add_neg_cancel, Complex.exp_zero]
    rw [show -(I * l) = -I * l by ring, mul_pow, div_eq_mul_inv (cexp _), hI]
    push_cast
    linear_combination
      (-(2 * (Real.pi : ℂ) * I * (-I) ^ (n + 1) * (l : ℂ) ^ (n + 1) / (n + 1).factorial)) * hexp
  · rw [hg0 l hl, mul_zero, mul_zero]

private lemma term_eq (f : ℂ → ℂ) (w : ℂ) (n : ℕ) :
    iteratedDeriv n f 0 / (n.factorial * (n + 1).factorial) * w ^ (n + 1) =
      taylorCoeff0 f n / (n + 1).factorial * w ^ (n + 1) := by
  rw [taylorCoeff0, div_div]

private lemma differentiable_sq_twistedProd (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    Differentiable ℂ fun w ↦ twistedProd τ w ^ 2 :=
  (isAdmissible_of_isExtremal hφ hτ).differentiable_twistedProd.pow 2

/-- The power series of `h` converges on `ℂ`. -/
theorem summable_fourierSeries (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (z : ℂ) :
    Summable fun n : ℕ ↦ iteratedDeriv n (fun w ↦ twistedProd τ w ^ 2) 0 /
      (n.factorial * (n + 1).factorial) * ((1 - z) / (2 * C₁)) ^ (n + 1) := by
  simp only [term_eq]
  refine Summable.of_norm ((summable_norm_taylorCoeff0_succ (differentiable_sq_twistedProd hφ hτ)
    (norm_nonneg ((1 - z) / (2 * C₁)))).congr fun n ↦ ?_)
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast]

private lemma fourierSeries_eq (Φ : ℂ → ℂ) (z : ℂ) :
    fourierSeries Φ z = Real.pi * ∑' n : ℕ,
      taylorCoeff0 (fun w ↦ Φ w ^ 2) n / (n + 1).factorial * ((1 - z) / (2 * C₁)) ^ (n + 1) := by
  simp only [fourierSeries, term_eq]

/-- The function `h` is entire. -/
theorem differentiable_fourierSeries (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    Differentiable ℂ (fourierSeries (twistedProd τ)) := by
  rw [funext (fourierSeries_eq (twistedProd τ))]
  exact ((differentiable_tsum_taylorCoeff0 (differentiable_sq_twistedProd hφ hτ)).comp
    (by fun_prop : Differentiable ℂ fun z : ℂ ↦ (1 - z) / (2 * C₁))).const_mul _

/-- `|z² φ₁(z)| = O(e^{π |Im z|})` away from the origin, hence everywhere the bound below. -/
private lemma exists_norm_le_exp_im (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    ∃ K : ℝ, ∀ z : ℂ, ‖φ z‖ ≤ K * Real.exp (Real.pi * |z.im|) / (1 + ‖z‖ ^ 2) := by
  have ha := isAdmissible_of_isExtremal hφ hτ
  have hπ := Real.pi_pos
  have hC : 0 < C₁ := C₁_pos
  have hφc : Continuous φ := by
    rw [← zeroProd_eq_of_isExtremal hφ hτ, funext ha.zeroProd_eq]
    exact ha.differentiable_twistedProd.continuous.mul
      (ha.differentiable_twistedProd.continuous.comp continuous_neg)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (2 * Real.pi * C₁)⁻¹).exists_bound_of_continuousOn
    ha.differentiable_twistedProd.continuous.continuousOn
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hφc.continuousOn
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 (by simp))
  set K₁ := M ^ 2 / (Real.pi * C₁) with hK₁
  have : 0 ≤ K₁ := by positivity
  refine ⟨max (2 * N) K₁, fun z ↦ ?_⟩
  have he : 1 ≤ Real.exp (Real.pi * |z.im|) := Real.one_le_exp (by positivity)
  rw [le_div_iff₀ (by positivity)]
  rcases le_total ‖z‖ 1 with hz | hz
  · have h1 := hN z (by simpa using hz)
    have h2 : 1 + ‖z‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg z]
    calc ‖φ z‖ * (1 + ‖z‖ ^ 2) ≤ N * 2 := by gcongr
      _ = 2 * N * 1 := by ring
      _ ≤ max (2 * N) K₁ * Real.exp (Real.pi * |z.im|) := by
        gcongr
        exact le_max_left _ _
  · have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hz)
    have hsmall : ‖1 / (2 * Real.pi * I * C₁ * z)‖ ≤ (2 * Real.pi * C₁)⁻¹ := by
      rw [norm_div, norm_one, one_div]
      refine inv_anti₀ (by positivity) ?_
      simp only [norm_mul, norm_I, norm_real, Real.norm_of_nonneg hπ.le,
        Real.norm_of_nonneg hC.le, Complex.norm_ofNat, mul_one]
      exact le_mul_of_one_le_right (by positivity) hz
    have hX := hM (1 / (2 * Real.pi * I * C₁ * z)) (by simpa only [mem_closedBall_zero_iff])
    have hY := hM (-(1 / (2 * Real.pi * I * C₁ * z)))
      (by simpa only [mem_closedBall_zero_iff, norm_neg])
    have hexp : ∀ s : ℂ, |s.re| = Real.pi * |z.im| → ‖exp s‖ ≤ Real.exp (Real.pi * |z.im|) :=
      fun s hs ↦ by
        rw [norm_exp, Real.exp_le_exp, ← hs]
        exact le_abs_self _
    have key : 4 * Real.pi * C₁ * ‖z‖ ^ 2 * ‖φ z‖ ≤
        2 * (Real.exp (Real.pi * |z.im|) * M ^ 2) := by
      have h := congrArg (‖·‖) (square_functionalEq hφ hτ hz0)
      simp only [norm_mul, norm_neg, norm_pow, norm_real, Real.norm_of_nonneg hπ.le,
        Real.norm_of_nonneg hC.le, Complex.norm_ofNat] at h
      rw [h, two_mul (Real.exp (Real.pi * |z.im|) * M ^ 2)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul, norm_pow] <;>
        gcongr <;> exact hexp _ (by simp [abs_of_pos hπ])
    have h2 : 1 + ‖z‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by nlinarith
    calc ‖φ z‖ * (1 + ‖z‖ ^ 2) ≤ ‖φ z‖ * (2 * ‖z‖ ^ 2) := by gcongr
      _ = (4 * Real.pi * C₁ * ‖z‖ ^ 2 * ‖φ z‖) / (2 * (Real.pi * C₁)) := by
        field_simp
        ring
      _ ≤ 2 * (Real.exp (Real.pi * |z.im|) * M ^ 2) / (2 * (Real.pi * C₁)) := by gcongr
      _ = K₁ * Real.exp (Real.pi * |z.im|) := by
        rw [hK₁]
        ring
      _ ≤ max (2 * N) K₁ * Real.exp (Real.pi * |z.im|) := by
        gcongr
        exact le_max_right _ _

/-- The integral of `e^{-ilz} G(b/z) z⁻²` on a horizontal line, term by term. -/
private lemma hasSum_integral_exp_comp_div {G : ℂ → ℂ} (hG : Differentiable ℂ G) {l Y : ℝ}
    (hl : 0 ≤ l) (hY : 0 < Y) (b : ℂ) :
    HasSum (fun n ↦ taylorCoeff0 G n * b ^ n *
        (-(2 * Real.pi * I) * (-(I * l)) ^ (n + 1) / (n + 1).factorial))
      (∫ x : ℝ, cexp (-(I * l * (x + Y * I))) * G (b / (x + Y * I)) / ((x : ℂ) + Y * I) ^ 2) := by
  set F : ℕ → ℝ → ℂ := fun n x ↦
    taylorCoeff0 G n * b ^ n *
      (cexp (-(I * l * (x + Y * I))) / ((x : ℂ) + Y * I) ^ (n + 2)) with hF
  have hFi : ∀ n, Integrable (F n) := fun n ↦ (integrable_exp_div_pow hY n).const_mul _
  have hbound : ∀ n x, ‖F n x‖ ≤ ‖taylorCoeff0 G n‖ * (‖b‖ / Y) ^ n *
      (Real.exp (l * Y) * (min 1 (Y ^ 2))⁻¹ * (1 + x ^ 2)⁻¹) := by
    intro n x
    have hre : (-(I * l * (x + Y * I))).re = l * Y := by simp
    simp only [hF]
    rw [norm_mul, norm_mul, norm_pow, norm_div, norm_pow, norm_exp, hre, div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_inv_pow_le hY n x)
      (Real.exp_pos _).le) (by positivity)).trans_eq ?_
    rw [div_pow]
    ring
  have hsum : Summable fun n ↦ ∫ x, ‖F n x‖ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun x ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_norm_taylorCoeff0 hG (R := ‖b‖ / Y) (by positivity)).mul_right
        (∫ x : ℝ, Real.exp (l * Y) * (min 1 (Y ^ 2))⁻¹ * (1 + x ^ 2)⁻¹))
    rw [← integral_const_mul]
    exact integral_mono (hFi n).norm ((integrable_inv_one_add_sq.const_mul _).const_mul _)
      (hbound n)
  have h := hasSum_integral_of_summable_integral_norm hFi hsum
  have hval : ∀ n, ∫ x, F n x =
      taylorCoeff0 G n * b ^ n *
        (-(2 * Real.pi * I) * (-(I * l)) ^ (n + 1) / (n + 1).factorial) := by
    intro n
    simp only [hF]
    rw [integral_const_mul, integral_exp_div_pow hY]
    split_ifs with h0
    · rfl
    · obtain rfl : l = 0 := le_antisymm (not_lt.1 h0) hl
      simp
  have hpt : ∀ x : ℝ, ∑' n, F n x =
      cexp (-(I * l * (x + Y * I))) * G (b / (x + Y * I)) / ((x : ℂ) + Y * I) ^ 2 := by
    intro x
    refine (((hasSum_taylorCoeff0 hG (b / (x + Y * I))).mul_left
      (cexp (-(I * l * (x + Y * I))) / ((x : ℂ) + Y * I) ^ 2)).congr_fun fun n ↦ ?_).tsum_eq.trans
      (by ring)
    simp only [hF]
    generalize (x : ℂ) + Y * I = z
    rw [div_pow, pow_add]
    ring
  simp only [hval, hpt] at h
  exact h

private lemma integral_extremal_eq_fourierSeries (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ)
    {ξ : ℝ} (hξ : ξ ∈ Icc (-1 : ℝ) 1) :
    ∫ x : ℝ, φ x * exp (-(I * (Real.pi * ξ) * x)) =
      fourierSeries (twistedProd τ) (-ξ) := by
  have ha := isAdmissible_of_isExtremal hφ hτ
  have hπ := Real.pi_pos
  have hC : 0 < C₁ := C₁_pos
  have hφd : Differentiable ℂ φ := by
    rw [← zeroProd_eq_of_isExtremal hφ hτ, funext ha.zeroProd_eq]
    exact ha.differentiable_twistedProd.mul
      (ha.differentiable_twistedProd.comp differentiable_neg)
  obtain ⟨K, hK⟩ := exists_norm_le_exp_im hφ hτ
  have hK0 : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hK 0)
    simpa using h
  set H : ℂ → ℂ := fun z ↦ φ z * exp (-(I * (Real.pi * ξ) * z)) with hH
  have hHd : Differentiable ℂ H := hφd.mul (by fun_prop)
  -- move the line of integration
  have hshift : ∫ x : ℝ, H (x + (1 : ℝ) * I) = ∫ x : ℝ, H x := by
    refine integral_horizontal_eq_of_bound (C := K * Real.exp Real.pi * Real.exp Real.pi) hHd
      zero_le_one fun x y hy ↦ ?_
    have him : ((x : ℂ) + y * I).im = y := by simp
    have h1 : ‖φ (x + y * I)‖ ≤ K * Real.exp Real.pi / (1 + x ^ 2) := by
      refine (hK _).trans ?_
      rw [him, abs_of_nonneg hy.1]
      have hx : x ^ 2 ≤ ‖(x : ℂ) + y * I‖ ^ 2 := by
        rw [Complex.sq_norm, normSq_add_mul_I]
        nlinarith
      gcongr
      exact mul_le_of_le_one_right hπ.le hy.2
    have h2 : ‖exp (-(I * (Real.pi * ξ) * (x + y * I)))‖ ≤ Real.exp Real.pi := by
      have hre : (-(I * (Real.pi * ξ) * (x + y * I))).re = Real.pi * (ξ * y) := by
        simp [mul_assoc]
      rw [norm_exp, hre, Real.exp_le_exp]
      refine mul_le_of_le_one_right hπ.le ?_
      exact (mul_le_of_le_one_left hy.1 hξ.2).trans hy.2
    rw [hH]
    simp only [norm_mul]
    refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  set G : ℂ → ℂ := fun w ↦ twistedProd τ w ^ 2 with hG
  have hGd : Differentiable ℂ G := differentiable_sq_twistedProd hφ hτ
  set c : ℂ := 1 / (2 * Real.pi * I * C₁) with hc
  clear_value c
  have hl1 : 0 ≤ -(Real.pi * (1 - ξ)) * -1 := by
    have := mul_nonneg hπ.le (sub_nonneg.2 hξ.2)
    linarith
  have hl2 : 0 ≤ Real.pi * (1 + ξ) := mul_nonneg hπ.le (by linarith [hξ.1])
  -- the first part vanishes
  have hfirst : ∫ x : ℝ, cexp (-(I * (-(Real.pi * (1 - ξ)) : ℝ) * (x + (1 : ℝ) * I))) *
      G (c / (x + (1 : ℝ) * I)) / ((x : ℂ) + (1 : ℝ) * I) ^ 2 = 0 := by
    set l : ℝ := -(Real.pi * (1 - ξ)) with hl
    have hl0 : l ≤ 0 := by
      rw [hl]
      linarith
    set F : ℕ → ℝ → ℂ := fun n x ↦ taylorCoeff0 G n * c ^ n *
      (cexp (-(I * l * (x + (1 : ℝ) * I))) / ((x : ℂ) + (1 : ℝ) * I) ^ (n + 2)) with hF
    have hFi : ∀ n, Integrable (F n) := fun n ↦
      (integrable_exp_div_pow one_pos n).const_mul _
    have hsum : Summable fun n ↦ ∫ x, ‖F n x‖ := by
      refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun x ↦ norm_nonneg _)
        (fun n ↦ ?_) ((summable_norm_taylorCoeff0 hGd (norm_nonneg c)).mul_right
          (∫ x : ℝ, (1 + x ^ 2)⁻¹))
      rw [← integral_const_mul]
      refine integral_mono (hFi n).norm (integrable_inv_one_add_sq.const_mul _) fun x ↦ ?_
      have hre : (-(I * l * (x + (1 : ℝ) * I))).re = l := by simp
      simp only [hF]
      rw [norm_mul, norm_mul, norm_pow, norm_div, norm_pow, norm_exp, hre, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h := norm_inv_pow_le one_pos n x
      simp only [one_pow, min_self, inv_one, mul_one, one_div] at h
      exact (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 hl0)).trans h
    have h := hasSum_integral_of_summable_integral_norm hFi hsum
    have hval : ∀ n, ∫ x, F n x = 0 := fun n ↦ by
      simp only [hF]
      rw [integral_const_mul, integral_exp_div_pow one_pos, ite_eq_right (not_lt.2 hl0), mul_zero]
    have hpt : ∀ x : ℝ, ∑' n, F n x =
        cexp (-(I * l * (x + (1 : ℝ) * I))) * G (c / (x + (1 : ℝ) * I)) /
          ((x : ℂ) + (1 : ℝ) * I) ^ 2 := by
      intro x
      refine (((hasSum_taylorCoeff0 hGd (c / (x + (1 : ℝ) * I))).mul_left
        (cexp (-(I * l * (x + (1 : ℝ) * I))) / ((x : ℂ) + (1 : ℝ) * I) ^ 2)).congr_fun
        fun n ↦ ?_).tsum_eq.trans (by ring)
      simp only [hF]
      generalize (x : ℂ) + (1 : ℝ) * I = z
      rw [div_pow, pow_add]
      ring
    simp only [hval, hpt] at h
    exact h.unique hasSum_zero
  have hsecond := hasSum_integral_exp_comp_div hGd hl2 one_pos (-c)
  -- the decomposition on the line `Im z = 1`
  have hdec : ∀ x : ℝ, H (x + (1 : ℝ) * I) = -(1 / (4 * Real.pi * C₁)) *
      (cexp (-(I * (-(Real.pi * (1 - ξ)) : ℝ) * (x + (1 : ℝ) * I))) *
          G (c / (x + (1 : ℝ) * I)) / ((x : ℂ) + (1 : ℝ) * I) ^ 2 +
        cexp (-(I * (Real.pi * (1 + ξ) : ℝ) * (x + (1 : ℝ) * I))) *
          G (-c / (x + (1 : ℝ) * I)) / ((x : ℂ) + (1 : ℝ) * I) ^ 2) := by
    intro x
    set z : ℂ := (x : ℂ) + (1 : ℝ) * I
    have hz0 : z ≠ 0 := add_mul_I_ne_zero one_pos x
    have h := square_functionalEq hφ hτ hz0
    have hcz : 1 / (2 * Real.pi * I * C₁ * z) = c / z := by rw [hc, div_div]
    rw [hcz] at h
    have e1 : cexp (-(I * (-(Real.pi * (1 - ξ)) : ℝ) * z)) =
        exp (I * Real.pi * z) * exp (-(I * (Real.pi * ξ) * z)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have e2 : cexp (-(I * (Real.pi * (1 + ξ) : ℝ) * z)) =
        exp (-(I * Real.pi * z)) * exp (-(I * (Real.pi * ξ) * z)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hπ0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    have hC0 : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hC.ne'
    rw [e1, e2, hH]
    simp only [hG, neg_div]
    field_simp
    linear_combination -h
  have hint1 : Integrable fun x : ℝ ↦
      cexp (-(I * (Real.pi * (1 + ξ) : ℝ) * (x + (1 : ℝ) * I))) *
        G (-c / (x + (1 : ℝ) * I)) / ((x : ℂ) + (1 : ℝ) * I) ^ 2 := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ‖c‖).exists_bound_of_continuousOn
      hGd.continuous.continuousOn
    have hcont : Continuous fun x : ℝ ↦ -c / ((x : ℂ) + (1 : ℝ) * I) :=
      continuous_const.div (by fun_prop) fun x ↦ add_mul_I_ne_zero one_pos x
    refine integrable_of_norm_le_inv_one_add_sq
      (C := Real.exp (Real.pi * (1 + ξ)) * M) ?_ fun x ↦ ?_
    · exact ((Continuous.mul (by fun_prop) (hGd.continuous.comp hcont)).div (by fun_prop)
        fun x ↦ pow_ne_zero _ (add_mul_I_ne_zero one_pos x))
    · have hre : (-(I * (Real.pi * (1 + ξ) : ℝ) * (x + (1 : ℝ) * I))).re =
          Real.pi * (1 + ξ) := by simp
      have hle : ‖-c / ((x : ℂ) + (1 : ℝ) * I)‖ ≤ ‖c‖ := by
        rw [norm_div, norm_neg]
        refine div_le_self (norm_nonneg _) ?_
        have := abs_im_le_norm ((x : ℂ) + (1 : ℝ) * I)
        simpa using this
      have h := norm_inv_pow_le one_pos 0 x
      simp only [zero_add, one_pow, min_self, inv_one, mul_one, pow_zero, one_div] at h
      have hv := hM (-c / ((x : ℂ) + (1 : ℝ) * I)) (by simpa only [mem_closedBall_zero_iff])
      have hM0 : 0 ≤ M := (norm_nonneg _).trans hv
      rw [norm_div, norm_mul, norm_exp, hre, norm_pow ((x : ℂ) + _), div_eq_mul_inv,
        div_eq_mul_inv (_ * M)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le) h
        (by positivity) (by positivity)
  have hint0 : Integrable fun x : ℝ ↦
      cexp (-(I * (-(Real.pi * (1 - ξ)) : ℝ) * (x + (1 : ℝ) * I))) *
        G (c / (x + (1 : ℝ) * I)) / ((x : ℂ) + (1 : ℝ) * I) ^ 2 := by
    have hHi : Integrable fun x : ℝ ↦ H (x + (1 : ℝ) * I) := by
      refine integrable_of_norm_le_inv_one_add_sq
        (C := K * Real.exp Real.pi * Real.exp Real.pi)
        (hHd.continuous.comp (by fun_prop)) fun x ↦ ?_
      have him : ((x : ℂ) + (1 : ℝ) * I).im = 1 := by simp
      have h1 : ‖φ (x + (1 : ℝ) * I)‖ ≤ K * Real.exp Real.pi / (1 + x ^ 2) := by
        refine (hK _).trans ?_
        rw [him, abs_one, mul_one]
        have hx : x ^ 2 ≤ ‖(x : ℂ) + (1 : ℝ) * I‖ ^ 2 := by
          rw [Complex.sq_norm, normSq_add_mul_I]
          linarith
        gcongr
      have h2 : ‖exp (-(I * (Real.pi * ξ) * (x + (1 : ℝ) * I)))‖ ≤ Real.exp Real.pi := by
        have hre : (-(I * (Real.pi * ξ) * (x + (1 : ℝ) * I))).re = Real.pi * ξ := by simp
        rw [norm_exp, hre, Real.exp_le_exp]
        exact mul_le_of_le_one_right hπ.le hξ.2
      rw [hH]
      simp only [norm_mul]
      refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
    refine ((hHi.const_mul (-(4 * Real.pi * C₁))).sub hint1).congr
      (Eventually.of_forall fun x ↦ ?_)
    have hπ0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    have hC0 : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hC.ne'
    simp only [Pi.sub_apply]
    rw [hdec x]
    field_simp
    ring
  change ∫ x : ℝ, H x = _
  rw [← hshift]
  simp only [hdec]
  rw [integral_const_mul, integral_add hint0 hint1, hfirst, zero_add, ← hsecond.tsum_eq,
    ← tsum_mul_left, fourierSeries_eq, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hπ0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  have hC0 : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hC.ne'
  have hw : -c * -(I * (Real.pi * (1 + ξ) : ℝ)) = (1 - -(ξ : ℂ)) / (2 * C₁) := by
    rw [hc]
    push_cast
    field_simp
    ring
  have hk : -(1 / (4 * (Real.pi : ℂ) * C₁)) *
      (-(2 * Real.pi * I) * -(I * (Real.pi * (1 + ξ) : ℝ))) =
      Real.pi * (-c * -(I * (Real.pi * (1 + ξ) : ℝ))) := by
    rw [hc]
    push_cast
    field_simp
    rw [I_sq]
    ring
  rw [← hw, pow_succ (-c * _), mul_pow, pow_succ (-(I * _))]
  linear_combination
    (taylorCoeff0 G n * (-c) ^ n * (-(I * (Real.pi * (1 + ξ) : ℝ))) ^ n / (n + 1).factorial) * hk

/-- `φ̂₁(π ξ) = h(ξ)` for `-1 ≤ ξ ≤ 1`, where `f̂(ξ) = ∫ f(x) e^{-iξx} dx`. -/
theorem fourier_extremal (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {ξ : ℝ}
    (hξ : ξ ∈ Icc (-1 : ℝ) 1) :
    ∫ x : ℝ, φ x * exp (-(I * (Real.pi * ξ) * x)) = fourierSeries (twistedProd τ) ξ := by
  have h := integral_extremal_eq_fourierSeries hφ hτ (ξ := -ξ)
    ⟨neg_le_neg hξ.2, neg_le.1 hξ.1⟩
  rw [ofReal_neg, neg_neg] at h
  rw [← h, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [ofReal_neg]
  rw [hφ.even le_rfl]
  ring_nf

/-! ### The order of `h` -/

/-- `|Φ(z)| = O(e^{2|z|})`. -/
private lemma exists_norm_twistedProd_le (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    ∃ K : ℝ, ∀ z : ℂ, ‖twistedProd τ z‖ ≤ K * Real.exp (2 * ‖z‖) := by
  have ha := isAdmissible_of_isExtremal hφ hτ
  have hπ := Real.pi_pos
  have hC : 0 < C₁ := C₁_pos
  have hs : 0 < √(Real.pi * C₁) := Real.sqrt_pos.2 (mul_pos hπ hC)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (2 * Real.pi * C₁)⁻¹).exists_bound_of_continuousOn
    ha.differentiable_twistedProd.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by
    rw [mem_closedBall_zero_iff, norm_zero]
    positivity))
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    ha.differentiable_twistedProd.continuous.continuousOn
  set K₁ := Real.exp (1 / (4 * C₁)) * (2 * M / (2 * √(Real.pi * C₁)))
  refine ⟨max N K₁, fun z ↦ ?_⟩
  rcases le_total ‖z‖ 1 with hz | hz
  · have h1 := hN z (by simpa using hz)
    have hN0 : 0 ≤ N := (norm_nonneg _).trans h1
    calc ‖twistedProd τ z‖ ≤ N * 1 := by rwa [mul_one]
      _ ≤ max N K₁ * Real.exp (2 * ‖z‖) := by
        gcongr
        · exact le_max_left _ _
        · exact Real.one_le_exp (by positivity)
  · have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hz)
    have hsmall : ‖1 / (2 * Real.pi * I * C₁ * z)‖ ≤ (2 * Real.pi * C₁)⁻¹ := by
      rw [norm_div, norm_one, one_div]
      refine inv_anti₀ (by positivity) ?_
      simp only [norm_mul, norm_I, norm_real, Real.norm_of_nonneg hπ.le,
        Real.norm_of_nonneg hC.le, Complex.norm_ofNat, mul_one]
      exact le_mul_of_one_le_right (by positivity) hz
    have hX := hM (1 / (2 * Real.pi * I * C₁ * z)) (by simpa only [mem_closedBall_zero_iff])
    have hY := hM (-(1 / (2 * Real.pi * I * C₁ * z)))
      (by simpa only [mem_closedBall_zero_iff, norm_neg])
    have h := solvesFunctionalEq_twistedProd hφ hτ z hz0
    have h' : twistedProd τ z = exp (-(1 / (4 * C₁ * z))) *
        (twistedProd τ z * exp (1 / (4 * C₁ * z))) := by
      rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have h1 : ‖exp (-(1 / (4 * C₁ * z)))‖ ≤ Real.exp (1 / (4 * C₁)) := by
      refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_neg, norm_div, norm_one]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hC.le, Complex.norm_ofNat]
      exact le_mul_of_one_le_right (by positivity) hz
    have hre : Real.pi / 2 * |z.im| ≤ 2 * ‖z‖ :=
      mul_le_mul (by linarith [Real.pi_le_four]) (abs_im_le_norm z) (abs_nonneg _) zero_le_two
    have e1 : ‖exp (-(I * Real.pi / 4) + I * Real.pi / 2 * z)‖ ≤ Real.exp (2 * ‖z‖) := by
      rw [norm_exp, Real.exp_le_exp]
      refine le_trans ?_ hre
      have : (-(I * Real.pi / 4) + I * Real.pi / 2 * z).re = Real.pi / 2 * -z.im := by
        simp
      rw [this]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
    have e2 : ‖exp (I * Real.pi / 4 - I * Real.pi / 2 * z)‖ ≤ Real.exp (2 * ‖z‖) := by
      rw [norm_exp, Real.exp_le_exp]
      refine le_trans ?_ hre
      have : (I * Real.pi / 4 - I * Real.pi / 2 * z).re = Real.pi / 2 * z.im := by
        simp
      rw [this]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    have h2 : ‖twistedProd τ z * exp (1 / (4 * C₁ * z))‖ ≤
        2 * M / (2 * √(Real.pi * C₁)) * Real.exp (2 * ‖z‖) := by
      rw [h, norm_div, div_mul_eq_mul_div (2 * M)]
      refine div_le_div₀ ?_ ?_ ?_ ?_
      · positivity
      · refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, two_mul M, add_mul, mul_comm M]
        exact add_le_add (mul_le_mul e1 hX (norm_nonneg _) (Real.exp_pos _).le)
          (mul_le_mul e2 hY (norm_nonneg _) (Real.exp_pos _).le)
      · positivity
      · rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hs.le, Complex.norm_ofNat]
        exact le_mul_of_one_le_right (by positivity) hz
    rw [h', norm_mul]
    refine (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- The Taylor coefficients of `Φ²` are `O((4e)^n / n!)`. -/
private lemma exists_norm_taylorCoeff0_sq_le (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖taylorCoeff0 (fun w ↦ twistedProd τ w ^ 2) n‖ ≤
      K * (4 * Real.exp 1) ^ n / n.factorial := by
  obtain ⟨K, hK⟩ := exists_norm_twistedProd_le hφ hτ
  have hGd := differentiable_sq_twistedProd hφ hτ
  have hG : ∀ z : ℂ, ‖twistedProd τ z ^ 2‖ ≤ K ^ 2 * Real.exp (4 * ‖z‖) := fun z ↦ by
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hK z) 2).trans_eq ?_
    rw [mul_pow, ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  refine ⟨K ^ 2, sq_nonneg _, fun n ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa [taylorCoeff0] using hG 0
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := norm_taylorCoeff0_le hGd (R := n / 4) (C := K ^ 2 * Real.exp n) (by positivity)
    (fun z hz ↦ (hG z).trans_eq (by rw [hz]; ring_nf)) n
  refine h.trans ?_
  have e : K ^ 2 * Real.exp n / (n / 4) ^ n = K ^ 2 * (4 * Real.exp 1) ^ n / (n : ℝ) ^ n := by
    rw [← Real.exp_one_pow, div_pow, mul_pow]
    field_simp
  rw [e]
  gcongr
  exact_mod_cast Nat.factorial_le_pow n

private lemma order_le (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {r : ℝ} (hr : 1 / 2 < r) :
    ∃ K : ℝ, ∀ z : ℂ, ‖fourierSeries (twistedProd τ) z‖ ≤ K * Real.exp (‖z‖ ^ r) := by
  have hπ := Real.pi_pos
  have hC : 0 < C₁ := C₁_pos
  obtain ⟨K, hK0, hK⟩ := exists_norm_taylorCoeff0_sq_le hφ hτ
  set A := 4 * Real.exp 1
  set B := 2 + 2 * √(A / (2 * C₁)) with hB
  set T := B ^ (r - 1 / 2)⁻¹ with hT
  have hA0 : 0 ≤ A := by positivity
  clear_value A
  have hB0 : 0 < B := by positivity
  have hr' : 0 < r - 1 / 2 := by linarith
  refine ⟨Real.pi * K / (2 * C₁) * Real.exp (B + B * √T), fun z ↦ ?_⟩
  set t := ‖z‖
  have ht0 : 0 ≤ t := norm_nonneg _
  set w : ℂ := (1 - z) / (2 * C₁) with hw
  have hwle : ‖w‖ ≤ (1 + t) / (2 * C₁) := by
    rw [hw, norm_div, norm_mul, norm_real, Real.norm_of_nonneg hC.le, Complex.norm_ofNat]
    gcongr
    exact (norm_sub_le _ _).trans_eq (by rw [norm_one])
  obtain ⟨hs, hsle⟩ := tsum_pow_div_sq_factorial_le (x := A * ‖w‖) (by positivity)
  have h1 : ‖fourierSeries (twistedProd τ) z‖ ≤
      Real.pi * (K * ‖w‖ * Real.exp (2 * √(A * ‖w‖))) := by
    rw [fourierSeries_eq, norm_mul, norm_real, Real.norm_of_nonneg hπ.le, ← hw]
    refine mul_le_mul_of_nonneg_left ?_ hπ.le
    refine (tsum_of_norm_bounded (hs.hasSum.mul_left (K * ‖w‖)) fun n ↦ ?_).trans
      (mul_le_mul_of_nonneg_left hsle (by positivity))
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    have hfac : (n.factorial : ℝ) ≤ (n + 1).factorial := by
      exact_mod_cast Nat.factorial_le n.le_succ
    refine (mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) (hK n) (by positivity) hfac)
      (by positivity)).trans_eq ?_
    rw [mul_pow, pow_succ]
    field_simp
  set s := √(1 + t) with hsdef
  have hs2 : s ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hw2 : ‖w‖ ≤ Real.exp (2 * s) / (2 * C₁) := by
    refine hwle.trans ?_
    gcongr
    rw [← hs2, two_mul, Real.exp_add, sq]
    have : s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    exact mul_le_mul this this hs0 (Real.exp_pos _).le
  have hsq : √(A * ‖w‖) ≤ √(A / (2 * C₁)) * s := by
    rw [hsdef, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hwle hA0).trans_eq ?_)
    ring
  have hsle' : s ≤ 1 + √t := by
    rw [hsdef, Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt ht0, Real.sqrt_nonneg t]
  have hBt : B * √t ≤ t ^ r + B * √T := by
    rcases le_total t T with h | h
    · have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hB0.le
      linarith [Real.rpow_nonneg ht0 r]
    · have hTt : B ≤ t ^ (r - 1 / 2) := by
        have := Real.rpow_le_rpow (by positivity) h hr'.le
        rwa [hT, Real.rpow_inv_rpow hB0.le hr'.ne'] at this
      have ht' : 0 < t := (show 0 < T by positivity).trans_le h
      have : B * √t ≤ t ^ r := by
        refine (mul_le_mul_of_nonneg_right hTt (Real.sqrt_nonneg _)).trans_eq ?_
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht', sub_add_cancel]
      linarith [mul_nonneg hB0.le (Real.sqrt_nonneg T)]
  have hexp : Real.exp (2 * s) * Real.exp (2 * √(A * ‖w‖)) ≤
      Real.exp (B + B * √T) * Real.exp (t ^ r) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have : 2 * s + 2 * √(A * ‖w‖) ≤ B * s := by
      rw [hB, add_mul, mul_assoc]
      linarith
    have h3 := mul_le_mul_of_nonneg_left hsle' hB0.le
    linarith
  refine h1.trans ?_
  calc Real.pi * (K * ‖w‖ * Real.exp (2 * √(A * ‖w‖)))
      ≤ Real.pi * (K * (Real.exp (2 * s) / (2 * C₁)) * Real.exp (2 * √(A * ‖w‖))) := by gcongr
    _ = Real.pi * K / (2 * C₁) * (Real.exp (2 * s) * Real.exp (2 * √(A * ‖w‖))) := by ring
    _ ≤ Real.pi * K / (2 * C₁) * (Real.exp (B + B * √T) * Real.exp (t ^ r)) := by gcongr
    _ = _ := by ring

/-- If `h` has order less than `1/2`, then `Φ²` has exponential type `0`. -/
private lemma exists_norm_taylorCoeff0_le_of_order_lt (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ)
    {r K : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) (hK : ∀ z : ℂ,
      ‖fourierSeries (twistedProd τ) z‖ ≤ K * Real.exp (‖z‖ ^ r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ n : ℕ,
      ‖taylorCoeff0 (fun w ↦ twistedProd τ w ^ 2) n‖ * n.factorial ≤ M * ε ^ n := by
  have hπ := Real.pi_pos
  have hC : 0 < C₁ := C₁_pos
  have hGd := differentiable_sq_twistedProd hφ hτ
  set a := taylorCoeff0 (fun w ↦ twistedProd τ w ^ 2) with ha
  have hK0 : 0 ≤ K :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hK 0)) (Real.exp_pos _)
  set H : ℂ → ℂ := fun v ↦ fourierSeries (twistedProd τ) (1 - 2 * C₁ * v) with hH
  have hHd : Differentiable ℂ H :=
    (differentiable_fourierSeries hφ hτ).comp (by fun_prop)
  set c : ℕ → ℂ := fun m ↦ if m = 0 then 0 else Real.pi * (a (m - 1) / m.factorial) with hc
  have hsum : ∀ v, HasSum (fun m ↦ c m * v ^ m) (H v) := by
    intro v
    have hv : (1 - (1 - 2 * C₁ * v)) / (2 * C₁) = v := by
      have : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hC.ne'
      rw [sub_sub_cancel]
      field_simp
    have hs : Summable fun n : ℕ ↦ a n / (n + 1).factorial * v ^ (n + 1) := by
      refine Summable.of_norm
        ((summable_norm_taylorCoeff0_succ hGd (norm_nonneg v)).congr fun n ↦ ?_)
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, ha]
    have h := hs.hasSum.mul_left (Real.pi : ℂ)
    rw [← hasSum_nat_add_iff' 1]
    simp only [hH, fourierSeries_eq, hv, hc, Finset.sum_range_one, ite_true, zero_mul,
      sub_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    exact h.congr_fun fun n ↦ by ring
  have htc := taylorCoeff0_eq_of_hasSum hHd hsum
  set B := 2 * C₁ * Real.exp 1 / ε with hB
  set δ := r⁻¹ - 2 with hδ
  have hδ0 : 0 < δ := by
    have : 2 < r⁻¹ := by
      rw [lt_inv_comm₀ two_pos hr0]
      linarith
    linarith
  have : 0 ≤ B := by positivity
  set u : ℕ → ℝ := fun m ↦ (B / (m : ℝ) ^ δ) ^ m with hu
  have hu1 : ∀ᶠ m in atTop, u m ≤ 1 := by
    have : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ δ) atTop atTop :=
      (tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop
    filter_upwards [this.eventually_ge_atTop B] with m hm
    exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ hm (by positivity))
  obtain ⟨U, hU⟩ := (isBoundedUnder_of_eventually_le hu1).bddAbove_range
  set L := K * Real.exp 1 / Real.pi * ε with hL
  have : 0 ≤ L := by positivity
  refine ⟨L * U, fun n ↦ ?_⟩
  set m := n + 1 with hm
  have hm0 : (0 : ℝ) < m := by positivity
  set R := (m : ℝ) ^ r⁻¹ / (2 * C₁) with hR
  have hR0 : 0 < R := by positivity
  have hbound : ∀ v : ℂ, ‖v‖ = R → ‖H v‖ ≤ K * Real.exp (1 + m) := by
    intro v hv
    refine (hK _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0)
    have h1 : ‖1 - 2 * (C₁ : ℂ) * v‖ ≤ 1 + (m : ℝ) ^ r⁻¹ := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_one, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hC.le, Complex.norm_ofNat,
        hv, hR]
      field_simp
    refine (Real.rpow_le_rpow (norm_nonneg _) h1 hr0.le).trans ?_
    refine (Real.rpow_add_le_add_rpow zero_le_one (by positivity) hr0.le (by linarith)).trans_eq ?_
    rw [Real.one_rpow, Real.rpow_inv_rpow hm0.le hr0.ne']
  have h := norm_taylorCoeff0_le hHd hR0 hbound m
  have hcm : c m = Real.pi * (a n / m.factorial) := by
    simp [hc, hm]
  rw [htc, hcm, norm_mul, norm_div, norm_real, Real.norm_of_nonneg hπ.le,
    Complex.norm_natCast] at h
  have h2 : ‖a n‖ ≤ K * Real.exp (1 + m) / R ^ m * m.factorial / Real.pi := by
    rw [le_div_iff₀ hπ]
    have := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) m.factorial)
    refine le_trans (le_of_eq ?_) this
    have : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    field_simp
  have hfm : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hfn : (n.factorial : ℝ) ≤ (m : ℝ) ^ m :=
    le_trans (by exact_mod_cast Nat.factorial_le n.le_succ) hfm
  have hum : u m ≤ U := hU ⟨m, rfl⟩
  have key : K * Real.exp (1 + m) / R ^ m * (m : ℝ) ^ m / Real.pi * (m : ℝ) ^ m =
      L * u m * ε ^ n := by
    have e1 : (m : ℝ) ^ δ = (m : ℝ) ^ r⁻¹ / (m : ℝ) ^ 2 := by
      rw [hδ, Real.rpow_sub hm0, Real.rpow_two]
    have e2 : Real.exp (1 + m) = Real.exp 1 * Real.exp 1 ^ m := by
      rw [Real.exp_add, Real.exp_one_pow]
    have e3 : ε ^ m = ε ^ n * ε := by rw [hm, pow_succ]
    have : (m : ℝ) ^ r⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hm0 _).ne'
    simp only [hu, hL, hB, hR, e1, e2, div_pow, mul_pow, ← pow_mul]
    rw [e3]
    field_simp
    ring
  calc ‖a n‖ * n.factorial
      ≤ (K * Real.exp (1 + m) / R ^ m * (m : ℝ) ^ m / Real.pi) * (m : ℝ) ^ m := by
        refine mul_le_mul (h2.trans ?_) hfn (by positivity) (by positivity)
        gcongr
    _ = L * u m * ε ^ n := key
    _ ≤ L * U * ε ^ n := by gcongr

private lemma not_order_lt (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {r : ℝ} (hr0 : 0 < r)
    (hr : r < 1 / 2) : ¬ ∃ K : ℝ, ∀ z : ℂ,
      ‖fourierSeries (twistedProd τ) z‖ ≤ K * Real.exp (‖z‖ ^ r) := by
  rintro ⟨K, hK⟩
  have ha := isAdmissible_of_isExtremal hφ hτ
  have hGd := differentiable_sq_twistedProd hφ hτ
  refine hφ.not_isExpTypeLE one_pos Real.pi_pos fun ε hε ↦ ?_
  obtain ⟨M, hM⟩ := exists_norm_taylorCoeff0_le_of_order_lt hφ hτ hr0 hr hK hε
  have hG : ∀ z : ℂ, ‖twistedProd τ z ^ 2‖ ≤ M * Real.exp (ε * ‖z‖) := by
    intro z
    have h : HasSum (fun n : ℕ ↦ (ε * ‖z‖) ^ n / n.factorial) (Real.exp (ε * ‖z‖)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    rw [← (hasSum_taylorCoeff0 hGd z).tsum_eq]
    refine tsum_of_norm_bounded (h.mul_left M) fun n ↦ ?_
    have hn : ‖taylorCoeff0 (fun w ↦ twistedProd τ w ^ 2) n‖ ≤ M * ε ^ n / n.factorial := by
      rw [le_div_iff₀ (by positivity)]
      exact hM n
    rw [norm_mul, norm_pow]
    refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq ?_
    rw [mul_pow]
    ring
  refine ⟨M, fun z ↦ ?_⟩
  rw [zero_add, ← zeroProd_eq_of_isExtremal hφ hτ, ha.zeroProd_eq, norm_mul]
  have h1 := hG z
  have h2 := hG (-z)
  rw [norm_pow] at h1
  rw [norm_pow, norm_neg] at h2
  nlinarith [sq_nonneg (‖twistedProd τ z‖ - ‖twistedProd τ (-z)‖)]

/-- The order of the entire function `h` is `1/2`. -/
theorem order_fourierSeries (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    (∀ r : ℝ, 1 / 2 < r → ∃ K : ℝ, ∀ z : ℂ,
      ‖fourierSeries (twistedProd τ) z‖ ≤ K * Real.exp (‖z‖ ^ r)) ∧
    ∀ r : ℝ, r < 1 / 2 → ¬ ∃ K : ℝ, ∀ z : ℂ,
      ‖fourierSeries (twistedProd τ) z‖ ≤ K * Real.exp (‖z‖ ^ r) := by
  refine ⟨fun r hr ↦ order_le hφ hτ hr, fun r hr ⟨K, hK⟩ ↦ ?_⟩
  set r' := max r (1 / 4)
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (differentiable_fourierSeries hφ hτ).continuous.continuousOn
  refine not_order_lt hφ hτ (r := r') (lt_max_of_lt_right (by norm_num))
    (max_lt hr (by norm_num)) ⟨max K N, fun z ↦ ?_⟩
  rcases le_total ‖z‖ 1 with hz | hz
  · have h1 := hN z (by simpa using hz)
    refine (h1.trans (le_max_right K N)).trans (le_mul_of_one_le_right ?_ ?_)
    · exact ((norm_nonneg _).trans h1).trans (le_max_right _ _)
    · exact Real.one_le_exp (Real.rpow_nonneg (norm_nonneg _) _)
  · have hK0 : 0 ≤ K :=
      nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hK z)) (Real.exp_pos _)
    refine (hK z).trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (hK0.trans (le_max_left _ _)))
    exact Real.rpow_le_rpow_of_exponent_le hz (le_max_left _ _)

end HBFunction
