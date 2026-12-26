/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Characterization.Sign
public import AnalysisToolkit.PaleyWiener.Zeros

/-!
# The quadratic equation from the formula for `∫ f sgn ψ_t`

Section M03.6 of the blueprint.
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {t : ℕ → ℝ} {c : ℝ}

/-- For `z` outside the real line, `x² - z²` does not vanish at real `x`. -/
private lemma ofReal_sq_sub_sq_ne_zero {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) :
    (x : ℂ) ^ 2 - z ^ 2 ≠ 0 := by
  intro h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 h) with h | h
  · exact hz (by rw [← h, ofReal_im])
  · exact hz (by rw [show z = -(x : ℂ) by rw [h, neg_neg], neg_im, ofReal_im, neg_zero])

/-- For `z` outside the real line, `(x² - z²)⁻¹ = O(1/(1+x²))` on the real line. -/
private lemma exists_bound_inv_sq_sub {z : ℂ} (hz : z.im ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, ‖((x : ℂ) ^ 2 - z ^ 2)⁻¹‖ ≤ K / (1 + x ^ 2) := by
  have hne := ofReal_sq_sub_sq_ne_zero hz
  set u : ℝ → ℝ := fun x ↦ (1 + x ^ 2) * ‖((x : ℂ) ^ 2 - z ^ 2)⁻¹‖ with hu
  have huc : Continuous u := by
    have := Continuous.inv₀ (f := fun x : ℝ ↦ (x : ℂ) ^ 2 - z ^ 2) (by fun_prop) hne
    fun_prop
  have hlim : ∀ᶠ x in cocompact ℝ, u x ≤ 3 := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (2 * ‖z‖ + 1)] with x hx
    have h1 : x ^ 2 - ‖z‖ ^ 2 ≤ ‖(x : ℂ) ^ 2 - z ^ 2‖ := by
      have := norm_sub_norm_le ((x : ℂ) ^ 2) (z ^ 2)
      simpa only [norm_pow, norm_real, Real.norm_eq_abs, sq_abs] using this
    have h2 : (2 * ‖z‖ + 1) ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (by positivity) hx 2
    have h3 : 1 + x ^ 2 ≤ 3 * ‖(x : ℂ) ^ 2 - z ^ 2‖ := by nlinarith [norm_nonneg z]
    simp only [hu, norm_inv]
    rw [← div_eq_mul_inv, div_le_iff₀ (norm_pos_iff.2 (hne x))]
    exact h3
  obtain ⟨S, hS, hSu⟩ := mem_cocompact.1 hlim
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn huc.continuousOn
  refine ⟨max M 3, le_max_of_le_right (by norm_num), fun x ↦ ?_⟩
  rw [le_div_iff₀ (by positivity), mul_comm]
  by_cases hx : x ∈ S
  · exact (le_abs_self _).trans ((hM x hx).trans (le_max_left _ _))
  · exact (hSu hx).trans (le_max_right _ _)

/-- The quotient `w (ψ(w) - ψ(z)) / (w² - z²)` is entire and of exponential type `π`. -/
private lemma exists_quotient (ht : IsAdmissible t) {z : ℂ} (hz : z.im ≠ 0) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ AnalysisToolkit.IsExpTypeLE Real.pi F ∧
      ∀ w : ℂ, w ^ 2 - z ^ 2 ≠ 0 →
        F w = w * (zeroProd t w - zeroProd t z) * (w ^ 2 - z ^ 2)⁻¹ := by
  have hz0 : z ≠ 0 := fun h0 ↦ hz (by simp [h0])
  have hψ := ht.zeroProd_mem_PW
  set ψ : ℂ → ℂ := zeroProd t with hψdef
  have hψd : Differentiable ℂ ψ := hψ.1
  have hzz : -z ≠ z := fun h0 ↦ hz0 (by linear_combination (-h0) / 2)
  set G : ℂ → ℂ := dslope ψ z with hGdef
  have hGd : Differentiable ℂ G := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope univ_mem).2 hψd.differentiableOn)
  have hGz : G (-z) = 0 := by
    rw [hGdef, dslope_of_ne _ hzz, slope_def_field, hψdef, zeroProd_neg, sub_self, zero_div]
  set H : ℂ → ℂ := dslope G (-z)
  have hHd : Differentiable ℂ H := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope univ_mem).2 hGd.differentiableOn)
  refine ⟨fun w ↦ G w - z * H w, hGd.sub (hHd.const_mul z), ?_, fun w hw ↦ ?_⟩
  · have hG := hψ.2.1.dslope hψd z
    exact hG.sub ((hG.dslope hGd (-z)).const_smul z)
  · have h3 : (w + z) * H w = G w := by
      have := sub_smul_dslope G (-z) w
      rw [smul_eq_mul, hGz, sub_zero, sub_neg_eq_add] at this
      exact this
    have h4 : (w - z) * G w = ψ w - ψ z := by
      have := sub_smul_dslope ψ z w
      rwa [smul_eq_mul] at this
    rw [eq_mul_inv_iff_mul_eq₀ hw]
    linear_combination (-(z * (w - z))) * h3 + w * h4

/-- The derivative on the real line of the quotient `F`. -/
private lemma deriv_quotient {ψ F : ℂ → ℂ} {z : ℂ} (hz : z.im ≠ 0) (hψd : Differentiable ℂ ψ)
    (hF : ∀ w : ℂ, w ^ 2 - z ^ 2 ≠ 0 → F w = w * (ψ w - ψ z) * (w ^ 2 - z ^ 2)⁻¹) (x : ℝ) :
    deriv F x = deriv ψ x * ((x : ℂ) * ((x : ℂ) ^ 2 - z ^ 2)⁻¹) -
      (ψ x - ψ z) * (((x : ℂ) ^ 2 + z ^ 2) * (((x : ℂ) ^ 2 - z ^ 2)⁻¹) ^ 2) := by
  have hne := ofReal_sq_sub_sq_ne_zero hz
  have h1 : F =ᶠ[𝓝 (x : ℂ)] fun w ↦ w * (ψ w - ψ z) / (w ^ 2 - z ^ 2) := by
    have : ∀ᶠ w in 𝓝 (x : ℂ), w ^ 2 - z ^ 2 ≠ 0 :=
      (show Continuous fun w : ℂ ↦ w ^ 2 - z ^ 2 by fun_prop).continuousAt.eventually_ne (hne x)
    filter_upwards [this] with w hw
    rw [hF w hw, div_eq_mul_inv]
  have h2 : HasDerivAt (fun w : ℂ ↦ w * (ψ w - ψ z) / (w ^ 2 - z ^ 2))
      (((1 * (ψ x - ψ z) + x * deriv ψ x) * ((x : ℂ) ^ 2 - z ^ 2) -
        x * (ψ x - ψ z) * (2 * (x : ℂ))) / ((x : ℂ) ^ 2 - z ^ 2) ^ 2) (x : ℂ) := by
    have h3 : HasDerivAt (fun w : ℂ ↦ w ^ 2 - z ^ 2) (2 * (x : ℂ)) (x : ℂ) := by
      simpa using (hasDerivAt_pow 2 (x : ℂ)).sub_const (z ^ 2)
    exact ((hasDerivAt_id (x : ℂ)).mul ((hψd x).hasDerivAt.sub_const (ψ z))).div h3 (hne x)
  rw [h1.deriv_eq, h2.deriv]
  have := hne x
  field_simp
  ring

/-- The quotient `F` tends to zero on the real line and `F'` is integrable there. -/
private lemma integrable_deriv_quotient (ht : IsAdmissible t) {z : ℂ} (hz : z.im ≠ 0)
    {F : ℂ → ℂ} (hFd : Differentiable ℂ F)
    (hF : ∀ w : ℂ, w ^ 2 - z ^ 2 ≠ 0 →
      F w = w * (zeroProd t w - zeroProd t z) * (w ^ 2 - z ^ 2)⁻¹) :
    (Integrable fun x : ℝ ↦ deriv F x) ∧ Tendsto (fun x : ℝ ↦ F x) (cocompact ℝ) (𝓝 0) := by
  have hψ := ht.zeroProd_mem_PW
  set ψ : ℂ → ℂ := zeroProd t
  have hne := ofReal_sq_sub_sq_ne_zero hz
  obtain ⟨K, hK0, hK⟩ := exists_bound_inv_sq_sub hz
  obtain ⟨Cψ, hCψ⟩ := ht.exists_norm_zeroProd_le
  have hCψ0 : 0 ≤ Cψ := by
    have := (norm_nonneg _).trans (hCψ 0)
    simpa using this
  have hbψ : ∀ x : ℝ, ‖ψ x - ψ z‖ ≤ Cψ + ‖ψ z‖ := fun x ↦ by
    refine (norm_sub_le _ _).trans (add_le_add ((hCψ x).trans ?_) le_rfl)
    exact div_le_self hCψ0 (le_add_of_nonneg_right (sq_nonneg x))
  have hxb : ∀ x : ℝ, ‖(x : ℂ) * ((x : ℂ) ^ 2 - z ^ 2)⁻¹‖ ≤ |x| * (K / (1 + x ^ 2)) := by
    intro x
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hK x) (abs_nonneg x)
  have hxK : ∀ x : ℝ, |x| * (K / (1 + x ^ 2)) ≤ K := by
    intro x
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm K]
    refine mul_le_mul_of_nonneg_right ?_ hK0
    nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  constructor
  · have hψ' : Integrable fun x : ℝ ↦ deriv ψ x :=
      integrable_of_mem_PW_one (AnalysisToolkit.deriv_mem_paleyWienerLp hψ)
    refine ((hψ'.norm.mul_const K).add (integrable_inv_one_add_sq.const_mul
      ((Cψ + ‖ψ z‖) * ((1 + ‖z‖ ^ 2) * K ^ 2)))).mono'
      (((hFd.contDiff (n := 1)).continuous_deriv le_rfl).comp
        continuous_ofReal).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [deriv_quotient hz hψ.1 hF x, Pi.add_apply]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hxb x).trans (hxK x)) (norm_nonneg _)
    · have h1 : ‖(x : ℂ) ^ 2 + z ^ 2‖ ≤ (1 + ‖z‖ ^ 2) * (1 + x ^ 2) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_pow, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
        nlinarith [mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg x)]
      rw [norm_mul, norm_mul, norm_pow, mul_assoc (Cψ + ‖ψ z‖)]
      refine mul_le_mul (hbψ x) ?_ (by positivity) (add_nonneg hCψ0 (norm_nonneg _))
      refine (mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) (hK x) 2) (by positivity)
        (by positivity)).trans_eq ?_
      have : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
      field_simp
  · have hlim : Tendsto (fun x : ℝ ↦ (Cψ + ‖ψ z‖) * K / ‖x‖) (cocompact ℝ) (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds tendsto_norm_cocompact_atTop
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs] at hx ⊢
    rw [hF x (hne x), mul_comm (x : ℂ), mul_assoc, norm_mul, mul_div_assoc]
    refine mul_le_mul (hbψ x) ((hxb x).trans ?_) (norm_nonneg _)
      (add_nonneg hCψ0 (norm_nonneg _))
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hx]
    have : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
    nlinarith

/-- The differences `F(t_n) - F(-t_n)` are the terms of the logarithmic derivatives of `Φ`
at `z` and `-z`. -/
private lemma quotient_sub_eq (ht : IsAdmissible t) {z : ℂ} (hz : z.im ≠ 0) {F : ℂ → ℂ}
    (hF : ∀ w : ℂ, w ^ 2 - z ^ 2 ≠ 0 →
      F w = w * (zeroProd t w - zeroProd t z) * (w ^ 2 - z ^ 2)⁻¹) (n : ℕ) :
    2 * (-1) ^ n * (F (t n) - F ((-t n : ℝ) : ℂ)) =
      2 * zeroProd t z * (1 / (z - (-1) ^ n * t n) + 1 / (-z - (-1) ^ n * t n)) := by
  have hne := ofReal_sq_sub_sq_ne_zero hz
  have hψt : zeroProd t (t n) = 0 := (ht.isZeroSeq_zeroProd.2.2.2 _).2 ⟨n, Or.inl rfl⟩
  have htz : (t n : ℂ) ^ 2 - z ^ 2 ≠ 0 := hne (t n)
  have h1 : (t n : ℂ) - z ≠ 0 := fun h0 ↦ htz (by linear_combination ((t n : ℂ) + z) * h0)
  have h2 : (t n : ℂ) + z ≠ 0 := fun h0 ↦ htz (by linear_combination ((t n : ℂ) - z) * h0)
  have : -(t n : ℂ) - z ≠ 0 := fun h0 ↦ h2 (by linear_combination -h0)
  have : -(t n : ℂ) + z ≠ 0 := fun h0 ↦ h1 (by linear_combination -h0)
  have h5 : z - (t n : ℂ) ≠ 0 := fun h0 ↦ h1 (by linear_combination -h0)
  have h6 : -z - (t n : ℂ) ≠ 0 := fun h0 ↦ h2 (by linear_combination -h0)
  have h7 : z + (t n : ℂ) ≠ 0 := fun h0 ↦ h2 (by linear_combination h0)
  have h8 : -z + (t n : ℂ) ≠ 0 := fun h0 ↦ h1 (by linear_combination h0)
  have htz' : (-(t n : ℂ)) ^ 2 - z ^ 2 ≠ 0 := by rwa [neg_sq]
  have hψt' : zeroProd t (-(t n : ℂ)) = 0 := by rw [zeroProd_neg]; exact hψt
  rw [ofReal_neg, hF _ htz, hF _ htz', hψt, hψt', neg_sq]
  rcases neg_one_pow_eq_or ℂ n with hn | hn <;> rw [hn]
  · rw [one_mul]
    field_simp
    ring
  · rw [neg_one_mul, sub_neg_eq_add, sub_neg_eq_add]
    field_simp
    ring

/-- The quadratic equation at a point outside the real line. -/
lemma quadraticEq_of_im_ne_zero (ht : IsAdmissible t)
    (h : ∀ f ∈ PW 1, ∫ x : ℝ, f x * (sgn t x : ℂ) = c * f 0) {z : ℂ}
    (hz : z.im ≠ 0) : z ^ 2 * (deriv (twistedProd t) z * twistedProd t (-z) +
    deriv (twistedProd t) (-z) * twistedProd t z) =
      c / 2 * (twistedProd t z * twistedProd t (-z) - 1) := by
  have hz0 : z ≠ 0 := fun h0 ↦ hz (by simp [h0])
  obtain ⟨F, hFd, hFexp, hF⟩ := exists_quotient ht hz
  obtain ⟨hF'i, hF0lim⟩ := integrable_deriv_quotient ht hz hFd hF
  -- integration by parts
  have hFr : ContDiff ℝ 1 (fun x : ℝ ↦ F x) :=
    (hFd.contDiff.restrict_scalars ℝ).comp ofRealCLM.contDiff
  have hdr : deriv (fun x : ℝ ↦ F x) = fun x : ℝ ↦ deriv F x := funext (deriv_comp_ofReal_eq hFd)
  have hF'PW : deriv F ∈ PW 1 := by
    refine ⟨fun w ↦ (hFd.analyticAt w).deriv.differentiableAt, hFexp.deriv hFd, ?_⟩
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    exact hF'i
  have h1 := hasSum_integral_deriv_mul_sgn ht hFr (hdr ▸ hF'i) hF0lim
  have h2 : ∫ x : ℝ, deriv F x * (sgn t x : ℂ) = c * deriv F 0 := h _ hF'PW
  have h3 : ∫ x : ℝ, deriv (fun x : ℝ ↦ F x) x * (sgn t x : ℂ) = c * deriv F 0 := by
    rw [← h2, hdr]
  rw [h3] at h1
  -- the values at the zeros
  have hΦ : ∀ w : ℂ, w.im ≠ 0 → twistedProd t w ≠ 0 := by
    intro w hw h0
    obtain ⟨n, hn⟩ := (ht.twistedProd_eq_zero_iff w).1 h0
    apply hw
    rw [hn, show (-1 : ℂ) ^ n * (t n : ℂ) = (((-1) ^ n * t n : ℝ) : ℂ) by push_cast; ring,
      ofReal_im]
  have hΦz := hΦ z hz
  have hΦnz := hΦ (-z) (by simpa using hz)
  have hL := (ht.hasSum_logDeriv_twistedProd hΦz).add (ht.hasSum_logDeriv_twistedProd hΦnz)
  have hψz : zeroProd t z = twistedProd t z * twistedProd t (-z) := ht.zeroProd_eq z
  have hF0 : deriv F 0 = (1 - zeroProd t z) / -z ^ 2 := by
    have := deriv_quotient hz ht.zeroProd_mem_PW.1 hF 0
    rw [ofReal_zero] at this
    rw [this, zeroProd_zero]
    have : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
    field_simp
    ring
  simp only [quotient_sub_eq ht hz hF] at h1
  have h4 := h1.unique (hL.mul_left (2 * zeroProd t z))
  rw [hF0, hψz] at h4
  have : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
  field_simp at h4
  linear_combination (-1 / 2 : ℂ) * h4

end HBFunction
