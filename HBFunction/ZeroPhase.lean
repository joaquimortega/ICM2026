/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.FunctionalEq
public import HBFunction.ZeroPhase.Arctan

/-!
# The phase function `H` of the functional equation

`H(z) = z + (2/π) ∑ (-1)^{n+1} arctan(1/(2π 𝒞₁ z τ_n))`, the function used for Theorem 5.4 of the
paper. By the functional equation, `H(τ_n) = n + 1/2`, and `e^{iπ H(w)}` is a Cayley transform of
`e^{iπ H(z)}` for `w = i/(2π 𝒞₁ z)`. In the half-plane `Re z ≥ 1/2` the function `H` is a small
perturbation of the identity, so that the curve `Re H = 1` is given by the fixed points of a
contraction (`exists_curve`).

The general estimates are in `HBFunction.ZeroPhase.Arctan`.

Module document: `blueprint/M07_ZeroPhase.md`.

## Implementation notes

* `phaseSum_re_mem` is proved with the formula
  `Re arctan (1/Z) = (π/2 - arctan ((|Z|² - 1)/(2 Re Z)))/2` for `Re Z > 0`.
* In `norm_phase_sub_le` the bound is proved for the partial sums of even order, with
  `2 arctan (s/2)` as majorant in `s`, instead of an integral.
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

/-- The constant `2π 𝒞₁` of the inversion `z ↦ 1/(2π 𝒞₁ z)`. -/
noncomputable def invConst : ℝ := 2 * Real.pi * C₁

/-- The series `∑ (-1)^{n+1} arctan(1/(2π 𝒞₁ z τ_n))` (index `n ≥ 1`). -/
noncomputable def phaseSum (τ : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑'[conditional ℕ] n, (-1) ^ n * arctan (1 / (invConst * z * τ n))

/-- The phase function `H(z) = z + (2/π) ∑ (-1)^{n+1} arctan(1/(2π 𝒞₁ z τ_n))`. -/
noncomputable def phase (τ : ℕ → ℝ) (z : ℂ) : ℂ := z + 2 / Real.pi * phaseSum τ z

/-- The plane without the segment of the imaginary axis between `±i/(2π 𝒞₁ τ_1)`. -/
def phaseDomain (τ : ℕ → ℝ) : Set ℂ := {z | z.re ≠ 0 ∨ 1 / (invConst * τ 0) < |z.im|}

/-- `𝒞₁ ≥ 1/2`, since `𝒞₂ = 1`. -/
theorem half_le_C₁ : 1 / 2 ≤ C₁ := by
  have h := pointConst_nat_mul_le (p := 1) one_pos (k := 2) two_pos
  rw [show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num, pointConst_two, div_one] at h
  exact h

/-- The domain of `H` is open. -/
theorem isOpen_phaseDomain (τ : ℕ → ℝ) : IsOpen (phaseDomain τ) := by
  exact (isOpen_ne_fun continuous_re continuous_const).union
    (isOpen_lt continuous_const (continuous_abs.comp continuous_im))

/-- `2π𝒞₁ > 0`. -/
theorem invConst_pos : 0 < invConst := by
  have := C₁_pos
  unfold invConst
  positivity

/-- `2π𝒞₁ ≥ π`. -/
theorem pi_le_invConst : Real.pi ≤ invConst := by
  have := half_le_C₁
  unfold invConst
  nlinarith [Real.pi_pos]

private lemma ne_zero_of_mem_phaseDomain {τ : ℕ → ℝ} (h0 : 0 < τ 0) {z : ℂ}
    (hz : z ∈ phaseDomain τ) : z ≠ 0 := by
  rintro rfl
  have h : 0 ≤ 1 / (invConst * τ 0) := by
    have := invConst_pos
    positivity
  rcases hz with hz | hz
  · exact hz rfl
  · rw [zero_im, abs_zero] at hz
    linarith

private lemma mem_phaseDomain_of_re_pos {τ : ℕ → ℝ} {z : ℂ} (hz : 0 < z.re) :
    z ∈ phaseDomain τ := Or.inl hz.ne'

/-- The terms of `phaseSum` avoid the cuts of `arctan`. -/
private lemma offCut_term {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hτ : IsZeroSeq φ τ) {z : ℂ}
    (hz : z ∈ phaseDomain τ) (n : ℕ) :
    (1 / (invConst * z * τ n)).re ≠ 0 ∨ |(1 / (invConst * z * τ n)).im| < 1 := by
  have hk := invConst_pos
  have h0 : 0 < τ 0 := hτ.2.1
  have hn : τ 0 ≤ τ n := hτ.1.monotone n.zero_le
  have hτn : 0 < τ n := h0.trans_le hn
  have hz0 := ne_zero_of_mem_phaseDomain h0 hz
  have e : (1 / (invConst * z * τ n) : ℂ) = ((invConst * τ n)⁻¹ : ℝ) * z⁻¹ := by
    push_cast
    field_simp
  have hpos : 0 < (invConst * τ n)⁻¹ := by positivity
  rw [e, re_ofReal_mul, im_ofReal_mul, inv_re, inv_im]
  by_cases hre : z.re = 0
  · right
    have him : 1 / (invConst * τ 0) < |z.im| := hz.resolve_left (not_not.2 hre)
    have hy : 0 < |z.im| := lt_trans (by positivity) him
    have hns : normSq z = |z.im| * |z.im| := by
      rw [normSq_apply, hre, abs_mul_abs_self]
      ring
    have h1 : |(invConst * τ n)⁻¹ * (-z.im / normSq z)| = 1 / (invConst * τ n * |z.im|) := by
      rw [abs_mul, abs_of_pos hpos, abs_div, abs_neg, abs_of_nonneg (normSq_nonneg z), hns]
      field_simp
    rw [h1, div_lt_one (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at him
    calc 1 < |z.im| * (invConst * τ 0) := him
      _ ≤ invConst * τ n * |z.im| := by
        rw [mul_comm]
        gcongr
  · left
    exact mul_ne_zero hpos.ne' (div_ne_zero hre (normSq_pos.2 hz0).ne')

private lemma one_div_term (z : ℂ) (a : ℝ) : 1 / (invConst * z * a) = 1 / (invConst * z) / a := by
  rw [div_div]

/-- The series `phaseSum` is the sum of the pairs, for every `z`. -/
private lemma hasSum_term {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hτ : IsZeroSeq φ τ) (z : ℂ) :
    HasSum (fun n ↦ (-1) ^ n * arctan (1 / (invConst * z * τ n)))
      (∑' j, (arctan (1 / (invConst * z) / τ (2 * j)) -
        arctan (1 / (invConst * z) / τ (2 * j + 1)))) (conditional ℕ) := by
  simp only [one_div_term z]
  exact hasSum_alternating_of_pairs (summable_arctan_pairs hτ _).hasSum (tendsto_arctan_div hτ _)

private lemma phaseSum_eq_tsum {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hτ : IsZeroSeq φ τ) (z : ℂ) :
    phaseSum τ z = ∑' j, (arctan (1 / (invConst * z) / τ (2 * j)) -
      arctan (1 / (invConst * z) / τ (2 * j + 1))) :=
  (hasSum_term hτ z).tsum_eq

section

variable {φ : ℂ → ℂ} {τ : ℕ → ℝ}

/-- The series `phaseSum` converges, in the order of `ℕ`, at every point. -/
theorem hasSum_phaseSum (hτ : IsZeroSeq φ τ) (z : ℂ) :
    HasSum (fun n ↦ (-1) ^ n * arctan (1 / (invConst * z * τ n))) (phaseSum τ z)
      (conditional ℕ) := by
  have h := hasSum_term hτ z
  rwa [← phaseSum_eq_tsum hτ] at h

/-- `H` is holomorphic on `phaseDomain`. -/
theorem differentiableOn_phase (hτ : IsZeroSeq φ τ) :
    DifferentiableOn ℂ (phase τ) (phaseDomain τ) := by
  refine differentiableOn_id.add (DifferentiableOn.const_mul (fun z₀ hz₀ ↦ ?_) _)
  have hk := invConst_pos
  have hp := hτ.pos
  have hz0 : 0 < ‖z₀‖ := norm_pos_iff.2 (ne_zero_of_mem_phaseDomain hτ.2.1 hz₀)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_phaseDomain τ) z₀ hz₀
  set U := Metric.ball z₀ (min r (‖z₀‖ / 2))
  have hUd : U ⊆ phaseDomain τ := (Metric.ball_subset_ball (min_le_left _ _)).trans hball
  set C := 1 / (invConst * (‖z₀‖ / 2)) with hC
  have hc : ∀ z ∈ U, ‖1 / (invConst * z)‖ ≤ C := by
    intro z hz
    have h1 : ‖z - z₀‖ < ‖z₀‖ / 2 := by
      rw [← dist_eq_norm]
      exact lt_of_lt_of_le (Metric.mem_ball.1 hz) (min_le_right _ _)
    have h2 := norm_sub_norm_le z₀ z
    rw [norm_sub_rev] at h2
    have h3 : ‖z₀‖ / 2 ≤ ‖z‖ := by linarith
    rw [norm_div, norm_one, norm_mul, norm_real, Real.norm_of_nonneg hk.le, hC]
    gcongr
  have hdiff : ∀ n, DifferentiableOn ℂ (fun z ↦ arctan (1 / (invConst * z) / τ n)) U := by
    intro n z hz
    have hz' := hUd hz
    have hz1 := ne_zero_of_mem_phaseDomain hτ.2.1 hz'
    have hoff := offCut_term hτ hz' n
    rw [one_div_term] at hoff
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ 1 / (invConst * z) / τ n) z :=
      ((differentiableAt_const _).div (differentiableAt_id.const_mul _)
        (mul_ne_zero (ofReal_ne_zero.2 hk.ne') hz1)).div_const _
    exact ((hasDerivAt_arctan_of_offCut hoff).differentiableAt.comp z h1).differentiableWithinAt
  have h2 : Tendsto (fun j : ℕ ↦ 2 * j) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ show j ≤ 2 * j by lia) tendsto_id
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((hτ.2.2.1.comp h2).const_div_atTop C).eventually_le_const
      (show (0 : ℝ) < 1 / 2 by norm_num))
  set P : ℕ → ℂ → ℂ := fun j z ↦ arctan (1 / (invConst * z) / τ (2 * j)) -
    arctan (1 / (invConst * z) / τ (2 * j + 1))
  have htail : DifferentiableOn ℂ (fun z ↦ ∑' j, P (j + N) z) U := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun j ↦ 2 * C * (1 / τ (2 * (j + N)) - 1 / τ (2 * (j + N) + 1)))
      (((summable_nat_add_iff N).2 (summable_inv_pairs hτ)).mul_left _)
      (fun j ↦ (hdiff _).sub (hdiff _)) Metric.isOpen_ball fun j z hz ↦ ?_
    have h3 : ‖1 / (invConst * z)‖ / τ (2 * (j + N)) ≤ 1 / 2 :=
      le_trans (div_le_div_of_nonneg_right (hc z hz) (hp _).le) (hN _ (Nat.le_add_left _ _))
    refine (norm_pair_le hτ h3).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hc z hz) zero_le_two) ?_)
    exact sub_nonneg.2 (one_div_le_one_div_of_le (hp _) (hτ.1.monotone (Nat.le_succ _)))
  have hsum : DifferentiableOn ℂ (fun z ↦ ∑ j ∈ Finset.range N, P j z + ∑' j, P (j + N) z) U :=
    (DifferentiableOn.fun_sum fun j _ ↦ (hdiff _).sub (hdiff _)).add htail
  have h4 : DifferentiableOn ℂ (phaseSum τ) U := by
    refine hsum.congr fun z _ ↦ ?_
    rw [phaseSum_eq_tsum hτ]
    exact ((summable_arctan_pairs hτ _).sum_add_tsum_nat_add N).symm
  have hmem : z₀ ∈ U := Metric.mem_ball_self (lt_min hr (half_pos hz0))
  exact (h4.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableWithinAt

/-- `H` is odd. On the segment removed from `phaseDomain` this fails, because `arctan` is not odd
on its cut. -/
theorem phase_neg (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : z ∈ phaseDomain τ) :
    phase τ (-z) = -phase τ z := by
  have h : phaseSum τ (-z) = -phaseSum τ z := by
    unfold phaseSum
    rw [← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [show (1 / (invConst * -z * τ n) : ℂ) = -(1 / (invConst * z * τ n)) by
      rw [mul_neg, neg_mul, div_neg], arctan_neg_of_offCut (offCut_term hτ hz n), mul_neg]
  unfold phase
  rw [h]
  ring

/-- `H` commutes with conjugation on `phaseDomain`. -/
theorem phase_conj (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : z ∈ phaseDomain τ) :
    phase τ (starRingEnd ℂ z) = starRingEnd ℂ (phase τ z) := by
  have h : phaseSum τ (starRingEnd ℂ z) = starRingEnd ℂ (phaseSum τ z) := by
    unfold phaseSum
    rw [Complex.conj_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [show (1 / (invConst * starRingEnd ℂ z * τ n) : ℂ) =
        starRingEnd ℂ (1 / (invConst * z * τ n)) by
      simp only [map_div₀, map_one, map_mul, conj_ofReal],
      arctan_conj_of_offCut (offCut_term hτ hz n)]
    simp only [map_mul, map_pow, map_neg, map_one]
  unfold phase
  rw [h]
  simp only [map_add, map_mul, map_div₀, map_ofNat, conj_ofReal]

/-- `e^{iπ H(z)} = e^{iπ z} Φ(-i/(kz)) / Φ(i/(kz))`, `k = 2π 𝒞₁`. -/
theorem exp_phase (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : z ∈ phaseDomain τ) :
    twistedProd τ (I / (invConst * z)) ≠ 0 ∧ twistedProd τ (-(I / (invConst * z))) ≠ 0 ∧
      exp (I * Real.pi * phase τ z) = exp (I * Real.pi * z) *
        twistedProd τ (-(I / (invConst * z))) / twistedProd τ (I / (invConst * z)) := by
  have ht := isAdmissible_of_isExtremal hφ hτ
  have hk := invConst_pos
  have hp := hτ.pos
  have hz0 := ne_zero_of_mem_phaseDomain hτ.2.1 hz
  have hkz : (invConst : ℂ) * z ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hk.ne') hz0
  set ζ := I / (invConst * z) with hζ
  have hne : ∀ x : ℂ, x = ζ ∨ x = -ζ → twistedProd τ x ≠ 0 := by
    intro x hx h
    obtain ⟨n, hn⟩ := (ht.twistedProd_eq_zero_iff x).1 h
    obtain ⟨r, hr, hrz⟩ : ∃ r : ℝ, |r| = τ n ∧ x = r :=
      ⟨(-1) ^ n * τ n, by rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (hp n)],
        by rw [hn]; push_cast; rfl⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [abs_zero] at hr
      exact (hp n).ne hr
    obtain ⟨ε, hε, hεr⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ζ = (ε * r : ℝ) := by
      rcases hx with hx | hx
      · exact ⟨1, abs_one, by rw [one_mul, ← hrz, hx]⟩
      · exact ⟨-1, by norm_num, by rw [neg_one_mul, ofReal_neg, ← hrz, hx, neg_neg]⟩
    have hε0 : ε ≠ 0 := by
      rintro rfl
      norm_num at hε
    have hzr : z = ((invConst * (ε * r))⁻¹ : ℝ) * I := by
      have h1 : ζ * (invConst * z) = I := div_mul_cancel₀ _ hkz
      rw [hεr] at h1
      have h2 : ((invConst * (ε * r) : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.2 (mul_ne_zero hk.ne' (mul_ne_zero hε0 hr0))
      rw [ofReal_inv, eq_inv_mul_iff_mul_eq₀ h2, ← h1]
      push_cast
      ring
    have hre : z.re = 0 := by rw [hzr, re_ofReal_mul, I_re, mul_zero]
    have him : |z.im| = 1 / (invConst * τ n) := by
      rw [hzr, im_ofReal_mul, I_im, mul_one, abs_inv, abs_mul, abs_mul, abs_of_pos hk, hε,
        one_mul, hr, one_div]
    have h3 := hz.resolve_left (not_not.2 hre)
    rw [him] at h3
    refine h3.not_ge (one_div_le_one_div_of_le (mul_pos hk (hp 0)) ?_)
    exact mul_le_mul_of_nonneg_left (hτ.1.monotone n.zero_le) hk.le
  have h1 := hne ζ (Or.inl rfl)
  have h2 := hne (-ζ) (Or.inr rfl)
  refine ⟨h1, h2, ?_⟩
  have hprod : ∀ x : ℂ, Tendsto (fun N ↦ ∏ n ∈ Finset.range N, (1 + (-1) ^ (n + 1) * x / τ n))
      atTop (𝓝 (twistedProd τ x)) := by
    intro x
    exact TauCeti.hasProd_conditional_nat_iff.1 (ht.hasProd_twistedProd x)
  have hsum : Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
      (-1) ^ n * arctan (1 / (invConst * z * τ n))) atTop (𝓝 (phaseSum τ z)) := by
    exact TauCeti.hasSum_conditional_nat_iff.1 (hasSum_phaseSum hτ _)
  have hfac : ∀ n, exp (2 * I * ((-1) ^ n * arctan (1 / (invConst * z * τ n)))) =
      (1 + (-1) ^ (n + 1) * -ζ / τ n) / (1 + (-1) ^ (n + 1) * ζ / τ n) := by
    intro n
    have hoff := offCut_term hτ hz n
    have he : 1 / (invConst * z * τ n) * I = ζ / τ n := by
      rw [hζ]
      field_simp
    rcases Nat.even_or_odd n with hn | hn
    · rw [hn.neg_one_pow, one_mul, exp_two_I_arctan hoff, he, pow_succ, hn.neg_one_pow]
      ring
    · rw [hn.neg_one_pow, neg_one_mul, mul_neg, exp_neg, exp_two_I_arctan hoff, he, inv_div,
        pow_succ, hn.neg_one_pow]
      ring
  have hlim : exp (2 * I * phaseSum τ z) = twistedProd τ (-ζ) / twistedProd τ ζ := by
    refine tendsto_nhds_unique ((continuous_exp.tendsto _).comp (hsum.const_mul (2 * I))) ?_
    refine ((hprod (-ζ)).div (hprod ζ) h1).congr fun N ↦ ?_
    rw [Function.comp_apply, Finset.mul_sum, exp_sum, Pi.div_apply, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun n _ ↦ (hfac n).symm
  rw [mul_div_assoc, ← hlim, ← exp_add]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  unfold phase
  field_simp

/-- The functional equation in terms of `u = e^{iπ H(w)}`. -/
theorem twistedProd_mul_exp_eq (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {w : ℂ}
    (hw : w ∈ phaseDomain τ) :
    2 * √(Real.pi * C₁) * w * exp (1 / (4 * C₁ * w)) * twistedProd τ w =
      exp (I * Real.pi / 4 - I * Real.pi / 2 * w) * twistedProd τ (I / (invConst * w)) *
        (1 - I * exp (I * Real.pi * phase τ w)) ∧
    -(2 * √(Real.pi * C₁) * w * exp (-(1 / (4 * C₁ * w)))) * twistedProd τ (-w) =
      exp (-(I * Real.pi / 4) - I * Real.pi / 2 * w) * twistedProd τ (I / (invConst * w)) *
        (1 + I * exp (I * Real.pi * phase τ w)) := by
  have hC : (0 : ℝ) < C₁ := C₁_pos
  have hw0 := ne_zero_of_mem_phaseDomain hτ.2.1 hw
  obtain ⟨h1, -, hu⟩ := exp_phase hφ hτ hw
  set ζ := I / (invConst * w) with hζ
  set u := exp (I * Real.pi * phase τ w)
  have hm : twistedProd τ (-ζ) = u * twistedProd τ ζ * exp (-(I * Real.pi * w)) := by
    rw [hu, exp_neg]
    have := exp_ne_zero (I * Real.pi * w)
    field_simp
  have hs : (2 * √(Real.pi * C₁) : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')
  have hinv : ∀ x : ℂ, x ≠ 0 → 1 / (2 * Real.pi * I * C₁ * x) = -(I / (invConst * x)) := by
    intro x hx
    have hC' : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hC.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    unfold invConst
    push_cast
    field_simp
    rw [I_sq]
    ring
  have hF := solvesFunctionalEq_twistedProd hφ hτ
  have e1 : exp (-(I * Real.pi / 4) + I * Real.pi / 2 * w) =
      exp (I * Real.pi / 4 - I * Real.pi / 2 * w) * exp (-(I * Real.pi / 2)) *
        exp (I * Real.pi * w) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have e2 : exp (I * Real.pi / 4 + I * Real.pi / 2 * w) =
      exp (-(I * Real.pi / 4) - I * Real.pi / 2 * w) * exp (I * Real.pi / 2) *
        exp (I * Real.pi * w) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have hIn : exp (-(I * Real.pi / 2)) = -I := by
    rw [show -(I * Real.pi / 2) = -(Real.pi : ℂ) / 2 * I by ring, exp_neg_pi_div_two_mul_I]
  have hIp : exp (I * Real.pi / 2) = I := by
    rw [show I * Real.pi / 2 = (Real.pi : ℂ) / 2 * I by ring, exp_pi_div_two_mul_I]
  have hew : exp (I * Real.pi * w) * exp (-(I * Real.pi * w)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  constructor
  · have h := hF w hw0
    rw [hinv w hw0, neg_neg, ← hζ, eq_div_iff (mul_ne_zero hs hw0)] at h
    rw [hm, e1, hIn] at h
    linear_combination h - (exp (I * Real.pi / 4 - I * Real.pi / 2 * w) * I * u *
      twistedProd τ ζ) * hew
  · have h := hF (-w) (neg_ne_zero.2 hw0)
    rw [hinv (-w) (neg_ne_zero.2 hw0), mul_neg (invConst : ℂ), div_neg, neg_neg, ← hζ,
      eq_div_iff (mul_ne_zero hs (neg_ne_zero.2 hw0))] at h
    rw [show (1 : ℂ) / (4 * C₁ * -w) = -(1 / (4 * C₁ * w)) by rw [mul_neg, div_neg],
      show -(I * Real.pi / 4) + I * Real.pi / 2 * -w =
        -(I * Real.pi / 4) - I * Real.pi / 2 * w by ring,
      show I * Real.pi / 4 - I * Real.pi / 2 * -w =
        I * Real.pi / 4 + I * Real.pi / 2 * w by ring, hm, e2, hIp] at h
    linear_combination h + (exp (-(I * Real.pi / 4) - I * Real.pi / 2 * w) * I * u *
      twistedProd τ ζ) * hew

/-- **The Cayley transform.** If `z` and `w = i/(kz)` are in `phaseDomain τ`, then
`e^{iπ H(z)} (1 - i u) = i (1 + i u)` with `u = e^{iπ H(w)}`. -/
theorem exp_phase_mul (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z : ℂ}
    (hz : z ∈ phaseDomain τ) (hw : I / (invConst * z) ∈ phaseDomain τ) :
    exp (I * Real.pi * phase τ z) * (1 - I * exp (I * Real.pi * phase τ (I / (invConst * z)))) =
      I * (1 + I * exp (I * Real.pi * phase τ (I / (invConst * z)))) := by
  have hk := invConst_pos
  have hC : (0 : ℝ) < C₁ := C₁_pos
  have hz0 := ne_zero_of_mem_phaseDomain hτ.2.1 hz
  obtain ⟨h1, -, hV⟩ := exp_phase hφ hτ hz
  set w := I / (invConst * z) with hwdef
  have hw0 := ne_zero_of_mem_phaseDomain hτ.2.1 hw
  have hzw : I / (invConst * w) = z := by
    have : (invConst : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
    rw [hwdef]
    field_simp
  obtain ⟨e1, e2⟩ := twistedProd_mul_exp_eq hφ hτ hw
  rw [hzw] at e1 e2
  rw [hV]
  set u := exp (I * Real.pi * phase τ w) with hu
  have hs : (2 * √(Real.pi * C₁) : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')
  have hz2 : twistedProd τ z ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_mul] at e1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs hw0) (exp_ne_zero _)) h1 e1
  set q := exp (-(1 / (4 * C₁ * w))) with hq
  have hq' : exp (1 / (4 * C₁ * w)) = q⁻¹ := by rw [hq, exp_neg, inv_inv]
  have hVz : exp (I * Real.pi * z) = q ^ 2 := by
    rw [hq, ← exp_natCast_mul]
    congr 1
    have hC' : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hC.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [← hzw]
    unfold invConst
    push_cast
    field_simp
    rw [I_sq]
    ring
  have hE : exp (I * Real.pi / 4 - I * Real.pi / 2 * w) =
      I * exp (-(I * Real.pi / 4) - I * Real.pi / 2 * w) := by
    have hIp : exp (I * Real.pi / 2) = I := by
      rw [show I * Real.pi / 2 = (Real.pi : ℂ) / 2 * I by ring, exp_pi_div_two_mul_I]
    conv_rhs => enter [1]; rw [← hIp]
    rw [← exp_add]
    congr 1
    ring
  rw [hq', hE] at e1
  set E := exp (-(I * Real.pi / 4) - I * Real.pi / 2 * w)
  have hE0 : E ≠ 0 := exp_ne_zero _
  have hq0 : q ≠ 0 := exp_ne_zero _
  rw [hVz, div_mul_eq_mul_div, div_eq_iff h1]
  have key : q ^ 2 * twistedProd τ (-w) * (1 - I * u) * (E * twistedProd τ z) =
      I * (1 + I * u) * twistedProd τ w * (E * twistedProd τ z) := by
    have e3 : 2 * √(Real.pi * C₁) * w * twistedProd τ w =
        q * (I * E * twistedProd τ z * (1 - I * u)) := by
      rw [← e1]
      field_simp
    linear_combination (I * q * twistedProd τ (-w)) * e3 + (I * twistedProd τ w) * e2 +
      (q ^ 2 * twistedProd τ (-w) * E * twistedProd τ z * (1 - I * u)) * I_sq
  exact mul_right_cancel₀ (mul_ne_zero hE0 hz2) key

private lemma re_phase (τ : ℕ → ℝ) (z : ℂ) :
    (phase τ z).re = z.re + 2 / Real.pi * (phaseSum τ z).re := by
  rw [phase, add_re, show (2 / Real.pi : ℂ) = ((2 / Real.pi : ℝ) : ℂ) by push_cast; rfl,
    re_ofReal_mul]

/-- For `Re z > 0` the real part of the perturbation is positive and less than the one of its first
term, which decreases in `|Im z|`. -/
theorem phaseSum_re_mem (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : 0 < z.re) :
    (phaseSum τ z).re ∈ Ioo 0 (Real.arctan (1 / (invConst * τ 0 * z.re))) := by
  have hk := invConst_pos
  have h0 : 0 < τ 0 := hτ.2.1
  have h := (hasSum_term hτ z)
  rw [← phaseSum_eq_tsum hτ] at h
  have hre : HasSum (fun n ↦ (-1) ^ n * (arctan (1 / (invConst * z * τ n))).re)
      (phaseSum τ z).re (conditional ℕ) := by
    refine (h.map reCLM reCLM.continuous).congr_fun fun n ↦ ?_
    rw [Function.comp_apply, reCLM_apply,
      show ((-1 : ℂ) ^ n) = (((-1) ^ n : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
  obtain ⟨h1, h2⟩ := alternating_mem_Ioo (strictAnti_re_term hτ hk hz) hre
  refine ⟨h1, h2.trans_le ?_⟩
  set X := invConst * τ 0 * z.re with hX
  have hX0 : 0 < X := by positivity
  have e : Real.arctan (1 / X) =
      (Real.pi / 2 - Real.arctan ((X ^ 2 - 1) / (2 * X))) / 2 := by
    have h3 := re_arctan_one_div (Z := (X : ℂ)) (by simpa using hX0)
    rw [show (1 / (X : ℂ)) = ((1 / X : ℝ) : ℂ) by push_cast; rfl, ← ofReal_arctan, ofReal_re,
      ofReal_re, normSq_ofReal, ← pow_two] at h3
    exact h3
  have e' : invConst * z.re * τ 0 = X := by rw [hX]; ring
  rw [re_term hk h0 hz, e, e']
  have h4 : X ^ 2 ≤ invConst ^ 2 * normSq z * τ 0 ^ 2 := by
    have h5 : z.re ^ 2 ≤ normSq z := by
      rw [normSq_apply]
      nlinarith [sq_nonneg z.im]
    calc X ^ 2 = invConst ^ 2 * z.re ^ 2 * τ 0 ^ 2 := by rw [hX]; ring
      _ ≤ _ := by gcongr
  have h6 := Real.arctan_strictMono.monotone
    (show (X ^ 2 - 1) / (2 * X) ≤ (invConst ^ 2 * normSq z * τ 0 ^ 2 - 1) / (2 * X) by
      gcongr)
  linarith

/-- `Re H(z) > Re z` for `Re z > 0`. -/
theorem phase_re_pos (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : 0 < z.re) :
    z.re < (phase τ z).re := by
  have h := (phaseSum_re_mem hτ hz).1
  have := Real.pi_pos
  rw [re_phase]
  exact lt_add_of_pos_right _ (by positivity)

private lemma abs_sub_node_le {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hφ : IsExtremal 1 φ)
    (hτ : IsZeroSeq φ τ) (n : ℕ) : |τ n - node n| ≤ 0.13 := by
  obtain ⟨hs, hle⟩ := theorem1_forall hφ hτ
  refine le_trans (Real.abs_le_sqrt ?_) hle
  have e : (τ n - node n) ^ 2 = (τ n - ((n : ℝ) + 1) - 1 / 2) ^ 2 := by
    rw [node]
    ring
  rw [e]
  exact hs.le_tsum n fun _ _ ↦ sq_nonneg _

/-- The first zero is at least `1.37`. -/
theorem le_tau_zero {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    1.37 ≤ τ 0 := by
  have h := (abs_le.1 (abs_sub_node_le hφ hτ 0)).1
  rw [node, Nat.cast_zero] at h
  norm_num at h ⊢
  linarith

private lemma le_invConst_mul {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hφ : IsExtremal 1 φ)
    (hτ : IsZeroSeq φ τ) : 4.3 ≤ invConst * τ 0 := by
  have h1 := le_tau_zero hφ hτ
  have h2 := pi_le_invConst
  have h3 := Real.pi_gt_d2
  calc (4.3 : ℝ) ≤ 3.14 * 1.37 := by norm_num
    _ ≤ invConst * τ 0 := mul_le_mul (by linarith) h1 (by norm_num) invConst_pos.le

/-- `Re H(z) < 1` for `0 < Re z ≤ 1/2`. -/
theorem phase_re_lt_one (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : 0 < z.re)
    (hz' : z.re ≤ 1 / 2) : (phase τ z).re < 1 := by
  have h := (phaseSum_re_mem hτ hz).2
  have hK := le_invConst_mul hφ hτ
  set K := invConst * τ 0
  have hKz : 0 < K * z.re := mul_pos (lt_of_lt_of_le (by norm_num) hK) hz
  have h1 : Real.pi / 4 < Real.arctan (K / 2) := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono (by norm_num at hK ⊢; linarith)
  have h2 := concaveOn_arctan.2 (show (0 : ℝ) ∈ Ici 0 from self_mem_Ici)
    (show K / 2 ∈ Ici (0 : ℝ) from mem_Ici.2 (by norm_num at hK; linarith))
    (show 0 ≤ 1 - 2 * z.re by linarith) (show 0 ≤ 2 * z.re by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.arctan_zero] at h2
  rw [show 2 * z.re * (K / 2) = K * z.re by ring] at h2
  have h3 : Real.pi * z.re / 2 < Real.arctan (K * z.re) := by
    refine lt_of_lt_of_le ?_ h2
    have := mul_lt_mul_of_pos_left h1 (show 0 < 2 * z.re by linarith)
    linarith
  rw [one_div, Real.arctan_inv_of_pos hKz] at h
  have h4 : (phaseSum τ z).re < Real.pi / 2 * (1 - z.re) := by linarith
  have h5 := mul_lt_mul_of_pos_left h4 (show 0 < 2 / Real.pi by positivity)
  rw [show 2 / Real.pi * (Real.pi / 2 * (1 - z.re)) = 1 - z.re by
    field_simp] at h5
  rw [re_phase]
  linarith

/-- `Re (H(z) - z) < 1/2` for `Re z ≥ 1/2`. -/
theorem phase_re_lt_add (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : 1 / 2 ≤ z.re) :
    (phase τ z).re < z.re + 1 / 2 := by
  have hz0 : 0 < z.re := by linarith
  have h := (phaseSum_re_mem hτ hz0).2
  have hK := le_invConst_mul hφ hτ
  set K := invConst * τ 0
  have h1 : 1 / (K * z.re) < 1 := by
    have : 1 < K * z.re := by
      calc (1 : ℝ) < 4.3 * (1 / 2) := by norm_num
        _ ≤ K * z.re := mul_le_mul hK hz (by norm_num) (le_trans (by norm_num) hK)
    rw [div_lt_one (by linarith)]
    exact this
  have h2 : (phaseSum τ z).re < Real.pi / 4 :=
    h.trans (Real.arctan_one ▸ Real.arctan_strictMono h1)
  have h3 := mul_lt_mul_of_pos_left h2 (show 0 < 2 / Real.pi by positivity)
  rw [show 2 / Real.pi * (Real.pi / 4) = 1 / 2 by
    field_simp
    ring] at h3
  rw [re_phase]
  linarith

private lemma phase_ofReal_eq_re {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hτ : IsZeroSeq φ τ) {w : ℝ}
    (hw : w ≠ 0) : phase τ w = (phase τ w).re := by
  have h := phase_conj hτ (z := (w : ℂ)) (Or.inl (by simpa using hw))
  rw [conj_ofReal] at h
  exact (conj_eq_iff_re.1 h.symm).symm

/-- `H(τ_n) = n + 1/2`. -/
theorem phase_zero (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (n : ℕ) :
    phase τ (τ n) = node n := by
  have ht := isAdmissible_of_isExtremal hφ hτ
  have hτn : 0 < τ n := hτ.pos n
  have hw : (τ n : ℂ) ∈ phaseDomain τ := Or.inl (by simpa using hτn.ne')
  obtain ⟨h1, -, -⟩ := exp_phase hφ hτ hw
  obtain ⟨e1, e2⟩ := twistedProd_mul_exp_eq hφ hτ hw
  set s := (phase τ (τ n)).re with hs
  have hreal : phase τ (τ n) = s := phase_ofReal_eq_re hτ hτn.ne'
  have h0 : twistedProd τ ((-1) ^ n * τ n) = 0 := (ht.twistedProd_eq_zero_iff _).2 ⟨n, rfl⟩
  have hnode : exp (I * Real.pi * node n) = (-1) ^ n * -I := by
    have h3 : exp (I * Real.pi * (3 / 2)) = -I := by
      rw [show I * Real.pi * (3 / 2) = (Real.pi : ℂ) * I + (Real.pi : ℂ) / 2 * I by ring,
        exp_add, exp_pi_mul_I, exp_pi_div_two_mul_I, neg_one_mul]
    rw [show I * Real.pi * (node n : ℂ) = n * ((Real.pi : ℂ) * I) + I * Real.pi * (3 / 2) by
      rw [node]; push_cast; ring, exp_add, exp_natCast_mul, exp_pi_mul_I, h3]
  have hu : exp (I * Real.pi * phase τ (τ n)) = exp (I * Real.pi * node n) := by
    rw [hnode]
    set u := exp (I * Real.pi * phase τ (τ n))
    rcases Nat.even_or_odd n with hn | hn
    · rw [hn.neg_one_pow, one_mul] at h0 ⊢
      rw [h0, mul_zero, eq_comm, mul_eq_zero] at e1
      have h2 := e1.resolve_left (mul_ne_zero (exp_ne_zero _) h1)
      linear_combination I * h2 + u * I_mul_I
    · rw [hn.neg_one_pow] at h0 ⊢
      rw [neg_one_mul] at h0
      rw [h0, mul_zero, eq_comm, mul_eq_zero] at e2
      have h2 := e2.resolve_left (mul_ne_zero (exp_ne_zero _) h1)
      linear_combination (-I) * h2 + u * I_mul_I
  have h4 : exp (I * Real.pi * (s - node n)) = 1 := by
    rw [mul_sub, exp_sub, ← hreal, hu, div_self (exp_ne_zero _)]
  obtain ⟨m, hm⟩ := exp_eq_one_iff.1 h4
  have h5 : s - node n = 2 * m := by
    have : I * Real.pi ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
    have h6 : (s : ℂ) - node n = 2 * m := mul_left_cancel₀ this (by rw [hm]; ring)
    exact_mod_cast h6
  have h7 : |s - node n| < 2 := by
    have h8 := phaseSum_re_mem hτ (z := (τ n : ℂ)) (by simpa using hτn)
    have h9 : s = τ n + 2 / Real.pi * (phaseSum τ (τ n)).re := by
      rw [hs, re_phase, ofReal_re]
    have h10 : 2 / Real.pi * (phaseSum τ (τ n)).re < 1 := by
      have h11 := mul_lt_mul_of_pos_left (h8.2.trans (Real.arctan_lt_pi_div_two _))
        (show 0 < 2 / Real.pi by positivity)
      rwa [show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp] at h11
    have h12 : 0 < 2 / Real.pi * (phaseSum τ (τ n)).re :=
      mul_pos (by positivity) h8.1
    have h13 := abs_le.1 (abs_sub_node_le hφ hτ n)
    norm_num at h13
    rw [abs_lt]
    constructor <;> linarith [h13.1, h13.2]
  have h14 : m = 0 := by
    rw [h5, abs_mul, abs_two] at h7
    have h15 : |(m : ℝ)| < 1 := by linarith
    have h16 : |m| < 1 := by exact_mod_cast h15
    exact Int.abs_lt_one_iff.1 h16
  rw [h14, Int.cast_zero, mul_zero, sub_eq_zero] at h5
  rw [hreal, h5]

/-- For `0 < w < 1/2`, the Cayley transform determines `cos (π H(w))`. -/
private lemma exists_cos_phase {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hφ : IsExtremal 1 φ)
    (hτ : IsZeroSeq φ τ) {w : ℝ} (hw : 0 < w) (hw' : w < 1 / 2) :
    ∃ s r : ℝ, phase τ w = s ∧ 0 < s ∧ s < 1 ∧ 0 < r ∧
      r = Real.exp (-(1 / (2 * C₁ * w))) * (twistedProd τ (-w)).re / (twistedProd τ w).re ∧
      Real.cos (Real.pi * s) = -(2 * r) / (1 + r ^ 2) := by
  have ht := isAdmissible_of_isExtremal hφ hτ
  have hk := invConst_pos
  have hC : (0 : ℝ) < C₁ := C₁_pos
  have hτ0 := le_tau_zero hφ hτ
  have hwτ : w < τ 0 := by
    norm_num at hτ0
    linarith
  have hkw : (invConst : ℂ) ≠ 0 := ofReal_ne_zero.2 hk.ne'
  have hwc : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  set z : ℂ := I / (invConst * w) with hzdef
  have hzw : I / (invConst * z) = (w : ℂ) := by
    rw [hzdef]
    field_simp
  have hz : z ∈ phaseDomain τ := by
    refine Or.inr ?_
    have e : z = ((invConst * w)⁻¹ : ℝ) * I := by
      rw [hzdef]
      push_cast
      ring
    rw [e, im_ofReal_mul, I_im, mul_one, abs_of_pos (by positivity), ← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left hwτ hk)
  have hwd : (w : ℂ) ∈ phaseDomain τ := Or.inl (by simpa using hw.ne')
  obtain ⟨p, hp, hpe⟩ := exists_twistedProd_pos hτ ht (x := w) (by rwa [abs_of_pos hw])
  obtain ⟨q, hq, hqe⟩ := exists_twistedProd_pos hτ ht (x := -w)
    (by rwa [abs_neg, abs_of_pos hw])
  rw [ofReal_neg] at hqe
  set s := (phase τ w).re
  have hreal : phase τ w = s := phase_ofReal_eq_re hτ hw.ne'
  have hs0 : 0 < s := by
    have := phase_re_pos hτ (z := (w : ℂ)) (by simpa using hw)
    rw [ofReal_re] at this
    exact hw.trans this
  have hs1 : s < 1 :=
    phase_re_lt_one hφ hτ (z := (w : ℂ)) (by simpa using hw) (by simpa using hw'.le)
  set r := Real.exp (-(1 / (2 * C₁ * w))) * q / p with hr
  have hr0 : 0 < r := by positivity
  refine ⟨s, r, hreal, hs0, hs1, hr0, ?_, ?_⟩
  · rw [hqe, hpe, ofReal_re, ofReal_re]
  have hV : exp (I * Real.pi * phase τ z) = r := by
    obtain ⟨-, -, h⟩ := exp_phase hφ hτ hz
    rw [h, hzw, hqe, hpe, hr]
    have e : exp (I * Real.pi * z) = (Real.exp (-(1 / (2 * C₁ * w))) : ℂ) := by
      rw [ofReal_exp]
      congr 1
      have hC' : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hC.ne'
      have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [hzdef]
      unfold invConst
      push_cast
      field_simp
      rw [I_sq]
    rw [e]
    push_cast
    ring
  have h := exp_phase_mul hφ hτ hz (hzw ▸ hwd)
  rw [hzw, hV, hreal, show I * Real.pi * (s : ℂ) = ((Real.pi * s : ℝ) : ℂ) * I by
    push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin] at h
  set c := Real.cos (Real.pi * s)
  set d := Real.sin (Real.pi * s)
  have h1 := congrArg re h
  have h2 := congrArg im h
  simp only [mul_re, mul_im, sub_re, sub_im, add_re, add_im, one_re, one_im, I_re, I_im,
    ofReal_re, ofReal_im, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero,
    zero_sub] at h1 h2
  rw [eq_div_iff (by positivity)]
  linear_combination h1 - r * h2

/-- For `w > 0`, `H(w)` is a real number larger than `1/2`. -/
theorem phase_ofReal (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {w : ℝ} (hw : 0 < w) :
    ∃ s : ℝ, phase τ w = s ∧ 1 / 2 < s := by
  refine ⟨(phase τ w).re, phase_ofReal_eq_re hτ hw.ne', ?_⟩
  rcases le_or_gt (1 / 2) w with h | h
  · have := phase_re_pos hτ (z := (w : ℂ)) (by simpa using hw)
    rw [ofReal_re] at this
    exact h.trans_lt this
  · obtain ⟨s, r, hs, hs0, -, hr, -, hc⟩ := exists_cos_phase hφ hτ hw h
    rw [hs, ofReal_re]
    by_contra hle
    rw [not_lt] at hle
    have h1 : 0 ≤ Real.cos (Real.pi * s) := by
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · have := mul_pos Real.pi_pos hs0
        linarith [Real.pi_pos]
      · have := mul_le_mul_of_nonneg_left hle Real.pi_pos.le
        linarith
    have h2 : -(2 * r) / (1 + r ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    linarith

/-- `H(w) → 1/2` when `w → 0`, `w > 0`. -/
theorem tendsto_phase_zero (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    Tendsto (fun w : ℝ ↦ (phase τ w).re) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have ht := isAdmissible_of_isExtremal hφ hτ
  have hC : (0 : ℝ) < C₁ := C₁_pos
  set r : ℝ → ℝ := fun w ↦
    Real.exp (-(1 / (2 * C₁ * w))) * (twistedProd τ (-w)).re / (twistedProd τ w).re
  have hΦ : ∀ f : ℝ → ℂ, Continuous f → f 0 = 0 →
      Tendsto (fun w ↦ (twistedProd τ (f w)).re) (𝓝[>] 0) (𝓝 1) := by
    intro f hf h0
    have h : Continuous fun w ↦ (twistedProd τ (f w)).re :=
      continuous_re.comp (ht.differentiable_twistedProd.continuous.comp hf)
    have h' := h.tendsto 0
    rw [h0, twistedProd_zero, one_re] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  have hr0 : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun w : ℝ ↦ 1 / (2 * C₁ * w)) (𝓝[>] 0) atTop := by
      have h2 := tendsto_inv_nhdsGT_zero.const_mul_atTop (show 0 < (2 * C₁)⁻¹ by positivity)
      refine h2.congr fun w ↦ ?_
      rw [one_div, mul_inv (2 * C₁)]
    have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have h4 := (h3.mul (hΦ (fun w ↦ -(w : ℂ)) continuous_ofReal.neg (by simp))).div
      (hΦ (fun w ↦ (w : ℂ)) continuous_ofReal (by simp)) one_ne_zero
    rw [zero_mul, zero_div] at h4
    exact h4
  have h5 : Tendsto (fun w ↦ Real.arccos (-(2 * r w) / (1 + r w ^ 2)) / Real.pi) (𝓝[>] 0)
      (𝓝 (1 / 2)) := by
    have h6 : Tendsto (fun w ↦ -(2 * r w) / (1 + r w ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have h7 := ((hr0.const_mul 2).neg).div ((hr0.pow 2).const_add 1) (by norm_num)
      simp only [mul_zero, neg_zero, zero_div] at h7
      exact h7
    have h8 := ((Real.continuous_arccos.tendsto 0).comp h6).div_const Real.pi
    rwa [Real.arccos_zero, show Real.pi / 2 / Real.pi = 1 / 2 by field_simp] at h8
  refine h5.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with w hw
  obtain ⟨s, r', hs, hs0, hs1, -, hr', hc⟩ := exists_cos_phase hφ hτ hw.1 hw.2
  have e : r w = r' := hr'.symm
  rw [e, ← hc, hs, ofReal_re, Real.arccos_cos (mul_pos Real.pi_pos hs0).le
    (mul_le_of_le_one_right Real.pi_pos.le hs1.le), mul_div_cancel_left₀ _ Real.pi_ne_zero]

/-- `H(z) - z → 0` when `|z| → ∞`. -/
theorem tendsto_phase_sub (hτ : IsZeroSeq φ τ) :
    Tendsto (fun z ↦ phase τ z - z) (Bornology.cobounded ℂ) (𝓝 0) := by
  have h0 : 0 < τ 0 := hτ.2.1
  set c : ℂ → ℂ := fun z ↦ 1 / (invConst * z) with hc
  have hc0 : Tendsto (fun z ↦ ‖c z‖) (Bornology.cobounded ℂ) (𝓝 0) := by
    have h := (tendsto_inv₀_cobounded.const_mul ((invConst : ℂ)⁻¹)).norm
    rw [mul_zero, norm_zero] at h
    refine h.congr fun z ↦ ?_
    simp only [hc, one_div, mul_inv]
  set T := ∑' j, (1 / τ (2 * j) - 1 / τ (2 * j + 1))
  have hsum : Tendsto (phaseSum τ) (Bornology.cobounded ℂ) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun z ↦ 2 * ‖c z‖ * T) ?_ ?_
    · have h1 : ∀ᶠ z in Bornology.cobounded ℂ, ‖c z‖ / τ 0 ≤ 1 / 2 :=
        (show Tendsto (fun z ↦ ‖c z‖ / τ 0) (Bornology.cobounded ℂ) (𝓝 0) by
          simpa using hc0.div_const (τ 0)).eventually_le_const (by norm_num)
      filter_upwards [h1] with z hz
      rw [phaseSum_eq_tsum hτ]
      refine tsum_of_norm_bounded ((summable_inv_pairs hτ).hasSum.mul_left (2 * ‖c z‖))
        fun j ↦ norm_pair_le hτ (le_trans ?_ hz)
      exact div_le_div_of_nonneg_left (norm_nonneg _) h0 (hτ.1.monotone (Nat.zero_le _))
    · simpa using (hc0.const_mul 2).mul_const T
  have h := hsum.const_mul (2 / Real.pi : ℂ)
  rw [mul_zero] at h
  refine h.congr fun z ↦ ?_
  rw [phase, add_sub_cancel_left]

/-- `H(z) → ∞` when `|z| → ∞`. -/
theorem tendsto_phase_cobounded (hτ : IsZeroSeq φ τ) :
    Tendsto (phase τ) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono' _ ?_
    (tendsto_atTop_add_const_right _ (-1) tendsto_norm_cobounded_atTop)
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_phase_sub hτ)).eventually_le_const
    one_pos] with w hw
  have := norm_sub_norm_le w (phase τ w)
  rw [norm_sub_rev] at this
  linarith

/-- `H - id` is a contraction on the half-plane `Re z ≥ 1/2`. -/
theorem norm_phase_sub_le (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z w : ℂ}
    (hz : 1 / 2 ≤ z.re) (hw : 1 / 2 ≤ w.re) :
    ‖(phase τ z - z) - (phase τ w - w)‖ ≤ 9 / 10 * ‖z - w‖ := by
  have hK := le_invConst_mul hφ hτ
  have hlim : ∀ x : ℂ, 1 / 2 ≤ x.re → Tendsto (fun M ↦ ∑ j ∈ Finset.range M,
      (arctan (1 / ((invConst * τ (2 * j) : ℝ) * x)) -
        arctan (1 / ((invConst * τ (2 * j + 1) : ℝ) * x)))) atTop (𝓝 (phaseSum τ x)) := by
    intro x _
    have e : ∀ n, (1 / ((invConst * τ n : ℝ) * x) : ℂ) = 1 / (invConst * x) / τ n := by
      intro n
      rw [div_div]
      push_cast
      ring
    simp only [e]
    rw [phaseSum_eq_tsum hτ]
    exact (summable_arctan_pairs hτ _).hasSum.tendsto_sum_nat
  have h : ‖phaseSum τ z - phaseSum τ w‖ ≤ 0.94 * ‖z - w‖ :=
    le_of_tendsto' ((hlim z hz).sub (hlim w hw)).norm fun M ↦
      norm_partialSum_sub_le hτ invConst_pos hK M hz hw
  have e : (phase τ z - z) - (phase τ w - w) =
      ((2 / Real.pi : ℝ) : ℂ) * (phaseSum τ z - phaseSum τ w) := by
    unfold phase
    push_cast
    ring
  have h2 : 2 / Real.pi ≤ 2 / 3 :=
    div_le_div_of_nonneg_left zero_le_two three_pos Real.pi_gt_three.le
  rw [e, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  calc 2 / Real.pi * ‖phaseSum τ z - phaseSum τ w‖ ≤ 2 / 3 * (0.94 * ‖z - w‖) :=
        mul_le_mul h2 h (norm_nonneg _) (by norm_num)
    _ ≤ 9 / 10 * ‖z - w‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)

/-- The curve `Re H = 1`: for each real `y` there is a point `ν(y)` with `H(ν(y)) = 1 + iy`, it is
the only one in the right half-plane, and it depends continuously on `y`. -/
theorem exists_curve (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    ∃ ν : ℝ → ℂ, Continuous ν ∧ (∀ y, 1 / 2 < (ν y).re ∧ (ν y).re < 1 ∧
      phase τ (ν y) = 1 + y * I) ∧ (∀ z : ℂ, 0 < z.re → ∀ y : ℝ, phase τ z = 1 + y * I → z = ν y) ∧
      (∀ y, ν (-y) = starRingEnd ℂ (ν y)) := by
  set ρ : ℂ → ℂ := fun z ↦ ⟨max z.re (1 / 2), z.im⟩ with hρ
  have hρre : ∀ z, 1 / 2 ≤ (ρ z).re := fun z ↦ le_max_right _ _
  have hρid : ∀ z : ℂ, 1 / 2 ≤ z.re → ρ z = z := fun z hz ↦
    Complex.ext (max_eq_left hz) rfl
  have hρlip : ∀ a b, ‖ρ a - ρ b‖ ≤ ‖a - b‖ := by
    intro a b
    rw [norm_def, norm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [normSq_apply, normSq_apply]
    have h := sq_le_sq.2 (abs_max_sub_max_le_abs a.re b.re (1 / 2))
    simp only [hρ, sub_re, sub_im]
    nlinarith only [h]
  set F : ℝ → ℂ → ℂ := fun y z ↦ 1 + y * I - (phase τ (ρ z) - ρ z) with hF
  have hlip : ∀ a b, ‖(phase τ (ρ a) - ρ a) - (phase τ (ρ b) - ρ b)‖ ≤ 9 / 10 * ‖a - b‖ :=
    fun a b ↦ (norm_phase_sub_le hφ hτ (hρre a) (hρre b)).trans
      (mul_le_mul_of_nonneg_left (hρlip a b) (by norm_num))
  have hcontr : ∀ y, ContractingWith (9 / 10) (F y) := by
    intro y
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have e : F y a - F y b =
        -((phase τ (ρ a) - ρ a) - (phase τ (ρ b) - ρ b)) := by
      simp only [hF]
      ring
    rw [e, norm_neg]
    simpa using hlip a b
  set ν : ℝ → ℂ := fun y ↦ ContractingWith.fixedPoint (F y) (hcontr y)
  have hfix : ∀ y, F y (ν y) = ν y := fun y ↦ (hcontr y).fixedPoint_isFixedPt
  have hre : ∀ y, 1 / 2 < (ν y).re ∧ (ν y).re < 1 := by
    intro y
    have h1 := hρre (ν y)
    have h2 := phase_re_pos hτ (z := ρ (ν y)) (lt_of_lt_of_le (by norm_num) h1)
    have h3 := phase_re_lt_add hφ hτ h1
    have h4 : (ν y).re = 1 - ((phase τ (ρ (ν y))).re - (ρ (ν y)).re) := by
      conv_lhs => rw [← hfix y]
      simp [hF]
    constructor <;> linarith
  have huniq : ∀ z : ℂ, 0 < z.re → ∀ y : ℝ, phase τ z = 1 + y * I → z = ν y := by
    intro z hz y h
    have h1 : 1 / 2 < z.re := by
      by_contra h2
      have := phase_re_lt_one hφ hτ hz (not_lt.1 h2)
      rw [h] at this
      simp at this
    refine (hcontr y).fixedPoint_unique (show F y z = z from ?_)
    simp only [hF, hρid z h1.le, h]
    ring
  refine ⟨ν, ?_, fun y ↦ ⟨(hre y).1, (hre y).2, ?_⟩, huniq, fun y ↦ ?_⟩
  · refine (LipschitzWith.of_dist_le_mul (K := 10) fun y y' ↦ ?_).continuous
    have e : ν y - ν y' = ((y - y' : ℝ) : ℂ) * I -
        ((phase τ (ρ (ν y)) - ρ (ν y)) - (phase τ (ρ (ν y')) - ρ (ν y'))) := by
      conv_lhs => rw [← hfix y, ← hfix y']
      simp only [hF]
      push_cast
      ring
    have h1 : ‖ν y - ν y'‖ ≤ |y - y'| + 9 / 10 * ‖ν y - ν y'‖ := by
      conv_lhs => rw [e]
      refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) (hlip _ _))
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    rw [dist_eq_norm, Real.dist_eq, NNReal.coe_ofNat]
    linarith
  · have h := hfix y
    simp only [hF, hρid _ (hre y).1.le] at h
    linear_combination -h
  · have h1 : 0 < (ν y).re := lt_trans (by norm_num) (hre y).1
    have h2 : phase τ (ν y) = 1 + y * I := by
      have h := hfix y
      simp only [hF, hρid _ (hre y).1.le] at h
      linear_combination -h
    refine (huniq _ (by simpa using h1) (-y) ?_).symm
    rw [phase_conj hτ (mem_phaseDomain_of_re_pos h1), h2]
    simp

end

end HBFunction
