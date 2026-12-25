/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.TwistedProduct
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# The logarithmic derivative of `Φ`, compared with the cotangent

For the nodes `n + 1/2` the logarithmic derivative is an explicit cotangent. For an admissible
sequence the difference is an absolutely convergent series, which tends to zero on the imaginary
axis.
-/

@[expose] public section

open Complex Filter Set SummationFilter Topology
open PointEval HB

namespace HBFunction

/-- The logarithmic derivative of the product `Φ` of the numbers `n + 1/2`. -/
theorem hasSum_inv_sub_node {z : ℂ} (hz : (z + 1 / 2) / 2 ∈ Complex.integerComplement) :
    HasSum (fun n ↦ 1 / (z - (-1) ^ n * node n))
      (Real.pi / 2 * cot (Real.pi * ((z + 1 / 2) / 2)) - 1 / (z + 1 / 2)) (conditional ℕ) := by
  set x := (z + 1 / 2) / 2 with hx
  have hv : Tendsto (fun n ↦ ‖(-1 : ℂ) ^ n * node n‖) atTop atTop := by
    refine tendsto_node_atTop.congr fun n ↦ ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_of_nonneg (node_pos n).le]
  refine hasSum_conditional_of_pairs ?_
    (tendsto_one_div_sub_of_tendsto_norm hv z)
  have h : HasSum (fun n ↦ cotTerm x n) (Real.pi * cot (Real.pi * x) - 1 / x) := by
    rw [cot_series_rep' hz]
    exact (summable_cotTerm hz).hasSum
  have e : Real.pi / 2 * cot (Real.pi * x) - 1 / (z + 1 / 2) =
      (1 / 2) * (Real.pi * cot (Real.pi * x) - 1 / x) := by
    rw [hx, one_div_div]
    ring
  rw [e]
  refine (h.mul_left (1 / 2)).congr_fun fun j ↦ ?_
  have e0 : z - (-1) ^ (2 * j) * (node (2 * j) : ℂ) = 2 * (x - (j + 1)) := by
    rw [pow_mul, neg_one_sq, one_pow, one_mul, hx, node]
    push_cast
    ring
  have e1 : z - (-1) ^ (2 * j + 1) * (node (2 * j + 1) : ℂ) = 2 * (x + (j + 1)) := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, hx, node]
    push_cast
    ring
  rw [e0, e1, cotTerm]
  simp only [one_div, mul_inv]
  ring

/-- `Φ'(iy)/Φ(iy) → -iπ/2` for `y → +∞`, for each admissible sequence. -/
theorem IsAdmissible.tendsto_logDeriv_twistedProd {t : ℕ → ℝ} (ht : IsAdmissible t) :
    Tendsto (fun y : ℝ ↦ deriv (twistedProd t) (I * y) / twistedProd t (I * y)) atTop
      (𝓝 (-(I * Real.pi / 2))) := by
  obtain ⟨c, hc, hct⟩ := ht.exists_mul_le
  -- the two series and their difference
  set D : ℝ → ℕ → ℂ := fun y n ↦
    1 / (I * y - (-1) ^ n * t n) - 1 / (I * y - (-1) ^ n * node n) with hD
  have hnorm : ∀ (y r : ℝ), 0 < r → ∀ n, r ≤ ‖I * y - (-1) ^ n * (r : ℂ)‖ := by
    intro y r hr n
    refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
    rcases neg_one_pow_eq_or ℂ n with h | h <;> simp [h, abs_of_pos hr]
  have hne : ∀ (y r : ℝ), 0 < r → ∀ n, I * y - (-1) ^ n * (r : ℂ) ≠ 0 := fun y r hr n ↦
    norm_pos_iff.1 (hr.trans_le (hnorm y r hr n))
  have hbound : Summable fun n ↦ ((node n - t n) ^ 2 + 1 / (c * (n + 1)) ^ 2) := by
    refine (TauCeti.memℓp_two_iff_summable_sq.1 ht.2.2).add ?_
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine (h.mul_left (1 / c ^ 2)).congr fun n ↦ ?_
    push_cast
    rw [div_mul_div_comm, one_mul, ← mul_pow]
  have hDle : ∀ y n, ‖D y n‖ ≤ (node n - t n) ^ 2 + 1 / (c * (n + 1)) ^ 2 := by
    intro y n
    have htn := ht.pos n
    have hun := node_pos n
    have h0 := hne y _ htn n
    have h1 := hne y _ hun n
    have e : D y n = ((-1) ^ n * ((t n : ℂ) - node n)) /
        ((I * y - (-1) ^ n * t n) * (I * y - (-1) ^ n * node n)) := by
      simp only [hD]
      rw [div_sub_div _ _ h0 h1]
      ring
    have hcn : 0 < c * ((n : ℝ) + 1) := by positivity
    have h2 : c * ((n : ℝ) + 1) ≤ ‖I * y - (-1) ^ n * t n‖ := (hct n).trans (hnorm y _ htn n)
    have h3 : (n : ℝ) + 1 ≤ ‖I * y - (-1) ^ n * node n‖ := by
      refine le_trans ?_ (hnorm y _ hun n)
      unfold node
      linarith
    rw [e, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have h4 : |node n - t n| / (c * (n + 1) * (n + 1)) ≤
        (node n - t n) ^ 2 + 1 / (c * (n + 1)) ^ 2 := by
      have h5 := two_mul_le_add_sq |node n - t n| (1 / (c * (n + 1)))
      rw [sq_abs, div_pow, one_pow, mul_one_div, mul_div_assoc] at h5
      have h6 : |node n - t n| / (c * (n + 1) * (n + 1)) ≤ |node n - t n| / (c * (n + 1)) := by
        exact div_le_div_of_nonneg_left (abs_nonneg _) hcn
          (le_mul_of_one_le_right hcn.le (by linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]))
      have h7 : 0 ≤ |node n - t n| / (c * (n + 1)) := by positivity
      linarith
    refine le_trans ?_ h4
    gcongr
  have hDs : ∀ y, Summable (D y) := fun y ↦ hbound.of_norm_bounded (hDle y)
  have hinv : ∀ a : ℂ, Tendsto (fun y : ℝ ↦ 1 / (I * y - a)) atTop (𝓝 0) := by
    intro a
    have h : Tendsto (fun y : ℝ ↦ ‖I * y - a‖) atTop atTop := by
      refine tendsto_atTop_mono (fun y ↦ ?_) (tendsto_atTop_add_const_right _ (-‖a‖) tendsto_id)
      have h1 := norm_sub_norm_le (I * y) a
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h1
      exact le_trans (by simpa [sub_eq_add_neg] using le_abs_self y) h1
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [one_div, norm_inv]
    exact h.inv_tendsto_atTop
  have hDt : Tendsto (fun y ↦ ∑' n, D y n) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (f := D) (g := fun _ : ℕ ↦ (0 : ℂ))
      (𝓕 := atTop) hbound (fun n ↦ by simpa [hD] using (hinv _).sub (hinv _))
      (Eventually.of_forall hDle)
    simpa using h
  -- the cotangent
  have hcot : Tendsto (fun y : ℝ ↦ cot (Real.pi * ((I * y + 1 / 2) / 2))) atTop (𝓝 (-I)) := by
    set q : ℝ → ℂ := fun y ↦ exp (2 * I * (Real.pi * ((I * y + 1 / 2) / 2))) with hq
    have hq0 : Tendsto q atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have e : ∀ y : ℝ, ‖q y‖ = Real.exp (-(Real.pi * y)) := fun y ↦ by
        simp only [hq]
        rw [Complex.norm_exp]
        congr 1
        simp [Complex.normSq]
        ring
      simp only [e]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop Real.pi_pos)
    have h : Tendsto (fun y ↦ -I * (1 + q y) / (1 - q y)) atTop
        (𝓝 (-I * (1 + 0) / (1 - 0))) :=
      ((hq0.const_add 1).const_mul (-I)).div (hq0.const_sub 1) (by simp)
    rw [add_zero, sub_zero, mul_one, div_one] at h
    refine h.congr fun y ↦ ?_
    set w : ℂ := Real.pi * ((I * y + 1 / 2) / 2) with hw
    have e2 : q y = exp (w * I) * exp (w * I) := by
      simp only [hq, ← hw]
      rw [← Complex.exp_add]
      ring_nf
    have e3 : exp (-w * I) = (exp (w * I))⁻¹ := by rw [neg_mul, Complex.exp_neg]
    have h0 := Complex.exp_ne_zero (w * I)
    rw [Complex.cot_eq_cos_div_sin, Complex.cos, Complex.sin, e2, e3]
    have e4 : ((exp (w * I))⁻¹ - exp (w * I)) * I / 2 =
        (1 - exp (w * I) * exp (w * I)) * I / (2 * exp (w * I)) := by
      field_simp
    have e5 : (exp (w * I) + (exp (w * I))⁻¹) / 2 =
        (1 + exp (w * I) * exp (w * I)) / (2 * exp (w * I)) := by
      field_simp
      ring
    rw [e4, e5, div_div_div_cancel_right₀ (mul_ne_zero two_ne_zero h0), div_mul_eq_div_div_swap,
      div_I]
    ring
  have hmain : Tendsto (fun y : ℝ ↦ Real.pi / 2 * cot (Real.pi * ((I * y + 1 / 2) / 2)) -
      1 / (I * y + 1 / 2) + ∑' n, D y n) atTop (𝓝 (Real.pi / 2 * -I - 0 + 0)) := by
    refine ((hcot.const_mul _).sub ?_).add hDt
    simpa only [sub_neg_eq_add] using hinv (-(1 / 2))
  have e : (Real.pi / 2 : ℂ) * -I - 0 + 0 = -(I * Real.pi / 2) := by ring
  rw [e] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  have hx : (I * y + 1 / 2) / 2 ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    have := congrArg Complex.im hk
    simp at this
    linarith
  have hΦ : twistedProd t (I * y) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := (ht.twistedProd_eq_zero_iff _).1 h
    have := congrArg Complex.im hn
    rcases neg_one_pow_eq_or ℂ n with h' | h' <;> simp [h'] at this <;> linarith
  have h1 := hasSum_conditional_nat_iff.1 (ht.hasSum_logDeriv_twistedProd hΦ)
  have h2 := (hasSum_conditional_nat_iff.1 (hasSum_inv_sub_node hx)).add
    (hDs y).hasSum.tendsto_sum_nat
  refine tendsto_nhds_unique (h2.congr fun N ↦ ?_) h1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by simp only [hD, add_sub_cancel]

end HBFunction
