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

For the nodes `n + 3/2` the logarithmic derivative is an explicit cotangent, by the Mittag-Leffler
series of the cotangent. For an admissible sequence the difference is an absolutely convergent
series. So `Φ'/Φ → -iπ/2` when `Im z → +∞` in the strip `|Re z| ≤ 1`, in particular on the
imaginary axis. Compare Section 5 of Bondarenko, Ortega-Cerdà, Radchenko and Seip,
*The Hörmander–Bernhardsson extremal function*, arXiv 2504.05205.

Module documents: `blueprint/M02_TwistedProduct.md`, `blueprint/M04_DiffEq.md`.
-/

@[expose] public section

open Complex Filter Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {t : ℕ → ℝ}

/-- The logarithmic derivative of the product `Φ` of the numbers `n + 3/2`. -/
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

/-- The logarithmic derivative of `Φ` as a cotangent plus an absolutely convergent series. -/
theorem IsAdmissible.logDeriv_twistedProd_eq_cot_add (ht : IsAdmissible t)
    {z : ℂ} (hz : twistedProd t z ≠ 0) (hz' : (z + 1 / 2) / 2 ∈ Complex.integerComplement)
    (hs : Summable fun n ↦ ‖1 / (z - (-1) ^ n * t n) - 1 / (z - (-1) ^ n * node n)‖) :
    deriv (twistedProd t) z / twistedProd t z =
      Real.pi / 2 * cot (Real.pi * ((z + 1 / 2) / 2)) - 1 / (z + 1 / 2) +
        ∑' n, (1 / (z - (-1) ^ n * t n) - 1 / (z - (-1) ^ n * node n)) := by
  have h := (ht.hasSum_logDeriv_twistedProd hz).sub (hasSum_inv_sub_node hz')
  have h' := hs.of_norm.hasSum.tendsto_sum_nat
  rw [HasSum, conditional_filter_eq_map_range, tendsto_map'_iff] at h
  have := tendsto_nhds_unique h h'
  rw [← this]
  ring

/-- The difference of two simple fractions whose poles are at distance at most `δ`. -/
theorem norm_one_div_sub_sub_one_div_sub_le {z x y : ℂ} {δ A B : ℝ} (hxy : ‖x - y‖ ≤ δ)
    (hA : 0 < A) (hB : 0 < B) (hx : A ≤ ‖z - x‖) (hy : B ≤ ‖z - y‖) :
    ‖1 / (z - x) - 1 / (z - y)‖ ≤ δ / (A * B) := by
  have h1 : z - x ≠ 0 := norm_pos_iff.1 (hA.trans_le hx)
  have h2 : z - y ≠ 0 := norm_pos_iff.1 (hB.trans_le hy)
  have h3 : 1 / (z - x) - 1 / (z - y) = (x - y) / ((z - x) * (z - y)) := by
    rw [div_sub_div _ _ h1 h2]
    ring
  rw [h3, norm_div, norm_mul]
  exact div_le_div₀ ((norm_nonneg _).trans hxy) hxy (mul_pos hA hB)
    (mul_le_mul hx hy hB.le (norm_nonneg _))

/-- The distance between the zero `(-1)^n t_n` of `Φ` and the one of the nodes. -/
theorem norm_neg_one_pow_mul_sub_node (t : ℕ → ℝ) (n : ℕ) :
    ‖(-1 : ℂ) ^ n * t n - (-1) ^ n * node n‖ = |node n - t n| := by
  rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

/-- `cot (π (z + 1/2) / 2) → -i` when `Im z → +∞`. -/
private lemma tendsto_cot_of_tendsto_im {l : Filter ℂ} (him : Tendsto Complex.im l atTop) :
    Tendsto (fun z : ℂ ↦ cot (Real.pi * ((z + 1 / 2) / 2))) l (𝓝 (-I)) := by
  have hu : Tendsto (fun z : ℂ ↦ exp (I * Real.pi * (z + 1 / 2))) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h : ∀ z : ℂ, ‖exp (I * Real.pi * (z + 1 / 2))‖ = Real.exp (-(Real.pi * z.im)) := by
      intro z
      rw [Complex.norm_exp]
      simp
    simp only [h]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (him.const_mul_atTop Real.pi_pos)
  have h1 : Tendsto (fun u : ℂ ↦ I * (u + 1) / (u - 1)) (𝓝 0) (𝓝 (-I)) := by
    have h2 : ContinuousAt (fun u : ℂ ↦ I * (u + 1) / (u - 1)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have h3 : I * (0 + 1) / (0 - 1) = -I := by simp [div_neg]
    exact h3 ▸ h2.tendsto
  refine (h1.comp hu).congr fun z ↦ ?_
  have h4 : exp (I * Real.pi * (z + 1 / 2)) = exp (2 * I * (Real.pi * ((z + 1 / 2) / 2))) := by
    congr 1
    ring
  rw [Function.comp_apply, h4, Complex.cot_eq_exp_ratio]
  set u := exp (2 * I * (Real.pi * ((z + 1 / 2) / 2)))
  rw [show I * (1 - u) = -(I * (u - 1)) by ring, div_neg, ← div_div, div_right_comm, div_I]
  ring

/-- In the upper part of the strip `|Re z| ≤ 1` a real point `x` is at distance at least `|x| / 2`
from `z`. -/
private lemma half_abs_le_norm_sub {z : ℂ} (h2 : 2 ≤ z.im) (h1 : |z.re| ≤ 1) (x : ℝ) :
    |x| / 2 ≤ ‖z - x‖ := by
  rcases le_total 2 |x| with hx | hx
  · have h3 : |z.re - x| ≤ ‖z - x‖ := by simpa using Complex.abs_re_le_norm (z - x)
    have h4 := abs_sub_abs_le_abs_sub x z.re
    rw [abs_sub_comm x] at h4
    linarith
  · have h3 : z.im ≤ ‖z - x‖ := by simpa using Complex.im_le_norm (z - x)
    linarith

/-- The logarithmic derivative of `Φ` tends to `-iπ/2` in the upper part of the strip
`|Re z| ≤ 1`. -/
theorem IsAdmissible.tendsto_logDeriv_twistedProd_strip (ht : IsAdmissible t) :
    Tendsto (fun z ↦ deriv (twistedProd t) z / twistedProd t z)
      (comap Complex.im atTop ⊓ 𝓟 {z : ℂ | |z.re| ≤ 1}) (𝓝 (-(I * Real.pi / 2))) := by
  set l := comap Complex.im atTop ⊓ 𝓟 {z : ℂ | |z.re| ≤ 1}
  have him : Tendsto Complex.im l atTop := tendsto_comap.mono_left inf_le_left
  have hev : ∀ᶠ z in l, 2 ≤ z.im ∧ |z.re| ≤ 1 :=
    (him.eventually_ge_atTop 2).and (mem_inf_of_right (mem_principal_self _))
  -- a common lower bound of the absolute values of the zeros
  obtain ⟨c, hc, hct⟩ := ht.exists_mul_le
  set c' := min c 1
  have hc'0 : 0 < c' := lt_min hc one_pos
  have hzeros : ∀ n : ℕ, c' * (n + 1) ≤ |(-1) ^ n * t n| ∧
      c' * (n + 1) ≤ |(-1) ^ n * node n| := by
    intro n
    simp only [abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (ht.pos n), abs_of_pos (node_pos n)]
    refine ⟨le_trans ?_ (hct n), ?_⟩
    · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    · refine (mul_le_of_le_one_left (by positivity) (min_le_right c 1)).trans ?_
      unfold node
      linarith
  have hlow : ∀ z : ℂ, 2 ≤ z.im → |z.re| ≤ 1 → ∀ (n : ℕ) (x : ℝ), c' * (n + 1) ≤ |x| →
      c' * (n + 1) / 2 ≤ ‖z - x‖ := fun z h2 h1 n x hx ↦
    (by linarith : c' * (n + 1) / 2 ≤ |x| / 2).trans (half_abs_le_norm_sub h2 h1 x)
  -- the series of the differences is dominated
  obtain ⟨B, hdB⟩ := ht.exists_abs_node_sub_le
  set g : ℕ → ℝ := fun n ↦ B / (c' * (n + 1) / 2 * (c' * (n + 1) / 2)) with hg
  have hgs : Summable g := by
    refine (summable_one_div_nat_add_one_sq.mul_left (4 * B / c' ^ 2)).congr fun n ↦ ?_
    simp only [hg]
    field_simp
    ring
  have hterm : ∀ᶠ z : ℂ in l, ∀ n : ℕ,
      ‖1 / (z - (-1) ^ n * t n) - 1 / (z - (-1) ^ n * node n)‖ ≤ g n := by
    filter_upwards [hev] with z hz n
    have h1 := hlow z hz.1 hz.2 n _ (hzeros n).1
    have h2 := hlow z hz.1 hz.2 n _ (hzeros n).2
    push_cast at h1 h2
    exact norm_one_div_sub_sub_one_div_sub_le
      ((norm_neg_one_pow_mul_sub_node t n).trans_le (hdB n)) (by positivity) (by positivity) h1 h2
  have hD : Tendsto (fun z : ℂ ↦
      ∑' n, (1 / (z - (-1) ^ n * t n) - 1 / (z - (-1) ^ n * node n))) l (𝓝 0) := by
    have h0 : ∀ a : ℂ, Tendsto (fun z : ℂ ↦ 1 / (z - a)) l (𝓝 0) := by
      intro a
      simp only [one_div]
      refine tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
      refine tendsto_atTop_mono (fun z ↦ ?_) (tendsto_atTop_add_const_right _ (-a.im) him)
      simpa [sub_eq_add_neg] using Complex.im_le_norm (z - a)
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := l) (g := fun _ : ℕ ↦ (0 : ℂ))
      (f := fun z n ↦ 1 / (z - (-1) ^ n * t n) - 1 / (z - (-1) ^ n * node n)) hgs
      (fun n ↦ by simpa using (h0 _).sub (h0 _)) hterm
    simpa using h
  have hinv : Tendsto (fun z : ℂ ↦ 1 / (z + 1 / 2)) l (𝓝 0) := by
    simp only [one_div (_ + _)]
    refine tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
    refine tendsto_atTop_mono (fun z ↦ ?_) him
    simpa using Complex.im_le_norm (z + 1 / 2)
  have hlim := (((tendsto_cot_of_tendsto_im him).const_mul ((Real.pi : ℂ) / 2)).sub hinv).add hD
  have hval : (Real.pi : ℂ) / 2 * -I - 0 + 0 = -(I * Real.pi / 2) := by ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev, hterm] with z hz ht'
  have hΦ : twistedProd t z ≠ 0 := ht.twistedProd_ne_zero_of_im (by linarith [hz.1])
  have hz' : (z + 1 / 2) / 2 ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    have := congrArg Complex.im hk
    simp at this
    linarith [hz.1]
  exact (ht.logDeriv_twistedProd_eq_cot_add hΦ hz'
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ht' hgs)).symm

/-- `Φ'(iy)/Φ(iy) → -iπ/2` for `y → +∞`, for each admissible sequence. -/
theorem IsAdmissible.tendsto_logDeriv_twistedProd {t : ℕ → ℝ} (ht : IsAdmissible t) :
    Tendsto (fun y : ℝ ↦ deriv (twistedProd t) (I * y) / twistedProd t (I * y)) atTop
      (𝓝 (-(I * Real.pi / 2))) := by
  refine ht.tendsto_logDeriv_twistedProd_strip.comp
    (tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩)
  · exact tendsto_id.congr fun y ↦ by simp
  · exact Eventually.of_forall fun y ↦ by simp

end HBFunction
