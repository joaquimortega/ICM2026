/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.TwistedProduct
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Estimates for the phase function

The complex arctangent off its cuts, the series of its values at `c / τ_n` summed in pairs, and
the kernel `-s / (1 + s² z²)`.
-/

public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval

namespace HBFunction

/-- Off the two cuts of `arctan` the Cayley transform `(1 + i w) / (1 - i w)` avoids `(-∞, 0]`. -/
theorem offCut {w : ℂ} (hw : w.re ≠ 0 ∨ |w.im| < 1) :
    (1 + w * I) / (1 - w * I) ∈ slitPlane ∧ 1 + w * I ≠ 0 ∧ 1 - w * I ≠ 0 := by
  have h1 : 1 + w * I ≠ 0 := by
    intro h
    have hr := congrArg re h
    have hi := congrArg im h
    simp only [add_re, one_re, mul_re, I_re, mul_zero, I_im, mul_one, zero_sub, zero_re,
      add_im, one_im, mul_im, add_zero, zero_add, zero_im] at hr hi
    rcases hw with hw | hw
    · exact hw hi
    · rw [show w.im = 1 by linarith] at hw
      norm_num at hw
  have h2 : 1 - w * I ≠ 0 := by
    intro h
    have hr := congrArg re h
    have hi := congrArg im h
    simp only [sub_re, one_re, mul_re, I_re, mul_zero, I_im, mul_one, zero_sub, zero_re,
      sub_im, one_im, mul_im, add_zero, zero_im] at hr hi
    rcases hw with hw | hw
    · exact hw (by linarith)
    · rw [show w.im = -1 by linarith] at hw
      norm_num at hw
  refine ⟨?_, h1, h2⟩
  rw [mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨hre, him⟩ := hc
  set q := (1 + w * I) / (1 - w * I) with hq
  have e : q = (q.re : ℂ) := Complex.ext (by simp) (by simpa using him)
  have h3 : 1 + w * I = (q.re : ℂ) * (1 - w * I) := by
    rw [← e, hq, div_mul_cancel₀ _ h2]
  have hr := congrArg re h3
  have hi := congrArg im h3
  simp only [add_re, one_re, mul_re, I_re, mul_zero, I_im, mul_one, zero_sub, sub_re, ofReal_re,
    ofReal_im, sub_im, one_im, mul_im, add_zero, zero_mul, sub_zero, add_im, zero_add] at hr hi
  have hwr : w.re = 0 := by
    have h4 : w.re * (1 + q.re) = 0 := by linear_combination hi
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact h5
    · have : q.re = -1 := by linarith
      rw [this] at hr
      linarith
  rcases hw with hw | hw
  · exact hw hwr
  · have := abs_lt.1 hw
    nlinarith

/-- `arctan` is odd off its cuts. -/
theorem arctan_neg_of_offCut {w : ℂ} (hw : w.re ≠ 0 ∨ |w.im| < 1) :
    arctan (-w) = -arctan w := by
  have e : (1 + -w * I) / (1 - -w * I) = ((1 + w * I) / (1 - w * I))⁻¹ := by
    rw [inv_div]
    ring
  unfold arctan
  rw [e, log_inv _ (slitPlane_arg_ne_pi (offCut hw).1)]
  ring

/-- `arctan` commutes with conjugation off its cuts. -/
theorem arctan_conj_of_offCut {w : ℂ} (hw : w.re ≠ 0 ∨ |w.im| < 1) :
    arctan (starRingEnd ℂ w) = starRingEnd ℂ (arctan w) := by
  have e : (1 + starRingEnd ℂ w * I) / (1 - starRingEnd ℂ w * I) =
      (starRingEnd ℂ ((1 + w * I) / (1 - w * I)))⁻¹ := by
    simp only [map_div₀, map_add, map_sub, map_mul, map_one, conj_I, inv_div]
    ring
  have ha := slitPlane_arg_ne_pi (offCut hw).1
  unfold arctan
  rw [e, log_inv _ (by rw [arg_conj, ite_eq_right ha]; intro h; exact ha (by
      linarith [neg_pi_lt_arg ((1 + w * I) / (1 - w * I)), Real.pi_pos])), log_conj _ ha]
  simp only [map_mul, map_div₀, map_neg, conj_I, map_ofNat]
  ring

/-- `e^{2 i arctan w}` is the Cayley transform of `w`. -/
theorem exp_two_I_arctan {w : ℂ} (hw : w.re ≠ 0 ∨ |w.im| < 1) :
    exp (2 * I * arctan w) = (1 + w * I) / (1 - w * I) := by
  have h := offCut hw
  have e : 2 * I * arctan w = log ((1 + w * I) / (1 - w * I)) := by
    unfold arctan
    linear_combination (-log ((1 + w * I) / (1 - w * I))) * I_mul_I
  rw [e, exp_log (div_ne_zero h.2.1 h.2.2)]

/-- The derivative of `arctan` off its cuts. -/
theorem hasDerivAt_arctan_of_offCut {w : ℂ} (hw : w.re ≠ 0 ∨ |w.im| < 1) :
    HasDerivAt arctan (1 / (1 + w ^ 2)) w := by
  obtain ⟨hs, -, h2⟩ := offCut hw
  have hn : HasDerivAt (fun x : ℂ ↦ 1 + x * I) I w := by
    simpa using ((hasDerivAt_id w).mul_const I).const_add 1
  have hd : HasDerivAt (fun x : ℂ ↦ 1 - x * I) (-I) w := by
    simpa using ((hasDerivAt_id w).mul_const I).const_sub 1
  have h := ((hn.fun_div hd h2).clog hs).const_mul (-I / 2)
  refine h.congr_deriv ?_
  have h3 : 1 + w ^ 2 = (1 + w * I) * (1 - w * I) := by
    linear_combination (w ^ 2) * I_mul_I
  have h4 : I * (1 - w * I) - (1 + w * I) * -I = 2 * I := by ring
  rw [h3, h4]
  field_simp
  rw [I_sq]
  ring

/-- The disc of radius `1/2` avoids the cuts of `arctan`. -/
theorem offCut_of_norm_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : w.re ≠ 0 ∨ |w.im| < 1 :=
  Or.inr ((abs_im_le_norm w).trans_lt (hw.trans_lt (by norm_num)))

/-- `arctan` is `2`-Lipschitz on the disc of radius `1/2`. -/
theorem norm_arctan_sub_le {a b : ℂ} (ha : ‖a‖ ≤ 1 / 2) (hb : ‖b‖ ≤ 1 / 2) :
    ‖arctan a - arctan b‖ ≤ 2 * ‖a - b‖ := by
  refine (convex_closedBall (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun w ↦ 1 / (1 + w ^ 2))
    (fun w hw ↦ (hasDerivAt_arctan_of_offCut
      (offCut_of_norm_le (by simpa using hw))).hasDerivWithinAt)
    (fun w hw ↦ ?_) (by simpa using hb) (by simpa using ha)
  have hw' : ‖w‖ ≤ 1 / 2 := by simpa using hw
  have h1 : 1 / 2 ≤ ‖1 + w ^ 2‖ := by
    have h2 := norm_sub_norm_le (1 : ℂ) (-(w ^ 2))
    rw [norm_one, norm_neg, norm_pow, sub_neg_eq_add] at h2
    nlinarith [norm_nonneg w]
  rw [norm_div, norm_one, div_le_iff₀ (lt_of_lt_of_le (by norm_num) h1)]
  linarith

/-- The real part of `arctan (1/Z)` in the right half-plane. -/
theorem re_arctan_one_div {Z : ℂ} (hZ : 0 < Z.re) :
    (arctan (1 / Z)).re =
      (Real.pi / 2 - Real.arctan ((normSq Z - 1) / (2 * Z.re))) / 2 := by
  have hZ0 : Z ≠ 0 := fun h ↦ by simp [h] at hZ
  have hZI : Z - I ≠ 0 := fun h ↦ by
    have := congrArg re h
    simp at this
    linarith
  set v : ℂ := ⟨normSq Z - 1, 2 * Z.re⟩ with hv
  have hq : (1 + 1 / Z * I) / (1 - 1 / Z * I) = (((normSq (Z - I))⁻¹ : ℝ) : ℂ) * v := by
    have e1 : (1 + 1 / Z * I) / (1 - 1 / Z * I) = (Z + I) / (Z - I) := by
      have : (1 - 1 / Z * I) = (Z - I) / Z := by field_simp
      have h' : (1 + 1 / Z * I) = (Z + I) / Z := by field_simp
      rw [this, h']
      field_simp
    have e2 : (Z + I) * starRingEnd ℂ (Z - I) = v := by
      apply Complex.ext <;> simp [hv, normSq_apply] <;> ring
    rw [e1, div_eq_mul_inv, inv_def, ← e2]
    push_cast
    ring
  have harg : arg v = Real.pi / 2 - Real.arctan ((normSq Z - 1) / (2 * Z.re)) := by
    set a := normSq Z - 1
    set b := 2 * Z.re
    have hb0 : 0 < b := by linarith
    have hr : 0 < ‖v‖ := norm_pos_iff.2 fun h ↦ by
      have : b = 0 := congrArg im h
      linarith
    have hn : ‖v‖ = b * √(1 + (a / b) ^ 2) := by
      rw [norm_def, show normSq v = b ^ 2 * (1 + (a / b) ^ 2) by
        rw [hv, normSq_mk]; field_simp; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb0.le]
    have : 0 < √(1 + (a / b) ^ 2) := by positivity
    set θ := Real.pi / 2 - Real.arctan (a / b) with hθ
    have hc : ‖v‖ * Real.cos θ = a := by
      rw [hθ, Real.cos_pi_div_two_sub, Real.sin_arctan, hn]
      field_simp
    have hsin : ‖v‖ * Real.sin θ = b := by
      rw [hθ, Real.sin_pi_div_two_sub, Real.cos_arctan, hn]
      field_simp
    have e : v = (‖v‖ : ℂ) * (Complex.cos θ + Complex.sin θ * I) := by
      apply Complex.ext
      · rw [re_ofReal_mul]
        simpa [cos_ofReal_re, sin_ofReal_im] using hc.symm
      · rw [im_ofReal_mul]
        simpa [sin_ofReal_re, cos_ofReal_im] using hsin.symm
    conv_lhs => rw [e]
    refine arg_mul_cos_add_sin_mul_I hr ⟨?_, ?_⟩
    · have := Real.arctan_lt_pi_div_two (a / b)
      linarith [Real.pi_pos]
    · have := Real.neg_pi_div_two_lt_arctan (a / b)
      linarith
  have hpos : 0 < (normSq (Z - I))⁻¹ := inv_pos.2 (normSq_pos.2 hZI)
  have h : (arctan (1 / Z)).re = arg v / 2 := by
    unfold arctan
    rw [hq, show -I / 2 * log ((((normSq (Z - I))⁻¹ : ℝ) : ℂ) * v) =
      -(I * log ((((normSq (Z - I))⁻¹ : ℝ) : ℂ) * v)) / (2 : ℝ) by push_cast; ring,
      div_ofReal_re, neg_re, I_mul_re, neg_neg, log_im, arg_ofReal_mul hpos]
  rw [h, harg]

/-- The norm of `c / a` for `a > 0`. -/
theorem norm_term {c : ℂ} {a : ℝ} (ha : 0 < a) : ‖c / a‖ = ‖c‖ / a := by
  rw [norm_div, norm_real, Real.norm_of_nonneg ha.le]

/-- The reciprocals of the zeros, subtracted in pairs, are summable. -/
theorem summable_inv_pairs {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hτ : IsZeroSeq φ τ) :
    Summable fun j ↦ 1 / τ (2 * j) - 1 / τ (2 * j + 1) := by
  have hp : ∀ n, 0 < τ n := fun n ↦ hτ.2.1.trans_le (hτ.1.monotone n.zero_le)
  have h1 : ∀ m n, m ≤ n → 1 / τ n ≤ 1 / τ m := fun m n h ↦
    one_div_le_one_div_of_le (hp m) (hτ.1.monotone h)
  refine summable_of_sum_range_le (c := 1 / τ 0)
    (fun j ↦ sub_nonneg.2 (h1 _ _ (Nat.le_succ _))) fun M ↦ ?_
  have h2 : ∑ j ∈ Finset.range M, (1 / τ (2 * j) - 1 / τ (2 * j + 1)) ≤
      1 / τ 0 - 1 / τ (2 * M) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have := h1 (2 * M + 1) (2 * (M + 1)) (by lia)
      linarith
  exact h2.trans (by linarith [one_div_pos.2 (hp (2 * M))])

/-- The bound of a pair of terms. -/
theorem norm_pair_le {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hτ : IsZeroSeq φ τ) {c : ℂ} {j : ℕ}
    (hc : ‖c‖ / τ (2 * j) ≤ 1 / 2) :
    ‖arctan (c / τ (2 * j)) - arctan (c / τ (2 * j + 1))‖ ≤
      2 * ‖c‖ * (1 / τ (2 * j) - 1 / τ (2 * j + 1)) := by
  have hp : ∀ n, 0 < τ n := fun n ↦ hτ.2.1.trans_le (hτ.1.monotone n.zero_le)
  have hm : τ (2 * j) ≤ τ (2 * j + 1) := hτ.1.monotone (Nat.le_succ _)
  refine (norm_arctan_sub_le (by rwa [norm_term (hp _)]) ?_).trans_eq ?_
  · rw [norm_term (hp _)]
    exact le_trans (by gcongr; exact hp _) hc
  · have e : c / τ (2 * j) - c / τ (2 * j + 1) =
        c * ((1 / τ (2 * j) - 1 / τ (2 * j + 1) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, norm_mul, norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le (hp _) hm)), mul_assoc]

/-- The terms `arctan (c / τ_n)` tend to zero. -/
theorem tendsto_term {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hτ : IsZeroSeq φ τ) (c : ℂ) :
    Tendsto (fun n ↦ arctan (c / τ n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n ↦ c / τ n) atTop (𝓝 0) := by
    have := ((tendsto_inv_atTop_zero.comp hτ.2.2.1).ofReal).const_mul c
    simpa [div_eq_mul_inv] using this
  have h0 : (0 : ℂ).re ≠ 0 ∨ |(0 : ℂ).im| < 1 := by simp
  have h2 := (hasDerivAt_arctan_of_offCut h0).continuousAt.tendsto.comp h
  simpa [Function.comp_def, arctan] using h2

/-- The pairs of terms of `phaseSum` are summable, for every `c`. -/
theorem summable_pairs {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hτ : IsZeroSeq φ τ) (c : ℂ) :
    Summable fun j ↦ arctan (c / τ (2 * j)) - arctan (c / τ (2 * j + 1)) := by
  have h2 : Tendsto (fun j : ℕ ↦ 2 * j) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ show j ≤ 2 * j by lia) tendsto_id
  have h : Tendsto (fun j ↦ ‖c‖ / τ (2 * j)) atTop (𝓝 0) :=
    (hτ.2.2.1.comp h2).const_div_atTop _
  refine Summable.of_norm_bounded_eventually_nat ((summable_inv_pairs hτ).mul_left (2 * ‖c‖)) ?_
  filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with j hj
  exact norm_pair_le hτ hj

/-- An alternating series with decreasing terms lies strictly between `0` and its first term. -/
theorem alternating_mem_Ioo {a : ℕ → ℝ} (ha : StrictAnti a) {S : ℝ}
    (hS : HasSum (fun n ↦ (-1) ^ n * a n) S (conditional ℕ)) : S ∈ Ioo 0 (a 0) := by
  set T : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, (-1) ^ n * a n with hT
  have hT' : Tendsto T atTop (𝓝 S) := hasSum_conditional_nat_iff.1 hS
  have hstep : ∀ M, T (2 * M + 2) = T (2 * M) + (a (2 * M) - a (2 * M + 1)) := by
    intro M
    simp only [hT, Finset.sum_range_succ, pow_succ, pow_mul]
    ring
  have hstep' : ∀ M, T (2 * M + 3) = T (2 * M + 1) - (a (2 * M + 1) - a (2 * M + 2)) := by
    intro M
    simp only [hT, Finset.sum_range_succ, pow_succ, pow_mul]
    ring
  have h2 : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
    tendsto_atTop_mono (fun M ↦ show M ≤ 2 * M by lia) tendsto_id
  have h3 : Tendsto (fun M : ℕ ↦ 2 * M + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp h2
  have hmono : Monotone fun M ↦ T (2 * M) := monotone_nat_of_le_succ fun M ↦ by
    rw [Nat.mul_succ, hstep]
    linarith [ha (show 2 * M < 2 * M + 1 by lia)]
  have hanti : Antitone fun M ↦ T (2 * M + 1) := antitone_nat_of_succ_le fun M ↦ by
    rw [show 2 * (M + 1) + 1 = 2 * M + 3 by lia, hstep']
    linarith [ha (show 2 * M + 1 < 2 * M + 2 by lia)]
  have hl := hmono.ge_of_tendsto (hT'.comp h2) 1
  have hu := hanti.le_of_tendsto (hT'.comp h3) 1
  have e2 : T (2 * 1) = a 0 - a 1 := by
    simp [hT, Finset.sum_range_succ, sub_eq_add_neg]
  have e3 : T (2 * 1 + 1) = a 0 - a 1 + a 2 := by
    simp [hT, Finset.sum_range_succ, sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · linarith [ha (show 0 < 1 by lia)]
  · linarith [ha (show 1 < 2 by lia)]

/-- `arctan` is concave on `[0, ∞)`. -/
theorem concaveOn_arctan : ConcaveOn ℝ (Ici 0) Real.arctan := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) Real.continuous_arctan.continuousOn
    Real.differentiable_arctan.differentiableOn fun x hx y hy hxy ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx
  simp only [Real.deriv_arctan]
  gcongr

/-- The derivative in `s` of `-s / (1 + s² z²)` is small for `s Re z ≥ 2`. -/
theorem norm_kernel_sub_le {z : ℂ} (hz : 1 / 2 ≤ z.re) {a b : ℝ} (ha : 4 ≤ a)
    (hab : a ≤ b) :
    ‖(-(b : ℂ) / (1 + (b : ℂ) ^ 2 * z ^ 2)) - (-(a : ℂ) / (1 + (a : ℂ) ^ 2 * z ^ 2))‖ ≤
      2 * Real.arctan (b / 2) - 2 * Real.arctan (a / 2) := by
  have key : ∀ t : ℝ, 4 ≤ t → 1 + (t : ℂ) ^ 2 * z ^ 2 ≠ 0 ∧
      ‖(-(1 - (t : ℂ) ^ 2 * z ^ 2)) / (1 + (t : ℂ) ^ 2 * z ^ 2) ^ 2‖ ≤ 1 / (1 + (t / 2) ^ 2) := by
    intro t ht
    set A := t ^ 2 * z.re ^ 2 with hA
    set e := t ^ 2 * z.im ^ 2 with he
    have he0 : 0 ≤ e := by positivity
    have htz : 2 ≤ t * z.re := by nlinarith
    have hA4 : 4 ≤ A := by
      rw [hA, ← mul_pow]
      nlinarith
    have hAt : (t / 2) ^ 2 ≤ A := by
      rw [hA, ← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by nlinarith) 2
    have hns : normSq (1 + (t : ℂ) ^ 2 * z ^ 2) = (1 + A) ^ 2 + e ^ 2 + 2 * e * (A - 1) := by
      rw [normSq_apply, hA, he]
      simp only [pow_two, add_re, one_re, mul_re, mul_im, ofReal_re, ofReal_im, add_im, one_im]
      ring
    have hge : (1 + A + e) * (1 + A) ≤ normSq (1 + (t : ℂ) ^ 2 * z ^ 2) := by
      rw [hns]
      nlinarith [mul_nonneg he0 (show 0 ≤ e + A - 3 by linarith)]
    have hpos : 0 < normSq (1 + (t : ℂ) ^ 2 * z ^ 2) :=
      lt_of_lt_of_le (by positivity) hge
    refine ⟨normSq_pos.1 hpos, ?_⟩
    have hnum : ‖-(1 - (t : ℂ) ^ 2 * z ^ 2)‖ ≤ 1 + A + e := by
      rw [norm_neg]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_one, norm_mul, norm_pow, norm_pow, norm_real, Real.norm_eq_abs, sq_abs,
        Complex.sq_norm, normSq_apply, hA, he]
      ring
    rw [norm_div, norm_pow, Complex.sq_norm, div_le_div_iff₀ hpos (by positivity), one_mul]
    calc _ ≤ (1 + A + e) * (1 + A) := mul_le_mul hnum (by linarith) (by positivity)
          (by positivity)
      _ ≤ _ := hge
  set g : ℝ → ℂ := fun t ↦ -(t : ℂ) / (1 + (t : ℂ) ^ 2 * z ^ 2)
  have hd : ∀ t : ℝ, 4 ≤ t → HasDerivAt g
      ((-(1 - (t : ℂ) ^ 2 * z ^ 2)) / (1 + (t : ℂ) ^ 2 * z ^ 2) ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h2 := ((h1.fun_pow 2).mul_const (z ^ 2)).const_add 1
    refine (h1.fun_neg.fun_div h2 (key t ht).1).congr_deriv ?_
    congr 1
    push_cast
    ring
  have hB : ∀ t : ℝ, HasDerivAt (fun t ↦ 2 * Real.arctan (t / 2) - 2 * Real.arctan (a / 2))
      (1 / (1 + (t / 2) ^ 2)) t := by
    intro t
    have h := ((((hasDerivAt_id t).div_const 2).arctan).const_mul 2).sub_const
      (2 * Real.arctan (a / 2))
    refine h.congr_deriv ?_
    simp only [id]
    ring
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t ↦ g t - g a)
    (a := a) (b := b)
    (fun t ht ↦ ((hd t (ha.trans ht.1)).continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun t ht ↦ ((hd t (ha.trans ht.1)).sub_const (g a)).hasDerivWithinAt)
    (by simp) hB (fun t ht ↦ (key t (ha.trans ht.1)).2) (right_mem_Icc.2 hab)

/-- The derivative of `x ↦ arctan (1 / (s x))`. -/
theorem hasDerivAt_arctan_term {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun x : ℂ ↦ arctan (1 / (s * x))) (-(s : ℂ) / (1 + (s : ℂ) ^ 2 * z ^ 2)) z := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hsz : (s : ℂ) * z ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hs.ne') hz0
  have hre : (1 / ((s : ℂ) * z)).re ≠ 0 := by
    rw [one_div, inv_re, re_ofReal_mul]
    exact div_ne_zero (mul_pos hs hz).ne' (normSq_pos.2 hsz).ne'
  have h1 : HasDerivAt (fun x : ℂ ↦ 1 / (s * x)) (-(s : ℂ) / (s * z) ^ 2) z := by
    simp only [one_div]
    simpa using ((hasDerivAt_id z).const_mul (s : ℂ)).fun_inv hsz
  refine ((hasDerivAt_arctan_of_offCut (Or.inl hre)).comp z h1).congr_deriv ?_
  have h2 : 1 + (1 / ((s : ℂ) * z)) ^ 2 = (1 + (s : ℂ) ^ 2 * z ^ 2) / (s * z) ^ 2 := by
    field_simp
    ring
  rw [h2, one_div_div, div_mul_div_comm, mul_comm (1 + (s : ℂ) ^ 2 * z ^ 2),
    mul_div_mul_left _ _ (pow_ne_zero 2 hsz)]

/-- `Φ` is positive on `(-τ_1, τ_1)`. -/
theorem exists_twistedProd_pos {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hτ : IsZeroSeq φ τ)
    (ht : IsAdmissible τ) {x : ℝ} (hx : |x| < τ 0) : ∃ p : ℝ, 0 < p ∧ twistedProd τ x = p := by
  have hp : ∀ n, 0 < τ n := fun n ↦ hτ.2.1.trans_le (hτ.1.monotone n.zero_le)
  have hreal : twistedProd τ x = (twistedProd τ x).re := by
    have h := ht.conj_twistedProd x
    rw [conj_ofReal] at h
    exact (conj_eq_iff_re.1 h.symm).symm
  have hne : twistedProd τ x ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := (ht.twistedProd_eq_zero_iff _).1 h
    have hn' : x = (-1) ^ n * τ n := by exact_mod_cast hn
    rw [hn', abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (hp n)] at hx
    exact hx.not_ge (hτ.1.monotone n.zero_le)
  have hlim := hasProd_conditional_nat_iff.1 (ht.hasProd_twistedProd x)
  have h0 : 0 ≤ (twistedProd τ x).re := by
    refine ge_of_tendsto' ((continuous_re.tendsto _).comp hlim) fun N ↦ ?_
    have e : ∏ n ∈ Finset.range N, (1 + (-1) ^ (n + 1) * (x : ℂ) / τ n) =
        ((∏ n ∈ Finset.range N, (1 + (-1) ^ (n + 1) * x / τ n) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [Function.comp_apply, e, ofReal_re]
    refine Finset.prod_nonneg fun n _ ↦ ?_
    have h1 : |(-1) ^ (n + 1) * x / τ n| < 1 := by
      rw [abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (hp n), div_lt_one (hp n)]
      exact hx.trans_le (hτ.1.monotone n.zero_le)
    linarith [(abs_lt.1 h1).1]
  refine ⟨_, h0.lt_of_ne' fun h ↦ hne ?_, hreal⟩
  rw [hreal, h, ofReal_zero]

/-- The bound for the partial sums of even order. -/
theorem norm_partialSum_sub_le {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hτ : IsZeroSeq φ τ) {k : ℝ}
    (hk : 0 < k) (hK : 4.3 ≤ k * τ 0) (M : ℕ) {z w : ℂ} (hz : 1 / 2 ≤ z.re) (hw : 1 / 2 ≤ w.re) :
    ‖∑ j ∈ Finset.range M, (arctan (1 / ((k * τ (2 * j) : ℝ) * z)) -
          arctan (1 / ((k * τ (2 * j + 1) : ℝ) * z))) -
        ∑ j ∈ Finset.range M, (arctan (1 / ((k * τ (2 * j) : ℝ) * w)) -
          arctan (1 / ((k * τ (2 * j + 1) : ℝ) * w)))‖ ≤ 0.94 * ‖z - w‖ := by
  set s : ℕ → ℝ := fun n ↦ k * τ n
  have hsmono : Monotone s := fun m n h ↦ mul_le_mul_of_nonneg_left (hτ.1.monotone h) hk.le
  have hs4 : ∀ n, 4 ≤ s n := fun n ↦
    le_trans (by norm_num) (hK.trans (hsmono n.zero_le))
  have hs0 : ∀ n, 0 < s n := fun n ↦ lt_of_lt_of_le (by norm_num) (hs4 n)
  refine (convex_halfSpace_re_ge (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x ↦ ∑ j ∈ Finset.range M, (arctan (1 / (s (2 * j) * x)) -
      arctan (1 / (s (2 * j + 1) * x))))
    (f' := fun x ↦ ∑ j ∈ Finset.range M,
      (-(s (2 * j) : ℂ) / (1 + (s (2 * j) : ℂ) ^ 2 * x ^ 2) -
        -(s (2 * j + 1) : ℂ) / (1 + (s (2 * j + 1) : ℂ) ^ 2 * x ^ 2)))
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) hw hz
  · have hx' : 0 < x.re := lt_of_lt_of_le (by norm_num) hx
    exact (HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_arctan_term (hs0 _) hx').sub
      (hasDerivAt_arctan_term (hs0 _) hx')).hasDerivWithinAt
  set F : ℕ → ℝ := fun n ↦ 2 * Real.arctan (s n / 2) with hF
  have hFmono : Monotone F := fun m n h ↦ mul_le_mul_of_nonneg_left
    (Real.arctan_strictMono.monotone (div_le_div_of_nonneg_right (hsmono h) zero_le_two))
    zero_le_two
  have htel : ∀ N, ∑ j ∈ Finset.range N, (F (2 * j + 1) - F (2 * j)) ≤ F (2 * N) - F 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have := hFmono (show 2 * N + 1 ≤ 2 * (N + 1) by lia)
      linarith
  have hend : F (2 * M) - F 0 ≤ 0.94 := by
    have h1 : F (2 * M) ≤ Real.pi := by
      have := Real.arctan_lt_pi_div_two (s (2 * M) / 2)
      simp only [hF]
      linarith
    have h2 : 0 < s 0 / 2 := half_pos (hs0 0)
    have h3 : Real.pi - F 0 = 2 * Real.arctan (s 0 / 2)⁻¹ := by
      simp only [hF]
      rw [Real.arctan_inv_of_pos h2]
      ring
    have h4 : ∀ y : ℝ, 0 ≤ y → Real.arctan y ≤ y := fun y hy ↦ by
      have h := Real.le_tan (Real.arctan_nonneg.2 hy) (Real.arctan_lt_pi_div_two y)
      rwa [Real.tan_arctan] at h
    have h5 : (s 0 / 2)⁻¹ ≤ 0.47 := by
      have h6 : (4.3 : ℝ) ≤ s 0 := hK
      rw [inv_le_comm₀ h2 (by norm_num)]
      norm_num at h6 ⊢
      linarith
    have h7 := (h4 _ (inv_nonneg.2 h2.le)).trans h5
    rw [inv_div] at h3 h7
    norm_num at h7
    linarith
  refine (norm_sum_le _ _).trans (le_trans ?_ ((htel M).trans hend))
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [norm_sub_rev]
  exact norm_kernel_sub_le hx (hs4 _) (hsmono (Nat.le_succ _))

/-- The real part of a term of `phaseSum`, in terms of `Z = k z τ_n`. -/
theorem re_term {k a : ℝ} (hk : 0 < k) (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    (arctan (1 / (k * z * a))).re = (Real.pi / 2 - Real.arctan
      ((k ^ 2 * normSq z * a ^ 2 - 1) / (2 * (k * z.re * a)))) / 2 := by
  have hre : (k * z * a : ℂ).re = k * z.re * a := by
    rw [re_mul_ofReal, re_ofReal_mul]
  have hns : normSq (k * z * a : ℂ) = k ^ 2 * normSq z * a ^ 2 := by
    rw [map_mul, map_mul, normSq_ofReal, normSq_ofReal]
    ring
  rw [re_arctan_one_div (by rw [hre]; positivity), hre, hns]

/-- For `Re z > 0` the real parts of the terms decrease strictly. -/
theorem strictAnti_re_term {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hτ : IsZeroSeq φ τ) {k : ℝ}
    (hk : 0 < k) {z : ℂ}
    (hz : 0 < z.re) : StrictAnti fun n ↦ (arctan (1 / (k * z * τ n))).re := by
  intro m n hmn
  have hp : ∀ n, 0 < τ n := fun n ↦ hτ.2.1.trans_le (hτ.1.monotone n.zero_le)
  have hz' : 0 < normSq z := normSq_pos.2 fun h ↦ by simp [h] at hz
  simp only [re_term hk (hp _) hz]
  have e : ∀ a : ℝ, 0 < a →
      (k ^ 2 * normSq z * a ^ 2 - 1) / (2 * (k * z.re * a)) =
        k * normSq z / (2 * z.re) * a - 1 / (2 * k * z.re) * a⁻¹ := by
    intro a ha
    field_simp
  have h : (k ^ 2 * normSq z * τ m ^ 2 - 1) / (2 * (k * z.re * τ m)) <
      (k ^ 2 * normSq z * τ n ^ 2 - 1) / (2 * (k * z.re * τ n)) := by
    rw [e _ (hp m), e _ (hp n)]
    have h1 : τ m < τ n := hτ.1 hmn
    have h2 := mul_lt_mul_of_pos_left h1
      (show 0 < k * normSq z / (2 * z.re) by positivity)
    have h3 := mul_le_mul_of_nonneg_left (inv_anti₀ (hp m) h1.le)
      (show 0 ≤ 1 / (2 * k * z.re) by positivity)
    linarith
  have := Real.arctan_strictMono h
  linarith

end HBFunction
