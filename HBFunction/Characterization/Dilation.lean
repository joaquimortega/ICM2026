/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Characterization.Sign

/-!
# The integrals of dilations against `sgn ψ_t`

The primitive of `sgn ψ_t` is `O(1 + √|x|)`, so the integrals of `ε f(ε x)` against `sgn ψ_t`
tend to `0` (Section M03.5a of the blueprint).
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {t : ℕ → ℝ} {c : ℝ}

/-- The primitive of `sgn ψ_t` at a zero. -/
private lemma integral_sgn_node (ht : IsAdmissible t) (N : ℕ) :
    ∫ x in (0 : ℝ)..t N, sgn t x =
      2 * (∑ n ∈ Finset.range N, (-1) ^ n * t n) + (-1) ^ N * t N := by
  have h := integral_deriv_mul_sgn ht (F := fun x : ℝ ↦ (x : ℂ)) ofRealCLM.contDiff N
  have hd : deriv (fun x : ℝ ↦ (x : ℂ)) = fun _ ↦ 1 :=
    funext fun x ↦ ((hasDerivAt_id x).ofReal_comp).deriv
  simp only [hd, one_mul, intervalIntegral.integral_ofReal] at h
  have h2 : ∫ x in (-t N)..(t N), sgn t x = 2 * ∫ x in (0 : ℝ)..t N, sgn t x := by
    have h3 := intervalIntegral.integral_comp_neg (a := 0) (b := t N) (sgn t)
    simp only [sgn_neg, neg_zero] at h3
    rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_sgn ht _ 0)
      (intervalIntegrable_sgn ht _ _), ← h3, two_mul]
  have h4 : (((2 * ∫ x in (0 : ℝ)..t N, sgn t x : ℝ)) : ℂ) =
      ((2 * (2 * (∑ n ∈ Finset.range N, (-1) ^ n * t n) + (-1) ^ N * t N) : ℝ) : ℂ) := by
    rw [← h2, h]
    push_cast
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun n _ ↦ by ring
    · ring
  exact mul_left_cancel₀ two_ne_zero (ofReal_injective h4)

/-- The alternating sums of the numbers `n + 3/2`. -/
private lemma sum_neg_one_pow_node (N : ℕ) :
    2 * (∑ n ∈ Finset.range N, (-1) ^ n * node n) + (-1) ^ N * node N =
      1 + (-1) ^ N / 2 := by
  induction N with
  | zero => norm_num [node]
  | succ N ih =>
    have h : node (N + 1) = node N + 1 := by simp only [node]; push_cast; ring
    rw [Finset.sum_range_succ, h, pow_succ]
    linear_combination ih

/-- The differences `n + 3/2 - t_n` are bounded by their `ℓ²` norm `D`, and by the
Cauchy–Schwarz inequality the first `N` of them have sum at most `√N D`. -/
private lemma exists_bound_node_sub (ht : IsAdmissible t) :
    ∃ D : ℝ, 0 ≤ D ∧ (∀ n, |node n - t n| ≤ D) ∧
      ∀ N : ℕ, ∑ n ∈ Finset.range N, |node n - t n| ≤ √N * D := by
  set d : ℕ → ℝ := fun n ↦ node n - t n
  have hd2 : Summable fun n ↦ d n ^ 2 := by
    refine ((memℓp_gen_iff (by norm_num)).1 ht.2.2).congr fun n ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine ⟨√(∑' n, d n ^ 2), Real.sqrt_nonneg _, fun n ↦ ?_, fun N ↦ ?_⟩
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hd2.le_tsum n fun _ _ ↦ sq_nonneg _)
  · have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N) (fun _ ↦ (1 : ℝ)) (fun n ↦ |d n|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      sq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hd2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)) (Real.sqrt_nonneg _))

/-- The primitive of `sgn ψ_t` at a zero is `O(√N)`. -/
private lemma abs_integral_sgn_node_le (ht : IsAdmissible t) {D : ℝ}
    (hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, |node n - t n| ≤ √N * D) (N : ℕ) :
    |∫ y in (0 : ℝ)..t N, sgn t y| ≤ 3 / 2 + 2 * (√(N + 1) * D) := by
  set d : ℕ → ℝ := fun n ↦ node n - t n with hd
  have e : ∫ y in (0 : ℝ)..t N, sgn t y = (1 + (-1) ^ N / 2) -
      (2 * (∑ n ∈ Finset.range N, (-1) ^ n * d n) + (-1) ^ N * d N) := by
    rw [integral_sgn_node ht, ← sum_neg_one_pow_node]
    simp only [hd, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rcases neg_one_pow_eq_or ℝ N with h | h <;> rw [h] <;> norm_num [abs_le]
  · have h5 := hsum (N + 1)
    rw [Finset.sum_range_succ, Nat.cast_add_one] at h5
    have h6 : |∑ n ∈ Finset.range N, (-1) ^ n * d n| ≤ ∑ n ∈ Finset.range N, |d n| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun n _ ↦ by rw [abs_mul, abs_neg_one_pow, one_mul])
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_two]
    have := abs_nonneg (d N)
    change ∑ n ∈ Finset.range N, |d n| + |d N| ≤ √(N + 1) * D at h5
    linarith

/-- The primitive of `sgn ψ_t` is `O(1 + √|x|)`. -/
private lemma exists_abs_integral_sgn_le (ht : IsAdmissible t) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, |∫ y in (0 : ℝ)..x, sgn t y| ≤ A * (1 + √|x|) := by
  obtain ⟨c₀, hc, hct⟩ := ht.exists_mul_le
  obtain ⟨D, hD0, hdD, hsum⟩ := exists_bound_node_sub ht
  have hshort : ∀ a b : ℝ, |∫ y in a..b, sgn t y| ≤ |b - a| := fun a b ↦ by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := a) (b := b)
      (f := sgn t) fun y _ ↦ abs_sgn_le t y
  set A : ℝ := t 0 + (3 / 2 + 1 + 2 * D) + 2 * D / √c₀ with hA
  have hA0 : 0 ≤ A := by
    have := (ht.pos 0).le
    positivity
  have hpos : ∀ x : ℝ, 0 ≤ x → |∫ y in (0 : ℝ)..x, sgn t y| ≤ A * (1 + √x) := by
    intro x hx
    have hsx := Real.sqrt_nonneg x
    have h2D : 0 ≤ 2 * D / √c₀ := by positivity
    have ht0 := (ht.pos 0).le
    have hAx : A ≤ A * (1 + √x) := le_mul_of_one_le_right hA0 (by linarith)
    rcases le_or_gt x (t 0) with h0 | h0
    · refine (hshort _ _).trans (le_trans ?_ hAx)
      rw [sub_zero, abs_of_nonneg hx, hA]
      linarith
    have hex : ∃ n, x < t n := (ht.tendsto_atTop.eventually_gt_atTop x).exists
    obtain ⟨N, hN⟩ : ∃ N, Nat.find hex = N + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h ↦ ?_
      have := Nat.find_spec hex
      rw [h] at this
      exact lt_asymm h0 this
    have h1 : x < t (N + 1) := hN ▸ Nat.find_spec hex
    have h2 : t N ≤ x := not_lt.1 (Nat.find_min hex (hN ▸ Nat.lt_succ_self N))
    have h3 : |∫ y in (t N)..x, sgn t y| ≤ 1 + 2 * D := by
      refine (hshort _ _).trans ?_
      rw [abs_of_nonneg (sub_nonneg.2 h2)]
      have e : t (N + 1) - t N = 1 - (node (N + 1) - t (N + 1)) + (node N - t N) := by
        simp only [node]
        push_cast
        ring
      have := abs_le.1 (hdD N)
      have := abs_le.1 (hdD (N + 1))
      linarith
    have h4 := abs_integral_sgn_node_le ht hsum N
    have h5 : √(N + 1) ≤ √x / √c₀ := by
      rw [← Real.sqrt_div hx]
      refine Real.sqrt_le_sqrt ?_
      rw [le_div_iff₀ hc, mul_comm]
      exact (hct N).trans h2
    have h6 : 2 * (√(N + 1) * D) ≤ 2 * D / √c₀ * √x := by
      have := mul_le_mul_of_nonneg_right h5 hD0
      refine (mul_le_mul_of_nonneg_left this zero_le_two).trans_eq ?_
      ring
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sgn ht 0 (t N)) (intervalIntegrable_sgn ht _ x)]
    refine (abs_add_le _ _).trans ((add_le_add h4 h3).trans ?_)
    have h7 : 2 * D / √c₀ * √x ≤ A * √x :=
      mul_le_mul_of_nonneg_right (by rw [hA]; linarith) hsx
    have : 3 / 2 + 1 + 2 * D ≤ A := by rw [hA]; linarith
    rw [mul_add, mul_one]
    linarith
  refine ⟨A, hA0, fun x ↦ ?_⟩
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact hpos x hx
  · have h := intervalIntegral.integral_comp_neg (a := 0) (b := -x) (sgn t)
    simp only [sgn_neg, neg_neg, neg_zero] at h
    rw [intervalIntegral.integral_symm, ← h, abs_neg, abs_of_nonpos hx]
    exact hpos (-x) (neg_nonneg.2 hx)

/-- The transform `F` of a test function satisfies `∫ |F(x)| (1 + √|x|) dx < ∞`. -/
private lemma integrable_norm_fourierLaplace_mul_sqrt {g : ℝ → ℂ} (hg : IsTest g) :
    Integrable fun x : ℝ ↦ ‖fourierLaplace g x‖ * (1 + √|x|) := by
  obtain ⟨K, hK0, hK⟩ := hg.exists_norm_fourierLaplace_le
  have h1 : Integrable fun x : ℝ ↦ (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num)
  have hc : Continuous fun x : ℝ ↦ fourierLaplace g x :=
    hg.differentiable_fourierLaplace.continuous.comp continuous_ofReal
  refine ((integrable_inv_one_add_sq.const_mul K).add (h1.const_mul K)).mono'
    (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), mul_add, mul_one, Pi.add_apply]
  refine add_le_add ((hK x).trans_eq (div_eq_mul_inv _ _)) ?_
  refine (mul_le_mul_of_nonneg_right (hK x) (Real.sqrt_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc, Real.norm_eq_abs, sq_abs]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  have hb : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h2 : √|x| ≤ (1 + x ^ 2) ^ (1 / 4 : ℝ) := by
    have h3 : √|x| = (x ^ 2) ^ (1 / 4 : ℝ) := by
      rw [← sq_abs, Real.sqrt_eq_rpow, ← Real.rpow_natCast |x| 2,
        ← Real.rpow_mul (abs_nonneg x)]
      norm_num
    rw [h3]
    exact Real.rpow_le_rpow (sq_nonneg x) (by linarith) (by norm_num)
  rw [div_le_iff₀ hb]
  refine h2.trans_eq ?_
  nth_rewrite 3 [← Real.rpow_one (1 + x ^ 2)]
  rw [← Real.rpow_add hb]
  norm_num

/-- Away from the zeros the primitive of `sgn ψ_t` has derivative `sgn ψ_t`. -/
private lemma hasDerivAt_integral_sgn (ht : IsAdmissible t) {x : ℝ}
    (hx : x ∉ range t ∪ range (fun n ↦ -t n)) :
    HasDerivAt (fun x ↦ ∫ y in (0 : ℝ)..x, sgn t y) (sgn t x) x := by
  have hψ : zeroProd t x ≠ 0 := by
    intro h0
    obtain ⟨n, h | h⟩ := (ht.isZeroSeq_zeroProd.2.2.2 _).1 h0
    · exact hx (Or.inl ⟨n, by exact_mod_cast h.symm⟩)
    · exact hx (Or.inr ⟨n, by exact_mod_cast h.symm⟩)
  have hre : (zeroProd t x).re ≠ 0 := fun h ↦ by
    rw [← ofReal_re_zeroProd ht, h, ofReal_zero] at hψ
    exact hψ rfl
  have hcont : ContinuousAt (sgn t) x := by
    have h1 : Continuous fun y : ℝ ↦ (zeroProd t y).re :=
      continuous_re.comp (ht.zeroProd_mem_PW.1.continuous.comp continuous_ofReal)
    have h2 : sgn t =ᶠ[𝓝 x] fun _ ↦ sgn t x := by
      rcases hre.lt_or_gt with h | h
      · filter_upwards [h1.continuousAt.eventually_lt_const h] with y hy
        rw [sgn, sgn, sign_neg hy, sign_neg h]
      · filter_upwards [h1.continuousAt.eventually_const_lt h] with y hy
        rw [sgn, sgn, sign_pos hy, sign_pos h]
    exact continuousAt_const.congr h2.symm
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_sgn ht _ _)
    (measurable_sgn ht).stronglyMeasurable.stronglyMeasurableAtFilter hcont

/-- Integration by parts over the whole line: the integral of the derivative `f'` of a
transform `F` against the primitive of `sgn ψ_t` is `-∫ F sgn ψ_t`, if `F = O(1/(1+x²))`. -/
private lemma integral_mul_sgn_eq_neg (ht : IsAdmissible t) {F F' : ℝ → ℂ} {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ x, ‖F x‖ ≤ K / (1 + x ^ 2)) (hFd : ∀ x, HasDerivAt F (F' x) x)
    (hFσ : Integrable fun x ↦ F x * (sgn t x : ℂ))
    (hF'S : Integrable fun x ↦ F' x * ((∫ y in (0 : ℝ)..x, sgn t y : ℝ) : ℂ)) :
    ∫ x, F x * (sgn t x : ℂ) = -∫ x, F' x * ((∫ y in (0 : ℝ)..x, sgn t y : ℝ) : ℂ) := by
  obtain ⟨A, hA0, hA⟩ := exists_abs_integral_sgn_le ht
  set S : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, sgn t y
  have hSc : Continuous S := intervalIntegral.continuous_primitive (intervalIntegrable_sgn ht) 0
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hFd x).continuousAt
  have hR : ∀ R : ℝ, 0 ≤ R → ∫ x in (-R)..R, F x * (sgn t x : ℂ) =
      (F R * S R - F (-R) * S (-R)) - ∫ x in (-R)..R, F' x * (S x : ℂ) := by
    intro R hR
    have h1 := integral_eq_of_hasDerivAt_off_countable_of_le (fun x ↦ F x * (S x : ℂ))
      (fun x ↦ F' x * (S x : ℂ) + F x * (sgn t x : ℂ))
      (neg_le_self hR) ((countable_range t).union (countable_range fun n ↦ -t n))
      (hFc.mul (continuous_ofReal.comp hSc)).continuousOn
      (fun x hx ↦ (hFd x).mul (hasDerivAt_integral_sgn ht hx.2).ofReal_comp)
      (hF'S.intervalIntegrable.add hFσ.intervalIntegrable)
    rw [intervalIntegral.integral_add hF'S.intervalIntegrable hFσ.intervalIntegrable] at h1
    linear_combination h1
  have hbdry : ∀ u : ℝ → ℝ, (∀ R, |u R| = |R|) →
      Tendsto (fun R ↦ F (u R) * (S (u R) : ℂ)) atTop (𝓝 0) := by
    intro u hu
    have hlim : Tendsto (fun R : ℝ ↦ 2 * K * A / R) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds tendsto_id
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hR0 : 0 < R := one_pos.trans_le hR
    have hsq : u R ^ 2 = R ^ 2 := by rw [← sq_abs, hu, sq_abs]
    have h1 : √R ≤ R := Real.sqrt_le_iff.2 ⟨hR0.le, by nlinarith⟩
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    refine (mul_le_mul (hK _) (hA _) (abs_nonneg _) (by positivity)).trans ?_
    rw [hsq, hu, abs_of_pos hR0, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hR0]
    have h2 : K * (A * (1 + √R)) * R ≤ K * (A * (R + R)) * R := by gcongr
    have h3 : 0 ≤ K * A := mul_nonneg hK0 hA0
    nlinarith
  have h1 := intervalIntegral_tendsto_integral hFσ tendsto_neg_atTop_atBot tendsto_id
  have h2 := intervalIntegral_tendsto_integral hF'S tendsto_neg_atTop_atBot tendsto_id
  have h3 := ((hbdry id fun _ ↦ rfl).sub (hbdry Neg.neg abs_neg)).sub h2
  rw [sub_zero, zero_sub] at h3
  refine tendsto_nhds_unique h1 (h3.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with R hR'
  exact (hR R hR').symm

/-- The integral of the dilation `ε f(ε x)` against `sgn ψ_t` is `O(ε + √ε)`. -/
private lemma norm_integral_dilation_le (ht : IsAdmissible t) {g : ℝ → ℂ} (hg : IsTest g)
    {A : ℝ} (hA : ∀ x : ℝ, |∫ y in (0 : ℝ)..x, sgn t y| ≤ A * (1 + √|x|))
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    ‖∫ x : ℝ, fourierLaplace (fun ξ ↦ g (ξ / ε)) x * (sgn t x : ℂ)‖ ≤
      A * (ε * (∫ y : ℝ, ‖fourierLaplace (fun ξ ↦ -(I * ξ) * g ξ) y‖) +
        √ε * ∫ y : ℝ, ‖fourierLaplace (fun ξ ↦ -(I * ξ) * g ξ) y‖ * √|y|) := by
  set f' : ℝ → ℂ := fun y ↦ fourierLaplace (fun ξ ↦ -(I * ξ) * g ξ) y with hf'
  have hf'i : Integrable f' := integrable_of_mem_PW_one hg.mul_I.fourierLaplace_mem_PW
  have hf's : Integrable fun y ↦ ‖f' y‖ * √|y| := by
    refine (integrable_norm_fourierLaplace_mul_sqrt hg.mul_I).mono' ?_ (.of_forall fun y ↦ ?_)
    · exact hf'i.aestronglyMeasurable.norm.mul (by fun_prop)
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  have hgε := hg.comp_div hε.1 hε.2
  set F : ℝ → ℂ := fun x ↦ fourierLaplace (fun ξ ↦ g (ξ / ε)) x
  set S : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, sgn t y
  have hSc : Continuous S := intervalIntegral.continuous_primitive (intervalIntegrable_sgn ht) 0
  have hFd : ∀ x : ℝ, HasDerivAt F ((ε : ℂ) ^ 2 * f' (ε * x)) x := by
    intro x
    have h1 : F = fun x : ℝ ↦ (ε : ℂ) * fourierLaplace g (ε * x) := by
      funext x
      exact IsTest.fourierLaplace_comp_div hε.1 x
    have h2 : HasDerivAt (fun z : ℂ ↦ (ε : ℂ) * fourierLaplace g (ε * z))
        ((ε : ℂ) ^ 2 * f' (ε * x)) x := by
      have h3 := ((hg.hasDerivAt_fourierLaplace ((ε : ℂ) * x)).comp (x : ℂ)
        ((hasDerivAt_id (x : ℂ)).const_mul (ε : ℂ))).const_mul (ε : ℂ)
      refine h3.congr_deriv ?_
      simp only [hf', ofReal_mul]
      ring
    rw [h1]
    exact h2.comp_ofReal
  have hF'i : Integrable fun x ↦ (ε : ℂ) ^ 2 * f' (ε * x) :=
    (hf'i.comp_mul_left' hε.1.ne').const_mul _
  have hbi : Integrable fun x ↦ A * ε ^ 2 * (‖f' (ε * x)‖ +
      ‖f' (ε * x)‖ * √|ε * x| / √ε) :=
    ((hf'i.norm.comp_mul_left' hε.1.ne').add
      ((hf's.comp_mul_left' hε.1.ne').div_const _)).const_mul _
  have hsε : √ε ≠ 0 := (Real.sqrt_pos.2 hε.1).ne'
  have hpt : ∀ x, ‖(ε : ℂ) ^ 2 * f' (ε * x) * (S x : ℂ)‖ ≤
      A * ε ^ 2 * (‖f' (ε * x)‖ + ‖f' (ε * x)‖ * √|ε * x| / √ε) := by
    intro x
    have e : √|ε * x| / √ε = √|x| := by
      rw [abs_mul, abs_of_pos hε.1, Real.sqrt_mul hε.1.le, mul_div_cancel_left₀ _ hsε]
    rw [norm_mul, norm_mul, norm_pow, norm_real, norm_real, Real.norm_of_nonneg hε.1.le,
      mul_div_assoc, e]
    refine (mul_le_mul_of_nonneg_left (hA x) (by positivity)).trans_eq ?_
    ring
  have hF'S : Integrable fun x ↦ (ε : ℂ) ^ 2 * f' (ε * x) * (S x : ℂ) :=
    hbi.mono' (hF'i.aestronglyMeasurable.mul
      (continuous_ofReal.comp hSc).aestronglyMeasurable) (.of_forall hpt)
  obtain ⟨K, hK0, hK⟩ := hgε.exists_norm_fourierLaplace_le
  have htot := integral_mul_sgn_eq_neg ht hK0 hK hFd
    (integrable_mul_sgn ht (integrable_of_mem_PW_one hgε.fourierLaplace_mem_PW)) hF'S
  change ‖∫ x, F x * (sgn t x : ℂ)‖ ≤ A * (ε * (∫ y, ‖f' y‖) + √ε * ∫ y, ‖f' y‖ * √|y|)
  rw [htot, norm_neg]
  refine (norm_integral_le_of_norm_le hbi (.of_forall hpt)).trans_eq ?_
  rw [integral_const_mul, integral_add (hf'i.norm.comp_mul_left' hε.1.ne')
    ((hf's.comp_mul_left' hε.1.ne').div_const _), integral_div,
    Measure.integral_comp_mul_left (fun y ↦ ‖f' y‖),
    Measure.integral_comp_mul_left (fun y ↦ ‖f' y‖ * √|y|), abs_inv, abs_of_pos hε.1]
  have := hε.1.ne'
  have hs2 : √ε ^ 2 = ε := Real.sq_sqrt hε.1.le
  simp only [smul_eq_mul]
  field_simp
  linear_combination (-(A * ∫ y, ‖f' y‖ * √|y|)) * hs2

/-- The integrals of the dilations `ε f (ε x)` against `sgn ψ_t` tend to `0`. -/
lemma tendsto_integral_dilation (ht : IsAdmissible t) {g : ℝ → ℂ} (hg : IsTest g) :
    Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, fourierLaplace (fun ξ ↦ g (ξ / ε)) x * (sgn t x : ℂ))
      (𝓝[Ioc 0 1] 0) (𝓝 0) := by
  obtain ⟨A, -, hA⟩ := exists_abs_integral_sgn_le ht
  set I₀ := ∫ y : ℝ, ‖fourierLaplace (fun ξ ↦ -(I * ξ) * g ξ) y‖
  set I₁ := ∫ y : ℝ, ‖fourierLaplace (fun ξ ↦ -(I * ξ) * g ξ) y‖ * √|y|
  have hlim : Tendsto (fun ε : ℝ ↦ A * (ε * I₀ + √ε * I₁)) (𝓝[Ioc 0 1] 0) (𝓝 0) := by
    have h : Continuous fun ε : ℝ ↦ A * (ε * I₀ + √ε * I₁) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε using norm_integral_dilation_le ht hg hA hε

end HBFunction
