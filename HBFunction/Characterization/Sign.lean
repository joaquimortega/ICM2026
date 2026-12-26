/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.TwistedProduct
public import HormanderBernhardsson.SquareWave
public import TauCeti.Topology.Algebra.InfiniteSum.NatInt
public import HBFunction.Characterization.TestFunctions

/-!
# Integration by parts against `sgn ψ_t`

The function `sgn ψ_t` on the real line and the formula for `∫ F' sgn ψ_t` as a series over the
zeros of `ψ_t` (Section M03.1 of the blueprint).
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {t : ℕ → ℝ} {c : ℝ}

/-- The function `sgn ψ_t` on the real line. -/
noncomputable def sgn (t : ℕ → ℝ) (x : ℝ) : ℝ := (SignType.sign (zeroProd t x).re : ℝ)

/-- `sgn ψ_t` is measurable. -/
lemma measurable_sgn (ht : IsAdmissible t) : Measurable (sgn t) := by
  have h1 : Measurable fun x : ℝ ↦ (zeroProd t x).re :=
    (continuous_re.comp (ht.zeroProd_mem_PW.1.continuous.comp continuous_ofReal)).measurable
  have h2 : Measurable fun r : ℝ ↦ (SignType.sign r : ℝ) := by
    have : (fun r : ℝ ↦ (SignType.sign r : ℝ)) =
        fun r ↦ if 0 < r then 1 else if r < 0 then -1 else 0 := by
      funext r
      rw [sign_apply]
      split_ifs <;> simp
    rw [this]
    exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  exact h2.comp h1

/-- `|sgn ψ_t| ≤ 1`. -/
lemma abs_sgn_le (t : ℕ → ℝ) (x : ℝ) : |sgn t x| ≤ 1 := by
  unfold sgn
  rcases SignType.sign (zeroProd t x).re with _ | _ | _ <;> simp

/-- `sgn ψ_t`, as a complex number, has modulus at most `1`. -/
lemma norm_ofReal_sgn_le (t : ℕ → ℝ) (x : ℝ) : ‖(sgn t x : ℂ)‖ ≤ 1 := by
  rw [norm_real]
  exact abs_sgn_le t x

/-- The product of an integrable function and `sgn ψ_t` is integrable. -/
lemma integrable_mul_sgn (ht : IsAdmissible t) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable fun x ↦ f x * (sgn t x : ℂ) :=
  hf.mul_bdd (c := 1) (measurable_ofReal.comp (measurable_sgn ht)).aestronglyMeasurable
    (.of_forall (norm_ofReal_sgn_le t))

/-- `sgn ψ_t` is integrable on every bounded interval. -/
lemma intervalIntegrable_sgn (ht : IsAdmissible t) (a b : ℝ) :
    IntervalIntegrable (sgn t) volume a b := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).mono'
    (measurable_sgn ht).aestronglyMeasurable (.of_forall (abs_sgn_le t))

/-- `sgn ψ_t` is even. -/
lemma sgn_neg (t : ℕ → ℝ) (x : ℝ) : sgn t (-x) = sgn t x := by
  have : zeroProd t ((-x : ℝ) : ℂ) = zeroProd t x := by
    simp only [HB.zeroProd, ofReal_neg, neg_sq]
  rw [sgn, sgn, this]

/-- The sign of `ψ_t` between two zeros. -/
lemma sgn_eq (ht : IsAdmissible t) {x : ℝ} {M : ℕ} (hlt : ∀ n < M, t n < |x|)
    (hgt : ∀ n, M ≤ n → |x| < t n) : sgn t x = (-1) ^ M := by
  set f : ℕ → ℝ := fun n ↦ 1 - x ^ 2 / t n ^ 2 with hf
  have hsum : Summable fun n ↦ -(x ^ 2 / t n ^ 2) := by
    obtain ⟨c, hc, hct⟩ := ht.exists_mul_le
    refine (Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      (((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left
        (x ^ 2 / c ^ 2))).neg
    have h := pow_le_pow_left₀ (by positivity) (hct n) 2
    rw [Nat.cast_add_one, div_mul_div_comm, mul_one, ← mul_pow]
    gcongr
  have hm : Multipliable f := by
    simpa only [hf, sub_eq_add_neg] using Real.multipliable_one_add_of_summable hsum
  have hP : (zeroProd t x).re = ∏' n, f n := by
    have h1 := hm.hasProd.map ofRealHom continuous_ofReal
    have h2 : (ofRealHom ∘ f) = fun n ↦ 1 - (x : ℂ) ^ 2 / (t n : ℂ) ^ 2 := by
      funext n
      simp [hf]
    rw [h2] at h1
    rw [(ht.hasForm_zeroProd.2.2 x).unique h1]
    simp
  have hneg : ∀ n < M, 0 < -f n := by
    intro n hn
    have h1 : t n ^ 2 < x ^ 2 := by
      rw [← sq_abs x]
      exact pow_lt_pow_left₀ (hlt n hn) (ht.pos n).le two_ne_zero
    have := (one_lt_div (pow_pos (ht.pos n) 2)).2 h1
    simp only [hf]
    linarith
  have hpos : ∀ n, 0 < f (n + M) := by
    intro n
    have h1 : x ^ 2 < t (n + M) ^ 2 := by
      rw [← sq_abs x]
      exact pow_lt_pow_left₀ (hgt _ (Nat.le_add_left _ _)) (abs_nonneg _) two_ne_zero
    have := (div_lt_one (pow_pos (ht.pos (n + M)) 2)).2 h1
    simp only [hf]
    linarith
  have hsumM : Summable fun n ↦ -(x ^ 2 / t (n + M) ^ 2) :=
    (summable_nat_add_iff (f := fun n ↦ -(x ^ 2 / t n ^ 2)) M).2 hsum
  have hmM : Multipliable fun n ↦ f (n + M) := by
    simpa only [hf, sub_eq_add_neg] using Real.multipliable_one_add_of_summable hsumM
  have htail : 0 < ∏' n, f (n + M) := by
    have hl : Summable fun n ↦ Real.log (f (n + M)) := by
      simpa only [hf, sub_eq_add_neg] using Real.summable_log_one_add_of_summable hsumM
    rw [← Real.rexp_tsum_eq_tprod hpos hl]
    exact Real.exp_pos _
  have hsplit := hmM.prod_mul_tprod_nat_mul'
  have hfin : ∏ n ∈ Finset.range M, f n = (-1) ^ M * ∏ n ∈ Finset.range M, -f n := by
    rw [Finset.prod_neg, Finset.card_range, ← mul_assoc, ← mul_pow]
    simp
  have hQ : 0 < (∏ n ∈ Finset.range M, -f n) * ∏' n, f (n + M) :=
    mul_pos (Finset.prod_pos fun n hn ↦ hneg n (Finset.mem_range.1 hn)) htail
  rw [sgn, hP, ← hsplit, hfin, mul_assoc]
  rcases neg_one_pow_eq_or ℝ M with h | h <;> rw [h]
  · rw [one_mul, sign_pos hQ, SignType.coe_one]
  · rw [neg_one_mul, sign_neg (neg_lt_zero.2 hQ), SignType.coe_neg_one]

/-- Integration on an interval where `sgn ψ_t` is constant. -/
lemma integral_deriv_mul_sgn_of_const {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F) {a b k : ℝ}
    (hab : a ≤ b) (hk : ∀ x ∈ Ioo a b, sgn t x = k) :
    ∫ x in a..b, deriv F x * (sgn t x : ℂ) = k * (F b - F a) := by
  have h1 : ∫ x in a..b, deriv F x * (sgn t x : ℂ) = ∫ x in a..b, (k : ℂ) * deriv F x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume b] with x hx hmem
    rw [uIoc_of_le hab] at hmem
    rw [hk x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩, mul_comm]
  rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
    (fun x _ ↦ hF.differentiable one_ne_zero x)
    ((hF.continuous_deriv le_rfl).intervalIntegrable _ _)]

/-- Interval integrability of the product with `sgn ψ_t`. -/
lemma intervalIntegrable_mul_sgn (ht : IsAdmissible t) {f : ℝ → ℂ} (hf : Continuous f)
    (a b : ℝ) : IntervalIntegrable (fun x ↦ f x * (sgn t x : ℂ)) volume a b := by
  rw [intervalIntegrable_iff]
  exact (hf.integrableOn_uIoc).mul_bdd (c := 1)
    (measurable_ofReal.comp (measurable_sgn ht)).aestronglyMeasurable
    (.of_forall (norm_ofReal_sgn_le t))

/-- Integration by parts against `sgn ψ_t` on the interval `(-t_N, t_N)`. -/
lemma integral_deriv_mul_sgn (ht : IsAdmissible t) {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F)
    (N : ℕ) : ∫ x in (-t N)..(t N), deriv F x * (sgn t x : ℂ) =
      (∑ n ∈ Finset.range N, 2 * (-1) ^ n * (F (t n) - F (-t n))) +
        (-1) ^ N * (F (t N) - F (-t N)) := by
  have hint := intervalIntegrable_mul_sgn ht (hF.continuous_deriv le_rfl)
  induction N with
  | zero =>
    have h0 := (ht.pos 0).le
    rw [integral_deriv_mul_sgn_of_const (k := 1) hF (by linarith)]
    · simp
    · intro x hx
      have : |x| < t 0 := abs_lt.2 hx
      rw [sgn_eq ht (M := 0) (by simp) fun n _ ↦ this.trans_le (ht.1.monotone (Nat.zero_le n)),
        pow_zero]
  | succ N ih =>
    have hle : t N ≤ t (N + 1) := ht.1.monotone (Nat.le_succ N)
    have hk : ∀ x : ℝ, t N < |x| → |x| < t (N + 1) → sgn t x = (-1) ^ (N + 1) := by
      intro x h1 h2
      exact sgn_eq ht (fun n hn ↦ (ht.1.monotone (Nat.le_of_lt_succ hn)).trans_lt h1)
        fun n hn ↦ h2.trans_le (ht.1.monotone hn)
    have h1 := integral_deriv_mul_sgn_of_const (t := t) (k := (-1) ^ (N + 1)) hF hle fun x hx ↦ by
      have : |x| = x := abs_of_pos ((ht.pos N).trans hx.1)
      exact hk x (this.symm ▸ hx.1) (this.symm ▸ hx.2)
    have h2 := integral_deriv_mul_sgn_of_const (t := t) (k := (-1) ^ (N + 1)) hF
      (neg_le_neg hle) fun x hx ↦ by
      have : |x| = -x := abs_of_neg (hx.2.trans (neg_lt_zero.2 (ht.pos N)))
      exact hk x (by rw [this]; linarith [hx.2]) (by rw [this]; linarith [hx.1])
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ (-t N)) (hint _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hint (-t N) (t N)) (hint _ _),
      h1, h2, ih, Finset.sum_range_succ]
    push_cast
    ring

/-- Integration by parts against `sgn ψ_t` on the real line. -/
theorem hasSum_integral_deriv_mul_sgn (ht : IsAdmissible t) {F : ℝ → ℂ}
    (hF : ContDiff ℝ 1 F) (hi : Integrable (deriv F)) (h0 : Tendsto F (cocompact ℝ) (𝓝 0)) :
    HasSum (fun n ↦ 2 * (-1) ^ n * (F (t n) - F (-t n)))
      (∫ x : ℝ, deriv F x * (sgn t x : ℂ)) (conditional ℕ) := by
  rw [TauCeti.hasSum_conditional_nat_iff]
  have htop := ht.tendsto_atTop
  have hbot : Tendsto (fun N ↦ -t N) atTop atBot := tendsto_neg_atTop_atBot.comp htop
  have h1 := intervalIntegral_tendsto_integral (integrable_mul_sgn ht hi) hbot htop
  have h2 : Tendsto (fun N ↦ (-1) ^ N * (F (t N) - F (-t N))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun N ↦ F (t N) - F (-t N)) atTop (𝓝 0) := by
      simpa using (h0.comp (htop.mono_right atTop_le_cocompact)).sub
        (h0.comp (hbot.mono_right atBot_le_cocompact))
    rw [tendsto_zero_iff_norm_tendsto_zero] at h3 ⊢
    simpa using h3
  have h := h1.sub h2
  rw [sub_zero] at h
  refine h.congr fun N ↦ ?_
  rw [integral_deriv_mul_sgn ht hF, add_sub_cancel_right]

/-- `ψ_t(0) = 1`. -/
lemma zeroProd_zero (t : ℕ → ℝ) : zeroProd t 0 = 1 := by
  simp [HB.zeroProd]

/-- `ψ_t` is even. -/
lemma zeroProd_neg (t : ℕ → ℝ) (z : ℂ) : zeroProd t (-z) = zeroProd t z := by
  simp only [HB.zeroProd, neg_sq]

/-- `ψ_t` is real on the real line. -/
lemma conj_zeroProd (ht : IsAdmissible t) (x : ℝ) :
    starRingEnd ℂ (zeroProd t x) = zeroProd t x := by
  rw [ht.zeroProd_eq, map_mul, ← ht.conj_twistedProd, ← ht.conj_twistedProd, map_neg, conj_ofReal]

/-- On the real line `ψ_t` is equal to its real part. -/
lemma ofReal_re_zeroProd (ht : IsAdmissible t) (x : ℝ) :
    ((zeroProd t x).re : ℂ) = zeroProd t x :=
  conj_eq_iff_re.1 (conj_zeroProd ht x)

/-- The derivative of `ψ_t` is odd. -/
lemma deriv_zeroProd_neg (t : ℕ → ℝ) (z : ℂ) :
    deriv (zeroProd t) (-z) = -deriv (zeroProd t) z := by
  have h := deriv_comp_neg (f := zeroProd t) (x := z)
  rw [show (fun w ↦ zeroProd t (-w)) = zeroProd t from funext (zeroProd_neg t)] at h
  rw [h, neg_neg]

/-- The series `∑ (-1)^n (F(t_n) - F(-t_n))` converges absolutely. -/
lemma summable_fourierLaplace_sub_neg (ht : IsAdmissible t) {g : ℝ → ℂ} (hg : IsTest g) :
    Summable fun n ↦ (-1) ^ n * (fourierLaplace g (t n) - fourierLaplace g (-t n)) := by
  obtain ⟨c₀, hc, hct⟩ := ht.exists_mul_le
  obtain ⟨K, hK0, hK⟩ := hg.exists_norm_fourierLaplace_le
  refine Summable.of_norm_bounded
    (((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left
      (2 * K / c₀ ^ 2)) fun n ↦ ?_
  have h1 : ∀ x : ℝ, x ^ 2 = t n ^ 2 → ‖fourierLaplace g x‖ ≤ K / c₀ ^ 2 * (1 / (n + 1) ^ 2) := by
    intro x hx
    refine (hK x).trans ?_
    rw [div_mul_div_comm, mul_one, ← mul_pow, hx]
    have h2 := pow_le_pow_left₀ (by positivity) (hct n) 2
    gcongr
    linarith
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Nat.cast_add_one]
  refine (norm_sub_le _ _).trans ?_
  rw [← ofReal_neg]
  refine (add_le_add (h1 _ rfl) (h1 _ (neg_sq _))).trans_eq ?_
  ring

/-- The restriction of the transform to the real line is `C¹`. -/
lemma contDiff_fourierLaplace_ofReal {g : ℝ → ℂ} (hg : IsTest g) :
    ContDiff ℝ 1 (fun x : ℝ ↦ fourierLaplace g x) :=
  (hg.differentiable_fourierLaplace.contDiff.restrict_scalars ℝ).comp ofRealCLM.contDiff

/-- The derivative on the real line of an entire function is its complex derivative. -/
lemma deriv_comp_ofReal_eq {f : ℂ → ℂ} (hf : Differentiable ℂ f) (x : ℝ) :
    deriv (fun y : ℝ ↦ f y) x = deriv f x :=
  (hf x).hasDerivAt.comp_ofReal.deriv

/-- Integration by parts for the transform of a test function. -/
lemma hasSum_integral_deriv_fourierLaplace_mul_sgn (ht : IsAdmissible t) {g : ℝ → ℂ}
    (hg : IsTest g) :
    HasSum (fun n ↦ 2 * (-1) ^ n * (fourierLaplace g (t n) - fourierLaplace g (-t n)))
      (∫ x : ℝ, deriv (fourierLaplace g) x * (sgn t x : ℂ)) (conditional ℕ) := by
  have hd := deriv_comp_ofReal_eq hg.differentiable_fourierLaplace
  have h0 : Tendsto (fun x : ℝ ↦ fourierLaplace g x) (cocompact ℝ) (𝓝 0) := by
    obtain ⟨K, -, hK⟩ := hg.exists_norm_fourierLaplace_le
    refine squeeze_zero_norm hK (Tendsto.div_atTop tendsto_const_nhds ?_)
    have h1 : Tendsto (fun x : ℝ ↦ ‖x‖ ^ 2) (cocompact ℝ) atTop :=
      (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
    simp only [Real.norm_eq_abs, sq_abs] at h1
    exact tendsto_atTop_add_const_left _ 1 h1
  have h := hasSum_integral_deriv_mul_sgn ht (contDiff_fourierLaplace_ofReal hg) ?_ h0
  · simp only [ofReal_neg, hd] at h
    exact h
  · rw [show deriv (fun x : ℝ ↦ fourierLaplace g x) = fun x : ℝ ↦ deriv (fourierLaplace g) x from
      funext hd, hg.deriv_fourierLaplace]
    exact integrable_of_mem_PW_one hg.mul_I.fourierLaplace_mem_PW

/-- The derivative of the transform of a test function is in `PW¹`. -/
lemma deriv_fourierLaplace_mem_PW {g : ℝ → ℂ} (hg : IsTest g) :
    deriv (fourierLaplace g) ∈ PW 1 := by
  rw [hg.deriv_fourierLaplace]
  exact hg.mul_I.fourierLaplace_mem_PW

end HBFunction
