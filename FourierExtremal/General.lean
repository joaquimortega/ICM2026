/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FourierExtremal.SmallPSharp
public import PointEvaluation.Convex
public import PointEvaluation.LargeP
public import PointEvaluation.PowerFormula

/-!
# Sections 1 to 3 of the survey

The statements of the survey, deduced from the formalization of the paper on point evaluation in
Paley–Wiener spaces (`PointEvaluation`).
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology
open PointEval HB

namespace FourierExtremal

variable {p q : ℝ} {φ f : ℂ → ℂ}

/-- (1.1): `𝒞_p` is a constant in the inequality `|f(0)|^p ≤ C ‖f‖_p^p`, and the smallest one. -/
theorem isLeast_pointConst (hp : 0 < p) :
    IsLeast {C : ℝ | ∀ f ∈ PW p, ‖f 0‖ ^ p ≤ C * normPow p f} (pointConst p) := by
  refine ⟨fun f hf ↦ norm_rpow_le_pointConst_mul hp hf, fun C hC ↦ ?_⟩
  refine pointConst_le ?_ hC
  obtain ⟨φ, hφ⟩ := exists_isExtremal hp
  have h := hC φ hφ.1
  rw [hφ.2.1, norm_one, Real.one_rpow] at h
  by_contra! hneg
  linarith [mul_nonpos_of_nonpos_of_nonneg hneg.le (normPow_nonneg p φ)]

/-- (1.2): `1/𝒞_p` is the minimum of `‖f‖_p^p` for `f ∈ PW^p` with `f(0) = 1`. -/
theorem isLeast_one_div_pointConst (hp : 0 < p) :
    IsLeast {r : ℝ | ∃ f ∈ PW p, f 0 = 1 ∧ normPow p f = r} (1 / pointConst p) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_isExtremal hp
    exact ⟨φ, hφ.1, hφ.2.1, by rw [hφ.pointConst_eq hp, one_div, inv_inv]⟩
  · rintro _ ⟨f, hf, h0, rfl⟩
    have h := norm_rpow_le_pointConst_mul hp hf
    rw [h0, norm_one, Real.one_rpow] at h
    rwa [div_le_iff₀' (pointConst_pos hp)]

/-- p. 719: a real translation of `f ∈ PW^p` is in `PW^p`, with the same norm. -/
theorem comp_sub_mem_PW (hf : f ∈ PW p) (x : ℝ) :
    (fun z ↦ f (z - x)) ∈ PW p ∧ normPow p (fun z ↦ f (z - x)) = normPow p f := by
  refine ⟨?_, ?_⟩
  · have h : (fun z ↦ f (z + ((-x : ℝ) : ℂ))) ∈ PW p :=
      AnalysisToolkit.comp_add_ofReal_mem_paleyWienerLp hf (-x)
    simpa only [Complex.ofReal_neg, ← sub_eq_add_neg] using h
  · simp only [normPow, ← Complex.ofReal_sub]
    exact integral_sub_right_eq_self (fun y : ℝ ↦ ‖f y‖ ^ p) x

/-- p. 719: `𝒞₂ = 1`, the extremal function is `sinc(πz)`, and `f(0) = ∫ f(x) sinc(πx) dx` on
`PW²`. -/
theorem case_two : pointConst 2 = 1 ∧
    (IsExtremal 2 φ ↔ Differentiable ℂ φ ∧ ∀ x : ℝ, φ x = (Real.sinc (Real.pi * x) : ℂ)) ∧
    ∀ f ∈ PW 2, f 0 = ∫ x : ℝ, f x * (Real.sinc (Real.pi * x) : ℂ) := by
  exact ⟨pointConst_two, isExtremal_two_iff, fun f hf ↦ (integral_mul_sinc hf).symm⟩

/-- Section 2: for `p ≥ 1` the extremal function exists and is unique, even, and real on `ℝ`. -/
theorem extremal_basic (hp : 1 ≤ p) : ∃ φ, IsExtremal p φ ∧ (∀ ψ, IsExtremal p ψ → ψ = φ) ∧
    (∀ z, φ (-z) = φ z) ∧ ∀ x : ℝ, (φ x).im = 0 := by
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_isExtremal hp
  exact ⟨φ, hφ, huniq, hφ.even hp, hφ.im_ofReal_eq_zero (zero_lt_one.trans_le hp)⟩

/-- **Theorem 2.1.** Let `1 ≤ p < ∞` and `φ ∈ PW^p` with `φ(0) = 1`. Then `φ = φ_p` if and only if
`f(0) = ∫ f Φ` for all `f ∈ PW^p`, where `Φ = |φ|^{p-2} φ / ‖φ‖_p^p`. -/
theorem theorem2_1 (hp : 1 ≤ p) (hφ : φ ∈ PW p) (h0 : φ 0 = 1) :
    IsExtremal p φ ↔ ∀ f ∈ PW p, Integrable (fun x : ℝ ↦ f x * dualFun p φ x) ∧
      f 0 = ∫ x : ℝ, f x * dualFun p φ x := by
  have hne : φ ≠ 0 := fun h ↦ by simp [h] at h0
  rw [isExtremal_iff_forall_integral_mul_dualFun hp hφ hne]
  exact forall₂_congr fun f hf ↦
    ⟨fun h ↦ ⟨integrable_mul_dualFun hp hφ hf, h.symm⟩, fun h ↦ h.2.symm⟩

/-- Where `φ` is real, `|φ|^{p-2} φ` with `p = 1` is the sign of `φ`. -/
lemma dualFun_one_eq_sign {x : ℝ} (h : (φ x).im = 0) :
    dualFun 1 φ x = ((SignType.sign (φ x).re : ℝ) : ℂ) / (normPow 1 φ : ℂ) := by
  have hr : φ x = ((φ x).re : ℂ) := Complex.ext (by simp) (by simp [h])
  have key : ∀ a : ℝ, |a| ^ ((1 : ℝ) - 2) * a = (SignType.sign a : ℝ) := fun a ↦ by
    rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [abs_of_neg ha, sign_neg ha, inv_neg, neg_mul, inv_mul_cancel₀ ha.ne]
      simp
    · simp
    · rw [abs_of_pos ha, sign_pos ha, inv_mul_cancel₀ ha.ne']
      simp
  unfold dualFun
  rw [hr, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, ← key]
  push_cast
  ring

/-- After Theorem 2.1: `f(0)/𝒞₁ = ∫ f sgn φ₁` on `PW¹`. -/
theorem apply_zero_div_pointConst (hφ : IsExtremal 1 φ) (hf : f ∈ PW 1) :
    f 0 / pointConst 1 = ∫ x : ℝ, f x * ((SignType.sign (φ x).re : ℝ) : ℂ) := by
  have h1 : (0 : ℝ) < 1 := one_pos
  have hne : φ 0 ≠ 0 := by simp [hφ.2.1]
  have hN : (normPow 1 φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (normPow_pos h1 hφ.1 hne).ne'
  have h := (((theorem2_1 le_rfl hφ.1 hφ.2.1).1 hφ) f hf).2
  rw [hφ.pointConst_eq h1, Complex.ofReal_inv, div_inv_eq_mul, h, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [dualFun_one_eq_sign (hφ.im_ofReal_eq_zero h1 x)]
  rw [mul_assoc, div_mul_cancel₀ _ hN]

/-- **Proposition 2.2.** For `p ≥ 1` the zeros of `φ_p` are real and simple, and
`φ_p(z) = ∏ (1 - z²/τ_n²)` for a strictly increasing sequence of positive numbers `τ_n`. -/
theorem proposition2_2 (hp : 1 ≤ p) (hφ : IsExtremal p φ) :
    (∀ z, φ z = 0 → z.im = 0 ∧ deriv φ z ≠ 0) ∧ ∃ τ : ℕ → ℝ, IsZeroSeq φ τ ∧
      ∀ z : ℂ, HasProd (fun n ↦ 1 - z ^ 2 / (τ n : ℂ) ^ 2) (φ z) := by
  have h0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨fun z hz ↦ ⟨hφ.im_eq_zero_of_apply_eq_zero h0 hz, ?_⟩, hφ.exists_zeros hp⟩
  exact hφ.deriv_ne_zero (by linarith) hz

/-- **Theorem 3.1.** The behaviour of `𝒞_p` for `p → ∞`. -/
theorem theorem3_1 : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ p : ℝ in atTop,
    pointConst p ∈ Icc (√(Real.pi * p / 2) - A * (Real.log p / √p))
      (√(Real.pi * p / 2) - B * (Real.log p / √p)) := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_pointConst_sub_sqrt_bounds
  refine ⟨A, B, hA, hB, h.mono fun p hp ↦ ⟨?_, ?_⟩⟩
  · linarith [hp.1]
  · linarith [hp.2]

/-- **Theorem 3.2.** `(2/p) 𝒞_p → c₀` for `p → 0⁺`, with `1.139 ≤ c₀ ≤ 1.149`. -/
theorem theorem3_2 : ∃ c₀ ∈ Icc (1.139 : ℝ) 1.149,
    Tendsto (fun p : ℝ ↦ 2 / p * pointConst p) (𝓝[>] 0) (𝓝 c₀) := by
  exact ⟨smallPConst, smallPConst_mem_Icc_sharp, tendsto_two_div_mul_pointConst⟩

/-- p. 722, the power trick: `𝒞_{kp}/(kp) ≤ 𝒞_p/p` for the integers `k ≥ 1`. -/
theorem power_trick (hp : 0 < p) {k : ℕ} (hk : 0 < k) :
    pointConst (k * p) / (k * p) ≤ pointConst p / p := by
  exact pointConst_nat_mul_le hp hk

/-- The positive zeros of a nonzero entire function, listed increasingly, tend to infinity. -/
private lemma tendsto_atTop_of_zeros (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) {s : ℕ → ℝ}
    (hs : StrictMono s) (hs0 : s 0 = 0) (hz : ∀ n, f (s (n + 1)) = 0) :
    Tendsto s atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone hs.monotone fun B ↦ ?_
  by_contra! h
  refine (finite_realZeros_inter_Icc hf h0 0 B).not_infinite
    ((infinite_range_of_injective (f := fun n ↦ s (n + 1))
      (hs.injective.comp Nat.succ_injective)).mono ?_)
  rintro _ ⟨n, rfl⟩
  exact ⟨hz n, hs0 ▸ hs.monotone (Nat.zero_le _), (h _).le⟩

/-- If the zeros of `f` in `S` are the `n` distinct simple zeros `a k`, `k < n`, then
`zeroCount f S = n`. -/
private lemma zeroCount_eq_of_simple (hf : Differentiable ℂ f) (hd : ∀ z, f z = 0 → deriv f z ≠ 0)
    {S : Set ℝ} {a : ℕ → ℝ} (ha : Function.Injective a) (n : ℕ)
    (h : {t : ℝ | t ∈ S ∧ f t = 0} = a '' Iio n) : zeroCount f S = n := by
  have h1 : ∀ t ∈ a '' Iio n, analyticOrderNatAt f t = 1 := fun t ht ↦ by
    rw [← h] at ht
    rw [analyticOrderNatAt, (hf.analyticAt _).analyticOrderAt_eq_one_of_zero_deriv_ne_zero ht.2
      (hd _ ht.2), ENat.toNat_one]
  rw [zeroCount, h, finsum_mem_congr rfl h1, finsum_mem_image ha.injOn, ← Finset.coe_range,
    finsum_mem_coe_finset]
  simp

/-- If the zeros of `f` are the simple zeros `s (n + 1) > 0` and `-r (n + 1) < 0`, there are `n` of
them between `0` and a point of `(s n, s (n + 1))`. -/
private lemma zerosBetween_eq_of_mem_Ioo_pos (hf : Differentiable ℂ f)
    (hd : ∀ z, f z = 0 → deriv f z ≠ 0) {s r : ℕ → ℝ} (hs : StrictMono s) (hr : StrictMono r)
    (hs0 : s 0 = 0) (hr0 : r 0 = 0)
    (hz : ∀ z : ℂ, f z = 0 ↔ ∃ n : ℕ, z = s (n + 1) ∨ z = -r (n + 1)) {n : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (s n) (s (n + 1))) : zerosBetween f x = n := by
  have hx0 : 0 < x := (hs0 ▸ hs.monotone (Nat.zero_le n)).trans_lt hx.1
  refine zeroCount_eq_of_simple hf hd (a := fun k ↦ s (k + 1))
    (hs.injective.comp Nat.succ_injective) n ?_
  ext t
  rw [uIoc_of_le hx0.le]
  constructor
  · rintro ⟨ht, htz⟩
    obtain ⟨k, hk | hk⟩ := (hz _).1 htz
    · have e : t = s (k + 1) := by exact_mod_cast hk
      refine ⟨k, ?_, e.symm⟩
      have : s (k + 1) < s (n + 1) := by linarith [ht.2, hx.2]
      exact Nat.succ_lt_succ_iff.1 (hs.lt_iff_lt.1 this)
    · have e : t = -r (k + 1) := by exact_mod_cast hk
      have : 0 ≤ r (k + 1) := hr0 ▸ hr.monotone (Nat.zero_le _)
      linarith [ht.1]
  · rintro ⟨k, hk, rfl⟩
    have h1 : s (k + 1) ≤ s n := hs.monotone (Nat.succ_le_of_lt hk)
    have h2 : 0 < s (k + 1) := hs0 ▸ hs k.succ_pos
    exact ⟨⟨h2, by linarith [hx.1]⟩, (hz _).2 ⟨k, Or.inl rfl⟩⟩

/-- The same count between `0` and a point of `(-r (n + 1), -r n)`. -/
private lemma zerosBetween_eq_of_mem_Ioo_neg (hf : Differentiable ℂ f)
    (hd : ∀ z, f z = 0 → deriv f z ≠ 0) {s r : ℕ → ℝ} (hs : StrictMono s) (hr : StrictMono r)
    (hs0 : s 0 = 0) (hr0 : r 0 = 0)
    (hz : ∀ z : ℂ, f z = 0 ↔ ∃ n : ℕ, z = s (n + 1) ∨ z = -r (n + 1)) {n : ℕ} {x : ℝ}
    (hx : x ∈ Ioo (-r (n + 1)) (-r n)) : zerosBetween f x = n := by
  have hx0 : x < 0 := by
    have : 0 ≤ r n := hr0 ▸ hr.monotone (Nat.zero_le n)
    linarith [hx.2]
  refine zeroCount_eq_of_simple hf hd (a := fun k ↦ -r (k + 1))
    (neg_injective.comp (hr.injective.comp Nat.succ_injective)) n ?_
  ext t
  rw [uIoc_of_ge hx0.le]
  constructor
  · rintro ⟨ht, htz⟩
    obtain ⟨k, hk | hk⟩ := (hz _).1 htz
    · have e : t = s (k + 1) := by exact_mod_cast hk
      have : 0 < s (k + 1) := hs0 ▸ hs k.succ_pos
      linarith [ht.2]
    · have e : t = -r (k + 1) := by exact_mod_cast hk
      refine ⟨k, ?_, e.symm⟩
      have : r (k + 1) < r (n + 1) := by linarith [ht.1, hx.1]
      exact Nat.succ_lt_succ_iff.1 (hr.lt_iff_lt.1 this)
  · rintro ⟨k, hk, rfl⟩
    have h1 : r (k + 1) ≤ r n := hr.monotone (Nat.succ_le_of_lt hk)
    have h2 : 0 < r (k + 1) := hr0 ▸ hr k.succ_pos
    exact ⟨⟨by linarith [hx.2], by linarith⟩, (hz _).2 ⟨k, Or.inr (Complex.ofReal_neg _)⟩⟩

open scoped Pointwise in
/-- The integrals over the intervals `(-r (n + 1), -r n]` and `(s n, s (n + 1)]`, which cover the
real line, add up to the integral over `ℝ`. -/
private lemma hasSum_integral_union_Ioc {F : ℝ → ℝ} (hF : Integrable F) {s r : ℕ → ℝ}
    (hs : Monotone s) (hr : Monotone r) (hs0 : s 0 = 0) (hr0 : r 0 = 0)
    (hst : Tendsto s atTop atTop) (hrt : Tendsto r atTop atTop) :
    HasSum (fun n ↦ (∫ x in Ioc (-r (n + 1)) (-r n), F x) + ∫ x in Ioc (s n) (s (n + 1)), F x)
      (∫ x, F x) := by
  set A : ℕ → Set ℝ := fun n ↦ Ioc (-r (n + 1)) (-r n) with hA
  set B : ℕ → Set ℝ := fun n ↦ Ioc (s n) (s (n + 1)) with hB
  have hAB : ∀ m n, Disjoint (A m) (B n) := fun m n ↦
    Set.disjoint_left.2 fun x hx hx' ↦ by
      have : 0 ≤ r m := hr0 ▸ hr (Nat.zero_le m)
      have : 0 ≤ s n := hs0 ▸ hs (Nat.zero_le n)
      linarith [hx.2, hx'.1]
  have hAd : Pairwise (Function.onFun Disjoint A) := by
    have h' : Antitone fun n ↦ -r n := fun a b hab ↦ neg_le_neg (hr hab)
    simpa only [hA, Order.succ_eq_add_one] using h'.pairwise_disjoint_on_Ioc_succ
  have hBd : Pairwise (Function.onFun Disjoint B) := by
    simpa only [hB, Order.succ_eq_add_one] using hs.pairwise_disjoint_on_Ioc_succ
  have hUA : (⋃ n, A n) = Iic 0 := by
    have h : (⋃ n, Ico (r n) (r (n + 1))) = Ici 0 := by
      have h := iUnion_Ico_map_succ_eq_Ici (f := r) (fun n ↦ hr (Nat.zero_le n))
        (not_bddAbove_of_tendsto_atTop hrt)
      simpa only [Order.succ_eq_add_one, bot_eq_zero, hr0] using h
    have h' := congrArg Neg.neg h
    simpa only [iUnion_neg, neg_Ico, neg_Ici, neg_zero] using h'
  have hUB : (⋃ n, B n) = Ioi 0 := by
    have h := iUnion_Ioc_map_succ_eq_Ioi (f := s) (fun n ↦ hs (Nat.zero_le n))
      (not_bddAbove_of_tendsto_atTop hst)
    simpa only [Order.succ_eq_add_one, bot_eq_zero, hs0] using h
  have h := hasSum_integral_iUnion (μ := volume) (f := F) (s := fun n ↦ A n ∪ B n)
    (fun n ↦ measurableSet_Ioc.union measurableSet_Ioc)
    (fun m n hmn ↦ by
      simp only [Function.onFun, disjoint_union_left, disjoint_union_right]
      exact ⟨⟨hAd hmn, (hAB n m).symm⟩, hAB m n, hBd hmn⟩)
    hF.integrableOn
  rw [iUnion_union_distrib, hUA, hUB, Iic_union_Ioi, setIntegral_univ] at h
  exact h.congr_fun fun n ↦
    (setIntegral_union (hAB n n) measurableSet_Ioc hF.integrableOn hF.integrableOn).symm

/-- **Lemma 3.3.** Let `f ∈ PW^p` have only real zeros, and let `s_0 < s_1 < …` be the positive ones
and `-r_0 > -r_1 > …` the negative ones, all of them simple. Then for `q > 0`
`|f(0)|^q = ∑_n ∫_{-r_n}^{-r_{n-1}} |f|^q sin(πq(x + n))/(πx) dx`
`+ ∑_n ∫_{s_{n-1}}^{s_n} |f|^q sin(πq(x - n))/(πx) dx`, with `r_{-1} = s_{-1} = 0`. The two series
are written here as one. -/
theorem lemma3_3 (hp : 0 < p) (hq : 0 < q) (hf : f ∈ PW p) {s r : ℕ → ℝ} (hs : StrictMono s)
    (hr : StrictMono r) (hs0 : s 0 = 0) (hr0 : r 0 = 0) (h0 : f 0 ≠ 0)
    (hz : ∀ z : ℂ, f z = 0 ↔ ∃ n : ℕ, z = s (n + 1) ∨ z = -r (n + 1))
    (hd : ∀ z, f z = 0 → deriv f z ≠ 0) :
    HasSum (fun n : ℕ ↦
      (∫ x in (-r (n + 1))..(-r n),
        ‖f x‖ ^ q * (Real.sin (Real.pi * q * (x + n)) / (Real.pi * x))) +
      ∫ x in (s n)..(s (n + 1)),
        ‖f x‖ ^ q * (Real.sin (Real.pi * q * (x - n)) / (Real.pi * x))) (‖f 0‖ ^ q) := by
  have hfd : Differentiable ℂ f := hf.1
  have hreal : ∀ z, f z = 0 → z.im = 0 := fun z h ↦ by
    obtain ⟨n, rfl | rfl⟩ := (hz z).1 h <;> simp
  have hsz : ∀ n, f (s (n + 1)) = 0 := fun n ↦ (hz _).2 ⟨n, Or.inl rfl⟩
  have hrz : ∀ n, f ((-r (n + 1) : ℝ) : ℂ) = 0 := fun n ↦
    (hz _).2 ⟨n, Or.inr (Complex.ofReal_neg _)⟩
  have hstop : Tendsto s atTop atTop := tendsto_atTop_of_zeros hfd h0 hs hs0 hsz
  have hrtop : Tendsto r atTop atTop := by
    refine tendsto_atTop_of_zeros (f := fun z ↦ f (-z)) (hfd.comp differentiable_neg)
      (by simpa using h0) hr hr0 fun n ↦ ?_
    simpa using hrz n
  set F : ℝ → ℝ := fun x ↦ ‖f x‖ ^ q *
    (Real.sin (Real.pi * q * (|x| - zerosBetween f x)) / (Real.pi * |x|)) with hF
  have hFi : Integrable F := integrable_norm_rpow_mul_sin_div hp hq hf h0 hreal
  have hsum := hasSum_integral_union_Ioc hFi hs.monotone hr.monotone hs0 hr0 hstop hrtop
  rw [hF, ← norm_rpow_eq_integral_zerosBetween hp hq hf h0 hreal] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hrn : -r (n + 1) ≤ -r n := neg_le_neg (hr.monotone n.le_succ)
  rw [intervalIntegral.integral_of_le hrn, intervalIntegral.integral_of_le (hs.monotone n.le_succ)]
  congr 1
  · rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx0 : x < 0 := by
      have : 0 ≤ r n := hr0 ▸ hr.monotone (Nat.zero_le n)
      linarith [hx.2]
    have e : Real.pi * q * (-x - n) = -(Real.pi * q * (x + n)) := by ring
    simp only [zerosBetween_eq_of_mem_Ioo_neg hfd hd hs hr hs0 hr0 hz hx, abs_of_neg hx0]
    rw [e, Real.sin_neg, mul_neg, neg_div_neg_eq]
  · rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx0 : 0 < x := (hs0 ▸ hs.monotone (Nat.zero_le n)).trans_lt hx.1
    simp only [zerosBetween_eq_of_mem_Ioo_pos hfd hd hs hr hs0 hr0 hz hx, abs_of_pos hx0]

/-- The statement of **Conjecture 3.4**: the function `p ↦ 𝒞_p/p` is strictly decreasing. It is a
theorem of J. Ortega-Cerdà, D. Radchenko and K. Seip (2026), with a formal proof in
<https://github.com/joaquimortega/PaleyWienerExtremals> (`PWExtremals.theorem12`). -/
def StrictAntiConjecture : Prop := StrictAntiOn (fun p ↦ pointConst p / p) (Ioi 0)

end FourierExtremal
