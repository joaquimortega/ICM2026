/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Kappa.Zeros

/-!
# The condition on `κ_±` determines `a`

For `b = π/2` and `f(0) = 1`: the zeros of `f(z) f(-z)` are those of `ψ_s` for an admissible
sequence `s`, and the derivatives at them give the formula of the series of sines, so
`a = 1/(2 𝒞₁)` (steps 3 to 6 of Section M13 of the blueprint). The sequence `s` is made of the
positive zeros of `ψ(z) = f(z) f(-z)`; its index is fixed by comparing the growth of `ψ` and of
`ψ_s` on the circles `|z| = N`.
-/

@[expose] public section

open Complex Filter Set Topology
open PointEval HB

namespace HBFunction

variable {a : ℝ} {ev : ℂ} {f : ℂ → ℂ} {κp κm : ℂ} {t : ℕ → ℝ}

/-- The zeros of `ψ_t` are `±t_n`. -/
private theorem zeroProd_eq_zero_iff (ht : IsAdmissible t) (z : ℂ) :
    zeroProd t z = 0 ↔ ∃ n, z = t n ∨ z = -t n :=
  ht.isZeroSeq_zeroProd.2.2.2 z

/-- The zeros of `ψ_t` are simple. -/
private theorem simpleZeros_zeroProd (ht : IsAdmissible t) : SimpleZeros (zeroProd t) := by
  have e : zeroProd t = fun z ↦ twistedProd t z * twistedProd t (-z) := funext ht.zeroProd_eq
  have s : SimpleZeros (twistedProd t) := fun z hz ↦ ht.deriv_twistedProd_ne_zero hz
  have d := ht.differentiable_twistedProd
  rw [e]
  refine s.mul (fun z hz ↦ ?_) d (d.comp differentiable_neg) fun z h1 h2 ↦ ?_
  · rw [deriv_comp_neg, neg_ne_zero]
    exact s _ hz
  · obtain ⟨n, hn⟩ := (ht.twistedProd_eq_zero_iff z).1 h1
    obtain ⟨m, hm⟩ := (ht.twistedProd_eq_zero_iff (-z)).1 h2
    have hnm : t n = t m := by
      have := congrArg (‖·‖) (hn.symm.trans (neg_eq_iff_eq_neg.1 hm))
      simpa [abs_of_pos (ht.pos _)] using this
    obtain rfl := ht.1.injective hnm
    rw [hn] at hm
    have : (-1 : ℂ) ^ n * t n = 0 := by linear_combination (-1 / 2 : ℂ) * hm
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (ofReal_ne_zero.2 (ht.pos n).ne') this

/-- A bound `O(1/j)` for the distance to `n + 1/2` gives a sequence in `ℓ²`. -/
private theorem memℓp_of_le {g : ℕ → ℝ} {K : ℝ} {n1 N0 : ℕ}
    (h : ∀ j : ℕ, |g (n1 + j)| ≤ K / (N0 + j : ℕ)) : Memℓp g 2 := by
  refine memℓp_gen ((summable_nat_add_iff n1).1 ?_)
  have hs : Summable fun j : ℕ ↦ K ^ 2 * (1 / ((j + N0 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff N0).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_) hs
  rw [show (2 : ENNReal).toReal = 2 by simp, Real.rpow_two, Real.norm_eq_abs, add_comm j n1,
    add_comm j N0]
  refine (pow_le_pow_left₀ (abs_nonneg _) (h j) 2).trans_eq ?_
  ring

/-- Two simple zeros of the same direction enclose a third zero. -/
private theorem exists_zero_between {P : ℝ → ℝ} (hP : Continuous P) {u v d e : ℝ} (huv : u < v)
    (hu : HasDerivAt P d u) (hv : HasDerivAt P e v) (hu0 : P u = 0) (hv0 : P v = 0)
    (hde : 0 < d * e) : ∃ x ∈ Ioo u v, P x = 0 := by
  have key : ∀ (P : ℝ → ℝ), Continuous P → ∀ d e : ℝ, HasDerivAt P d u → HasDerivAt P e v →
      P u = 0 → P v = 0 → 0 < d → 0 < e → ∃ x ∈ Ioo u v, P x = 0 := by
    intro P hP d e hu hv hu0 hv0 hd he
    have h1 : ∀ᶠ x in 𝓝[>] u, 0 < P x ∧ x ∈ Ioo u v := by
      have hs := (hasDerivAt_iff_tendsto_slope.1 hu).mono_left (nhdsGT_le_nhdsNE u)
      filter_upwards [hs.eventually_const_lt hd, Ioo_mem_nhdsGT huv] with x hx hxI
      rw [slope_def_field, hu0, sub_zero, div_pos_iff_of_pos_right (sub_pos.2 hxI.1)] at hx
      exact ⟨hx, hxI⟩
    obtain ⟨x, hx, hxI⟩ := h1.exists
    have h2 : ∀ᶠ y in 𝓝[<] v, P y < 0 ∧ y ∈ Ioo x v := by
      have hs := (hasDerivAt_iff_tendsto_slope.1 hv).mono_left (nhdsLT_le_nhdsNE v)
      filter_upwards [hs.eventually_const_lt he, Ioo_mem_nhdsLT hxI.2] with y hy hyI
      rw [slope_def_field, hv0, sub_zero, div_pos_iff] at hy
      rcases hy with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd hyI.2 (by linarith)
      · exact ⟨h, hyI⟩
    obtain ⟨y, hy, hyI⟩ := h2.exists
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo' hyI.1.le hP.continuousOn ⟨hy, hx⟩
    exact ⟨z, ⟨hxI.1.trans hz.1, hz.2.trans hyI.2⟩, hz0⟩
  rcases mul_pos_iff.1 hde with ⟨hd, he⟩ | ⟨hd, he⟩
  · exact key P hP d e hu hv hu0 hv0 hd he
  · obtain ⟨x, hx, h⟩ := key (-P) hP.neg (-d) (-e) hu.neg hv.neg (by simpa) (by simpa)
      (neg_pos.2 hd) (neg_pos.2 he)
    exact ⟨x, hx, by simpa using h⟩

/-- The bound `‖f(z) f(-z)‖ ≤ K e^{π |Im z|}/‖z‖²` for `‖z‖ ≥ 1`. -/
private theorem exists_norm_mul_le (ha : 0 < a) (hf : Differentiable ℂ f)
    (hκ : ∀ z : ℂ, z ≠ 0 → z * exp (a / (2 * z)) * f z =
      κp * exp (-(I * (Real.pi / 2) * z)) * f (I * a / (2 * (Real.pi / 2) * z)) +
        κm * exp (I * (Real.pi / 2) * z) * f (-(I * a / (2 * (Real.pi / 2) * z)))) :
    ∃ K : ℝ, ∀ z : ℂ, 1 ≤ ‖z‖ →
      ‖f z * f (-z)‖ ≤ K * Real.exp (Real.pi * |z.im|) / ‖z‖ ^ 2 := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (a / Real.pi)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have : 0 ≤ B := (norm_nonneg _).trans
    (hB 0 (Metric.mem_closedBall_self (div_pos ha Real.pi_pos).le))
  set C := (‖κp‖ + ‖κm‖) * B * Real.exp (a / 2) with hC
  have key : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖f z‖ ≤ C * Real.exp (Real.pi * |z.im| / 2) / ‖z‖ := by
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      norm_num at hz
    have hzpos : 0 < ‖z‖ := one_pos.trans_le hz
    have hw : ‖I * a / (2 * (Real.pi / 2) * z)‖ ≤ a / Real.pi := by
      have e : ‖I * a / (2 * (Real.pi / 2) * z)‖ = a / (Real.pi * ‖z‖) := by
        simp [abs_of_pos ha, abs_of_pos Real.pi_pos, mul_div_cancel₀]
      rw [e]
      exact div_le_div_of_nonneg_left ha.le Real.pi_pos
        (le_mul_of_one_le_right Real.pi_pos.le hz)
    have hexp : ∀ s : ℂ, s.re ≤ Real.pi * |z.im| / 2 →
        ‖exp s‖ ≤ Real.exp (Real.pi * |z.im| / 2) := fun s hs ↦ by
      rw [norm_exp]
      exact Real.exp_le_exp.2 hs
    have r1 : (-(I * (Real.pi / 2) * z)).re = Real.pi / 2 * z.im := by
      simp
    have r2 : (I * (Real.pi / 2) * z).re = -(Real.pi / 2 * z.im) := by
      simp
    have hR : ‖z * exp (a / (2 * z)) * f z‖ ≤
        (‖κp‖ + ‖κm‖) * B * Real.exp (Real.pi * |z.im| / 2) := by
      rw [hκ z hz0]
      refine (norm_add_le _ _).trans ?_
      rw [show (‖κp‖ + ‖κm‖) * B * Real.exp (Real.pi * |z.im| / 2) =
        ‖κp‖ * Real.exp (Real.pi * |z.im| / 2) * B +
          ‖κm‖ * Real.exp (Real.pi * |z.im| / 2) * B by ring, norm_mul, norm_mul, norm_mul,
        norm_mul]
      have hp := Real.pi_pos
      refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (hexp _ ?_) (norm_nonneg _))
        (hB _ (by simpa using hw)) (norm_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left (hexp _ ?_) (norm_nonneg _))
        (hB _ (by simpa using hw)) (norm_nonneg _) (by positivity))
      · rw [r1]
        nlinarith [le_abs_self z.im]
      · rw [r2]
        nlinarith [neg_le_abs z.im]
    have hE : Real.exp (-(a / 2)) ≤ ‖exp (a / (2 * z))‖ := by
      rw [norm_exp]
      refine Real.exp_le_exp.2 (abs_le.1 ((abs_re_le_norm _).trans ?_)).1
      have e : ‖(a : ℂ) / (2 * z)‖ = a / 2 / ‖z‖ := by
        simp [abs_of_pos ha, div_div]
      rw [e]
      exact div_le_self (by positivity) hz
    rw [norm_mul, norm_mul] at hR
    have h1 : ‖z‖ * Real.exp (-(a / 2)) * ‖f z‖ ≤
        (‖κp‖ + ‖κm‖) * B * Real.exp (Real.pi * |z.im| / 2) :=
      le_trans (by gcongr) hR
    rw [Real.exp_neg] at h1
    rw [le_div_iff₀ hzpos, hC]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (a / 2)).le
    have e : Real.exp (a / 2) * (‖z‖ * (Real.exp (a / 2))⁻¹ * ‖f z‖) = ‖f z‖ * ‖z‖ := by
      field_simp
    rw [e] at h2
    exact h2.trans_eq (by ring)
  refine ⟨C ^ 2, fun z hz ↦ ?_⟩
  have h1 := key z hz
  have h2 := key (-z) (by rwa [norm_neg])
  rw [norm_neg, neg_im, abs_neg] at h2
  rw [norm_mul]
  refine (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)).trans_eq ?_
  rw [show Real.pi * |z.im| = Real.pi * |z.im| / 2 + Real.pi * |z.im| / 2 by ring, Real.exp_add]
  ring_nf

/-- The finite product `∏ (1 - z² / c_i²)` is `O(‖z‖^{2k})`. -/
private lemma norm_evenPoly_le {k : ℕ} {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) {z : ℂ}
    (hz : 1 ≤ ‖z‖) : ‖evenPoly c z‖ ≤ (∏ i, (1 + 1 / c i ^ 2)) * ‖z‖ ^ (2 * k) := by
  have e : ‖z‖ ^ (2 * k) = ∏ _i : Fin k, ‖z‖ ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  rw [evenPoly, norm_prod, e, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_of_nonneg (hc i).le, add_mul, one_mul,
    one_div_mul_eq_div]
  exact add_le_add_left (one_le_pow₀ hz) _

/-- For large `‖z‖` the finite product `∏ (1 - z² / c_i²)` is at least `m ‖z‖^{2k}`. -/
private lemma exists_le_norm_evenPoly {k : ℕ} {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) :
    ∃ m : ℝ, 0 < m ∧ ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → m * ‖z‖ ^ (2 * k) ≤ ‖evenPoly c z‖ := by
  refine ⟨∏ i, 1 / (2 * c i ^ 2), Finset.prod_pos fun i _ ↦ by have := hc i; positivity,
    ∑ i, 2 * c i, fun z hzR ↦ ?_⟩
  have e : ‖z‖ ^ (2 * k) = ∏ _i : Fin k, ‖z‖ ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
  rw [evenPoly, norm_prod, e, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ ↦ by have := hc i; positivity) fun i _ ↦ ?_
  have hi : 2 * c i ≤ ‖z‖ :=
    (Finset.single_le_sum (f := fun i ↦ 2 * c i) (fun j _ ↦ by have := hc j; positivity)
      (Finset.mem_univ i)).trans hzR
  have hci := hc i
  have h2 : 2 ≤ ‖z‖ ^ 2 / c i ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have := norm_sub_norm_le (z ^ 2 / (c i : ℂ) ^ 2) 1
  rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_of_nonneg hci.le,
    norm_sub_rev] at this
  refine le_trans (le_of_eq_of_le (b := ‖z‖ ^ 2 / c i ^ 2 / 2) (by ring) ?_) this
  linarith

/-- The bound on the circles `|z| = N` of a quotient `Q = ψ P₁ / (ψ_t P₂)`. -/
private lemma exists_norm_quotient_le {ψ Q : ℂ → ℂ} {K : ℝ}
    (hψ : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖ψ z‖ ≤ K * Real.exp (Real.pi * |z.im|) / ‖z‖ ^ 2)
    (ht : IsAdmissible t) {k1 k2 : ℕ} {c1 : Fin k1 → ℝ} {c2 : Fin k2 → ℝ}
    (p1 : ∀ i, 0 < c1 i) (p2 : ∀ i, 0 < c2 i)
    (hQ : ∀ z, ψ z * evenPoly c1 z = Q z * (zeroProd t z * evenPoly c2 z)) :
    ∃ (B : ℝ) (N0 : ℕ), ∀ N : ℕ, N0 ≤ N → ∀ z : ℂ, ‖z‖ = N →
      ‖Q z‖ ≤ B * (N : ℝ) ^ (2 * k1) / (N : ℝ) ^ (2 * k2) := by
  obtain ⟨c, hc, N0, hlow⟩ := ht.exists_le_norm_zeroProd
  obtain ⟨m2, hm2, R, h2⟩ := exists_le_norm_evenPoly p2
  obtain ⟨M, hM⟩ := exists_nat_ge R
  have hK : 0 ≤ K := by
    have h := hψ 1 (by simp)
    simp only [norm_one, one_im, abs_zero, mul_zero, Real.exp_zero, mul_one, one_pow,
      div_one] at h
    exact (norm_nonneg _).trans h
  set A := ∏ i, (1 + 1 / c1 i ^ 2) with hA
  have : 0 ≤ A := Finset.prod_nonneg fun i _ ↦ by positivity
  refine ⟨K * A / (c * m2), max (max N0 M) 1, fun N hN z hzN ↦ ?_⟩
  simp only [max_le_iff] at hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN.2
  have : (0 : ℝ) < N := one_pos.trans_le hN1
  have l1 := hlow N hN.1.1 z hzN
  have l2 := h2 z (by rw [hzN]; exact hM.trans (Nat.cast_le.2 hN.1.2))
  have u1 := norm_evenPoly_le p1 (hzN ▸ hN1)
  have u2 := hψ z (hzN ▸ hN1)
  rw [← hA] at u1
  rw [hzN] at l2 u1 u2
  have e := congrArg (‖·‖) (hQ z)
  simp only [norm_mul] at e
  set E := Real.exp (Real.pi * |z.im|)
  have hE0 : 0 < E := Real.exp_pos _
  have h3 : ‖Q z‖ * (c * E / N ^ 2 * (m2 * N ^ (2 * k2))) ≤
      K * E / N ^ 2 * (A * N ^ (2 * k1)) := by
    refine le_trans ?_ (mul_le_mul u2 u1 (norm_nonneg _) (by positivity))
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul l1 l2 (by positivity) (norm_nonneg _))
      (norm_nonneg _)
  rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (N : ℝ) ^ 2 / E by positivity)
  refine le_of_eq_of_le ?_ (h4.trans_eq ?_)
  · field_simp
  · field_simp

/-- If `ψ P = ψ_t` with a finite product `P` and `x² ψ(x)` has a nonzero limit along the
multiples of `4`, then `P` is the empty product. -/
private lemma eq_zero_of_mul_evenPoly_eq_zeroProd {ψ : ℂ → ℂ} {L : ℝ} (hL : L ≠ 0)
    (hlim : Tendsto (fun j : ℕ ↦ ((4 * j : ℕ) : ℂ) ^ 2 * ψ ((4 * j : ℕ) : ℝ)) atTop (𝓝 L))
    (ht : IsAdmissible t) {k : ℕ} {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (heq : ∀ z, ψ z * evenPoly c z = zeroProd t z) : k = 0 := by
  by_contra hk
  obtain ⟨m1, hm1, R1, h1⟩ := exists_le_norm_evenPoly hc
  obtain ⟨C, hC⟩ := ht.exists_norm_zeroProd_le
  have h4 : Tendsto (fun j : ℕ ↦ ((4 * j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun j ↦ by simp; lia) tendsto_id)
  have hL' : 0 < ‖L‖ / 2 := by
    have := norm_pos_iff.2 hL
    positivity
  have hbig : ∀ᶠ j : ℕ in atTop, C < ‖L‖ / 2 * (m1 * ((4 * j : ℕ) : ℝ) ^ 2) :=
    ((((tendsto_pow_atTop two_ne_zero).comp h4).const_mul_atTop hm1).const_mul_atTop
      hL').eventually_gt_atTop C
  have hnear : ∀ᶠ j : ℕ in atTop, ‖L‖ / 2 < ‖((4 * j : ℕ) : ℂ) ^ 2 * ψ ((4 * j : ℕ) : ℝ)‖ :=
    hlim.norm.eventually_const_lt (by rw [Complex.norm_real]; linarith)
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := (hbig.and (hnear.and ((h4.eventually_ge_atTop R1).and
    (h4.eventually_ge_atTop 1)))).exists
  set x : ℝ := ((4 * j : ℕ) : ℝ) with hx
  have ex : ((4 * j : ℕ) : ℂ) = (x : ℂ) := by rw [hx, ofReal_natCast]
  rw [ex, norm_mul, norm_pow, Complex.norm_of_nonneg (by positivity)] at hj2
  have hx0 : ‖(x : ℂ)‖ = x := Complex.norm_of_nonneg (by positivity)
  have l1 := h1 x (by rwa [hx0])
  rw [hx0] at l1
  have l2 : m1 * x ^ 2 ≤ ‖evenPoly c x‖ := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hm1.le) l1
    exact pow_le_pow_right₀ hj4 (by lia)
  have l3 := hC x
  rw [← heq, norm_mul, le_div_iff₀ (by positivity)] at l3
  have h5 : ‖L‖ / 2 * (m1 * x ^ 2) ≤ x ^ 2 * ‖ψ x‖ * ‖evenPoly c x‖ :=
    mul_le_mul hj2.le l2 (by positivity) (by positivity)
  have h6 : x ^ 2 * ‖ψ x‖ * ‖evenPoly c x‖ ≤ ‖ψ x‖ * ‖evenPoly c x‖ * (1 + x ^ 2) := by
    have : 0 ≤ ‖ψ x‖ * ‖evenPoly c x‖ := by positivity
    nlinarith
  linarith

/-- The last step of the identification of the zeros. Let `ψ` be an even entire function with
simple zeros. If `ψ P₁ = Q ψ_t P₂` with finite products `P₁`, `P₂`, one of which is empty, the
growth of `ψ` shows that both are empty. -/
private theorem eq_zeroProd {ψ : ℂ → ℂ} (dψ : Differentiable ℂ ψ) (sψ : SimpleZeros ψ)
    (ψ0 : ψ 0 = 1) {K L : ℝ} (hL : L ≠ 0)
    (hψ : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖ψ z‖ ≤ K * Real.exp (Real.pi * |z.im|) / ‖z‖ ^ 2)
    (hlim : Tendsto (fun j : ℕ ↦ ((4 * j : ℕ) : ℂ) ^ 2 * ψ ((4 * j : ℕ) : ℝ)) atTop (𝓝 L))
    (ht : IsAdmissible t) {k1 k2 : ℕ} {c1 : Fin k1 → ℝ} {c2 : Fin k2 → ℝ}
    (p1 : ∀ i, 0 < c1 i) (p2 : ∀ i, 0 < c2 i) (i1 : Function.Injective c1)
    (i2 : Function.Injective c2) (d1 : ∀ z, ψ z = 0 → evenPoly c1 z ≠ 0)
    (d2 : ∀ z, zeroProd t z = 0 → evenPoly c2 z ≠ 0)
    (hz : ∀ z, ψ z * evenPoly c1 z = 0 ↔ zeroProd t z * evenPoly c2 z = 0)
    (hk : k1 = 0 ∨ k2 = 0) : k1 = 0 ∧ k2 = 0 ∧ ψ = zeroProd t := by
  have dt : Differentiable ℂ (zeroProd t) := by
    have e : zeroProd t = fun z ↦ twistedProd t z * twistedProd t (-z) := funext ht.zeroProd_eq
    rw [e]
    exact ht.differentiable_twistedProd.mul (ht.differentiable_twistedProd.comp differentiable_neg)
  have t0 : zeroProd t 0 = 1 := by simp [ht.zeroProd_eq]
  obtain ⟨Q, dQ, Q0, hQ⟩ := exists_eq_mul_of_simpleZeros
    (dψ.mul (differentiable_evenPoly c1)) (dt.mul (differentiable_evenPoly c2))
    (sψ.mul (simpleZeros_evenPoly p1 i1) dψ (differentiable_evenPoly c1) d1)
    ((simpleZeros_zeroProd ht).mul (simpleZeros_evenPoly p2 i2) dt (differentiable_evenPoly c2)
      d2) hz
  simp only [Pi.mul_apply] at hQ
  have hQ0 : Q 0 = 1 := by
    have := hQ 0
    rw [ψ0, t0, evenPoly_zero, evenPoly_zero] at this
    simpa using this.symm
  obtain ⟨B, N0, bound⟩ := exists_norm_quotient_le hψ ht p1 p2 hQ
  have hk2 : k2 = 0 := by
    by_contra hk2
    have hk1 : k1 = 0 := hk.resolve_right hk2
    have := apply_zero_eq_zero_of_growth dQ (K := B) (d := 2 * k2) (N0 := N0) (by lia)
      fun N hN z hzN ↦ by simpa [hk1] using bound N hN z hzN
    rw [hQ0] at this
    exact one_ne_zero this
  have hQ1 : ∀ z, Q z = 1 := fun z ↦ by
    rw [← hQ0]
    exact eq_const_of_growth dQ Q0 (K := B) (d := 2 * k1) (N0 := N0)
      (fun N hN z hzN ↦ by simpa [hk2] using bound N hN z hzN) z
  subst hk2
  have heq : ∀ z, ψ z * evenPoly c1 z = zeroProd t z := fun z ↦ by
    rw [hQ z, hQ1, one_mul]
    simp [evenPoly]
  obtain rfl := eq_zero_of_mul_evenPoly_eq_zeroProd hL hlim ht p1 heq
  exact ⟨rfl, rfl, funext fun z ↦ by simpa [evenPoly] using heq z⟩

/-- A shift `t` of `s` by the right index is close to `n + 1/2`. -/
private theorem memℓp_node_sub {s t : ℕ → ℝ} {K : ℝ} {N0 n0 n1 j0 : ℕ}
    (sasym : ∀ j : ℕ, |s (n0 + j) - ((N0 + j : ℕ) + 1 / 2)| ≤ K / (N0 + j : ℕ))
    (ht : ∀ j, t (n1 + j) = s (n0 + (j0 + j))) (hn : n1 + 1 = N0 + j0) :
    Memℓp (fun n ↦ node n - t n) 2 := by
  refine memℓp_of_le (K := |K|) (n1 := n1) (N0 := N0 + j0) fun j ↦ ?_
  have e : node (n1 + j) = ((N0 + (j0 + j) : ℕ) : ℝ) + 1 / 2 := by
    have : n1 + j + 1 = N0 + (j0 + j) := by lia
    rw [node, ← this]
    push_cast
    ring
  rw [e, ht, abs_sub_comm, show N0 + j0 + j = N0 + (j0 + j) by lia]
  exact (sasym _).trans (div_le_div_of_nonneg_right (le_abs_self K) (Nat.cast_nonneg _))

/-- A sequence of positive zeros can be preceded by `k` further positive numbers, keeping it
strictly increasing. -/
private lemma exists_prepend {s : ℕ → ℝ} (smono : StrictMono s) (s0 : 0 < s 0) (k : ℕ) :
    ∃ (e : Fin k → ℝ) (t : ℕ → ℝ), (∀ i, 0 < e i) ∧ Function.Injective e ∧ (∀ i, e i < s 0) ∧
      StrictMono t ∧ 0 < t 0 ∧ (∀ i : Fin k, t i = e i) ∧ (∀ m, t (k + m) = s m) ∧
      ∀ n (h : n < k), t n = e ⟨n, h⟩ := by
  set e : ℕ → ℝ := fun i ↦ s 0 * (i + 1) / (k + 1)
  have hk0 : (0 : ℝ) < k + 1 := by positivity
  have epos : ∀ i, 0 < e i := fun i ↦ by positivity
  have emono : StrictMono e := fun i j h ↦ by
    simp only [e]
    gcongr
  have elt : ∀ i < k, e i < s 0 := fun i hi ↦ by
    simp only [e]
    rw [div_lt_iff₀ hk0]
    have : (i : ℝ) + 1 < k + 1 := by exact_mod_cast Nat.succ_lt_succ hi
    exact mul_lt_mul_of_pos_left this s0
  set t : ℕ → ℝ := fun n ↦ if n < k then e n else s (n - k) with ht
  have tlo : ∀ n < k, t n = e n := fun n h ↦ by simp [ht, h]
  have thi : ∀ m, t (k + m) = s m := fun m ↦ by
    simp [ht]
  have tmono : StrictMono t := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rcases lt_trichotomy (n + 1) k with h | h | h
    · rw [tlo n (by lia), tlo (n + 1) h]
      exact emono (Nat.lt_succ_self n)
    · have e1 : t (n + 1) = s 0 := by
        rw [h]
        simpa using thi 0
      rw [tlo n (by lia), e1]
      exact elt n (by lia)
    · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := Nat.exists_eq_add_of_le (by lia)
      rw [add_assoc, thi, thi]
      exact smono (Nat.lt_succ_self m)
  have t0 : 0 < t 0 := by
    simp only [ht]
    split
    exacts [epos 0, by simpa using s0]
  exact ⟨fun i ↦ e i, t, fun i ↦ epos i, fun i j h ↦ Fin.ext (emono.injective h),
    fun i ↦ elt i i.isLt, tmono, t0, fun i ↦ tlo i i.isLt, thi, fun n h ↦ tlo n h⟩

/-- The case `m ≥ 1` of the index shift. -/
private theorem eq_zeroProd_of_le {ψ : ℂ → ℂ} {s : ℕ → ℝ} {K L Kψ : ℝ} {N0 n0 : ℕ}
    (dψ : Differentiable ℂ ψ)
    (sψ : SimpleZeros ψ) (ψ0 : ψ 0 = 1) (hL : L ≠ 0)
    (hKψ : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖ψ z‖ ≤ Kψ * Real.exp (Real.pi * |z.im|) / ‖z‖ ^ 2)
    (hlim : Tendsto (fun j : ℕ ↦ ((4 * j : ℕ) : ℂ) ^ 2 * ψ ((4 * j : ℕ) : ℝ)) atTop (𝓝 L))
    (smono : StrictMono s) (spos : ∀ n, 0 < s n)
    (ψzero : ∀ w : ℂ, ψ w = 0 ↔ ∃ n, w = s n ∨ w = -s n)
    (sasym : ∀ j : ℕ, |s (n0 + j) - ((N0 + j : ℕ) + 1 / 2)| ≤ K / (N0 + j : ℕ))
    (hcase : n0 + 1 ≤ N0) : IsAdmissible s ∧ ψ = zeroProd s := by
  obtain ⟨k, hk⟩ : ∃ k, N0 = n0 + 1 + k := Nat.exists_eq_add_of_le hcase
  obtain ⟨e, t, c1pos, einj, elt, tmono, t0, -, thi, tlo⟩ := exists_prepend smono (spos 0) k
  have tadm : IsAdmissible t := by
    refine ⟨tmono, t0, memℓp_node_sub (j0 := 0) sasym (n1 := k + n0) (fun j ↦ ?_) (by lia)⟩
    rw [add_assoc, thi, zero_add]
  have d1 : ∀ w, ψ w = 0 → evenPoly e w ≠ 0 := by
    intro w h h'
    obtain ⟨i, hi⟩ := (evenPoly_eq_zero_iff c1pos w).1 h'
    obtain ⟨n, hn⟩ := (ψzero w).1 h
    have h1 : e i = s n := by
      have h2 : ‖w‖ = e i := by
        rcases hi with rfl | rfl <;> simp [abs_of_pos (c1pos _)]
      have h3 : ‖w‖ = s n := by
        rcases hn with rfl | rfl <;> simp [abs_of_pos (spos _)]
      rw [← h2, h3]
    have := smono.monotone (Nat.zero_le n)
    linarith [elt i]
  have zeq : ∀ w, ψ w * evenPoly e w = 0 ↔
      zeroProd t w * evenPoly (Fin.elim0 : Fin 0 → ℝ) w = 0 := by
    intro w
    have e0 : evenPoly (Fin.elim0 : Fin 0 → ℝ) w = 1 := by simp [evenPoly]
    rw [e0, mul_one, mul_eq_zero, ψzero, evenPoly_eq_zero_iff c1pos,
      zeroProd_eq_zero_iff tadm]
    constructor
    · rintro (⟨n, hn⟩ | ⟨i, hi⟩)
      · exact ⟨k + n, by rwa [thi]⟩
      · exact ⟨i, by rwa [tlo i i.isLt]⟩
    · rintro ⟨n, hn⟩
      rcases lt_or_ge n k with h | h
      · rw [tlo n h] at hn
        exact Or.inr ⟨⟨n, h⟩, hn⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [thi] at hn
        exact Or.inl ⟨m, hn⟩
  obtain ⟨h1, -, h3⟩ := eq_zeroProd dψ sψ ψ0 hL hKψ hlim tadm (c1 := e)
    (c2 := Fin.elim0) c1pos (fun i ↦ i.elim0) einj (fun i ↦ i.elim0) d1
    (fun w _ ↦ by simp [evenPoly]) zeq (Or.inr rfl)
  have : t = s := funext fun n ↦ by simpa [h1] using thi n
  rw [this] at tadm h3
  exact ⟨tadm, h3⟩

/-- The case `m ≤ 0` of the index shift is impossible. -/
private theorem false_of_lt {ψ : ℂ → ℂ} {s : ℕ → ℝ} {K L Kψ : ℝ} {N0 n0 : ℕ}
    (dψ : Differentiable ℂ ψ)
    (sψ : SimpleZeros ψ) (ψ0 : ψ 0 = 1) (hL : L ≠ 0)
    (hKψ : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖ψ z‖ ≤ Kψ * Real.exp (Real.pi * |z.im|) / ‖z‖ ^ 2)
    (hlim : Tendsto (fun j : ℕ ↦ ((4 * j : ℕ) : ℂ) ^ 2 * ψ ((4 * j : ℕ) : ℝ)) atTop (𝓝 L))
    (smono : StrictMono s) (spos : ∀ n, 0 < s n)
    (ψzero : ∀ w : ℂ, ψ w = 0 ↔ ∃ n, w = s n ∨ w = -s n)
    (sasym : ∀ j : ℕ, |s (n0 + j) - ((N0 + j : ℕ) + 1 / 2)| ≤ K / (N0 + j : ℕ))
    (hcase : N0 < n0 + 1) : False := by
  obtain ⟨k, hk⟩ : ∃ k, n0 + 1 = N0 + k := Nat.exists_eq_add_of_le hcase.le
  have hk0 : k ≠ 0 := by lia
  set t : ℕ → ℝ := fun n ↦ s (k + n) with ht
  have tadm : IsAdmissible t := by
    refine ⟨fun i j h ↦ smono (by lia), spos _,
      memℓp_node_sub (j0 := 1) sasym (n1 := N0) (fun j ↦ ?_) (by lia)⟩
    simp only [ht]
    congr 1
    lia
  have c2pos : ∀ i : Fin k, 0 < s i := fun i ↦ spos _
  have d2 : ∀ w, zeroProd t w = 0 → evenPoly (fun i : Fin k ↦ s i) w ≠ 0 := by
    intro w h h'
    obtain ⟨i, hi⟩ := (evenPoly_eq_zero_iff c2pos w).1 h'
    obtain ⟨n, hn⟩ := (zeroProd_eq_zero_iff tadm w).1 h
    have h1 : s i = s (k + n) := by
      have h2 : ‖w‖ = s i := by
        rcases hi with rfl | rfl <;> simp [abs_of_pos (spos _)]
      have h3 : ‖w‖ = s (k + n) := by
        rcases hn with rfl | rfl <;> simp [t, abs_of_pos (spos _)]
      rw [← h2, h3]
    have := smono.injective h1
    lia
  have zeq : ∀ w, ψ w * evenPoly (Fin.elim0 : Fin 0 → ℝ) w = 0 ↔
      zeroProd t w * evenPoly (fun i : Fin k ↦ s i) w = 0 := by
    intro w
    have e0 : evenPoly (Fin.elim0 : Fin 0 → ℝ) w = 1 := by simp [evenPoly]
    rw [e0, mul_one, ψzero, mul_eq_zero, evenPoly_eq_zero_iff c2pos,
      zeroProd_eq_zero_iff tadm]
    constructor
    · rintro ⟨n, hn⟩
      rcases lt_or_ge n k with h | h
      · exact Or.inr ⟨⟨n, h⟩, hn⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
        exact Or.inl ⟨m, hn⟩
    · rintro (⟨n, hn⟩ | ⟨i, hi⟩)
      · exact ⟨k + n, hn⟩
      · exact ⟨i, hi⟩
  obtain ⟨-, h2, -⟩ := eq_zeroProd dψ sψ ψ0 hL hKψ hlim tadm (c1 := Fin.elim0)
    (c2 := fun i : Fin k ↦ s i) (fun i ↦ i.elim0) c2pos (fun i ↦ i.elim0)
    (fun i j h ↦ Fin.ext (smono.injective h)) (fun w _ ↦ by simp [evenPoly]) d2 zeq (Or.inl rfl)
  exact hk0 h2

/-- A function with simple zeros has finitely many zeros in a segment of the real line. -/
private theorem finite_zeros {ψ : ℂ → ℂ} (dψ : Differentiable ℂ ψ) (sψ : SimpleZeros ψ)
    (b : ℝ) : ({x : ℝ | 0 < x ∧ ψ x = 0} ∩ Iic b).Finite := by
  by_contra hinf
  obtain ⟨x0, -, hx0⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_Icc (a := (0 : ℝ)) (b := b)) fun x hx ↦ ⟨hx.1.1.le, hx.2⟩
  rw [accPt_iff_frequently_nhdsNE] at hx0
  have h0 : ψ x0 = 0 := by
    have : IsClosed {x : ℝ | ψ x = 0} :=
      isClosed_eq (dψ.continuous.comp continuous_ofReal) continuous_const
    exact this.mem_of_frequently_of_tendsto (hx0.mono fun x hx ↦ hx.1.2)
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] x0) (𝓝[≠] (x0 : ℂ)) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx ↦
      mt ofReal_inj.1 hx
  obtain ⟨x, hx1, hx2⟩ := (hx0.and_eventually
    (ht.eventually ((dψ x0).hasDerivAt.eventually_ne (sψ _ h0) (c := 0)))).exists
  exact hx2 hx1.1.2

/-- The cosine and the sine near `N + 1/2`, with the phases `π/4` for even `N` and `-π/4` for
odd `N`. -/
private lemma abs_cos_sin_alternating (N : ℕ) (δ : ℝ) :
    |Real.cos (Real.pi * (N + 1 / 2 + δ) / 2 +
        if Even N then Real.pi / 4 else -(Real.pi / 4))| = |Real.sin (Real.pi * δ / 2)| ∧
      |Real.sin (Real.pi * (N + 1 / 2 + δ) / 2 +
        if Even N then Real.pi / 4 else -(Real.pi / 4))| = |Real.cos (Real.pi * δ / 2)| ∧
      |Real.cos (Real.pi * (N + 1 / 2 + δ) / 2 +
        if Even (N + 1) then Real.pi / 4 else -(Real.pi / 4))| = |Real.cos (Real.pi * δ / 2)| := by
  have hsign : ∀ (x : ℝ) (k : ℕ), |Real.cos (x + k * Real.pi)| = |Real.cos x| ∧
      |Real.sin (x + k * Real.pi)| = |Real.sin x| := fun x k ↦ by
    rw [Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi, abs_mul, abs_mul, abs_neg_one_pow,
      one_mul, one_mul]
    exact ⟨rfl, rfl⟩
  set s := Real.pi * δ / 2 with hs
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · have e1 : Real.pi * (((2 * k : ℕ) : ℝ) + 1 / 2 + δ) / 2 + Real.pi / 4 =
        s + Real.pi / 2 + k * Real.pi := by rw [hs]; push_cast; ring
    have e2 : Real.pi * (((2 * k : ℕ) : ℝ) + 1 / 2 + δ) / 2 + -(Real.pi / 4) =
        s + k * Real.pi := by rw [hs]; push_cast; ring
    simp only [even_two_mul, Nat.not_even_two_mul_add_one, ite_true, ite_false]
    rw [e1, e2, (hsign _ _).1, (hsign _ _).2, (hsign _ _).1, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, abs_neg]
    exact ⟨rfl, rfl, rfl⟩
  · have e1 : Real.pi * (((2 * k + 1 : ℕ) : ℝ) + 1 / 2 + δ) / 2 + -(Real.pi / 4) =
        s + Real.pi / 2 + k * Real.pi := by rw [hs]; push_cast; ring
    have e2 : Real.pi * (((2 * k + 1 : ℕ) : ℝ) + 1 / 2 + δ) / 2 + Real.pi / 4 =
        s + ((k + 1 : ℕ) : ℝ) * Real.pi := by rw [hs]; push_cast; ring
    have e3 : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    simp only [Nat.not_even_two_mul_add_one, e3, ite_true, ite_false]
    rw [e1, e2, (hsign _ _).1, (hsign _ _).2, (hsign _ _).1, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, abs_neg]
    exact ⟨rfl, rfl, rfl⟩

/-- Let `z N` be the only point of `Z` in `[N, N + 1)` for `N ≥ N0`, and `s` the increasing
enumeration of `Z`. Then `s` is `z` up to a shift of the index. -/
private lemma exists_shift {Z : Set ℝ} {s z : ℕ → ℝ} {N0 : ℕ} (smono : StrictMono s)
    (stop : Tendsto s atTop atTop) (srange : range s = Z) (spos : ∀ n, 0 < s n)
    (zI : ∀ N, N0 ≤ N → z N ∈ Ico (N : ℝ) (N + 1))
    (key : ∀ N, N0 ≤ N → ∀ x ∈ Ico (N : ℝ) (N + 1), (x ∈ Z ↔ x = z N)) :
    ∃ n0, ∀ j, s (n0 + j) = z (N0 + j) := by
  have sZ : ∀ n, s n ∈ Z := fun n ↦ srange ▸ mem_range_self n
  have zZ : ∀ N, N0 ≤ N → z N ∈ Z := fun N hN ↦ (key N hN _ (zI N hN)).2 rfl
  have zmono : StrictMono fun j ↦ z (N0 + j) := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    have h1 := (zI (N0 + j) (by lia)).2
    have h2 := (zI (N0 + (j + 1)) (by lia)).1
    refine h1.trans_le (le_of_eq_of_le ?_ h2)
    push_cast
    ring
  have hex : ∃ n, (N0 : ℝ) ≤ s n := (stop.eventually_ge_atTop _).exists
  set n0 := Nat.find hex
  have hn0' : ∀ n, (N0 : ℝ) ≤ s n ↔ n0 ≤ n := fun n ↦
    ⟨fun h ↦ Nat.find_min' hex h, fun h ↦ (Nat.find_spec hex).trans (smono.monotone h)⟩
  refine ⟨n0, congrFun <| (StrictMono.range_inj_of_wellFoundedLT
    (fun i j h ↦ smono (by lia)) zmono).1 (Set.ext fun x ↦ ?_)⟩
  constructor
  · rintro ⟨j, rfl⟩
    have h1 : (N0 : ℝ) ≤ s (n0 + j) := (hn0' _).2 (by lia)
    have h2 : N0 ≤ ⌊s (n0 + j)⌋₊ := Nat.le_floor h1
    have h3 := (key _ h2 (s (n0 + j))
      ⟨Nat.floor_le (spos _).le, Nat.lt_floor_add_one _⟩).1 (sZ _)
    refine ⟨⌊s (n0 + j)⌋₊ - N0, ?_⟩
    dsimp only
    rw [Nat.add_sub_cancel' h2, ← h3]
  · rintro ⟨j, rfl⟩
    have h1 := zZ (N0 + j) (by lia)
    rw [← srange] at h1
    obtain ⟨n, hn⟩ := h1
    have h2 : (N0 : ℝ) ≤ s n := by
      rw [hn]
      exact le_trans (Nat.cast_le.2 (by lia)) (zI (N0 + j) (by lia)).1
    refine ⟨n - n0, ?_⟩
    dsimp only
    rw [Nat.add_sub_cancel' ((hn0' _).1 h2), hn]

/-- The positive zeros of `ψ`, enumerated in increasing order, are close to the numbers
`N + 1/2`, up to a shift of the index. -/
private theorem exists_enum {ψ : ℂ → ℂ} {q : ℝ → ℝ} {r C : ℝ} (dψ : Differentiable ℂ ψ)
    (sψ : SimpleZeros ψ) (hr : r ≠ 0) (c1 : CosLike q r (-(Real.pi / 4)) C)
    (c2 : CosLike (fun x ↦ q (-x)) r (Real.pi / 4) C)
    (qZ : ∀ x : ℝ, 0 < x → (ψ x = 0 ↔ q x = 0 ∨ q (-x) = 0)) :
    ∃ (s : ℕ → ℝ) (N0 n0 : ℕ) (K : ℝ), StrictMono s ∧ range s = {x : ℝ | 0 < x ∧ ψ x = 0} ∧
      ∀ j : ℕ, |s (n0 + j) - ((N0 + j : ℕ) + 1 / 2)| ≤ K / (N0 + j : ℕ) := by
  obtain ⟨K, N0, z, hN0, hzN⟩ := exists_zeros_of_cosLike (r := r) (C := C) hr
    (h := fun N ↦ if Even N then fun x ↦ q (-x) else q)
    (φ := fun N ↦ if Even N then Real.pi / 4 else -(Real.pi / 4))
    (fun N ↦ by
      split_ifs
      exacts [c2, c1])
    abs_cos_sin_alternating
  -- the positive zeros
  set Z : Set ℝ := {x : ℝ | 0 < x ∧ ψ x = 0} with hZ
  have key : ∀ N, N0 ≤ N → ∀ x ∈ Ico (N : ℝ) (N + 1), (x ∈ Z ↔ x = z N) := by
    intro N hN x hx
    have hx0 : 0 < x := lt_of_lt_of_le (Nat.cast_pos.2 (hN0.trans hN)) hx.1
    rw [← (hzN N hN).2.2 x hx]
    simp only [hZ, mem_ofPred_eq, hx0, true_and, qZ x hx0]
    by_cases hN2 : Even N
    · have : ¬Even (N + 1) := by simpa [Nat.even_add_one] using hN2
      simp only [hN2, this, ite_true, ite_false, or_comm]
    · have : Even (N + 1) := by simpa [Nat.even_add_one] using hN2
      simp only [hN2, this, ite_true, ite_false]
  have Zinf : Z.Infinite := by
    refine infinite_of_forall_exists_gt fun x ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt x
    have hN' : N0 ≤ max N N0 := le_max_right _ _
    refine ⟨z (max N N0), (key _ hN' _ (hzN _ hN').1).2 rfl, hN.trans_le ?_⟩
    exact (Nat.cast_le.2 (le_max_left _ _)).trans (hzN _ hN').1.1
  obtain ⟨s, smono, stop, srange⟩ := exists_strictMono_range Zinf (fun x hx ↦ hx.1)
    (finite_zeros dψ sψ)
  have spos : ∀ n, 0 < s n := fun n ↦ (srange ▸ mem_range_self n : s n ∈ Z).1
  obtain ⟨n0, shift⟩ := exists_shift smono stop srange spos (fun N hN ↦ (hzN N hN).1) key
  refine ⟨s, N0, n0, K, smono, srange, fun j ↦ ?_⟩
  rw [shift j]
  exact (hzN (N0 + j) (by lia)).2.1

/-- The derivatives at the consecutive positive zeros have alternating signs. -/
private theorem deriv_zero_eq {ψ : ℂ → ℂ} {s c : ℕ → ℝ} (dψ : Differentiable ℂ ψ)
    (ψ0 : ψ 0 = 1) (real : ∀ x : ℝ, (ψ x).im = 0) (smono : StrictMono s)
    (srange : range s = {x : ℝ | 0 < x ∧ ψ x = 0}) (cpos : ∀ n, 0 < c n)
    (dval : ∀ n, deriv ψ (s n) = (c n : ℂ) ∨ deriv ψ (s n) = ((-c n : ℝ) : ℂ)) (n : ℕ) :
    deriv ψ (s n) = (-1) ^ (n + 1) * c n := by
  set P : ℝ → ℝ := fun x ↦ (ψ x).re with hP
  have ψP : ∀ x : ℝ, ψ x = P x := fun x ↦ Complex.ext rfl (by simp [real x])
  have P0 : P 0 = 1 := by simp [hP, ψ0]
  have cP : Continuous P := continuous_re.comp (dψ.continuous.comp continuous_ofReal)
  have dP : ∀ x : ℝ, HasDerivAt P (deriv ψ x).re x := fun x ↦ (dψ x).hasDerivAt.real_of_complex
  have sZ : ∀ n, 0 < s n ∧ ψ (s n) = 0 := fun n ↦ by
    have : s n ∈ range s := mem_range_self n
    rwa [srange] at this
  have spos : ∀ n, 0 < s n := fun n ↦ (sZ n).1
  have sP : ∀ n, P (s n) = 0 := fun n ↦ by simp [hP, (sZ n).2]
  have dne : ∀ n, (deriv ψ (s n)).re ≠ 0 := by
    intro n
    rcases dval n with e | e <;> rw [e, ofReal_re]
    exacts [(cpos n).ne', neg_ne_zero.2 (cpos n).ne']
  have nozero : ∀ x : ℝ, 0 < x → P x = 0 → ∃ n, s n = x := fun x h1 h2 ↦ by
    have : x ∈ range s := srange.symm ▸ ⟨h1, by rw [ψP, h2, ofReal_zero]⟩
    exact this
  have sign : ∀ n, 0 < (-1) ^ (n + 1) * (deriv ψ (s n)).re := by
    intro n
    induction n with
    | zero =>
      rw [zero_add, pow_one, neg_one_mul, neg_pos]
      refine lt_of_le_of_ne (not_lt.1 fun hd ↦ ?_) (dne 0)
      have hs := (hasDerivAt_iff_tendsto_slope.1 (dP (s 0))).mono_left (nhdsLT_le_nhdsNE _)
      obtain ⟨x, hx, hxI⟩ := ((hs.eventually_const_lt hd).and
        (Ioo_mem_nhdsLT (spos 0))).exists
      rw [slope_def_field, (sP 0), sub_zero, div_pos_iff] at hx
      rcases hx with ⟨-, h⟩ | ⟨hx, -⟩
      · exact absurd hxI.2 (by linarith)
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo' hxI.1.le cP.continuousOn
        (show (0 : ℝ) ∈ Ioo (P x) (P 0) from ⟨hx, by rw [P0]; exact one_pos⟩)
      obtain ⟨n, hn⟩ := nozero y hy.1 hy0
      have := smono.monotone (Nat.zero_le n)
      linarith [hy.2, hxI.2]
    | succ n ih =>
      by_contra hcon
      have h1 : (-1) ^ (n + 1 + 1) * (deriv ψ (s (n + 1))).re < 0 :=
        lt_of_le_of_ne (not_lt.1 hcon)
          (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (dne _))
      have h2 : 0 < (deriv ψ (s n)).re * (deriv ψ (s (n + 1))).re := by
        have h3 := mul_neg_of_pos_of_neg ih h1
        have e : (-1 : ℝ) ^ (n + 1) * (deriv ψ (s n)).re *
            ((-1) ^ (n + 1 + 1) * (deriv ψ (s (n + 1))).re) =
            -((deriv ψ (s n)).re * (deriv ψ (s (n + 1))).re) := by
          have : ((-1 : ℝ) ^ (n + 1)) ^ 2 = 1 := by
            rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
          rw [pow_succ (-1 : ℝ) (n + 1)]
          linear_combination (-((deriv ψ (s n)).re * (deriv ψ (s (n + 1))).re)) * this
        rw [e, neg_lt_zero] at h3
        exact h3
      obtain ⟨x, hx, hx0⟩ := exists_zero_between cP (smono (Nat.lt_succ_self n)) (dP _) (dP _)
        (sP n) (sP _) h2
      obtain ⟨m, hm⟩ := nozero x ((spos n).trans hx.1) hx0
      rw [← hm] at hx
      have h4 := smono.lt_iff_lt.1 hx.1
      have h5 := smono.lt_iff_lt.1 hx.2
      lia
  have h1 := sign n
  rcases neg_one_pow_eq_or ℝ (n + 1) with e1 | e1 <;>
    rcases dval n with e2 | e2 <;> rw [e1, e2, ofReal_re] at h1
  all_goals
    have e3 : (-1 : ℂ) ^ (n + 1) = (((-1 : ℝ) ^ (n + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [e2, e3, e1]
  · push_cast; ring
  · linarith [cpos n]
  · linarith [cpos n]
  · push_cast; ring

/-- The limit of `x² f(x) f(-x)` along the multiples of `4`. -/
private theorem tendsto_sq_mul {F : ℝ → ℝ} {r C : ℝ}
    (c1 : CosLike (fun x ↦ x * Real.exp (a / (2 * x)) * F x) r (-(Real.pi / 4)) C)
    (c2 : CosLike (fun x ↦ -x * Real.exp (a / (2 * -x)) * F (-x)) r (Real.pi / 4) C) :
    Tendsto (fun j : ℕ ↦ ((4 * j : ℕ) : ℝ) ^ 2 * (F (4 * j : ℕ) * F (-(4 * j : ℕ)))) atTop
      (𝓝 (-(2 * r ^ 2))) := by
  set q : ℝ → ℝ := fun x ↦ x * Real.exp (a / (2 * x)) * F x with hq
  have h4 : Tendsto (fun j : ℕ ↦ ((4 * j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun j ↦ by simp; lia) tendsto_id)
  have lim : ∀ (g : ℝ → ℝ) (φ : ℝ), CosLike g r φ C →
      (∀ j : ℕ, Real.cos (Real.pi * ((4 * j : ℕ) : ℝ) / 2 + φ) = √2 / 2) →
      Tendsto (fun j : ℕ ↦ g ((4 * j : ℕ) : ℝ)) atTop (𝓝 (2 * r * (√2 / 2))) := by
    intro g φ hg hcos
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := C)).div_atTop h4)
    filter_upwards [h4.eventually_ge_atTop 1] with j hj
    rw [Real.norm_eq_abs, ← hcos j]
    exact (hg _ hj).1
  have hcos : ∀ (j : ℕ) (φ : ℝ), Real.cos φ = √2 / 2 →
      Real.cos (Real.pi * ((4 * j : ℕ) : ℝ) / 2 + φ) = √2 / 2 := fun j φ hφ ↦ by
    rw [show Real.pi * ((4 * j : ℕ) : ℝ) / 2 + φ = φ + j * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, hφ]
  have l1 := lim q _ c1 fun j ↦ hcos j _ (by rw [Real.cos_neg, Real.cos_pi_div_four])
  have l2 := lim _ _ c2 fun j ↦ hcos j _ Real.cos_pi_div_four
  have l := (l1.mul l2).neg
  have e : -(2 * r * (√2 / 2) * (2 * r * (√2 / 2))) = -(2 * r ^ 2) := by
    have : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination (-r ^ 2) * this
  rw [e] at l
  refine l.congr' ?_
  filter_upwards [h4.eventually_ge_atTop 1] with j hj
  set x : ℝ := ((4 * j : ℕ) : ℝ)
  have hE : Real.exp (a / (2 * x)) * Real.exp (a / (2 * -x)) = 1 := by
    rw [← Real.exp_add, mul_neg, div_neg, add_neg_cancel, Real.exp_zero]
  simp only [hq]
  linear_combination (x ^ 2 * F x * F (-x)) * hE

/-- At a zero of `ψ(z) = f(z) f(-z)` one has `z² ψ'(z) = ∓ a`, according to the factor that
vanishes. -/
private lemma sq_mul_deriv_of_zero (hf : IsEigenfunction a (Real.pi / 2) ev f) (h0 : f 0 = 1)
    {z : ℂ} (h : f z * f (-z) = 0) :
    z ^ 2 * deriv (fun z ↦ f z * f (-z)) z = -a ∧ f z = 0 ∨
      z ^ 2 * deriv (fun z ↦ f z * f (-z)) z = a ∧ f (-z) = 0 := by
  have d : DifferentiableAt ℂ (fun w ↦ f (-w)) z := (hf.1.comp differentiable_neg) z
  have hderiv : deriv (fun z ↦ f z * f (-z)) z = deriv f z * f (-z) - f z * deriv f (-z) := by
    rw [deriv_fun_mul (hf.1 z) d, deriv_comp_neg]
    ring
  rcases mul_eq_zero.1 h with h1 | h1
  · have q := hf.quadratic z
    rw [h1, h0] at q
    refine Or.inl ⟨?_, h1⟩
    rw [hderiv, h1]
    linear_combination q
  · have q := hf.quadratic (-z)
    rw [h1, h0, neg_neg] at q
    refine Or.inr ⟨?_, h1⟩
    rw [hderiv, h1]
    linear_combination -q

/-- An even function with real zeros, not vanishing at `0`, whose positive zeros are the `s_n`,
has the zeros `±s_n`. -/
private lemma eq_zero_iff_of_even {ψ : ℂ → ℂ} {s : ℕ → ℝ} (even : ∀ z, ψ (-z) = ψ z)
    (ψ0 : ψ 0 ≠ 0) (real : ∀ z, ψ z = 0 → z.im = 0)
    (srange : range s = {x : ℝ | 0 < x ∧ ψ x = 0}) (w : ℂ) :
    ψ w = 0 ↔ ∃ n, w = s n ∨ w = -s n := by
  have sψ0 : ∀ n, ψ (s n) = 0 := fun n ↦ by
    have : s n ∈ range s := mem_range_self n
    rw [srange] at this
    exact this.2
  have nozero : ∀ x : ℝ, 0 < x → ψ x = 0 → ∃ n, s n = x := fun x h1 h2 ↦ by
    have : x ∈ range s := srange.symm ▸ ⟨h1, h2⟩
    exact this
  constructor
  · intro h
    have hw : w = (w.re : ℂ) := Complex.ext rfl (by simpa using real w h)
    have hP0 : ψ (w.re : ℝ) = 0 := hw ▸ h
    rcases lt_trichotomy w.re 0 with h1 | h1 | h1
    · obtain ⟨n, hn⟩ := nozero (-w.re) (neg_pos.2 h1) (by rw [ofReal_neg, even, hP0])
      exact ⟨n, Or.inr (by rw [hn, ofReal_neg, neg_neg, ← hw])⟩
    · rw [h1, ofReal_zero] at hP0
      exact absurd hP0 ψ0
    · obtain ⟨n, hn⟩ := nozero _ h1 hP0
      exact ⟨n, Or.inl (by rw [hn, ← hw])⟩
  · rintro ⟨n, rfl | rfl⟩
    · exact sψ0 n
    · rw [even, sψ0 n]

/-- The zeros of `ψ(z) = f(z) f(-z)` under the condition on `κ_±`: `ψ` is real on the real line,
`x² ψ(x)` tends to `-2r²` along the multiples of `4`, and the positive zeros are close to the
numbers `N + 1/2`, up to a shift of the index. -/
private lemma asymptotics_of_kappa_cond (ha : 0 < a) (hf : IsEigenfunction a (Real.pi / 2) ev f)
    (h0 : f 0 = 1)
    (hκ : ∀ z : ℂ, z ≠ 0 → z * exp (a / (2 * z)) * f z =
      κp * exp (-(I * (Real.pi / 2) * z)) * f (I * a / (2 * (Real.pi / 2) * z)) +
        κm * exp (I * (Real.pi / 2) * z) * f (-(I * a / (2 * (Real.pi / 2) * z))))
    {r : ℝ} (hr : r ≠ 0) (hp : κp = r * exp (I * Real.pi / 4))
    (hm : κm = r * exp (-(I * Real.pi / 4)))
    (sψ : SimpleZeros fun z ↦ f z * f (-z)) :
    (∀ x : ℝ, (f x * f (-x)).im = 0) ∧
      Tendsto (fun j : ℕ ↦ ((4 * j : ℕ) : ℂ) ^ 2 *
        (f ((4 * j : ℕ) : ℝ) * f (-((4 * j : ℕ) : ℝ)))) atTop (𝓝 ((-(2 * r ^ 2) : ℝ) : ℂ)) ∧
      ∃ (s : ℕ → ℝ) (N0 n0 : ℕ) (K : ℝ), StrictMono s ∧
        range s = {x : ℝ | 0 < x ∧ f x * f (-x) = 0} ∧
        ∀ j : ℕ, |s (n0 + j) - ((N0 + j : ℕ) + 1 / 2)| ≤ K / (N0 + j : ℕ) := by
  have hreal := conj_apply_of_kappa_cond ha hf h0 hκ hp hm
  set F : ℝ → ℝ := fun x ↦ (f x).re
  have hfF : ∀ x : ℝ, f x = F x := fun x ↦ by
    have := hreal x
    rw [conj_ofReal] at this
    exact (conj_eq_iff_re.1 this.symm).symm
  set ψ : ℂ → ℂ := fun z ↦ f z * f (-z) with hψ
  have dψ : Differentiable ℂ ψ := hf.1.mul (hf.1.comp differentiable_neg)
  set P : ℝ → ℝ := fun x ↦ F x * F (-x) with hP
  have ψP : ∀ x : ℝ, ψ x = P x := fun x ↦ by
    simp only [hψ, hP]
    rw [ofReal_mul, ← hfF, ← hfF, ofReal_neg]
  set q : ℝ → ℝ := fun x ↦ ((x : ℂ) * exp (a / (2 * x)) * f x).re with hq
  have qF : ∀ x : ℝ, q x = x * Real.exp (a / (2 * x)) * F x := fun x ↦ by
    have e : (x : ℂ) * exp (a / (2 * x)) * f x =
        ((x * Real.exp (a / (2 * x)) * F x : ℝ) : ℂ) := by
      rw [hfF x]
      push_cast
      ring
    simp only [hq, e, ofReal_re]
  obtain ⟨C, hC⟩ := exists_cosLike_of_kappa_cond ha hf.1 h0 hκ hp hm
  obtain ⟨c1, c2⟩ := hC q fun _ ↦ rfl
  have qZ : ∀ x : ℝ, 0 < x → (ψ x = 0 ↔ q x = 0 ∨ q (-x) = 0) := by
    intro x hx
    have h1 : ∀ y : ℝ, y ≠ 0 → (q y = 0 ↔ F y = 0) := fun y hy ↦ by
      rw [qF, mul_eq_zero, or_iff_right (mul_ne_zero hy (Real.exp_ne_zero _))]
    rw [h1 x hx.ne', h1 (-x) (neg_ne_zero.2 hx.ne'), ψP, ofReal_eq_zero, hP, mul_eq_zero]
  refine ⟨fun x ↦ ?_, ?_, exists_enum dψ sψ hr c1 c2 qZ⟩
  · change (ψ x).im = 0
    rw [ψP, ofReal_im]
  have eq1 : (fun x ↦ x * Real.exp (a / (2 * x)) * F x) = q := funext fun x ↦ (qF x).symm
  have eq2 : (fun x ↦ -x * Real.exp (a / (2 * -x)) * F (-x)) = fun x ↦ q (-x) :=
    funext fun x ↦ (qF (-x)).symm
  refine ((continuous_ofReal.tendsto _).comp
    (tendsto_sq_mul (a := a) (C := C) (eq1 ▸ c1) (eq2 ▸ c2))).congr fun j ↦ ?_
  change _ = _ * ψ ((4 * j : ℕ) : ℝ)
  simp only [Function.comp, ψP, hP]
  push_cast
  ring

/-- The condition on `κ_±` determines `a`, for `b = π/2` and `f(0) = 1`. -/
theorem two_mul_eq_of_kappa_cond (ha : 0 < a) (hf : IsEigenfunction a (Real.pi / 2) ev f)
    (h0 : f 0 = 1) (hz : ∀ z, f z = 0 → z.im = 0)
    (hκ : ∀ z : ℂ, z ≠ 0 → z * exp (a / (2 * z)) * f z =
      κp * exp (-(I * (Real.pi / 2) * z)) * f (I * a / (2 * (Real.pi / 2) * z)) +
        κm * exp (I * (Real.pi / 2) * z) * f (-(I * a / (2 * (Real.pi / 2) * z))))
    (h : κp * exp (I * Real.pi / 4) + κm * exp (-(I * Real.pi / 4)) = 0) :
    2 * a = 1 / C₁ := by
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  obtain ⟨r, hr2, hp, hm⟩ := exists_kappa_eq ha hf hκ h
  have hr : r ≠ 0 := by
    rintro rfl
    have : 0 < a / (2 * Real.pi) := by positivity
    rw [← hr2] at this
    simp at this
  -- the product `ψ(z) = f(z) f(-z)`
  set ψ : ℂ → ℂ := fun z ↦ f z * f (-z) with hψ
  have dψ : Differentiable ℂ ψ := hf.1.mul (hf.1.comp differentiable_neg)
  have ψ0 : ψ 0 = 1 := by simp [hψ, h0]
  have hzero : ∀ z, ψ z = 0 →
      z ^ 2 * deriv ψ z = -a ∧ f z = 0 ∨ z ^ 2 * deriv ψ z = a ∧ f (-z) = 0 :=
    fun z h ↦ sq_mul_deriv_of_zero hf h0 h
  have sψ : SimpleZeros ψ := by
    intro z h h1
    rcases hzero z h with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [h1, mul_zero] at e
    · exact neg_ne_zero.2 ha' e.symm
    · exact ha' e.symm
  have ψre : ∀ z, ψ z = 0 → z.im = 0 := by
    intro z h
    rcases mul_eq_zero.1 h with h1 | h1
    · exact hz z h1
    · simpa using hz _ h1
  obtain ⟨real, hlim, s, N0, n0, K, smono, srange, sasym⟩ :=
    asymptotics_of_kappa_cond ha hf h0 hκ hr hp hm sψ
  have sZ : ∀ n, 0 < s n ∧ ψ (s n) = 0 := fun n ↦ by
    have : s n ∈ range s := mem_range_self n
    rwa [srange] at this
  have spos : ∀ n, 0 < s n := fun n ↦ (sZ n).1
  have sψ0 : ∀ n, ψ (s n) = 0 := fun n ↦ (sZ n).2
  have dval : ∀ n, deriv ψ (s n) = ((a / s n ^ 2 : ℝ) : ℂ) ∨
      deriv ψ (s n) = ((-(a / s n ^ 2) : ℝ) : ℂ) := by
    intro n
    have hs : (s n : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.2 (spos n).ne')
    rcases hzero _ (sψ0 n) with ⟨e, -⟩ | ⟨e, -⟩
    · right
      push_cast
      rw [← neg_div, eq_div_iff hs, mul_comm, e]
    · left
      push_cast
      rw [eq_div_iff hs, mul_comm, e]
  have dψs := deriv_zero_eq dψ ψ0 real smono srange
    (fun n ↦ div_pos ha (pow_pos (spos n) 2)) dval
  obtain ⟨Kψ, hKψ⟩ := exists_norm_mul_le ha hf.1 hκ
  have ψzero := eq_zero_iff_of_even (ψ := ψ) (s := s)
    (fun z ↦ by simp only [hψ, neg_neg, mul_comm]) (by rw [ψ0]; exact one_ne_zero) ψre srange
  have hL : -(2 * r ^ 2) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr))
  obtain ⟨sadm, hψs⟩ : IsAdmissible s ∧ ψ = zeroProd s := by
    rcases le_or_gt (n0 + 1) N0 with hcase | hcase
    · exact eq_zeroProd_of_le dψ sψ ψ0 hL hKψ hlim smono spos ψzero sasym hcase
    · exact (false_of_lt dψ sψ ψ0 hL hKψ hlim smono spos ψzero sasym hcase).elim
  have hsine : SineFormula s (2 * a) := by
    refine sadm.sineFormula_of_deriv (mul_ne_zero two_ne_zero ha.ne') fun n ↦ ?_
    rw [← hψs, dψs]
    have : (s n : ℂ) ≠ 0 := ofReal_ne_zero.2 (spos n).ne'
    push_cast
    field_simp
  exact ((hsine.signFormula sadm).isExtremal sadm).1

end HBFunction
