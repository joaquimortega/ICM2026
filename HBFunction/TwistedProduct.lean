/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Defs
public import HormanderBernhardsson.Product

/-!
# The products `Φ` and `ψ_t` of an admissible sequence

Convergence of the conditional series and products, zeros, logarithmic derivative, and the size of
`ψ_t`: an upper bound on the real line (so `ψ_t ∈ PW¹`) and a lower bound on the circles `|z| = N`.

The first part has general lemmas: a sum or product in the order of `ℕ` converges if the series or
product of the pairs `(2j, 2j+1)` of terms converges and the terms tend to `0`, resp. `1`.

Module document: `blueprint/M02_TwistedProduct.md`.

## Implementation notes

* The zeros of `Φ` are found by applying `tprod_one_add_ne_zero_of_summable` to the product of the
  pairs, without splitting off a tail.
* In the lower bound on `|z| = N` the errors `e_n` are summed with `ab ≤ (a² + b²) / 2`, and they
  are at most `1/2` by separating the finitely many `n` where `|n + 1/2 - t_n|` is not small.
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

/-- Convergence of a product in the order of `ℕ` is convergence of the partial products. -/
@[to_additive /-- Convergence of a series in the order of `ℕ` is convergence of the partial
sums. -/]
theorem hasProd_conditional_nat_iff {α : Type*} [CommMonoid α] [TopologicalSpace α]
    {f : ℕ → α} {a : α} :
    HasProd f a (conditional ℕ) ↔
      Tendsto (fun N ↦ ∏ n ∈ Finset.range N, f n) atTop (𝓝 a) := by
  rw [HasProd, conditional_filter_eq_map_range, tendsto_map'_iff]
  rfl

/-- If the product of the pairs `f (2j) * f (2j+1)` is `a` and `f n → 1`, then the product of the
`f n` in the order of `ℕ` is `a`. -/
@[to_additive /-- If the sum of the pairs `f (2j) + f (2j+1)` is `a` and `f n → 0`, then the sum of
the `f n` in the order of `ℕ` is `a`. -/]
theorem hasProd_conditional_of_pairs {α : Type*} [CommMonoid α] [TopologicalSpace α]
    [ContinuousMul α] {f : ℕ → α} {a : α}
    (h : HasProd (fun j ↦ f (2 * j) * f (2 * j + 1)) a) (hf : Tendsto f atTop (𝓝 1)) :
    HasProd f a (conditional ℕ) := by
  have he : ∀ M, ∏ n ∈ Finset.range (2 * M), f n =
      ∏ j ∈ Finset.range M, (f (2 * j) * f (2 * j + 1)) := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih,
        Finset.prod_range_succ _ M, mul_assoc]
  have h1 : Tendsto (fun M ↦ ∏ n ∈ Finset.range (2 * M), f n) atTop (𝓝 a) := by
    simpa only [he] using h.tendsto_prod_nat
  have h2 : Tendsto (fun M ↦ ∏ n ∈ Finset.range (2 * M + 1), f n) atTop (𝓝 a) := by
    have h3 := h1.mul (hf.comp (tendsto_id.const_mul_atTop' (two_pos (α := ℕ))))
    rw [mul_one] at h3
    simpa only [Finset.prod_range_succ, Function.comp_def, id_eq] using h3
  rw [hasProd_conditional_nat_iff, tendsto_def]
  intro U hU
  obtain ⟨N₁, hN₁⟩ := mem_atTop_sets.1 (h1 hU)
  obtain ⟨N₂, hN₂⟩ := mem_atTop_sets.1 (h2 hU)
  refine mem_atTop_sets.2 ⟨2 * (N₁ + N₂) + 1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact hN₁ m (by lia)
  · exact hN₂ m (by lia)

variable {t : ℕ → ℝ}

private lemma summable_sq_sub (ht : IsAdmissible t) : Summable fun n ↦ (node n - t n) ^ 2 :=
  TauCeti.memℓp_two_iff_summable_sq.1 ht.2.2

private lemma tendsto_sub_zero (ht : IsAdmissible t) :
    Tendsto (fun n ↦ node n - t n) atTop (𝓝 0) := by
  have h := (summable_sq_sub ht).tendsto_atTop_zero.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h

theorem IsAdmissible.pos (ht : IsAdmissible t) (n : ℕ) : 0 < t n := by
  exact ht.2.1.trans_le (ht.1.monotone n.zero_le)

theorem IsAdmissible.tendsto_atTop (ht : IsAdmissible t) : Tendsto t atTop atTop := by
  refine tendsto_atTop_of_memℓp ?_
  have e : (fun n ↦ t n - node n) = -fun n ↦ node n - t n := by
    funext n
    simp
  rw [e]
  exact ht.2.2.neg

/-- An admissible sequence grows at least linearly. -/
theorem IsAdmissible.exists_mul_le (ht : IsAdmissible t) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (n + 1) ≤ t n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_sub_zero ht).eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num))
  have h0 := ht.2.1
  refine ⟨min 1 (t 0 / (N + 1)), lt_min one_pos (by positivity), fun n ↦ ?_⟩
  rcases le_or_gt N n with h | h
  · have h1 := hN n h
    unfold node at h1
    refine (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans (by linarith)
  · have h1 : (n : ℝ) + 1 ≤ N + 1 := by
      have : (n : ℝ) ≤ N := by exact_mod_cast h.le
      linarith
    calc min 1 (t 0 / (N + 1)) * (n + 1) ≤ t 0 / (N + 1) * (N + 1) := by
          gcongr
          exact min_le_right _ _
      _ = t 0 := div_mul_cancel₀ _ (by positivity)
      _ ≤ t n := ht.1.monotone n.zero_le

/-- The coefficient of `z` in the product of the pair of factors `(2j, 2j+1)`. -/
private noncomputable def pairA (t : ℕ → ℝ) (j : ℕ) : ℂ :=
  1 / (t (2 * j + 1) : ℂ) - 1 / (t (2 * j) : ℂ)

/-- The coefficient of `-z²` in the product of the pair of factors `(2j, 2j+1)`. -/
private noncomputable def pairB (t : ℕ → ℝ) (j : ℕ) : ℂ :=
  1 / ((t (2 * j) : ℂ) * (t (2 * j + 1) : ℂ))

private lemma summable_inv_succ_sq : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
  simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)

private lemma exists_norm_pair_le (ht : IsAdmissible t) :
    ∃ K : ℝ, ∀ j : ℕ, ‖pairA t j‖ ≤ K * (1 / ((j : ℝ) + 1) ^ 2) ∧
      ‖pairB t j‖ ≤ K * (1 / ((j : ℝ) + 1) ^ 2) := by
  obtain ⟨c, hc, hct⟩ := ht.exists_mul_le
  set D := ∑' n, (node n - t n) ^ 2
  have hd : ∀ n, |node n - t n| ≤ 1 + D := fun n ↦ by
    have h1 : (node n - t n) ^ 2 ≤ D := (summable_sq_sub ht).le_tsum n fun _ _ ↦ sq_nonneg _
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hD : 0 ≤ D := tsum_nonneg fun _ ↦ sq_nonneg _
  refine ⟨(3 + 2 * D + 1) / c ^ 2, fun j ↦ ?_⟩
  have h0 := ht.pos (2 * j)
  have h1 := ht.pos (2 * j + 1)
  have hl : ∀ n, j ≤ n → c * ((j : ℝ) + 1) ≤ t n := fun n hn ↦ by
    refine le_trans ?_ (hct n)
    gcongr
  have hprod : (c * ((j : ℝ) + 1)) ^ 2 ≤ t (2 * j) * t (2 * j + 1) := by
    rw [sq]
    exact mul_le_mul (hl _ (by lia)) (hl _ (by lia)) (by positivity) h0.le
  have key : ∀ x : ℝ, x ≤ 3 + 2 * D + 1 →
      x / (t (2 * j) * t (2 * j + 1)) ≤ (3 + 2 * D + 1) / c ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) := by
    intro x hx'
    rw [div_mul_div_comm, mul_one, ← mul_pow]
    exact div_le_div₀ (by positivity) hx' (by positivity) hprod
  constructor
  · have e : pairA t j = (((t (2 * j) - t (2 * j + 1)) / (t (2 * j) * t (2 * j + 1)) : ℝ) : ℂ) := by
      have := (Complex.ofReal_ne_zero.2 h0.ne')
      have := (Complex.ofReal_ne_zero.2 h1.ne')
      unfold pairA
      push_cast
      field_simp
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos h0 h1)]
    refine key _ ?_
    have h2 := abs_le.1 (hd (2 * j))
    have h3 := abs_le.1 (hd (2 * j + 1))
    have h4 : node (2 * j + 1) = node (2 * j) + 1 := by
      unfold node
      push_cast
      ring
    exact abs_le.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
  · have e : pairB t j = ((1 / (t (2 * j) * t (2 * j + 1)) : ℝ) : ℂ) := by
      unfold pairB
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact key 1 (by linarith)

private lemma summable_norm_pairA (ht : IsAdmissible t) : Summable fun j ↦ ‖pairA t j‖ := by
  obtain ⟨K, hK⟩ := exists_norm_pair_le ht
  exact (summable_inv_succ_sq.mul_left K).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ (hK j).1

private lemma summable_norm_pairB (ht : IsAdmissible t) : Summable fun j ↦ ‖pairB t j‖ := by
  obtain ⟨K, hK⟩ := exists_norm_pair_le ht
  exact (summable_inv_succ_sq.mul_left K).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ (hK j).2

private lemma tendsto_div_t (ht : IsAdmissible t) (z : ℂ) :
    Tendsto (fun n ↦ z / (t n : ℂ)) atTop (𝓝 0) := by
  have h := ((ht.tendsto_atTop).inv_tendsto_atTop).ofReal.const_mul z
  simpa [div_eq_mul_inv] using h

/-- The product `∏ (1 + z a_j - z² b_j)`. -/
private noncomputable def quadProd (a b : ℕ → ℂ) (z : ℂ) : ℂ := ∏' j, (1 + (z * a j - z ^ 2 * b j))

private lemma summable_norm_quad {a b : ℕ → ℂ} (ha : Summable fun j ↦ ‖a j‖)
    (hb : Summable fun j ↦ ‖b j‖) (z : ℂ) : Summable fun j ↦ ‖z * a j - z ^ 2 * b j‖ := by
  refine ((ha.mul_left ‖z‖).add (hb.mul_left (‖z‖ ^ 2))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun j ↦ (norm_sub_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul, norm_pow]

private lemma hasProdLocallyUniformlyOn_quad {a b : ℕ → ℂ} (ha : Summable fun j ↦ ‖a j‖)
    (hb : Summable fun j ↦ ‖b j‖) :
    HasProdLocallyUniformlyOn (fun j z ↦ 1 + (z * a j - z ^ 2 * b j)) (quadProd a b) univ := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine Summable.hasProdUniformlyOn_nat_one_add (f := fun j z ↦ z * a j - z ^ 2 * b j) hK
    ((ha.mul_left R).add (hb.mul_left (R ^ 2)))
    (Eventually.of_forall fun j z hz ↦ (norm_sub_le _ _).trans ?_) fun j ↦ by fun_prop
  rw [norm_mul, norm_mul, norm_pow]
  have : 0 ≤ R := (norm_nonneg z).trans (hR z hz)
  gcongr <;> exact hR z hz

private lemma hasProd_quad {a b : ℕ → ℂ} (ha : Summable fun j ↦ ‖a j‖)
    (hb : Summable fun j ↦ ‖b j‖) (z : ℂ) :
    HasProd (fun j ↦ 1 + (z * a j - z ^ 2 * b j)) (quadProd a b z) :=
  (hasProdLocallyUniformlyOn_quad ha hb).hasProd (mem_univ z)

private lemma differentiable_quad {a b : ℕ → ℂ} (ha : Summable fun j ↦ ‖a j‖)
    (hb : Summable fun j ↦ ‖b j‖) : Differentiable ℂ (quadProd a b) := by
  rw [← differentiableOn_univ]
  refine (hasProdLocallyUniformlyOn_quad ha hb).differentiableOn
    (Eventually.of_forall fun s ↦ ?_) isOpen_univ
  have h : Differentiable ℂ (∏ j ∈ s, fun z : ℂ ↦ 1 + (z * a j - z ^ 2 * b j)) :=
    Differentiable.finsetProd fun j _ ↦ by fun_prop
  refine h.differentiableOn.congr fun z _ ↦ ?_
  rw [Finset.prod_apply]

/-- The product of the factors `2j` and `2j+1`. -/
private lemma pair_eq (ht : IsAdmissible t) (z : ℂ) (j : ℕ) :
    1 + (z * pairA t j - z ^ 2 * pairB t j) =
      (1 - z / (t (2 * j) : ℂ)) * (1 + z / (t (2 * j + 1) : ℂ)) := by
  have := Complex.ofReal_ne_zero.2 (ht.pos (2 * j)).ne'
  have := Complex.ofReal_ne_zero.2 (ht.pos (2 * j + 1)).ne'
  unfold pairA pairB
  field_simp
  ring

private lemma factor_even (t : ℕ → ℝ) (z : ℂ) (j : ℕ) :
    1 + (-1) ^ (2 * j + 1) * z / (t (2 * j) : ℂ) = 1 - z / (t (2 * j) : ℂ) := by
  rw [pow_succ, pow_mul, neg_one_sq, one_pow]
  ring

private lemma factor_odd (t : ℕ → ℝ) (z : ℂ) (j : ℕ) :
    1 + (-1) ^ (2 * j + 1 + 1) * z / (t (2 * j + 1) : ℂ) = 1 + z / (t (2 * j + 1) : ℂ) := by
  rw [pow_succ, pow_succ, pow_mul, neg_one_sq, one_pow]
  ring

private lemma hasProd_factors (ht : IsAdmissible t) (z : ℂ) :
    HasProd (fun n ↦ 1 + (-1) ^ (n + 1) * z / t n) (quadProd (pairA t) (pairB t) z)
      (conditional ℕ) := by
  refine hasProd_conditional_of_pairs ?_ ?_
  · have h := hasProd_quad (summable_norm_pairA ht) (summable_norm_pairB ht) z
    refine h.congr_fun fun j ↦ ?_
    rw [factor_even, factor_odd, pair_eq ht]
  · have h : Tendsto (fun n ↦ (-1) ^ (n + 1) * z / (t n : ℂ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ le_of_eq ?_)
        (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_div_t ht z))
      simp
    simpa using h.const_add 1

private lemma twistedProd_eq_quad (ht : IsAdmissible t) :
    twistedProd t = quadProd (pairA t) (pairB t) :=
  funext fun z ↦ (hasProd_factors ht z).tprod_eq

/-- The series `L_t(1) = ∑ (-1)^n / t_n` converges in the order of `ℕ`. -/
theorem IsAdmissible.hasSum_altSum (ht : IsAdmissible t) :
    HasSum (fun n ↦ (-1) ^ (n + 1) / t n) (altSum t) (conditional ℕ) := by
  have h : HasSum (fun n ↦ (-1) ^ (n + 1) / (t n : ℂ)) (∑' j, pairA t j) (conditional ℕ) := by
    refine hasSum_conditional_of_pairs ?_ ?_
    · refine (summable_norm_pairA ht).of_norm.hasSum.congr_fun fun j ↦ ?_
      unfold pairA
      rw [pow_succ, pow_succ, pow_succ, pow_mul, neg_one_sq, one_pow]
      ring
    · refine squeeze_zero_norm (fun n ↦ le_of_eq ?_)
        (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_div_t ht 1))
      simp
  have h' : HasSum (fun n ↦ (-1) ^ (n + 1) / t n) (∑' j, pairA t j).re (conditional ℕ) := by
    have h1 := h.map Complex.reCLM Complex.reCLM.continuous
    refine h1.congr_fun fun n ↦ ?_
    have e : (-1) ^ (n + 1) / (t n : ℂ) = (((-1) ^ (n + 1) / t n : ℝ) : ℂ) := by push_cast; rfl
    simp only [Function.comp_apply, Complex.reCLM_apply, e, Complex.ofReal_re]
  rwa [altSum, h'.tsum_eq]

/-- The product `Φ` converges in the order of `ℕ`. -/
theorem IsAdmissible.hasProd_twistedProd (ht : IsAdmissible t) (z : ℂ) :
    HasProd (fun n ↦ 1 + (-1) ^ (n + 1) * z / t n) (twistedProd t z) (conditional ℕ) := by
  rw [twistedProd_eq_quad ht]
  exact hasProd_factors ht z

theorem IsAdmissible.differentiable_twistedProd (ht : IsAdmissible t) :
    Differentiable ℂ (twistedProd t) := by
  rw [twistedProd_eq_quad ht]
  exact differentiable_quad (summable_norm_pairA ht) (summable_norm_pairB ht)

@[simp]
theorem twistedProd_zero (t : ℕ → ℝ) : twistedProd t 0 = 1 := by
  simp [twistedProd]

/-- `Φ` is real on the real line. -/
theorem IsAdmissible.conj_twistedProd (ht : IsAdmissible t) (z : ℂ) :
    twistedProd t (starRingEnd ℂ z) = starRingEnd ℂ (twistedProd t z) := by
  have h1 := (ht.hasProd_twistedProd z).map (starRingEnd ℂ) Complex.continuous_conj
  have e : (starRingEnd ℂ ∘ fun n ↦ 1 + (-1) ^ (n + 1) * z / (t n : ℂ)) =
      fun n ↦ 1 + (-1) ^ (n + 1) * starRingEnd ℂ z / (t n : ℂ) := by
    funext n
    simp only [Function.comp_apply, map_add, map_one, map_div₀, map_mul, map_pow, map_neg,
      Complex.conj_ofReal]
  rw [e] at h1
  exact (ht.hasProd_twistedProd _).unique h1

/-- A factor of `Φ` vanishes only at `(-1)^n t_n`. -/
private lemma factor_eq_zero_iff (ht : IsAdmissible t) (z : ℂ) (n : ℕ) :
    1 + (-1) ^ (n + 1) * z / (t n : ℂ) = 0 ↔ z = (-1) ^ n * t n := by
  have h0 := Complex.ofReal_ne_zero.2 (ht.pos n).ne'
  have h1 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have e : 1 + (-1) ^ (n + 1) * z / (t n : ℂ) = ((t n : ℂ) - (-1) ^ n * z) / t n := by
    rw [pow_succ]
    field_simp
    ring
  rw [e, div_eq_zero_iff, or_iff_left h0, sub_eq_zero]
  constructor
  · intro h
    rw [h]
    linear_combination -z * h1
  · intro h
    rw [h]
    linear_combination -(t n : ℂ) * h1

private lemma quadProd_ne_zero {a b : ℕ → ℂ} (ha : Summable fun j ↦ ‖a j‖)
    (hb : Summable fun j ↦ ‖b j‖) {z : ℂ} (h : ∀ j, 1 + (z * a j - z ^ 2 * b j) ≠ 0) :
    quadProd a b z ≠ 0 :=
  tprod_one_add_ne_zero_of_summable h (summable_norm_quad ha hb z)

private lemma pair_ne_zero (ht : IsAdmissible t) {z : ℂ} {j : ℕ}
    (h0 : z ≠ (-1) ^ (2 * j) * t (2 * j)) (h1 : z ≠ (-1) ^ (2 * j + 1) * t (2 * j + 1)) :
    1 + (z * pairA t j - z ^ 2 * pairB t j) ≠ 0 := by
  rw [pair_eq ht, ← factor_even, ← factor_odd]
  exact mul_ne_zero (mt (factor_eq_zero_iff ht z _).1 h0) (mt (factor_eq_zero_iff ht z _).1 h1)

/-- The zeros of `Φ` are `t_1, -t_2, t_3, …`. -/
theorem IsAdmissible.twistedProd_eq_zero_iff (ht : IsAdmissible t) (z : ℂ) :
    twistedProd t z = 0 ↔ ∃ n : ℕ, z = (-1) ^ n * t n := by
  constructor
  · intro hz
    by_contra hc
    rw [not_exists] at hc
    rw [twistedProd_eq_quad ht] at hz
    exact quadProd_ne_zero (summable_norm_pairA ht) (summable_norm_pairB ht)
      (fun j ↦ pair_ne_zero ht (hc _) (hc _)) hz
  · rintro ⟨n, hn⟩
    exact (ht.hasProd_twistedProd z).unique
      (hasProd_zero_of_exists_eq_zero ⟨n, (factor_eq_zero_iff ht z n).2 hn⟩)

/-- The points `(-1)^n t_n` are different. -/
private lemma zero_injective (ht : IsAdmissible t) {m n : ℕ}
    (h : (-1 : ℂ) ^ m * t m = (-1) ^ n * t n) : m = n := by
  have h1 := congrArg norm h
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (ht.pos _).le] at h1
  exact ht.1.injective h1

/-- The zeros of `Φ` are simple. -/
theorem IsAdmissible.deriv_twistedProd_ne_zero (ht : IsAdmissible t) {z : ℂ}
    (hz : twistedProd t z = 0) : deriv (twistedProd t) z ≠ 0 := by
  obtain ⟨n, hn⟩ := (ht.twistedProd_eq_zero_iff z).1 hz
  obtain ⟨j, hj⟩ : ∃ j, n = 2 * j ∨ n = 2 * j + 1 := ⟨n / 2, by lia⟩
  obtain ⟨a, ha⟩ : ∃ a, a = Function.update (pairA t) j 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Function.update (pairB t) j 0 := ⟨_, rfl⟩
  have hsum : ∀ f : ℕ → ℂ, (Summable fun i ↦ ‖f i‖) →
      Summable fun i ↦ ‖Function.update f j 0 i‖ := fun f hf ↦ by
    refine hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    rw [Function.update_apply]
    split_ifs <;> simp
  have hsa : Summable fun i ↦ ‖a i‖ := ha ▸ hsum _ (summable_norm_pairA ht)
  have hsb : Summable fun i ↦ ‖b i‖ := hb ▸ hsum _ (summable_norm_pairB ht)
  have hsplit : twistedProd t =
      (fun w ↦ 1 + (w * pairA t j - w ^ 2 * pairB t j)) * quadProd a b := by
    funext w
    rw [twistedProd_eq_quad ht, Pi.mul_apply]
    refine (hasProd_quad (summable_norm_pairA ht) (summable_norm_pairB ht) w).unique ?_
    have h1 := (hasProd_ite_eq j (1 + (w * pairA t j - w ^ 2 * pairB t j))).mul
      (hasProd_quad hsa hsb w)
    refine h1.congr_fun fun i ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simp [ha, hb]
    · simp [ha, hb, hij]
  have hne : quadProd a b z ≠ 0 := by
    refine quadProd_ne_zero hsa hsb fun i ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simp [ha, hb]
    · simp only [ha, hb, Function.update_of_ne hij]
      refine pair_ne_zero ht (fun h ↦ ?_) (fun h ↦ ?_)
      · have := zero_injective ht (h.symm.trans hn)
        lia
      · have := zero_injective ht (h.symm.trans hn)
        lia
  have hs := Complex.ofReal_ne_zero.2 (ht.pos (2 * j)).ne'
  have hr := Complex.ofReal_ne_zero.2 (ht.pos (2 * j + 1)).ne'
  have hrs : (t (2 * j) : ℂ) + t (2 * j + 1) ≠ 0 := by
    exact_mod_cast (add_pos (ht.pos (2 * j)) (ht.pos (2 * j + 1))).ne'
  have hfun : (fun w ↦ 1 + (w * pairA t j - w ^ 2 * pairB t j)) =
      fun w ↦ (1 - w / (t (2 * j) : ℂ)) * (1 + w / (t (2 * j + 1) : ℂ)) :=
    funext fun w ↦ pair_eq ht w j
  have hder : HasDerivAt (fun w ↦ 1 + (w * pairA t j - w ^ 2 * pairB t j))
      (-(1 / (t (2 * j) : ℂ)) * (1 + z / (t (2 * j + 1) : ℂ)) +
        (1 - z / (t (2 * j) : ℂ)) * (1 / (t (2 * j + 1) : ℂ))) z := by
    rw [hfun]
    exact (((hasDerivAt_id z).div_const _).const_sub 1).mul
      (((hasDerivAt_id z).div_const _).const_add 1)
  have hP : 1 + (z * pairA t j - z ^ 2 * pairB t j) = 0 ∧
      -(1 / (t (2 * j) : ℂ)) * (1 + z / (t (2 * j + 1) : ℂ)) +
        (1 - z / (t (2 * j) : ℂ)) * (1 / (t (2 * j + 1) : ℂ)) ≠ 0 := by
    rw [pair_eq ht]
    rcases hj with rfl | rfl
    · have hz' : z = t (2 * j) := by rw [hn, pow_mul, neg_one_sq, one_pow, one_mul]
      rw [hz', div_self hs, sub_self, zero_mul, zero_mul, add_zero]
      refine ⟨rfl, mul_ne_zero (by simpa using hs) ?_⟩
      rw [one_add_div hr, add_comm]
      exact div_ne_zero hrs hr
    · have hz' : z = -t (2 * j + 1) := by
        rw [hn, pow_succ, pow_mul, neg_one_sq, one_pow]
        ring
      rw [hz', neg_div (t (2 * j + 1) : ℂ) (t (2 * j + 1)), div_self hr, add_neg_cancel,
        mul_zero, mul_zero, zero_add]
      refine ⟨rfl, mul_ne_zero ?_ (by simpa using hr)⟩
      rw [neg_div, sub_neg_eq_add, one_add_div hs]
      exact div_ne_zero hrs hs
  rw [hsplit, (hder.mul (differentiable_quad hsa hsb z).hasDerivAt).deriv, hP.1, zero_mul,
    add_zero]
  exact mul_ne_zero hP.2 hne

private lemma summable_inv_sq (ht : IsAdmissible t) : Summable fun n ↦ 1 / t n ^ 2 := by
  obtain ⟨c, hc, hct⟩ := ht.exists_mul_le
  refine (summable_inv_succ_sq.mul_left (1 / c ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity)
    fun n ↦ ?_
  rw [div_mul_div_comm, one_mul, ← mul_pow]
  gcongr
  exact hct n

private lemma hasProd_zeroProd' (ht : IsAdmissible t) (z : ℂ) :
    HasProd (fun n ↦ 1 - z ^ 2 / (t n : ℂ) ^ 2) (zeroProd t z) := by
  have h : Summable fun n ↦ ‖-(z ^ 2 / (t n : ℂ) ^ 2)‖ := by
    refine ((summable_inv_sq ht).mul_left (‖z‖ ^ 2)).congr fun n ↦ ?_
    rw [norm_neg, norm_div, norm_pow, norm_pow, Complex.norm_of_nonneg (ht.pos n).le, mul_one_div]
  have h' := (multipliable_one_add_of_summable h).hasProd
  simp only [← sub_eq_add_neg] at h'
  exact h'

/-- `ψ_t(z) = Φ(z) Φ(-z)`. -/
theorem IsAdmissible.zeroProd_eq (ht : IsAdmissible t) (z : ℂ) :
    zeroProd t z = twistedProd t z * twistedProd t (-z) := by
  refine tendsto_nhds_unique (hasProd_zeroProd' ht z).tendsto_prod_nat ?_
  have h := (hasProd_conditional_nat_iff.1 (ht.hasProd_twistedProd z)).mul
    (hasProd_conditional_nat_iff.1 (ht.hasProd_twistedProd (-z)))
  refine h.congr fun N ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have h1 : ((-1 : ℂ) ^ (n + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination (-(z ^ 2 / (t n : ℂ) ^ 2)) * h1

theorem IsAdmissible.hasForm_zeroProd (ht : IsAdmissible t) : HasForm (zeroProd t) t := by
  exact ⟨ht.2.1, ht.1, hasProd_zeroProd' ht⟩

theorem IsAdmissible.isZeroSeq_zeroProd (ht : IsAdmissible t) : IsZeroSeq (zeroProd t) t := by
  refine ⟨ht.1, ht.2.1, ht.tendsto_atTop, fun z ↦ ?_⟩
  rw [ht.zeroProd_eq, mul_eq_zero, ht.twistedProd_eq_zero_iff, ht.twistedProd_eq_zero_iff,
    ← exists_or]
  refine exists_congr fun n ↦ ?_
  rcases neg_one_pow_eq_or ℂ n with h | h
  · simp only [h, one_mul, neg_eq_iff_eq_neg]
  · simp only [h, neg_one_mul, neg_inj]
    exact or_comm

/-- `ψ_t(z) = A_t(z) A_t(-z)`. -/
theorem IsAdmissible.zeroProd_eq_expProd_mul (ht : IsAdmissible t) (z : ℂ) :
    zeroProd t z = expProd t z * expProd t (-z) := by
  have h : exp (1 / (4 * C₁ * z)) * exp (1 / (4 * C₁ * -z)) = 1 := by
    rw [mul_neg, div_neg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [ht.zeroProd_eq, expProd, expProd]
  linear_combination -(twistedProd t z * twistedProd t (-z)) * h

/-- If the norms of `v n` tend to infinity, then `1 / (z - v n)` tends to zero. -/
theorem tendsto_one_div_sub_of_tendsto_norm {v : ℕ → ℂ}
    (hv : Tendsto (fun n ↦ ‖v n‖) atTop atTop) (z : ℂ) :
    Tendsto (fun n ↦ 1 / (z - v n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n ↦ ‖z - v n‖) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_atTop_add_const_right _ (-‖z‖) hv)
    have := norm_sub_norm_le (v n) z
    rw [norm_sub_rev] at this
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [one_div, norm_inv]
  exact h.inv_tendsto_atTop

/-- The logarithmic derivative of `Φ`. -/
theorem IsAdmissible.hasSum_logDeriv_twistedProd (ht : IsAdmissible t) {z : ℂ}
    (hz : twistedProd t z ≠ 0) :
    HasSum (fun n ↦ 1 / (z - (-1) ^ n * t n)) (deriv (twistedProd t) z / twistedProd t z)
      (conditional ℕ) := by
  have hv : Tendsto (fun n ↦ ‖(-1 : ℂ) ^ n * t n‖) atTop atTop := by
    refine ht.tendsto_atTop.congr fun n ↦ ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_of_nonneg (ht.pos n).le]
  have hfac : ∀ n, z ≠ (-1) ^ n * t n := fun n h ↦
    hz ((ht.twistedProd_eq_zero_iff z).2 ⟨n, h⟩)
  set P : ℕ → ℂ → ℂ := fun j w ↦ 1 + (w * pairA t j - w ^ 2 * pairB t j)
  have hne : ∀ j, P j z ≠ 0 := fun j ↦ pair_ne_zero ht (hfac _) (hfac _)
  have hder : ∀ j, deriv (P j) z = pairA t j - 2 * z * pairB t j := fun j ↦ by
    have h : HasDerivAt (P j) (1 * pairA t j - (2 : ℕ) * z ^ (2 - 1) * pairB t j) z :=
      (((hasDerivAt_id z).mul_const _).sub ((hasDerivAt_pow 2 z).mul_const _)).const_add 1
    rw [h.deriv]
    simp
  have hsa := summable_norm_pairA ht
  have hsb := summable_norm_pairB ht
  have hm : Summable fun j ↦ logDeriv (P j) z := by
    have h1 : Tendsto (fun j ↦ P j z) atTop (𝓝 1) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.2
        (summable_norm_quad hsa hsb z).tendsto_atTop_zero).const_add 1
    have h2 : ∀ᶠ j in atTop, 1 / 2 ≤ ‖P j z‖ :=
      h1.norm.eventually_const_le (by norm_num)
    refine Summable.of_norm_bounded_eventually_nat
      (g := fun j ↦ 2 * (‖pairA t j‖ + ‖2 * z‖ * ‖pairB t j‖))
      ((hsa.add (hsb.mul_left _)).mul_left 2) ?_
    filter_upwards [h2] with j hj
    rw [logDeriv_apply, hder, norm_div, div_le_iff₀ (by linarith)]
    have h3 : ‖pairA t j - 2 * z * pairB t j‖ ≤ ‖pairA t j‖ + ‖2 * z‖ * ‖pairB t j‖ :=
      (norm_sub_le _ _).trans_eq (by rw [norm_mul (2 * z)])
    have h4 : 0 ≤ ‖pairA t j‖ + ‖2 * z‖ * ‖pairB t j‖ := by positivity
    nlinarith
  have hprod : (fun w ↦ ∏' j, P j w) = twistedProd t := (twistedProd_eq_quad ht).symm
  have hlog : logDeriv (twistedProd t) z = ∑' j, logDeriv (P j) z := by
    rw [← hprod]
    refine logDeriv_tprod_eq_tsum isOpen_univ (mem_univ z) hne
      (fun j ↦ by fun_prop) hm ⟨_, hasProdLocallyUniformlyOn_quad hsa hsb⟩ ?_
    rw [congrFun hprod z]
    exact hz
  rw [← logDeriv_apply, hlog]
  refine hasSum_conditional_of_pairs ?_
    (tendsto_one_div_sub_of_tendsto_norm hv z)
  refine hm.hasSum.congr_fun fun j ↦ ?_
  have h0 : z - t (2 * j) ≠ 0 := by
    have := hfac (2 * j)
    rw [pow_mul, neg_one_sq, one_pow, one_mul] at this
    exact sub_ne_zero.2 this
  have h1 : z + t (2 * j + 1) ≠ 0 := by
    have := hfac (2 * j + 1)
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul] at this
    rwa [Ne, add_eq_zero_iff_eq_neg]
  have e0 : (-1 : ℂ) ^ (2 * j) * t (2 * j) = t (2 * j) := by
    rw [pow_mul, neg_one_sq, one_pow, one_mul]
  have e1 : (-1 : ℂ) ^ (2 * j + 1) * t (2 * j + 1) = -t (2 * j + 1) := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
  have hs := Complex.ofReal_ne_zero.2 (ht.pos (2 * j)).ne'
  have hr := Complex.ofReal_ne_zero.2 (ht.pos (2 * j + 1)).ne'
  have hPj : P j = fun w ↦ (1 - w / (t (2 * j) : ℂ)) * (1 + w / (t (2 * j + 1) : ℂ)) :=
    funext fun w ↦ pair_eq ht w j
  have h2 : 1 - z / (t (2 * j) : ℂ) ≠ 0 := by
    rw [one_sub_div hs]
    refine div_ne_zero (fun h ↦ h0 ?_) hs
    linear_combination -h
  have h3 : 1 + z / (t (2 * j + 1) : ℂ) ≠ 0 := by
    rw [one_add_div hr, add_comm]
    exact div_ne_zero h1 hr
  have d0 : HasDerivAt (fun w ↦ 1 - w / (t (2 * j) : ℂ)) (-(1 / (t (2 * j) : ℂ))) z :=
    ((hasDerivAt_id z).div_const _).const_sub 1
  have d1 : HasDerivAt (fun w ↦ 1 + w / (t (2 * j + 1) : ℂ)) (1 / (t (2 * j + 1) : ℂ)) z :=
    ((hasDerivAt_id z).div_const _).const_add 1
  rw [e0, e1, sub_neg_eq_add, hPj]
  refine Eq.trans ?_ (logDeriv_mul (f := fun w ↦ 1 - w / (t (2 * j) : ℂ))
    (g := fun w ↦ 1 + w / (t (2 * j + 1) : ℂ)) z h2 h3 d0.differentiableAt
    d1.differentiableAt).symm
  rw [logDeriv_apply, logDeriv_apply, d0.deriv, d1.deriv]
  have h4 : (t (2 * j) : ℂ) - z ≠ 0 := fun h ↦ h0 (by linear_combination -h)
  have h5 : (t (2 * j + 1) : ℂ) + z ≠ 0 := by rwa [add_comm]
  rw [one_sub_div hs, one_add_div hr]
  field_simp
  ring

/-- `Φ'(0) = L_t(1)`. -/
theorem IsAdmissible.deriv_twistedProd_zero (ht : IsAdmissible t) :
    deriv (twistedProd t) 0 = altSum t := by
  have h := ht.hasSum_logDeriv_twistedProd (z := 0) (by simp)
  rw [twistedProd_zero, div_one] at h
  refine h.unique (ht.hasSum_altSum.map Complex.ofRealHom Complex.continuous_ofReal |>.congr_fun
    fun n ↦ ?_)
  have h1 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have h2 : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 := Complex.ofReal_ne_zero.2 (ht.pos n).ne'
  simp only [Function.comp_apply, map_div₀, map_pow, map_neg, map_one, Complex.ofRealHom_eq_coe,
    zero_sub]
  rw [pow_succ]
  field_simp
  linear_combination h1

private lemma hasSum_theta_aux (ht : IsAdmissible t) {z : ℂ} (hz : zeroProd t z ≠ 0) :
    HasSum (fun n ↦ (-1) ^ (n + 1) * (1 / (t n - z) + 1 / (t n + z)))
      (deriv (twistedProd t) z / twistedProd t z +
        deriv (twistedProd t) (-z) / twistedProd t (-z)) (conditional ℕ) := by
  rw [ht.zeroProd_eq, mul_ne_zero_iff] at hz
  refine ((ht.hasSum_logDeriv_twistedProd hz.1).add
    (ht.hasSum_logDeriv_twistedProd hz.2)).congr_fun fun n ↦ ?_
  have e : ∀ a b : ℂ, 1 / (a - b) + 1 / (-a - b) = -(1 / (b - a) + 1 / (b + a)) := fun a b ↦ by
    rw [← neg_sub b a, show -a - b = -(b + a) by ring, one_div_neg_eq_neg_one_div,
      one_div_neg_eq_neg_one_div]
    ring
  rcases neg_one_pow_eq_or ℂ n with h | h
  · rw [pow_succ, h, one_mul, one_mul, e, neg_one_mul]
  · simp only [pow_succ, h, mul_neg, mul_one, neg_neg, one_mul, neg_one_mul, sub_neg_eq_add]
    rw [add_comm z, neg_add_eq_sub]
    exact add_comm _ _

/-- The series in the definition of `Θ_t` converges. -/
theorem IsAdmissible.hasSum_theta (ht : IsAdmissible t) {z : ℂ} (hz : zeroProd t z ≠ 0) :
    HasSum (fun n ↦ (-1) ^ (n + 1) * (1 / (t n - z) + 1 / (t n + z)))
      (∑'[conditional ℕ] n, (-1) ^ (n + 1) * (1 / (t n - z) + 1 / (t n + z)))
      (conditional ℕ) := by
  have h := hasSum_theta_aux ht hz
  rwa [h.tsum_eq]

/-- `Θ_t(z) = (z/2) (A_t'(z)/A_t(z) + A_t'(-z)/A_t(-z))`. -/
theorem IsAdmissible.theta_eq (ht : IsAdmissible t) {z : ℂ} (h0 : z ≠ 0) (hz : zeroProd t z ≠ 0) :
    theta t z = z / 2 * (deriv (expProd t) z / expProd t z +
      deriv (expProd t) (-z) / expProd t (-z)) := by
  have hz' := hz
  rw [ht.zeroProd_eq, mul_ne_zero_iff] at hz'
  have key : ∀ w : ℂ, w ≠ 0 → twistedProd t w ≠ 0 →
      deriv (expProd t) w / expProd t w =
        -(1 / (4 * C₁ * w ^ 2)) + deriv (twistedProd t) w / twistedProd t w := by
    intro w hw hP
    have h1 : HasDerivAt (fun u : ℂ ↦ 1 / (4 * C₁ * u)) (-(1 / (4 * C₁ * w ^ 2))) w := by
      have h2 := (hasDerivAt_inv hw).const_mul (1 / (4 * (C₁ : ℂ)))
      have e : (fun u : ℂ ↦ 1 / (4 * C₁ * u)) = fun u ↦ 1 / (4 * (C₁ : ℂ)) * u⁻¹ := by
        funext u
        rw [← div_eq_mul_inv, div_div]
      have e' : -(1 / (4 * C₁ * w ^ 2)) = 1 / (4 * (C₁ : ℂ)) * -(w ^ 2)⁻¹ := by
        rw [mul_neg, ← div_eq_mul_inv, div_div]
      rw [e, e']
      exact h2
    have h3 : HasDerivAt (expProd t)
        (exp (1 / (4 * C₁ * w)) * -(1 / (4 * C₁ * w ^ 2)) * twistedProd t w +
          exp (1 / (4 * C₁ * w)) * deriv (twistedProd t) w) w :=
      h1.cexp.mul (ht.differentiable_twistedProd w).hasDerivAt
    have h4 := Complex.exp_ne_zero (1 / (4 * C₁ * w))
    rw [h3.deriv, expProd]
    field_simp
  rw [key z h0 hz'.1, key (-z) (neg_ne_zero.2 h0) hz'.2, neg_sq, theta,
    (hasSum_theta_aux ht hz).tsum_eq]
  field_simp
  ring

private lemma differentiable_zeroProd' (ht : IsAdmissible t) : Differentiable ℂ (zeroProd t) := by
  rw [funext ht.zeroProd_eq]
  exact ht.differentiable_twistedProd.mul
    (ht.differentiable_twistedProd.comp differentiable_neg)

/-- Away from a disc, `ψ_t` is bounded by the product `ψ_{t'}` for a sequence `t' = node - δ` with
`δ` small, which differs from `t` only in finitely many terms. -/
private lemma exists_norm_le_small (ht : IsAdmissible t) :
    ∃ δ : ℕ → ℝ, Memℓp δ 2 ∧ (∀ n, |δ n| ≤ 1 / 4) ∧ ∃ R K : ℝ, 0 ≤ R ∧ 0 ≤ K ∧
      ∀ z : ℂ, R ≤ ‖z‖ → ‖zeroProd t z‖ ≤ K * ‖zeroProd (fun n ↦ node n - δ n) z‖ := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((tendsto_zero_iff_abs_tendsto_zero _).1
    (tendsto_sub_zero ht) |>.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℝ, δ = fun n ↦ if n < n₀ then 0 else node n - t n := ⟨_, rfl⟩
  have hδ2 : Memℓp δ 2 := by
    refine TauCeti.memℓp_two_iff_summable_sq.2
      ((summable_sq_sub ht).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_)
    simp only [hδ]
    split_ifs
    · simpa using sq_nonneg _
    · exact le_rfl
  have hb : ∀ n, |δ n| ≤ 1 / 4 := fun n ↦ by
    simp only [hδ]
    split_ifs with h
    · norm_num
    · exact hn₀ n (not_lt.1 h)
  have hu : 3 / 2 ≤ node n₀ := by
    unfold node
    linarith [show (0 : ℝ) ≤ n₀ from n₀.cast_nonneg]
  refine ⟨δ, hδ2, hb, 2 * node n₀, ∏ n ∈ Finset.range n₀, 2 * node n ^ 2 * (1 + 1 / t n ^ 2),
    by linarith, Finset.prod_nonneg fun n _ ↦ by positivity, fun z hz ↦ ?_⟩
  set f : ℕ → ℂ := fun n ↦ 1 - z ^ 2 / (t n : ℂ) ^ 2 with hf
  set g : ℕ → ℂ := fun n ↦ 1 - z ^ 2 / (node n : ℂ) ^ 2 with hg
  set f' : ℕ → ℂ := fun n ↦ 1 - z ^ 2 / ((node n - δ n : ℝ) : ℂ) ^ 2 with hf'
  have key : zeroProd t z * ∏ n ∈ Finset.range n₀, g n =
      zeroProd (fun n ↦ node n - δ n) z * ∏ n ∈ Finset.range n₀, f n := by
    have h1 := (hasProd_zeroProd' ht z).tendsto_prod_nat.mul_const (∏ n ∈ Finset.range n₀, g n)
    have h2 := (((HB.hasForm_zeroProd hδ2 hb).1.2.2 z).tendsto_prod_nat).mul_const
      (∏ n ∈ Finset.range n₀, f n)
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [eventually_ge_atTop n₀] with N hN
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    change (∏ n ∈ Finset.range (n₀ + k), f' n) * _ = (∏ n ∈ Finset.range (n₀ + k), f n) * _
    have e1 : ∏ n ∈ Finset.range n₀, f' n = ∏ n ∈ Finset.range n₀, g n := by
      refine Finset.prod_congr rfl fun n hn ↦ ?_
      simp [hf', hg, hδ, Finset.mem_range.1 hn]
    have e2 : ∏ i ∈ Finset.range k, f' (n₀ + i) = ∏ i ∈ Finset.range k, f (n₀ + i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [hf', hf, hδ]
    rw [Finset.prod_range_add, Finset.prod_range_add, e1, e2]
    ring
  have hfac : ∀ n ∈ Finset.range n₀, 0 < ‖g n‖ ∧
      ‖f n‖ ≤ 2 * node n ^ 2 * (1 + 1 / t n ^ 2) * ‖g n‖ := by
    intro n hn
    have hun : node n ≤ node n₀ := (strictMono_node (Finset.mem_range.1 hn)).le
    have h0 := node_pos n
    have h1 := ht.pos n
    have hz1 : 1 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hz2 : 2 * node n ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hg1 : ‖z‖ ^ 2 / (2 * node n ^ 2) ≤ ‖g n‖ := by
      have h2 := norm_sub_norm_le (z ^ 2 / (node n : ℂ) ^ 2) 1
      rw [norm_sub_rev, norm_one, norm_div, norm_pow, norm_pow,
        Complex.norm_of_nonneg h0.le] at h2
      refine le_trans ?_ h2
      have h3 : 1 ≤ ‖z‖ ^ 2 / (2 * node n ^ 2) := by
        rw [one_le_div (by positivity)]
        exact hz2
      have h4 : ‖z‖ ^ 2 / node n ^ 2 = 2 * (‖z‖ ^ 2 / (2 * node n ^ 2)) := by ring
      linarith
    have hf1 : ‖f n‖ ≤ ‖z‖ ^ 2 * (1 + 1 / t n ^ 2) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_of_nonneg h1.le, mul_add, mul_one,
        mul_one_div]
      gcongr
    refine ⟨lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hg1, hf1.trans ?_⟩
    calc ‖z‖ ^ 2 * (1 + 1 / t n ^ 2)
        = 2 * node n ^ 2 * (1 + 1 / t n ^ 2) * (‖z‖ ^ 2 / (2 * node n ^ 2)) := by
          field_simp
      _ ≤ _ := by gcongr
  have hpos : 0 < ∏ n ∈ Finset.range n₀, ‖g n‖ := Finset.prod_pos fun n hn ↦ (hfac n hn).1
  have hle : ∏ n ∈ Finset.range n₀, ‖f n‖ ≤
      (∏ n ∈ Finset.range n₀, 2 * node n ^ 2 * (1 + 1 / t n ^ 2)) *
        ∏ n ∈ Finset.range n₀, ‖g n‖ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun n hn ↦ (hfac n hn).2
  have h := congrArg norm key
  rw [norm_mul, norm_mul, norm_prod, norm_prod] at h
  refine le_of_mul_le_mul_right ?_ hpos
  rw [h]
  refine (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq ?_
  ring

/-- `ψ_t(x) = O(1/(1 + x²))` on the real line. -/
theorem IsAdmissible.exists_norm_zeroProd_le (ht : IsAdmissible t) :
    ∃ C : ℝ, ∀ x : ℝ, ‖zeroProd t x‖ ≤ C / (1 + x ^ 2) := by
  obtain ⟨δ, hδ, hb, R, K, _, hK, h⟩ := exists_norm_le_small ht
  obtain ⟨C, hC⟩ := HB.exists_norm_zeroProd_le hδ hb
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    ((differentiable_zeroProd' ht).continuous.comp Complex.continuous_ofReal).continuousOn
  refine ⟨max (M * (1 + R ^ 2)) (K * C), fun x ↦ ?_⟩
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt |x| R with hx | hx
  · have h1 := hM x (abs_le.1 hx)
    refine le_trans ?_ (le_max_left _ _)
    have h2 : x ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]
      gcongr
    exact mul_le_mul h1 (by linarith) (by positivity) ((norm_nonneg _).trans h1)
  · refine le_trans ?_ (le_max_right _ _)
    have h1 := h x (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hx.le)
    have h2 := hC x
    rw [le_div_iff₀ (by positivity)] at h2
    calc ‖zeroProd t x‖ * (1 + x ^ 2)
        ≤ K * ‖zeroProd (fun n ↦ node n - δ n) x‖ * (1 + x ^ 2) := by gcongr
      _ ≤ K * C := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h2 hK

/-- For an admissible sequence the product `ψ_t` is in `PW¹`. -/
theorem IsAdmissible.zeroProd_mem_PW (ht : IsAdmissible t) : zeroProd t ∈ PW 1 := by
  have hd := differentiable_zeroProd' ht
  refine AnalysisToolkit.mem_paleyWienerLp_iff.2 ⟨hd, fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, hb, R, K, _, hK, h⟩ := exists_norm_le_small ht
    obtain ⟨C, _, hC⟩ :=
      (AnalysisToolkit.mem_paleyWienerLp_iff.1 (HB.zeroProd_mem_PW hδ hb)).2.1.exists_pos hε
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      hd.continuous.continuousOn
    refine ⟨max M (K * C), fun z ↦ ?_⟩
    have h1 : 1 ≤ Real.exp ((Real.pi + ε) * ‖z‖) := Real.one_le_exp (by positivity)
    rcases le_or_gt ‖z‖ R with hz | hz
    · have h2 := hM z (by simpa using hz)
      refine h2.trans ((le_max_left M (K * C)).trans (le_mul_of_one_le_right ?_ h1))
      exact ((norm_nonneg _).trans h2).trans (le_max_left _ _)
    · refine (h z hz.le).trans ((mul_le_mul_of_nonneg_left (hC z) hK).trans ?_)
      rw [← mul_assoc]
      gcongr
      exact le_max_right _ _
  · obtain ⟨C, hC⟩ := ht.exists_norm_zeroProd_le
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
      (hd.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    simpa only [div_eq_mul_inv] using hC x

/-- Euler's product of the cosine without its first factor. -/
private lemma tendsto_prod_one_sub_sq_div_node {z : ℂ} (h4 : 1 - 4 * z ^ 2 ≠ 0) :
    Tendsto (fun N ↦ ∏ n ∈ Finset.range N, (1 - z ^ 2 / (node n : ℂ) ^ 2)) atTop
      (𝓝 (cos (Real.pi * z) / (1 - 4 * z ^ 2))) := by
  have h1 := (Complex.tendsto_euler_cos_prod z).comp (tendsto_add_atTop_nat 1)
  have h2 : ∀ N : ℕ, ∏ j ∈ Finset.range (N + 1), (1 - 4 * z ^ 2 / (2 * (j : ℂ) + 1) ^ 2)
      = (∏ n ∈ Finset.range N, (1 - z ^ 2 / (node n : ℂ) ^ 2)) * (1 - 4 * z ^ 2) := by
    intro N
    rw [Finset.prod_range_succ']
    congr 1
    · refine Finset.prod_congr rfl fun n _ ↦ ?_
      have : (2 * (((n + 1 : ℕ)) : ℂ) + 1) = 2 * (node n : ℂ) := by
        unfold node
        push_cast
        ring
      rw [this, mul_pow]
      ring
    · simp
  simp only [Function.comp_def, h2] at h1
  exact (h1.div_const _).congr fun N ↦ mul_div_cancel_right₀ _ h4

/-- The lower bound of the cosine on the circles `|z| = N`. -/
private lemma exp_le_norm_cos {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : ‖z‖ = N) :
    Real.exp (Real.pi * |z.im|) / 6 ≤ ‖cos (Real.pi * z)‖ := by
  set x := z.re with hx
  set y := z.im with hy
  have hsq : ‖cos (Real.pi * z)‖ ^ 2 =
      Real.cos (Real.pi * x) ^ 2 + Real.sinh (Real.pi * y) ^ 2 := by
    have e : (Real.pi : ℂ) * z = ((Real.pi * x : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * I := by
      conv_lhs => rw [← Complex.re_add_im z]
      push_cast
      ring
    have e' : cos (Real.pi * z) =
        ((Real.cos (Real.pi * x) * Real.cosh (Real.pi * y) : ℝ) : ℂ) +
          ((-(Real.sin (Real.pi * x) * Real.sinh (Real.pi * y)) : ℝ) : ℂ) * I := by
      rw [e, Complex.cos_add_mul_I]
      push_cast
      ring
    rw [e', Complex.sq_norm, Complex.normSq_add_mul_I, mul_pow, neg_sq, mul_pow, Real.cosh_sq,
      Real.sin_sq]
    ring
  have hpi := Real.pi_pos
  rcases le_or_gt (1 / 4) |y| with h | h
  · have h1 : Real.sinh (Real.pi * |y|) ≤ ‖cos (Real.pi * z)‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      have : Real.sinh (Real.pi * |y|) ^ 2 = Real.sinh (Real.pi * y) ^ 2 := by
        rcases abs_choice y with h | h <;> rw [h]
        rw [mul_neg, Real.sinh_neg, neg_sq]
      rw [hsq, this]
      exact le_add_of_nonneg_left (sq_nonneg _)
    refine le_trans ?_ h1
    set w := Real.pi * |y|
    have h2 : 3 / 4 ≤ w := by
      have := mul_le_mul Real.pi_gt_three.le h (by norm_num) hpi.le
      linarith
    have h3 : 2 ≤ Real.exp w := by
      have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ w by positivity)
      nlinarith
    have h4 : Real.exp (-w) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos h3
    rw [Real.sinh_eq]
    linarith
  · have h1 : Real.exp (Real.pi * |y|) ≤ 3 := by
      have h2 : Real.pi * |y| ≤ 1 := by
        have := mul_le_mul Real.pi_lt_four.le h.le (abs_nonneg y) (by norm_num)
        linarith
      exact (Real.exp_le_exp.2 h2).trans Real.exp_one_lt_three.le
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hxy : x ^ 2 + y ^ 2 = (N : ℝ) ^ 2 := by
      rw [← hz, Complex.sq_norm, Complex.normSq_apply, ← hx, ← hy]
      ring
    have hxN : |x| ≤ N := by
      rw [← hz]
      exact Complex.abs_re_le_norm z
    have hd : N - |x| ≤ 1 / 16 := by
      have h2 : y ^ 2 ≤ (1 / 4) ^ 2 := by
        rw [← sq_abs]
        gcongr
      have h3 : (N - |x|) * (N + |x|) = y ^ 2 := by
        have := sq_abs x
        linear_combination -this - hxy
      nlinarith [abs_nonneg x]
    have h4 : 1 / 2 ≤ |Real.cos (Real.pi * x)| := by
      have h5 : |Real.cos (Real.pi * x)| = |Real.cos (Real.pi * (N - |x|))| := by
        rw [mul_sub, mul_comm Real.pi (N : ℝ), Real.cos_nat_mul_pi_sub, abs_mul, abs_pow,
          abs_neg, abs_one, one_pow, one_mul]
        rcases abs_choice x with h | h <;> rw [h]
        rw [mul_neg, Real.cos_neg]
      have h6 : Real.pi * (N - |x|) ≤ Real.pi / 3 := by
        have := mul_le_mul_of_nonneg_left hd hpi.le
        linarith
      have h7 : 0 ≤ Real.pi * (N - |x|) := mul_nonneg hpi.le (sub_nonneg.2 hxN)
      have h8 := Real.cos_le_cos_of_nonneg_of_le_pi h7 (by linarith) h6
      rw [Real.cos_pi_div_three] at h8
      rw [h5]
      exact h8.trans (le_abs_self _)
    have h9 : |Real.cos (Real.pi * x)| ≤ ‖cos (Real.pi * z)‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [hsq, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
    linarith

/-- The lower bound of `ψ_t` on the circles `|z| = N`. -/
theorem IsAdmissible.exists_le_norm_zeroProd (ht : IsAdmissible t) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z : ℂ, ‖z‖ = N →
      c * Real.exp (Real.pi * |z.im|) / N ^ 2 ≤ ‖zeroProd t z‖ := by
  set D := ∑' n, (node n - t n) ^ 2
  have hD0 : 0 ≤ D := tsum_nonneg fun _ ↦ sq_nonneg _
  have hdB : ∀ n, |node n - t n| ≤ 1 + D := fun n ↦ by
    have h1 : (node n - t n) ^ 2 ≤ D := (summable_sq_sub ht).le_tsum n fun _ _ ↦ sq_nonneg _
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  set B := 1 + D
  set K := 2 + B with hK
  have hK0 : 0 < K := by positivity
  have hhalf : Summable fun k : ℤ ↦ 1 / ((k : ℝ) + 1 / 2) ^ 2 := by
    have h := (Real.summable_one_div_int_add_rpow (1 / 2) 2).2 one_lt_two
    simpa only [Real.rpow_two, sq_abs] using h
  set S := ∑' k : ℤ, 1 / ((k : ℝ) + 1 / 2) ^ 2
  have hnode : ∀ n, 3 / 2 ≤ node n := fun n ↦ by
    unfold node
    linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]
  have hsq : Summable fun n ↦ 1 / node n ^ 2 := by
    refine summable_inv_succ_sq.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    gcongr
    unfold node
    linarith
  set E := ∑' n, ((node n - t n) ^ 2 + 1 / node n ^ 2)
  have hEs : Summable fun n ↦ (node n - t n) ^ 2 + 1 / node n ^ 2 := (summable_sq_sub ht).add hsq
  -- the factors of the comparison with the cosine
  have hdist : ∀ N n : ℕ, 1 / 2 ≤ |node n - N| := fun N n ↦ by
    rcases le_or_gt N (n + 1) with h | h
    · have : (N : ℝ) ≤ n + 1 := by exact_mod_cast h
      unfold node
      exact le_trans (by linarith) (le_abs_self _)
    · have : (n : ℝ) + 2 ≤ N := by exact_mod_cast h
      unfold node
      exact le_trans (by linarith) (neg_le_abs _)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((tendsto_zero_iff_abs_tendsto_zero _).1
    (tendsto_sub_zero ht) |>.eventually_le_const (show 0 < 1 / (4 * K) by positivity))
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (node n₁ + 2 * K * B)
  refine ⟨Real.exp (-(2 * E) - 2 * (K * (D + S))) / 30, by positivity, max N₁ 1,
    fun N hN z hz ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNN : node n₁ + 2 * K * B ≤ N :=
    hN₁.trans (by exact_mod_cast (le_max_left _ _).trans hN)
  have hsmall : ∀ n, K * |node n - t n| / |node n - N| ≤ 1 / 2 := fun n ↦ by
    have h0 : 0 < |node n - N| := lt_of_lt_of_le (by norm_num) (hdist N n)
    rw [div_le_iff₀ h0]
    rcases le_or_gt n₁ n with h | h
    · have h1 : K * |node n - t n| ≤ K * (1 / (4 * K)) :=
        mul_le_mul_of_nonneg_left (hn₁ n h) hK0.le
      have h2 : K * (1 / (4 * K)) = 1 / 4 := by field_simp
      have := hdist N n
      linarith
    · have h1 : K * |node n - t n| ≤ K * B := mul_le_mul_of_nonneg_left (hdB n) hK0.le
      have h2 : node n ≤ node n₁ := (strictMono_node h).le
      have h3 : 2 * K * B ≤ |node n - N| := le_trans (by linarith) (neg_le_abs _)
      linarith
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℂ, e = fun n ↦
      ((t n : ℂ) ^ 2 - (node n : ℂ) ^ 2) / ((node n : ℂ) ^ 2 - z ^ 2) := ⟨_, rfl⟩
  have hden : ∀ n, |node n - N| * (node n + N) ≤ ‖(node n : ℂ) ^ 2 - z ^ 2‖ := fun n ↦ by
    have h := abs_norm_sub_norm_le ((node n : ℂ) ^ 2) (z ^ 2)
    rw [norm_pow, norm_pow, Complex.norm_of_nonneg (node_pos n).le, hz, sq_sub_sq, abs_mul,
      abs_of_nonneg (by linarith [hnode n] : 0 ≤ node n + N), mul_comm] at h
    exact h
  have hden0 : ∀ n, (node n : ℂ) ^ 2 - z ^ 2 ≠ 0 := fun n ↦ by
    have h1 : 0 < |node n - N| * (node n + N) :=
      mul_pos (lt_of_lt_of_le (by norm_num) (hdist N n)) (by linarith [hnode n])
    exact norm_pos_iff.1 (h1.trans_le (hden n))
  have he_le : ∀ n, ‖e n‖ ≤ K * |node n - t n| / |node n - N| := fun n ↦ by
    have h0 : 0 < |node n - N| := lt_of_lt_of_le (by norm_num) (hdist N n)
    have hu := hnode n
    have htn := ht.pos n
    have hnum : ‖(t n : ℂ) ^ 2 - (node n : ℂ) ^ 2‖ ≤ K * |node n - t n| * node n := by
      have h1 : (t n : ℂ) ^ 2 - (node n : ℂ) ^ 2 = ((t n ^ 2 - node n ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_sub_sq, abs_mul, abs_sub_comm,
        abs_of_pos (by linarith : 0 < t n + node n)]
      have h2 : t n + node n ≤ K * node n := by
        have h3 := (abs_le.1 (hdB n)).1
        have h4 : B * 1 ≤ B * node n := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        rw [hK]
        linarith
      calc (t n + node n) * |node n - t n| ≤ K * node n * |node n - t n| := by gcongr
        _ = K * |node n - t n| * node n := by ring
    simp only [he]
    rw [norm_div, div_le_div_iff₀ (norm_pos_iff.2 (hden0 n)) h0]
    calc ‖(t n : ℂ) ^ 2 - (node n : ℂ) ^ 2‖ * |node n - N|
        ≤ K * |node n - t n| * node n * |node n - N| := by gcongr
      _ = K * |node n - t n| * (|node n - N| * node n) := by ring
      _ ≤ K * |node n - t n| * ‖(node n : ℂ) ^ 2 - z ^ 2‖ := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (hden n)) (by positivity)
        gcongr
        linarith
  have hsum : ∀ M, ∑ n ∈ Finset.range M, ‖e n‖ ≤ K * (D + S) := fun M ↦ by
    have h1 : ∀ n ∈ Finset.range M,
        ‖e n‖ ≤ K * ((node n - t n) ^ 2 + 1 / (node n - N) ^ 2) := fun n _ ↦ by
      refine (he_le n).trans ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hK0.le
      have h2 := two_mul_le_add_sq |node n - t n| (1 / |node n - N|)
      rw [sq_abs, div_pow, one_pow, sq_abs, mul_one_div, mul_div_assoc] at h2
      have h3 : 0 ≤ |node n - t n| / |node n - N| := by positivity
      linarith
    have h2 : ∑ n ∈ Finset.range M, 1 / (node n - N) ^ 2 ≤ S := by
      have h := hhalf.sum_le_tsum ((Finset.range M).map
        ⟨fun n : ℕ ↦ (n : ℤ) + 1 - N, fun a b hab ↦ by simpa using hab⟩)
        (fun _ _ ↦ by positivity)
      rw [Finset.sum_map] at h
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_)) h
      change 1 / (node n - N) ^ 2 = 1 / ((((n : ℤ) + 1 - N : ℤ) : ℝ) + 1 / 2) ^ 2
      unfold node
      push_cast
      ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    gcongr
    exact (summable_sq_sub ht).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  have hfac : ∀ n, Real.exp (-(2 * ((node n - t n) ^ 2 + 1 / node n ^ 2))) *
        Real.exp (-(2 * ‖e n‖)) * ‖1 - z ^ 2 / (node n : ℂ) ^ 2‖ ≤
      ‖1 - z ^ 2 / (t n : ℂ) ^ 2‖ := fun n ↦ by
    have hu := node_pos n
    have htn := ht.pos n
    have huc := Complex.ofReal_ne_zero.2 hu.ne'
    have htc := Complex.ofReal_ne_zero.2 htn.ne'
    have hid : 1 - z ^ 2 / (t n : ℂ) ^ 2 = (((node n / t n) ^ 2 : ℝ) : ℂ) * (1 + e n) *
        (1 - z ^ 2 / (node n : ℂ) ^ 2) := by
      have := hden0 n
      simp only [he]
      push_cast
      field_simp
      ring
    have h1 : Real.exp (-(2 * ((node n - t n) ^ 2 + 1 / node n ^ 2))) ≤ (node n / t n) ^ 2 := by
      have h2 : Real.exp (-(|node n - t n| / node n)) ≤ node n / t n := by
        have h3 : t n / node n ≤ Real.exp (|node n - t n| / node n) := by
          refine le_trans ?_ (Real.add_one_le_exp _)
          rw [div_add_one hu.ne']
          gcongr
          linarith [neg_le_abs (node n - t n)]
        rw [Real.exp_neg]
        refine (inv_anti₀ (div_pos htn hu) h3).trans_eq ?_
        rw [inv_div]
      have h4 : |node n - t n| / node n ≤ (node n - t n) ^ 2 + 1 / node n ^ 2 := by
        have h5 := two_mul_le_add_sq |node n - t n| (1 / node n)
        rw [sq_abs, div_pow, one_pow, mul_one_div, mul_div_assoc] at h5
        have h6 : 0 ≤ |node n - t n| / node n := by positivity
        linarith
      refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h2 2)
      rw [← Real.exp_natCast_mul, Real.exp_le_exp]
      push_cast
      linarith
    have h7 : Real.exp (-(2 * ‖e n‖)) ≤ ‖1 + e n‖ := by
      have h8 : ‖e n‖ ≤ 1 / 2 := (he_le n).trans (hsmall n)
      have h9 : 1 - ‖e n‖ ≤ ‖1 + e n‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-e n)
        rwa [norm_one, norm_neg, sub_neg_eq_add] at this
      refine le_trans ?_ h9
      rw [Real.exp_neg]
      have h10 := Real.add_one_le_exp (2 * ‖e n‖)
      refine inv_le_of_inv_le₀ (by linarith) ?_
      refine le_trans ?_ h10
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith [norm_nonneg (e n)]
    rw [hid, norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity)]
    gcongr
  have hprod : ∀ M, Real.exp (-(2 * E) - 2 * (K * (D + S))) *
        ‖∏ n ∈ Finset.range M, (1 - z ^ 2 / (node n : ℂ) ^ 2)‖ ≤
      ‖∏ n ∈ Finset.range M, (1 - z ^ 2 / (t n : ℂ) ^ 2)‖ := fun M ↦ by
    have h1 := Finset.prod_le_prod₀ (s := Finset.range M) (fun _ _ ↦ by positivity)
      fun n _ ↦ hfac n
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum,
      ← Real.exp_add, ← norm_prod, ← norm_prod] at h1
    refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)) h1
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h2 : ∑ n ∈ Finset.range M, ((node n - t n) ^ 2 + 1 / node n ^ 2) ≤ E :=
      hEs.sum_le_tsum _ fun _ _ ↦ by positivity
    have h3 := hsum M
    linarith
  have h4z : 1 - 4 * z ^ 2 ≠ 0 ∧ ‖1 - 4 * z ^ 2‖ ≤ 5 * (N : ℝ) ^ 2 := by
    have h1 : ‖4 * z ^ 2‖ = 4 * (N : ℝ) ^ 2 := by rw [norm_mul, norm_pow, hz]; norm_num
    have h2 : 1 ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1'
    constructor
    · intro h
      rw [sub_eq_zero] at h
      rw [← h, norm_one] at h1
      linarith
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_one, h1]
      linarith
  have hlim := le_of_tendsto_of_tendsto'
    ((tendsto_prod_one_sub_sq_div_node h4z.1).norm.const_mul
      (Real.exp (-(2 * E) - 2 * (K * (D + S)))))
    (hasProd_zeroProd' ht z).tendsto_prod_nat.norm hprod
  refine le_trans ?_ hlim
  rw [norm_div]
  have h5 : Real.exp (Real.pi * |z.im|) / 6 / (5 * (N : ℝ) ^ 2) ≤
      ‖cos (Real.pi * z)‖ / ‖1 - 4 * z ^ 2‖ :=
    div_le_div₀ (norm_nonneg _) (exp_le_norm_cos hN1 hz) (norm_pos_iff.2 h4z.1) h4z.2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le)
  ring

end HBFunction
