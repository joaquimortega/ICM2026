/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Defs
public import HormanderBernhardsson.Product

/-!
# The products `Φ` and `ψ_t`: convergence, zeros, logarithmic derivative

The series `L_t(1)` and the product `Φ` of an admissible sequence converge in the order of `ℕ`, `Φ`
is entire and real on the real line, its zeros are `t_0, -t_1, t_2, …` and they are simple, and
`ψ_t(z) = Φ(z) Φ(-z)`. The logarithmic derivative of `Φ` is the sum of the simple fractions, and
this gives the formula for `Θ_t`.

The first part has general lemmas: a sum or product in the order of `ℕ` converges if the series or
product of the pairs `(2j, 2j+1)` of terms converges and the terms tend to `0`, resp. `1`.

Reference: Section 5 of the survey; Bondarenko, Ortega-Cerdà, Radchenko and Seip,
*The Hörmander–Bernhardsson extremal function*, arXiv 2504.05205.

Module document: `blueprint/M02_TwistedProduct.md`.

## Implementation notes

The zeros of `Φ` are found by applying `tprod_one_add_ne_zero_of_summable` to the product of the
pairs, without splitting off a tail.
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

/-- The distances of an admissible sequence to the nodes are square summable. -/
lemma IsAdmissible.summable_sq_sub (ht : IsAdmissible t) :
    Summable fun n ↦ (node n - t n) ^ 2 :=
  TauCeti.memℓp_two_iff_summable_sq.1 ht.2.2

/-- An admissible sequence gets close to the nodes. -/
lemma IsAdmissible.tendsto_node_sub (ht : IsAdmissible t) :
    Tendsto (fun n ↦ node n - t n) atTop (𝓝 0) := by
  have h := ht.summable_sq_sub.tendsto_atTop_zero.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h

/-- The terms of an admissible sequence are positive. -/
theorem IsAdmissible.pos (ht : IsAdmissible t) (n : ℕ) : 0 < t n :=
  ht.2.1.trans_le (ht.1.monotone n.zero_le)

/-- An admissible sequence tends to infinity. -/
theorem IsAdmissible.tendsto_atTop (ht : IsAdmissible t) : Tendsto t atTop atTop := by
  refine tendsto_atTop_of_memℓp ?_
  have e : (fun n ↦ t n - node n) = -fun n ↦ node n - t n := by
    funext n
    simp
  rw [e]
  exact ht.2.2.neg

/-- The distances of an admissible sequence to the nodes are bounded. -/
lemma IsAdmissible.exists_abs_node_sub_le (ht : IsAdmissible t) :
    ∃ B : ℝ, ∀ n, |node n - t n| ≤ B := by
  refine ⟨1 + ∑' n, (node n - t n) ^ 2, fun n ↦ ?_⟩
  have h1 : (node n - t n) ^ 2 ≤ ∑' n, (node n - t n) ^ 2 :=
    ht.summable_sq_sub.le_tsum n fun _ _ ↦ sq_nonneg _
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- An admissible sequence grows at least linearly. -/
theorem IsAdmissible.exists_mul_le (ht : IsAdmissible t) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (n + 1) ≤ t n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((ht.tendsto_node_sub).eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num))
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

/-- The series `∑ 1/(n+1)²` converges. -/
lemma summable_one_div_nat_add_one_sq : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
  simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)

private lemma exists_norm_pair_le (ht : IsAdmissible t) :
    ∃ K : ℝ, ∀ j : ℕ, ‖pairA t j‖ ≤ K * (1 / ((j : ℝ) + 1) ^ 2) ∧
      ‖pairB t j‖ ≤ K * (1 / ((j : ℝ) + 1) ^ 2) := by
  obtain ⟨c, hc, hct⟩ := ht.exists_mul_le
  obtain ⟨B, hd⟩ := ht.exists_abs_node_sub_le
  have hB : 0 ≤ B := (abs_nonneg _).trans (hd 0)
  refine ⟨(1 + 2 * B + 1) / c ^ 2, fun j ↦ ?_⟩
  have h0 := ht.pos (2 * j)
  have h1 := ht.pos (2 * j + 1)
  have hl : ∀ n, j ≤ n → c * ((j : ℝ) + 1) ≤ t n := fun n hn ↦ by
    refine le_trans ?_ (hct n)
    gcongr
  have hprod : (c * ((j : ℝ) + 1)) ^ 2 ≤ t (2 * j) * t (2 * j + 1) := by
    rw [sq]
    exact mul_le_mul (hl _ (by lia)) (hl _ (by lia)) (by positivity) h0.le
  have key : ∀ x : ℝ, x ≤ 1 + 2 * B + 1 →
      x / (t (2 * j) * t (2 * j + 1)) ≤ (1 + 2 * B + 1) / c ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) := by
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
  exact (summable_one_div_nat_add_one_sq.mul_left K).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun j ↦ (hK j).1

private lemma summable_norm_pairB (ht : IsAdmissible t) : Summable fun j ↦ ‖pairB t j‖ := by
  obtain ⟨K, hK⟩ := exists_norm_pair_le ht
  exact (summable_one_div_nat_add_one_sq.mul_left K).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun j ↦ (hK j).2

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

/-- `Φ` is an entire function. -/
theorem IsAdmissible.differentiable_twistedProd (ht : IsAdmissible t) :
    Differentiable ℂ (twistedProd t) := by
  rw [twistedProd_eq_quad ht]
  exact differentiable_quad (summable_norm_pairA ht) (summable_norm_pairB ht)

/-- `Φ(0) = 1`. -/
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

/-- The zeros of `Φ` are real. -/
theorem IsAdmissible.twistedProd_ne_zero_of_im (ht : IsAdmissible t) {z : ℂ} (hz : z.im ≠ 0) :
    twistedProd t z ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (ht.twistedProd_eq_zero_iff z).1 h
  refine hz (hn ▸ ?_)
  rcases neg_one_pow_eq_or ℂ n with h | h <;> simp [h]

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
  refine (summable_one_div_nat_add_one_sq.mul_left (1 / c ^ 2)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  rw [div_mul_div_comm, one_mul, ← mul_pow]
  gcongr
  exact hct n

/-- The product `ψ_t` converges. -/
lemma IsAdmissible.hasProd_zeroProd (ht : IsAdmissible t) (z : ℂ) :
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
  refine tendsto_nhds_unique (ht.hasProd_zeroProd z).tendsto_prod_nat ?_
  have h := (hasProd_conditional_nat_iff.1 (ht.hasProd_twistedProd z)).mul
    (hasProd_conditional_nat_iff.1 (ht.hasProd_twistedProd (-z)))
  refine h.congr fun N ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have h1 : ((-1 : ℂ) ^ (n + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination (-(z ^ 2 / (t n : ℂ) ^ 2)) * h1

/-- `ψ_t` has the form of the extremal functions, with zeros `±t_n`. -/
theorem IsAdmissible.hasForm_zeroProd (ht : IsAdmissible t) : HasForm (zeroProd t) t :=
  ⟨ht.2.1, ht.1, ht.hasProd_zeroProd⟩

/-- `t` is the sequence of the positive zeros of `ψ_t`. -/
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

/-- The logarithmic derivatives of the products of the pairs of factors are summable. -/
private lemma summable_logDeriv_pair (ht : IsAdmissible t) (z : ℂ) :
    Summable fun j ↦ logDeriv (fun w ↦ 1 + (w * pairA t j - w ^ 2 * pairB t j)) z := by
  set P : ℕ → ℂ → ℂ := fun j w ↦ 1 + (w * pairA t j - w ^ 2 * pairB t j)
  have hder : ∀ j, deriv (P j) z = pairA t j - 2 * z * pairB t j := fun j ↦ by
    have h : HasDerivAt (P j) (1 * pairA t j - (2 : ℕ) * z ^ (2 - 1) * pairB t j) z :=
      (((hasDerivAt_id z).mul_const _).sub ((hasDerivAt_pow 2 z).mul_const _)).const_add 1
    rw [h.deriv, one_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hsa := summable_norm_pairA ht
  have hsb := summable_norm_pairB ht
  have h1 : Tendsto (fun j ↦ P j z) atTop (𝓝 1) := by
    simpa using (tendsto_zero_iff_norm_tendsto_zero.2
      (summable_norm_quad hsa hsb z).tendsto_atTop_zero).const_add 1
  have h2 : ∀ᶠ j in atTop, 1 / 2 ≤ ‖P j z‖ := h1.norm.eventually_const_le (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun j ↦ 2 * (‖pairA t j‖ + ‖2 * z‖ * ‖pairB t j‖))
    ((hsa.add (hsb.mul_left _)).mul_left 2) ?_
  filter_upwards [h2] with j hj
  rw [logDeriv_apply, hder, norm_div, div_le_iff₀ (by linarith)]
  have h3 : ‖pairA t j - 2 * z * pairB t j‖ ≤ ‖pairA t j‖ + ‖2 * z‖ * ‖pairB t j‖ :=
    (norm_sub_le _ _).trans_eq (by rw [norm_mul (2 * z)])
  have h4 : 0 ≤ ‖pairA t j‖ + ‖2 * z‖ * ‖pairB t j‖ := by positivity
  nlinarith

/-- The logarithmic derivative of the product of a pair of factors is the sum of the two simple
fractions. -/
private lemma logDeriv_pair (ht : IsAdmissible t) {z : ℂ} (hfac : ∀ n, z ≠ (-1) ^ n * t n)
    (j : ℕ) : logDeriv (fun w ↦ 1 + (w * pairA t j - w ^ 2 * pairB t j)) z =
      1 / (z - (-1) ^ (2 * j) * t (2 * j)) + 1 / (z - (-1) ^ (2 * j + 1) * t (2 * j + 1)) := by
  have e0 : (-1 : ℂ) ^ (2 * j) * t (2 * j) = t (2 * j) := by
    rw [pow_mul, neg_one_sq, one_pow, one_mul]
  have e1 : (-1 : ℂ) ^ (2 * j + 1) * t (2 * j + 1) = -t (2 * j + 1) := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul]
  have h0 : z - t (2 * j) ≠ 0 := sub_ne_zero.2 (e0 ▸ hfac (2 * j))
  have h1 : z + t (2 * j + 1) ≠ 0 := by
    rw [← sub_neg_eq_add]
    exact sub_ne_zero.2 (e1 ▸ hfac (2 * j + 1))
  have hs := Complex.ofReal_ne_zero.2 (ht.pos (2 * j)).ne'
  have hr := Complex.ofReal_ne_zero.2 (ht.pos (2 * j + 1)).ne'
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
  rw [e0, e1, sub_neg_eq_add, funext fun w ↦ pair_eq ht w j]
  refine (logDeriv_mul (f := fun w ↦ 1 - w / (t (2 * j) : ℂ))
    (g := fun w ↦ 1 + w / (t (2 * j + 1) : ℂ)) z h2 h3 d0.differentiableAt
    d1.differentiableAt).trans ?_
  rw [logDeriv_apply, logDeriv_apply, d0.deriv, d1.deriv]
  have h4 : (t (2 * j) : ℂ) - z ≠ 0 := fun h ↦ h0 (by linear_combination -h)
  have h5 : (t (2 * j + 1) : ℂ) + z ≠ 0 := by rwa [add_comm]
  rw [one_sub_div hs, one_add_div hr]
  field_simp
  ring

/-- The logarithmic derivative of `Φ` is the sum of the simple fractions at its zeros. -/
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
  have hm := summable_logDeriv_pair ht z
  have hprod : (fun w ↦ ∏' j, (1 + (w * pairA t j - w ^ 2 * pairB t j))) = twistedProd t :=
    (twistedProd_eq_quad ht).symm
  have hlog : logDeriv (twistedProd t) z =
      ∑' j, logDeriv (fun w ↦ 1 + (w * pairA t j - w ^ 2 * pairB t j)) z := by
    rw [← hprod]
    refine logDeriv_tprod_eq_tsum isOpen_univ (mem_univ z)
      (fun j ↦ pair_ne_zero ht (hfac _) (hfac _)) (fun j ↦ by fun_prop) hm
      ⟨_, hasProdLocallyUniformlyOn_quad (summable_norm_pairA ht) (summable_norm_pairB ht)⟩ ?_
    rw [congrFun hprod z]
    exact hz
  rw [← logDeriv_apply, hlog]
  exact hasSum_conditional_of_pairs (hm.hasSum.congr_fun fun j ↦ (logDeriv_pair ht hfac j).symm)
    (tendsto_one_div_sub_of_tendsto_norm hv z)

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

/-- `ψ_t` is an entire function. -/
lemma IsAdmissible.differentiable_zeroProd (ht : IsAdmissible t) :
    Differentiable ℂ (zeroProd t) := by
  rw [funext ht.zeroProd_eq]
  exact ht.differentiable_twistedProd.mul
    (ht.differentiable_twistedProd.comp differentiable_neg)

end HBFunction
