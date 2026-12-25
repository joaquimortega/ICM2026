/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.TwistedProduct.Basic

/-!
# The size of `ψ_t`

For an admissible sequence `t`, `ψ_t(x) = O(1/(1 + x²))` on the real line and `ψ_t ∈ PW¹`: far
from the origin `ψ_t` is bounded by the product of a sequence close to the nodes `n + 3/2`, for
which this is in `HormanderBernhardsson/Product.lean`. On the circles `|z| = N`, `N` large,
`|ψ_t(z)| ≥ c e^{π |Im z|} / N²`: each factor is compared with the factor of the cosine.

The file gives also all the results of `HBFunction/TwistedProduct/Basic.lean`.

Module document: `blueprint/M02_TwistedProduct.md`.

## Implementation notes

In the lower bound on `|z| = N` the errors `e_n` are summed with `ab ≤ (a² + b²) / 2`, and they
are at most `1/2` by separating the finitely many `n` where `|n + 1/2 - t_n|` is not small.
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {t : ℕ → ℝ}

/-- Far from the origin, the factor of `ψ_t` is bounded by a multiple of the factor of the cosine
at a node `u`. -/
private lemma norm_factor_le {u τ : ℝ} (hu : 3 / 2 ≤ u) (hτ : 0 < τ) {z : ℂ}
    (hz : 2 * u ≤ ‖z‖) : 0 < ‖1 - z ^ 2 / (u : ℂ) ^ 2‖ ∧
      ‖1 - z ^ 2 / (τ : ℂ) ^ 2‖ ≤ 2 * u ^ 2 * (1 + 1 / τ ^ 2) * ‖1 - z ^ 2 / (u : ℂ) ^ 2‖ := by
  have h0 : 0 < u := by linarith
  have hz1 : 1 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hz2 : 2 * u ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hg1 : ‖z‖ ^ 2 / (2 * u ^ 2) ≤ ‖1 - z ^ 2 / (u : ℂ) ^ 2‖ := by
    have h2 := norm_sub_norm_le (z ^ 2 / (u : ℂ) ^ 2) 1
    rw [norm_sub_rev, norm_one, norm_div, norm_pow, norm_pow,
      Complex.norm_of_nonneg h0.le] at h2
    refine le_trans ?_ h2
    have h3 : 1 ≤ ‖z‖ ^ 2 / (2 * u ^ 2) := by
      rw [one_le_div (by positivity)]
      exact hz2
    have h4 : ‖z‖ ^ 2 / u ^ 2 = 2 * (‖z‖ ^ 2 / (2 * u ^ 2)) := by ring
    linarith
  have hf1 : ‖1 - z ^ 2 / (τ : ℂ) ^ 2‖ ≤ ‖z‖ ^ 2 * (1 + 1 / τ ^ 2) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_of_nonneg hτ.le, mul_add, mul_one,
      mul_one_div]
    gcongr
  refine ⟨lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hg1, hf1.trans ?_⟩
  calc ‖z‖ ^ 2 * (1 + 1 / τ ^ 2)
      = 2 * u ^ 2 * (1 + 1 / τ ^ 2) * (‖z‖ ^ 2 / (2 * u ^ 2)) := by field_simp
    _ ≤ _ := by gcongr

/-- Away from a disc, `ψ_t` is bounded by the product `ψ_{t'}` for a sequence `t' = node - δ` with
`δ` small, which differs from `t` only in finitely many terms. -/
private lemma exists_norm_le_small (ht : IsAdmissible t) :
    ∃ δ : ℕ → ℝ, Memℓp δ 2 ∧ (∀ n, |δ n| ≤ 1 / 4) ∧ ∃ R K : ℝ, 0 ≤ R ∧ 0 ≤ K ∧
      ∀ z : ℂ, R ≤ ‖z‖ → ‖zeroProd t z‖ ≤ K * ‖zeroProd (fun n ↦ node n - δ n) z‖ := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((tendsto_zero_iff_abs_tendsto_zero _).1
    (ht.tendsto_node_sub) |>.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℝ, δ = fun n ↦ if n < n₀ then 0 else node n - t n := ⟨_, rfl⟩
  have hδ2 : Memℓp δ 2 := by
    refine TauCeti.memℓp_two_iff_summable_sq.2
      ((ht.summable_sq_sub).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_)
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
    have h1 := (ht.hasProd_zeroProd z).tendsto_prod_nat.mul_const (∏ n ∈ Finset.range n₀, g n)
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
      ‖f n‖ ≤ 2 * node n ^ 2 * (1 + 1 / t n ^ 2) * ‖g n‖ := fun n hn ↦ by
    have hun : node n ≤ node n₀ := (strictMono_node (Finset.mem_range.1 hn)).le
    have h32 : 3 / 2 ≤ node n := by
      unfold node
      linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]
    exact norm_factor_le h32 (ht.pos n) (by linarith)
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
    (ht.differentiable_zeroProd.continuous.comp Complex.continuous_ofReal).continuousOn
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
  have hd := ht.differentiable_zeroProd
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

/-- The nodes `n + 3/2` are at distance at least `1/2` from the integers. -/
private lemma half_le_abs_node_sub (N n : ℕ) : 1 / 2 ≤ |node n - N| := by
  rcases le_or_gt N (n + 1) with h | h
  · have : (N : ℝ) ≤ n + 1 := by exact_mod_cast h
    unfold node
    exact le_trans (by linarith) (le_abs_self _)
  · have : (n : ℝ) + 2 ≤ N := by exact_mod_cast h
    unfold node
    exact le_trans (by linarith) (neg_le_abs _)

/-- The quotients `d_n / |u_n - N|` are uniformly small for `N` large, when `d_n → 0`. -/
private lemma exists_mul_abs_div_le_half {d : ℕ → ℝ} {B K : ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hdB : ∀ n, |d n| ≤ B) (hK : 0 < K) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ n, K * |d n| / |node n - N| ≤ 1 / 2 := by
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((tendsto_zero_iff_abs_tendsto_zero _).1 hd
    |>.eventually_le_const (show 0 < 1 / (4 * K) by positivity))
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (node n₁ + 2 * K * B)
  refine ⟨N₁, fun N hN n ↦ ?_⟩
  have hNN : node n₁ + 2 * K * B ≤ N := hN₁.trans (by exact_mod_cast hN)
  have hdist := half_le_abs_node_sub N n
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hdist)]
  rcases le_or_gt n₁ n with h | h
  · have h1 : K * |d n| ≤ K * (1 / (4 * K)) := mul_le_mul_of_nonneg_left (hn₁ n h) hK.le
    have h2 : K * (1 / (4 * K)) = 1 / 4 := by field_simp
    linarith
  · have h1 : K * |d n| ≤ K * B := mul_le_mul_of_nonneg_left (hdB n) hK.le
    have h2 : node n ≤ node n₁ := (strictMono_node h).le
    have h3 : 2 * K * B ≤ |node n - N| := le_trans (by linarith) (neg_le_abs _)
    linarith

/-- The relative error `e = (τ² - u²)/(u² - z²)` of a factor of `ψ_t` with respect to the factor of
the cosine at the node `u`, on the circle `|z| = N`. -/
private lemma norm_factor_error_le {u τ B N : ℝ} (hu : 1 ≤ u) (hτ : 0 < τ) (hB : |u - τ| ≤ B)
    (hN : 0 ≤ N) (huN : u ≠ N) {z : ℂ} (hz : ‖z‖ = N) :
    (u : ℂ) ^ 2 - z ^ 2 ≠ 0 ∧
      ‖((τ : ℂ) ^ 2 - (u : ℂ) ^ 2) / ((u : ℂ) ^ 2 - z ^ 2)‖ ≤ (2 + B) * |u - τ| / |u - N| := by
  have hu0 : 0 < u := by linarith
  have h0 : 0 < |u - N| := abs_pos.2 (sub_ne_zero.2 huN)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have hden : |u - N| * (u + N) ≤ ‖(u : ℂ) ^ 2 - z ^ 2‖ := by
    have h := abs_norm_sub_norm_le ((u : ℂ) ^ 2) (z ^ 2)
    rw [norm_pow, norm_pow, Complex.norm_of_nonneg hu0.le, hz, sq_sub_sq, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ u + N), mul_comm] at h
    exact h
  have hden0 : (u : ℂ) ^ 2 - z ^ 2 ≠ 0 :=
    norm_pos_iff.1 ((mul_pos h0 (by linarith : 0 < u + N)).trans_le hden)
  refine ⟨hden0, ?_⟩
  have hnum : ‖(τ : ℂ) ^ 2 - (u : ℂ) ^ 2‖ ≤ (2 + B) * |u - τ| * u := by
    have h1 : (τ : ℂ) ^ 2 - (u : ℂ) ^ 2 = ((τ ^ 2 - u ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_sub_sq, abs_mul, abs_sub_comm,
      abs_of_pos (by linarith : 0 < τ + u)]
    have h2 : τ + u ≤ (2 + B) * u := by
      have h3 := (abs_le.1 hB).1
      have h4 : B * 1 ≤ B * u := mul_le_mul_of_nonneg_left hu hB0
      linarith
    calc (τ + u) * |u - τ| ≤ (2 + B) * u * |u - τ| := by gcongr
      _ = (2 + B) * |u - τ| * u := by ring
  rw [norm_div, div_le_div_iff₀ (norm_pos_iff.2 hden0) h0]
  calc ‖(τ : ℂ) ^ 2 - (u : ℂ) ^ 2‖ * |u - N|
      ≤ (2 + B) * |u - τ| * u * |u - N| := by gcongr
    _ = (2 + B) * |u - τ| * (|u - N| * u) := by ring
    _ ≤ (2 + B) * |u - τ| * ‖(u : ℂ) ^ 2 - z ^ 2‖ := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hden) (by positivity)
      gcongr
      linarith

/-- The sum of `|d_n| / |u_n - N|` is bounded uniformly in `N`, when `d ∈ ℓ²`. -/
private lemma exists_sum_abs_div_le {d : ℕ → ℝ} (hd : Summable fun n ↦ d n ^ 2) :
    ∃ S : ℝ, ∀ N M : ℕ, ∑ n ∈ Finset.range M, |d n| / |node n - N| ≤ S := by
  have hhalf : Summable fun k : ℤ ↦ 1 / ((k : ℝ) + 1 / 2) ^ 2 := by
    have h := (Real.summable_one_div_int_add_rpow (1 / 2) 2).2 one_lt_two
    simpa only [Real.rpow_two, sq_abs] using h
  refine ⟨∑' n, d n ^ 2 + ∑' k : ℤ, 1 / ((k : ℝ) + 1 / 2) ^ 2, fun N M ↦ ?_⟩
  have h1 : ∀ n ∈ Finset.range M,
      |d n| / |node n - N| ≤ d n ^ 2 + 1 / (node n - N) ^ 2 := fun n _ ↦ by
    have h2 := two_mul_le_add_sq |d n| (1 / |node n - N|)
    rw [sq_abs, div_pow, one_pow, sq_abs, mul_one_div, mul_div_assoc] at h2
    have h3 : 0 ≤ |d n| / |node n - N| := by positivity
    linarith
  have h2 : ∑ n ∈ Finset.range M, 1 / (node n - N) ^ 2 ≤ ∑' k : ℤ, 1 / ((k : ℝ) + 1 / 2) ^ 2 := by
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
  rw [Finset.sum_add_distrib]
  exact add_le_add (hd.sum_le_tsum _ fun _ _ ↦ sq_nonneg _) h2

/-- `(u/τ)²` is at least `exp (-2 (d² + 1/u²))`, `d = u - τ`. -/
private lemma exp_le_sq_div {u τ : ℝ} (hu : 0 < u) (hτ : 0 < τ) :
    Real.exp (-(2 * ((u - τ) ^ 2 + 1 / u ^ 2))) ≤ (u / τ) ^ 2 := by
  have h2 : Real.exp (-(|u - τ| / u)) ≤ u / τ := by
    have h3 : τ / u ≤ Real.exp (|u - τ| / u) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [div_add_one hu.ne']
      gcongr
      linarith [neg_le_abs (u - τ)]
    rw [Real.exp_neg]
    refine (inv_anti₀ (div_pos hτ hu) h3).trans_eq ?_
    rw [inv_div]
  have h4 : |u - τ| / u ≤ (u - τ) ^ 2 + 1 / u ^ 2 := by
    have h5 := two_mul_le_add_sq |u - τ| (1 / u)
    rw [sq_abs, div_pow, one_pow, mul_one_div, mul_div_assoc] at h5
    have h6 : 0 ≤ |u - τ| / u := by positivity
    linarith
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h2 2)
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  push_cast
  linarith

/-- `‖1 + e‖ ≥ exp (-2 ‖e‖)` for `‖e‖ ≤ 1/2`. -/
private lemma exp_neg_two_mul_norm_le_norm_one_add {e : ℂ} (he : ‖e‖ ≤ 1 / 2) :
    Real.exp (-(2 * ‖e‖)) ≤ ‖1 + e‖ := by
  have h9 : 1 - ‖e‖ ≤ ‖1 + e‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-e)
    rwa [norm_one, norm_neg, sub_neg_eq_add] at this
  refine le_trans ?_ h9
  rw [Real.exp_neg]
  have h10 := Real.add_one_le_exp (2 * ‖e‖)
  refine inv_le_of_inv_le₀ (by linarith) (le_trans ?_ h10)
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith [norm_nonneg e]

/-- On the circles `|z| = N`, `N` large, the partial products of `ψ_t` are bounded below by a
multiple of those of the cosine. -/
private lemma exists_mul_norm_prod_node_le (ht : IsAdmissible t) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ z : ℂ, ‖z‖ = N → ∀ M : ℕ,
      c * ‖∏ n ∈ Finset.range M, (1 - z ^ 2 / (node n : ℂ) ^ 2)‖ ≤
        ‖∏ n ∈ Finset.range M, (1 - z ^ 2 / (t n : ℂ) ^ 2)‖ := by
  obtain ⟨B, hdB⟩ := ht.exists_abs_node_sub_le
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hdB 0)
  have hK0 : 0 < 2 + B := by linarith
  have hnode : ∀ n, 1 ≤ node n := fun n ↦ by
    unfold node
    linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]
  have hEs : Summable fun n ↦ (node n - t n) ^ 2 + 1 / node n ^ 2 := by
    refine ht.summable_sq_sub.add (summable_one_div_nat_add_one_sq.of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_)
    gcongr
    unfold node
    linarith
  set E := ∑' n, ((node n - t n) ^ 2 + 1 / node n ^ 2)
  obtain ⟨S, hS⟩ := exists_sum_abs_div_le ht.summable_sq_sub
  obtain ⟨N₁, hsmall⟩ := exists_mul_abs_div_le_half ht.tendsto_node_sub hdB hK0
  refine ⟨Real.exp (-(2 * E) - 2 * ((2 + B) * S)), Real.exp_pos _, N₁, fun N hN z hz M ↦ ?_⟩
  set e : ℕ → ℂ := fun n ↦
    ((t n : ℂ) ^ 2 - (node n : ℂ) ^ 2) / ((node n : ℂ) ^ 2 - z ^ 2) with he
  have herr : ∀ n, (node n : ℂ) ^ 2 - z ^ 2 ≠ 0 ∧
      ‖e n‖ ≤ (2 + B) * |node n - t n| / |node n - N| := fun n ↦ by
    have huN : node n ≠ N := fun h ↦ by
      have h2 := half_le_abs_node_sub N n
      rw [h, sub_self, abs_zero] at h2
      norm_num at h2
    exact norm_factor_error_le (hnode n) (ht.pos n) (hdB n) N.cast_nonneg huN hz
  have hsum : ∑ n ∈ Finset.range M, ‖e n‖ ≤ (2 + B) * S := by
    refine (Finset.sum_le_sum fun n _ ↦ (herr n).2).trans ?_
    simp only [mul_div_assoc]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hS N M) hK0.le
  have hfac : ∀ n, Real.exp (-(2 * ((node n - t n) ^ 2 + 1 / node n ^ 2))) *
        Real.exp (-(2 * ‖e n‖)) * ‖1 - z ^ 2 / (node n : ℂ) ^ 2‖ ≤
      ‖1 - z ^ 2 / (t n : ℂ) ^ 2‖ := fun n ↦ by
    have hu := node_pos n
    have htn := ht.pos n
    have huc := Complex.ofReal_ne_zero.2 hu.ne'
    have htc := Complex.ofReal_ne_zero.2 htn.ne'
    have hid : 1 - z ^ 2 / (t n : ℂ) ^ 2 = (((node n / t n) ^ 2 : ℝ) : ℂ) * (1 + e n) *
        (1 - z ^ 2 / (node n : ℂ) ^ 2) := by
      have := (herr n).1
      simp only [he]
      push_cast
      field_simp
      ring
    have h7 := exp_neg_two_mul_norm_le_norm_one_add ((herr n).2.trans (hsmall N hN n))
    rw [hid, norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity)]
    gcongr
    exact exp_le_sq_div hu htn
  have h1 := Finset.prod_le_prod₀ (s := Finset.range M) (fun _ _ ↦ by positivity)
    fun n _ ↦ hfac n
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum,
    ← Real.exp_add, ← norm_prod, ← norm_prod] at h1
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)) h1
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 : ∑ n ∈ Finset.range M, ((node n - t n) ^ 2 + 1 / node n ^ 2) ≤ E :=
    hEs.sum_le_tsum _ fun _ _ ↦ by positivity
  linarith

/-- The lower bound of `ψ_t` on the circles `|z| = N`. -/
theorem IsAdmissible.exists_le_norm_zeroProd (ht : IsAdmissible t) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z : ℂ, ‖z‖ = N →
      c * Real.exp (Real.pi * |z.im|) / N ^ 2 ≤ ‖zeroProd t z‖ := by
  obtain ⟨c, hc, N₁, h⟩ := exists_mul_norm_prod_node_le ht
  refine ⟨c / 30, by positivity, max N₁ 1, fun N hN z hz ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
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
    ((tendsto_prod_one_sub_sq_div_node h4z.1).norm.const_mul c)
    (ht.hasProd_zeroProd z).tendsto_prod_nat.norm (h N ((le_max_left _ _).trans hN) z hz)
  refine le_trans ?_ hlim
  rw [norm_div]
  have h5 : Real.exp (Real.pi * |z.im|) / 6 / (5 * (N : ℝ) ^ 2) ≤
      ‖cos (Real.pi * z)‖ / ‖1 - 4 * z ^ 2‖ :=
    div_le_div₀ (norm_nonneg _) (exp_le_norm_cos hN1 hz) (norm_pos_iff.2 h4z.1) h4z.2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5 hc.le)
  ring

end HBFunction
