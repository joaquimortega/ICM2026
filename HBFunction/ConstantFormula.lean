/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.ZeroExpansion

/-!
# The formula `1/𝒞₁ = 2 + 4 ∑ (-1)^n (n + 1/2 - τ_n)`

The formula of p. 724 of the paper; the sum starts at `n = 1` there, and `τ` is indexed from `0`
here (`one_div_C₁_eq`).

The sums `∑ (-1)^n h_y(τ_n)` and `∑ (-1)^n h_y(n + 1/2)`, with `h_y(x) = y² x / (x² + y²)`, are
computed at `z = iy` from the quadratic equation and from the cotangent. The limit `y → ∞` of
their difference is taken on the pairs of consecutive terms, by dominated convergence.

Module document: `blueprint/M09_ConstantFormula.md`.
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {φ : ℂ → ℂ} {τ : ℕ → ℝ}

/-- The kernel `h_y(x) = y² x / (x² + y²)`. -/
private noncomputable def kern (y x : ℝ) : ℝ := y ^ 2 * x / (x ^ 2 + y ^ 2)

/-- The derivative of `h_y`. -/
private noncomputable def kern' (y x : ℝ) : ℝ :=
  y ^ 2 * (y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2

private theorem hasDerivAt_kern {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (kern y) (kern' y x) x := by
  have h : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have := ((hasDerivAt_id x).const_mul (y ^ 2)).fun_div
    (((hasDerivAt_id x).fun_pow 2).add_const (y ^ 2)) h
  refine this.congr_deriv ?_
  simp only [kern', id_eq]
  push_cast
  ring

private theorem hasDerivAt_kern' {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasDerivAt (kern' y) (2 * y ^ 2 * x * (x ^ 2 - 3 * y ^ 2) / (x ^ 2 + y ^ 2) ^ 3) x := by
  have h : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  have := ((((hasDerivAt_id x).fun_pow 2).const_sub (y ^ 2)).const_mul (y ^ 2)).fun_div
    ((((hasDerivAt_id x).fun_pow 2).add_const (y ^ 2)).fun_pow 2) (pow_ne_zero 2 h)
  refine this.congr_deriv ?_
  simp only [id_eq]
  push_cast
  field_simp
  ring

private theorem abs_kern'_le {y : ℝ} (hy : 0 < y) (x : ℝ) : |kern' y x| ≤ 1 := by
  have h : 0 < (x ^ 2 + y ^ 2) ^ 2 := by positivity
  rw [kern', abs_div, abs_of_pos h, div_le_one h, abs_mul, abs_of_pos (pow_pos hy 2)]
  have h1 : |y ^ 2 - x ^ 2| ≤ x ^ 2 + y ^ 2 :=
    abs_le.2 ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg x]⟩
  rw [sq (x ^ 2 + y ^ 2)]
  exact mul_le_mul (by nlinarith [sq_nonneg x]) h1 (abs_nonneg _) (by positivity)

private theorem abs_deriv_kern'_le {y x : ℝ} (hy : 0 < y) (hx : 0 < x) :
    |2 * y ^ 2 * x * (x ^ 2 - 3 * y ^ 2) / (x ^ 2 + y ^ 2) ^ 3| ≤ 6 / x := by
  have h : 0 < (x ^ 2 + y ^ 2) ^ 3 := by positivity
  have h1 : |x ^ 2 - 3 * y ^ 2| ≤ 3 * (x ^ 2 + y ^ 2) :=
    abs_le.2 ⟨by nlinarith [sq_nonneg x], by nlinarith [sq_nonneg x, sq_nonneg y]⟩
  have h2 : y ^ 2 * x ^ 2 ≤ (x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2) :=
    mul_le_mul (by nlinarith [sq_nonneg x]) (by nlinarith [sq_nonneg y]) (sq_nonneg _)
      (by positivity)
  rw [abs_div, abs_of_pos h, abs_mul, abs_of_pos (by positivity : 0 < 2 * y ^ 2 * x),
    div_le_div_iff₀ h hx]
  calc 2 * y ^ 2 * x * |x ^ 2 - 3 * y ^ 2| * x
      ≤ 2 * y ^ 2 * x * (3 * (x ^ 2 + y ^ 2)) * x := by gcongr
    _ = 6 * (y ^ 2 * x ^ 2) * (x ^ 2 + y ^ 2) := by ring
    _ ≤ 6 * ((x ^ 2 + y ^ 2) * (x ^ 2 + y ^ 2)) * (x ^ 2 + y ^ 2) := by gcongr
    _ = 6 * (x ^ 2 + y ^ 2) ^ 3 := by ring

private theorem abs_kern_sub_le {y : ℝ} (hy : 0 < y) (a b : ℝ) :
    |kern y a - kern y b| ≤ |a - b| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := kern y) (C := 1)
    (fun x _ ↦ (hasDerivAt_kern hy x).hasDerivWithinAt)
    (fun x _ ↦ abs_kern'_le hy x) (mem_univ b) (mem_univ a)
  simpa using this

/-- The second difference of `h_y`. -/
private theorem abs_kern_second_diff_le {y u d : ℝ} (hy : 0 < y) (hd : 0 ≤ d) (hu : d < u) :
    |(kern y u - kern y (u - d)) - (kern y (u + 1) - kern y (u + 1 - d))| ≤ 6 * d / (u - d) := by
  have hud : 0 < u - d := sub_pos.2 hu
  have h1 : ∀ v ∈ Ici u, ‖kern' y v - kern' y (v - d)‖ ≤ 6 * d / (u - d) := by
    intro v hv
    have := (convex_Ici (u - d)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := kern' y)
      (C := 6 / (u - d)) (fun x _ ↦ (hasDerivAt_kern' hy x).hasDerivWithinAt)
      (fun x hx ↦ (abs_deriv_kern'_le hy (hud.trans_le hx)).trans
        (div_le_div_of_nonneg_left (by norm_num) hud hx))
      (x := v - d) (y := v) (sub_le_sub_right (mem_Ici.1 hv) d)
      (mem_Ici.2 ((sub_le_self u hd).trans hv))
    rw [sub_sub_cancel, Real.norm_of_nonneg hd] at this
    exact this.trans_eq (by ring)
  have h2 := (convex_Ici u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun v ↦ kern y v - kern y (v - d)) (C := 6 * d / (u - d))
    (fun v _ ↦ ((hasDerivAt_kern hy v).sub
      ((hasDerivAt_kern hy (v - d)).comp_sub_const v d)).hasDerivWithinAt)
    h1 (x := u + 1) (y := u) (mem_Ici.2 (by linarith)) self_mem_Ici
  simpa using h2

private theorem tendsto_kern (x : ℝ) : Tendsto (fun y ↦ kern y x) atTop (𝓝 x) := by
  have h : Tendsto (fun y : ℝ ↦ x - x ^ 3 / (x ^ 2 + y ^ 2)) atTop (𝓝 (x - 0)) :=
    tendsto_const_nhds.sub ((tendsto_atTop_add_const_left _ _
      (tendsto_pow_atTop two_ne_zero)).const_div_atTop _)
  rw [sub_zero] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun y hy ↦ ?_)
  have : x ^ 2 + y ^ 2 ≠ 0 := by positivity
  unfold kern
  field_simp
  ring

/-- Adding the logarithmic derivatives at `iy` and `-iy`. -/
private theorem hasSum_kern_of_logDeriv {v : ℕ → ℝ} {y : ℝ} (hy : 0 < y) {L L' : ℂ}
    (h : HasSum (fun n ↦ 1 / (I * y - (-1) ^ n * v n)) L (conditional ℕ))
    (h' : HasSum (fun n ↦ 1 / (-(I * y) - (-1) ^ n * v n)) L' (conditional ℕ)) :
    HasSum (fun n ↦ (((-1) ^ n * kern y (v n) : ℝ) : ℂ)) ((I * y) ^ 2 * (L + L') / 2)
      (conditional ℕ) := by
  refine (((h.add h').mul_left ((I * y) ^ 2)).div_const 2).congr_fun fun n ↦ ?_
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  have h1 : I * y - (-1) ^ n * v n ≠ 0 := fun h ↦ by
    have := congrArg im h
    rcases neg_one_pow_eq_or ℂ n with e | e <;> simp [e, hy.ne'] at this
  have h2 : -(I * y) - (-1) ^ n * v n ≠ 0 := fun h ↦ by
    have := congrArg im h
    rcases neg_one_pow_eq_or ℂ n with e | e <;> simp [e, hy.ne'] at this
  have h3 : ((v n : ℂ)) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
    have : (0 : ℝ) < v n ^ 2 + y ^ 2 := by positivity
    exact_mod_cast this.ne'
  have h4 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have h5 : (I * y - (-1) ^ n * v n) * (-(I * y) - (-1) ^ n * v n) =
      (v n : ℂ) ^ 2 + (y : ℂ) ^ 2 := by
    linear_combination (v n : ℂ) ^ 2 * h4 - (y : ℂ) ^ 2 * I_sq
  rw [div_add_div _ _ h1 h2, h5, mul_pow, I_sq, kern]
  push_cast
  field_simp
  ring

private theorem hasSum_kern_zeros (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {y : ℝ}
    (hy : 0 < y) :
    HasSum (fun n ↦ (-1) ^ n * kern y (τ n))
      (1 / (4 * C₁) * (1 - ((zeroProd τ (I * y))⁻¹).re)) (conditional ℕ) := by
  have ht := isAdmissible_of_isExtremal hφ hτ
  have hΦ : ∀ z : ℂ, z.im ≠ 0 → twistedProd τ z ≠ 0 := by
    intro z hz h
    obtain ⟨n, hn⟩ := (ht.twistedProd_eq_zero_iff z).1 h
    refine hz ?_
    rcases neg_one_pow_eq_or ℂ n with e | e <;> simp [hn, e]
  have h1 := hΦ (I * y) (by simpa using hy.ne')
  have h2 := hΦ (-(I * y)) (by simpa using hy.ne')
  have h := hasSum_kern_of_logDeriv hy (ht.hasSum_logDeriv_twistedProd h1)
    (ht.hasSum_logDeriv_twistedProd h2)
  have hq := quadraticEq_of_isExtremal hφ hτ (I * y)
  have hC : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 C₁_pos.ne'
  have hv : (I * y) ^ 2 * (deriv (twistedProd τ) (I * y) / twistedProd τ (I * y) +
        deriv (twistedProd τ) (-(I * y)) / twistedProd τ (-(I * y))) / 2 =
      ((1 / (4 * C₁) : ℝ) : ℂ) * (1 - (zeroProd τ (I * y))⁻¹) := by
    rw [ht.zeroProd_eq, div_add_div _ _ h1 h2, mul_div_assoc', mul_comm (twistedProd τ (I * y))
      (deriv _ _), hq]
    push_cast
    field_simp
    ring
  rw [hv] at h
  have h3 := h.map reCLM reCLM.continuous
  rw [reCLM_apply, re_ofReal_mul, sub_re, one_re] at h3
  exact h3

private theorem tendsto_inv_zeroProd (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    Tendsto (fun y : ℝ ↦ ((zeroProd τ (I * y))⁻¹).re) atTop (𝓝 0) := by
  have ht := isAdmissible_of_isExtremal hφ hτ
  have h : ∀ y : ℝ, 1 + y ^ 2 / τ 0 ^ 2 ≤ ‖zeroProd τ (I * y)‖ := by
    intro y
    have h1 := (ht.hasForm_zeroProd.2.2 (I * y)).norm
    have h2 : ∀ n, ‖1 - (I * y) ^ 2 / (τ n : ℂ) ^ 2‖ = 1 + y ^ 2 / τ n ^ 2 := by
      intro n
      have h3 : 1 - (I * y) ^ 2 / (τ n : ℂ) ^ 2 = ((1 + y ^ 2 / τ n ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, I_sq]
        push_cast
        ring
      rw [h3, norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [h2] at h1
    refine ge_of_tendsto h1.tendsto_prod_nat ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [Finset.prod_range_succ']
    refine le_mul_of_one_le_left (by positivity) ?_
    exact Finset.prod_induction _ (1 ≤ ·) (fun _ _ ↦ one_le_mul_of_one_le_of_one_le) le_rfl
      fun k _ ↦ le_add_of_nonneg_right (by positivity)
  have h1 : Tendsto (fun y : ℝ ↦ ‖zeroProd τ (I * y)‖) atTop atTop := by
    have h0 := ht.pos 0
    refine tendsto_atTop_mono h (tendsto_atTop_add_const_left _ _ ?_)
    exact (tendsto_pow_atTop two_ne_zero).atTop_div_const (pow_pos h0 2)
  have h2 : Tendsto (fun y : ℝ ↦ (zeroProd τ (I * y))⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact h1.inv_tendsto_atTop.congr fun y ↦ (norm_inv _).symm
  have h3 := (Complex.continuous_re.tendsto' 0 0 zero_re).comp h2
  exact h3

private theorem hasSum_kern_nodes {y : ℝ} (hy : 0 < y) :
    HasSum (fun n ↦ (-1) ^ n * kern y (node n))
      (-(y ^ 2 / 2 * (Real.pi / Real.cosh (Real.pi * y) - 1 / (1 / 4 + y ^ 2))))
      (conditional ℕ) := by
  have hmem : ∀ z : ℂ, z.im ≠ 0 → (z + 1 / 2) / 2 ∈ Complex.integerComplement := by
    rintro z hz ⟨k, hk⟩
    have := congrArg im hk
    simp at this
    exact hz (by linarith)
  have h1 := hmem (I * y) (by simpa using hy.ne')
  have h2 := hmem (-(I * y)) (by simpa using hy.ne')
  have h := hasSum_kern_of_logDeriv hy (hasSum_inv_sub_node h1) (hasSum_inv_sub_node h2)
  set A : ℂ := Real.pi * ((I * y + 1 / 2) / 2) with hA
  set B : ℂ := Real.pi * ((-(I * y) + 1 / 2) / 2) with hB
  have hAB : A + B = Real.pi / 2 := by
    rw [hA, hB]
    ring
  have hsub : A - B = ((Real.pi * y : ℝ) : ℂ) * I := by
    rw [hA, hB]
    push_cast
    ring
  have hprod : Complex.sin A * Complex.sin B = Real.cosh (Real.pi * y) / 2 := by
    have h3 := Complex.cos_sub A B
    have h4 := Complex.cos_add A B
    rw [hsub, Complex.cos_mul_I, ← ofReal_cosh] at h3
    rw [hAB, Complex.cos_pi_div_two] at h4
    linear_combination (-(1 / 2) : ℂ) * h3 + (1 / 2 : ℂ) * h4
  have hch : (Real.cosh (Real.pi * y) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.cosh_pos _).ne'
  have hsin : Complex.sin A * Complex.sin B ≠ 0 := by
    rw [hprod]
    exact div_ne_zero hch two_ne_zero
  have hcot : cot A + cot B = 2 / Real.cosh (Real.pi * y) := by
    have h3 : Complex.cos A * Complex.sin B + Complex.sin A * Complex.cos B = 1 := by
      rw [← Complex.sin_pi_div_two, ← hAB, Complex.sin_add]
      ring
    rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin,
      div_add_div _ _ (left_ne_zero_of_mul hsin) (right_ne_zero_of_mul hsin), h3, hprod,
      one_div_div]
  have h5 : I * y + 1 / 2 ≠ 0 := fun h ↦ by
    have := congrArg re h
    simp at this
  have h6 : -(I * y) + 1 / 2 ≠ 0 := fun h ↦ by
    have := congrArg re h
    simp at this
  have h7 : 1 / (I * y + 1 / 2) + 1 / (-(I * y) + 1 / 2) =
      ((1 / (1 / 4 + y ^ 2) : ℝ) : ℂ) := by
    have h8 : (I * y + 1 / 2) * (-(I * y) + 1 / 2) = ((1 / 4 + y ^ 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination (-(y : ℂ) ^ 2) * I_sq
    rw [div_add_div _ _ h5 h6, h8]
    push_cast
    ring
  have hv : (I * y) ^ 2 * (Real.pi / 2 * cot A - 1 / (I * y + 1 / 2) +
        (Real.pi / 2 * cot B - 1 / (-(I * y) + 1 / 2))) / 2 =
      ((-(y ^ 2 / 2 * (Real.pi / Real.cosh (Real.pi * y) - 1 / (1 / 4 + y ^ 2))) : ℝ) : ℂ) := by
    have h8 : Real.pi / 2 * cot A - 1 / (I * y + 1 / 2) +
          (Real.pi / 2 * cot B - 1 / (-(I * y) + 1 / 2)) =
        Real.pi / 2 * (cot A + cot B) - (1 / (I * y + 1 / 2) + 1 / (-(I * y) + 1 / 2)) := by
      ring
    rw [h8, hcot, h7, mul_pow, I_sq]
    push_cast
    ring
  rw [hv] at h
  have h3 := h.map reCLM reCLM.continuous
  rw [reCLM_apply, ofReal_re] at h3
  exact h3

private theorem tendsto_value_nodes :
    Tendsto (fun y : ℝ ↦
      -(y ^ 2 / 2 * (Real.pi / Real.cosh (Real.pi * y) - 1 / (1 / 4 + y ^ 2)))) atTop
      (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun y : ℝ ↦ y ^ 2 / Real.cosh (Real.pi * y)) atTop (𝓝 0) := by
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop Real.pi_pos)
    have h3 := h2.const_mul (2 / Real.pi ^ 2)
    rw [mul_zero] at h3
    refine squeeze_zero' (Eventually.of_forall fun y ↦
      div_nonneg (sq_nonneg y) (Real.cosh_pos _).le) (Eventually.of_forall fun y ↦ ?_) h3
    have h4 : Real.exp (Real.pi * y) / 2 ≤ Real.cosh (Real.pi * y) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(Real.pi * y))]
    have h5 : y ^ 2 / Real.cosh (Real.pi * y) ≤ y ^ 2 / (Real.exp (Real.pi * y) / 2) :=
      div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) h4
    refine h5.trans_eq ?_
    have := Real.pi_ne_zero
    rw [Function.comp_apply, id_eq, Real.exp_neg]
    field_simp
  have h6 : Tendsto (fun y : ℝ ↦ (1 / 4) / (1 / 4 + y ^ 2)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)).const_div_atTop _
  have h7 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h6).sub (h1.const_mul Real.pi)
  have h8 := h7.div_const 2
  rw [mul_zero, sub_zero, sub_zero] at h8
  refine h8.congr fun y ↦ ?_
  have : (1 / 4 : ℝ) + y ^ 2 ≠ 0 := by positivity
  have := (Real.cosh_pos (Real.pi * y)).ne'
  field_simp
  ring

/-- The differences `h_y(n + 1/2) - h_y(τ_n)` of consecutive indices are `O(1/n²)`, uniformly in
`y`. -/
private theorem abs_kern_pair_le (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {K : ℝ}
    (hK1 : ∀ n, node n - τ n ≤ K / node n)
    (hK2 : ∀ n, (node n - τ n) - (node (n + 1) - τ (n + 1)) ≤ K / node n ^ 2) {y : ℝ}
    (hy : 0 < y) (n : ℕ) :
    |(kern y (node n) - kern y (τ n)) - (kern y (node (n + 1)) - kern y (τ (n + 1)))| ≤
      7 * K * (1 / ((n : ℝ) + 1) ^ 2) := by
  obtain ⟨hpos, hanti, -⟩ := node_sub_zero hφ hτ
  set d : ℕ → ℝ := fun n ↦ node n - τ n with hd
  have hdτ : ∀ n, τ n = node n - d n := fun n ↦ by simp [hd]
  have hnode : node (n + 1) = node n + 1 := by
    rw [node, node]
    push_cast
    ring
  have hnode1 : (n : ℝ) + 1 ≤ node n := by
    rw [node]
    linarith
  have hK0 : 0 ≤ K := by
    have := (hpos 0).le.trans (hK1 0)
    exact (div_nonneg_iff.1 this).elim (·.1) fun h ↦ absurd h.2 (node_pos 0).not_ge
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hτn := add_one_lt_tau hφ hτ n
  have hdn : d n < node n := by
    rw [hdτ] at hτn
    linarith
  have h1 := abs_kern_second_diff_le hy (hpos n).le hdn
  have h2 := abs_kern_sub_le hy (node n + 1 - d n) (node n + 1 - d (n + 1))
  have h3 : |node n + 1 - d n - (node n + 1 - d (n + 1))| = d n - d (n + 1) := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.2 (hanti n.lt_succ_self).le
  rw [h3] at h2
  have h4 : (kern y (node n) - kern y (τ n)) - (kern y (node (n + 1)) - kern y (τ (n + 1))) =
      ((kern y (node n) - kern y (node n - d n)) -
        (kern y (node n + 1) - kern y (node n + 1 - d n))) -
      (kern y (node n + 1 - d n) - kern y (node n + 1 - d (n + 1))) := by
    simp only [hdτ, hnode]
    ring
  have h5 : 6 * d n / (node n - d n) ≤ 6 * K * (1 / ((n : ℝ) + 1) ^ 2) := by
    rw [← hdτ]
    have h6 : d n ≤ K / ((n : ℝ) + 1) :=
      (hK1 n).trans (div_le_div_of_nonneg_left hK0 hn hnode1)
    calc 6 * d n / τ n ≤ 6 * (K / ((n : ℝ) + 1)) / ((n : ℝ) + 1) :=
          div_le_div₀ (by positivity) (by linarith) hn hτn.le
      _ = _ := by field_simp
  have h6 : d n - d (n + 1) ≤ K * (1 / ((n : ℝ) + 1) ^ 2) := by
    rw [mul_one_div]
    exact (hK2 n).trans (div_le_div_of_nonneg_left hK0 (pow_pos hn 2)
      (pow_le_pow_left₀ hn.le hnode1 2))
  rw [h4]
  refine (abs_sub _ _).trans ?_
  linarith

/-- The sum of the pairs of the differences `h_y(n + 1/2) - h_y(τ_n)`. -/
private theorem hasSum_kern_pairs (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {y : ℝ} (hy : 0 < y)
    (hs : Summable fun j ↦ (kern y (node (2 * j)) - kern y (τ (2 * j))) -
      (kern y (node (2 * j + 1)) - kern y (τ (2 * j + 1)))) :
    HasSum (fun j ↦ (kern y (node (2 * j)) - kern y (τ (2 * j))) -
        (kern y (node (2 * j + 1)) - kern y (τ (2 * j + 1))))
      (-(y ^ 2 / 2 * (Real.pi / Real.cosh (Real.pi * y) - 1 / (1 / 4 + y ^ 2))) -
        1 / (4 * C₁) * (1 - ((zeroProd τ (I * y))⁻¹).re)) := by
  refine hs.hasSum_iff_tendsto_nat.2 ?_
  have h1 := (hasSum_kern_nodes hy).sub (hasSum_kern_zeros hφ hτ hy)
  rw [hasSum_conditional_nat_iff] at h1
  refine (h1.comp (tendsto_id.const_mul_atTop' two_pos)).congr fun M ↦ ?_
  simp only [Function.comp_apply, id_eq]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih,
      Finset.sum_range_succ _ M, pow_succ, pow_mul, neg_one_sq, one_pow]
    ring

/-- `1/𝒞₁ = 2 + 4 ∑ (-1)^n (n + 1/2 - τ_n)`; the series converges in the order of `ℕ`. -/
theorem one_div_C₁_eq (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    Summable (fun n ↦ (-1) ^ (n + 1) * (node n - τ n)) (conditional ℕ) ∧
      1 / C₁ = 2 + 4 * ∑'[conditional ℕ] n, (-1) ^ (n + 1) * (node n - τ n) := by
  obtain ⟨hpos, hanti, K, hK1, hK2⟩ := node_sub_zero hφ hτ
  set d : ℕ → ℝ := fun n ↦ node n - τ n
  set b : ℝ → ℕ → ℝ := fun y n ↦ kern y (node n) - kern y (τ n)
  have hbound : ∀ y, 0 < y → ∀ n : ℕ, |b y n - b y (n + 1)| ≤ 7 * K * (1 / ((n : ℝ) + 1) ^ 2) :=
    fun y hy n ↦ abs_kern_pair_le hφ hτ hK1 hK2 hy n
  have hsq : Summable fun j : ℕ ↦ 7 * K * (1 / (((2 * j : ℕ) : ℝ) + 1) ^ 2) := by
    have h1 : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      simpa using this
    exact (h1.comp_injective (mul_right_injective₀ two_ne_zero)).mul_left _
  have hval : ∀ y, 0 < y → ∑' j, (b y (2 * j) - b y (2 * j + 1)) =
      -(y ^ 2 / 2 * (Real.pi / Real.cosh (Real.pi * y) - 1 / (1 / 4 + y ^ 2))) -
        1 / (4 * C₁) * (1 - ((zeroProd τ (I * y))⁻¹).re) := fun y hy ↦
    (hasSum_kern_pairs hφ hτ hy
      (Summable.of_norm_bounded hsq fun j ↦ hbound y hy (2 * j))).tsum_eq
  -- the limit `y → ∞`, term by term and for the value
  have hlim : Tendsto (fun y ↦ ∑' j, (b y (2 * j) - b y (2 * j + 1))) atTop
      (𝓝 (∑' j, (d (2 * j) - d (2 * j + 1)))) := by
    have h1 : ∀ n, Tendsto (fun y ↦ b y n) atTop (𝓝 (d n)) := fun n ↦
      (tendsto_kern _).sub (tendsto_kern _)
    refine tendsto_tsum_of_dominated_convergence hsq (fun j ↦ (h1 _).sub (h1 _)) ?_
    exact (eventually_gt_atTop 0).mono fun y hy j ↦ hbound y hy (2 * j)
  have hsum : ∑' j, (d (2 * j) - d (2 * j + 1)) = 1 / 2 - 1 / (4 * C₁) := by
    refine tendsto_nhds_unique hlim ?_
    have h1 := tendsto_value_nodes.sub
      (((tendsto_inv_zeroProd hφ hτ).const_sub 1).const_mul (1 / (4 * C₁)))
    rw [sub_zero, mul_one] at h1
    exact h1.congr' ((eventually_gt_atTop 0).mono fun y hy ↦ (hval y hy).symm)
  -- the series of `d`
  have hnode1 : ∀ n : ℕ, (n : ℝ) + 1 ≤ node n := fun n ↦ by
    rw [node]
    linarith
  have hK0 : 0 ≤ K := by
    have := (hpos 0).le.trans (hK1 0)
    exact (div_nonneg_iff.1 this).elim (·.1) fun h ↦ absurd h.2 (node_pos 0).not_ge
  have hdpair : Summable fun j ↦ d (2 * j) - d (2 * j + 1) := by
    refine Summable.of_norm_bounded hsq fun j ↦ ?_
    have hn : (0 : ℝ) < ((2 * j : ℕ) : ℝ) + 1 := by positivity
    rw [Real.norm_of_nonneg (sub_nonneg.2 (hanti (2 * j).lt_succ_self).le)]
    have h1 : d (2 * j) - d (2 * j + 1) ≤ K * (1 / (((2 * j : ℕ) : ℝ) + 1) ^ 2) := by
      rw [mul_one_div]
      exact (hK2 _).trans (div_le_div_of_nonneg_left hK0 (pow_pos hn 2)
        (pow_le_pow_left₀ hn.le (hnode1 _) 2))
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith
  have hd0 : Tendsto d atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hpos n).le) hK1 (tendsto_node_atTop.const_div_atTop K)
  have hfin : HasSum (fun n ↦ (-1) ^ (n + 1) * d n) (-(1 / 2 - 1 / (4 * C₁)))
      (conditional ℕ) := by
    rw [← hsum]
    refine (hasSum_alternating_of_pairs hdpair.hasSum hd0).neg.congr_fun fun n ↦ ?_
    rw [pow_succ, mul_neg_one, neg_mul]
  refine ⟨hfin.summable, ?_⟩
  change 1 / C₁ = 2 + 4 * ∑'[conditional ℕ] n, (-1) ^ (n + 1) * d n
  rw [hfin.tsum_eq]
  ring

end HBFunction
