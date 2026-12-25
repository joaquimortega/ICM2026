/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Characterization
public import HBFunction.LogDeriv
public import HBFunction.Commutation

/-!
# The differential equations of `Φ` and `φ₁`, and the Taylor coefficients

## Implementation notes

The limit `S' → 0` of `S = Φ'/Φ` on the imaginary axis needs the limit of `S` uniformly near the
axis. So the limit of `S` is proved here in the upper part of the strip `|Re z| ≤ 1`
(`tendsto_logDeriv_strip`), and Cauchy's estimate on discs of radius `1` gives the one of `S'`.
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {φ : ℂ → ℂ} {τ : ℕ → ℝ}

/-- Removable singularities: if the zeros of `g` are simple and `f` vanishes at them, then
`f = g M` with `M` entire. -/
private theorem exists_entire_eq_mul {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hs : ∀ z, g z = 0 → deriv g z ≠ 0) (h0 : ∀ z, g z = 0 → f z = 0) :
    ∃ M : ℂ → ℂ, Differentiable ℂ M ∧ ∀ z, f z = g z * M z := by
  classical
  refine ⟨fun z ↦ if g z = 0 then deriv f z / deriv g z else f z / g z, fun ζ ↦ ?_, fun z ↦ ?_⟩
  swap
  · dsimp only
    split_ifs with h
    · rw [h, h0 z h, zero_mul]
    · rw [mul_div_cancel₀ _ h]
  by_cases hζ : g ζ = 0
  · have hdf : DifferentiableOn ℂ (dslope f ζ) univ :=
      (differentiableOn_dslope univ_mem).2 hf.differentiableOn
    have hdg : DifferentiableOn ℂ (dslope g ζ) univ :=
      (differentiableOn_dslope univ_mem).2 hg.differentiableOn
    have hne : dslope g ζ ζ ≠ 0 := by
      rw [dslope_same]
      exact hs ζ hζ
    have hev : ∀ᶠ z in 𝓝 ζ, dslope g ζ z ≠ 0 :=
      (hdg.differentiableAt univ_mem).continuousAt.eventually_ne hne
    have hq : DifferentiableAt ℂ (fun z ↦ dslope f ζ z / dslope g ζ z) ζ :=
      (hdf.differentiableAt univ_mem).div (hdg.differentiableAt univ_mem) hne
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    by_cases h : z = ζ
    · subst h
      simp [hζ]
    · rw [dslope_of_ne _ h, slope_def_field] at hz
      rw [dslope_of_ne _ h, dslope_of_ne _ h, slope_def_field, slope_def_field]
      rw [hζ, sub_zero] at hz
      have hgz : g z ≠ 0 := fun h' ↦ hz (by rw [h', zero_div])
      rw [ite_eq_right hgz, h0 ζ hζ, hζ, sub_zero, sub_zero,
        div_div_div_cancel_right₀ (sub_ne_zero.2 h)]
  · have hev : ∀ᶠ z in 𝓝 ζ, g z ≠ 0 := (hg ζ).continuousAt.eventually_ne hζ
    refine ((hf ζ).div (hg ζ) hζ).congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    rw [ite_eq_right hz]
    rfl

/-- The zeros of `φ₁` are close to the nodes. -/
private theorem abs_node_sub_le (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (n : ℕ) :
    |node n - τ n| ≤ 0.13 := by
  obtain ⟨hs, hle⟩ := theorem1_forall hφ hτ
  have h1 := hs.le_tsum n fun _ _ ↦ sq_nonneg _
  have h2 : |τ n - ((n : ℝ) + 1) - 1 / 2| ≤ 0.13 := by
    refine le_trans ?_ hle
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h1
  have h3 : node n - τ n = -(τ n - ((n : ℝ) + 1) - 1 / 2) := by
    rw [node]
    ring
  rwa [h3, abs_neg]

/-- The number `(-1)^n (n + 3/2) + 1/2` is an even integer of modulus `n + 1` or `n + 2`. -/
private theorem node_add_half (n : ℕ) :
    ∃ e : ℤ, (-1 : ℂ) ^ n * node n + 1 / 2 = 2 * e ∧
      ((Even n ∧ 2 * e = n + 2) ∨ (Odd n ∧ 2 * e = -(n + 1))) := by
  rcases Nat.even_or_odd n with h | h
  · obtain ⟨j, hj⟩ := h
    refine ⟨j + 1, ?_, Or.inl ⟨⟨j, hj⟩, by omega⟩⟩
    rw [Even.neg_one_pow ⟨j, hj⟩, node, hj]
    push_cast
    ring
  · obtain ⟨j, hj⟩ := h
    refine ⟨-(j + 1), ?_, Or.inr ⟨⟨j, hj⟩, by omega⟩⟩
    rw [Odd.neg_one_pow ⟨j, hj⟩, node, hj]
    push_cast
    ring

/-- The distance from the circles `|z + 1/2| = 2N + 1` to the nodes. -/
private theorem le_norm_sub_node (n N : ℕ) {z : ℂ} (hz : |‖z + 1 / 2‖ - (2 * N + 1)| ≤ 1 / 4) :
    (|(n : ℝ) - 2 * N| + 1) / 4 ≤ ‖z - (-1) ^ n * node n‖ ∧
      3 / 4 ≤ ‖z - (-1) ^ n * node n‖ := by
  obtain ⟨e, he, hn⟩ := node_add_half n
  have h1 : abs (‖z + 1 / 2‖ - |((2 * e : ℤ) : ℝ)|) ≤ ‖z - (-1) ^ n * node n‖ := by
    have h := abs_norm_sub_norm_le (z + 1 / 2) ((2 * e : ℤ) : ℂ)
    rw [Complex.norm_intCast] at h
    refine h.trans (le_of_eq (congrArg _ ?_))
    push_cast
    linear_combination he
  have h2 : (1 : ℝ) ≤ abs ((2 * N + 1) - |((2 * e : ℤ) : ℝ)|) ∧
      |(n : ℝ) - 2 * N| - 1 ≤ abs ((2 * N + 1) - |((2 * e : ℤ) : ℝ)|) := by
    have h : (1 : ℤ) ≤ abs ((2 * N + 1) - |2 * e|) ∧
        |(n : ℤ) - 2 * N| - 1 ≤ abs ((2 * N + 1) - |2 * e|) := by
      have h1 : (|2 * e| = n + 2 ∧ Even n) ∨ (|2 * e| = n + 1 ∧ Odd n) := by
        rcases hn with ⟨hp, h⟩ | ⟨hp, h⟩
        · exact Or.inl ⟨by rw [h, abs_of_nonneg (by positivity)], hp⟩
        · exact Or.inr ⟨by rw [h, abs_neg, abs_of_nonneg (by positivity)], hp⟩
      generalize |2 * e| = m at h1 ⊢
      have h2 := le_abs_self (2 * (N : ℤ) + 1 - m)
      have h3 := neg_le_abs (2 * (N : ℤ) + 1 - m)
      constructor
      · rcases h1 with ⟨h, ⟨j, hj⟩⟩ | ⟨h, ⟨j, hj⟩⟩ <;> omega
      · rw [sub_le_iff_le_add, abs_le]
        rcases h1 with ⟨h, -⟩ | ⟨h, -⟩ <;> constructor <;> omega
    exact_mod_cast h
  have h3 : abs ((2 * N + 1) - |((2 * e : ℤ) : ℝ)|) - 1 / 4 ≤ ‖z - (-1) ^ n * node n‖ := by
    have h := abs_sub_le (2 * (N : ℝ) + 1) ‖z + 1 / 2‖ |((2 * e : ℤ) : ℝ)|
    rw [abs_sub_comm] at hz
    linarith
  obtain ⟨h4, h5⟩ := h2
  have h6 : 3 / 4 ≤ ‖z - (-1) ^ n * node n‖ := by linarith
  refine ⟨?_, h6⟩
  rcases le_total |(n : ℝ) - 2 * N| 2 with _ | _ <;> linarith

/-- The cotangent is bounded on the annuli around the circles `|w| = 2N + 1`. -/
private theorem norm_cot_le {N : ℕ} (hN : 1 ≤ N) {w : ℂ} (hw : |‖w‖ - (2 * N + 1)| ≤ 1 / 4) :
    ‖cot (Real.pi * (w / 2))‖ ≤ 2 := by
  set x : ℂ := Real.pi * (w / 2) with hx
  set u : ℂ := exp (2 * I * x) with hu
  have hcot : cot x = I * (u + 1) / (u - 1) := by
    rw [cot_eq_cos_div_sin, cos, sin, hu]
    have h1 : exp (2 * I * x) = exp (x * I) * exp (x * I) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have h2 : exp (-x * I) = (exp (x * I))⁻¹ := by
      rw [← Complex.exp_neg, neg_mul]
    rw [h1, h2]
    have h3 := Complex.exp_ne_zero (x * I)
    generalize exp (x * I) = q at h3 ⊢
    have h4 : (q⁻¹ - q) * I / 2 = -((q * q - 1) * I) / (2 * q) := by
      field_simp
      ring
    have h5 : (q + q⁻¹) / 2 = (q * q + 1) / (2 * q) := by
      field_simp
    rw [h4, h5, div_div_div_cancel_right₀ (mul_ne_zero two_ne_zero h3), div_neg,
      ← div_div, div_right_comm, div_I]
    ring
  have hnu : ‖u‖ = Real.exp (-(Real.pi * w.im)) := by
    rw [hu, Complex.norm_exp, hx]
    congr 1
    simp
    ring
  rw [hcot, norm_div, norm_mul, norm_I, one_mul]
  have hpi := Real.pi_gt_three
  have key : ‖u + 1‖ ≤ 2 * ‖u - 1‖ → ‖u + 1‖ / ‖u - 1‖ ≤ 2 := fun h ↦
    div_le_of_le_mul₀ (norm_nonneg _) zero_le_two h
  apply key
  have ha : ‖u + 1‖ ≤ ‖u‖ + 1 := by simpa using norm_add_le u 1
  have hb : 1 - ‖u‖ ≤ ‖u - 1‖ := by
    rw [norm_sub_rev]
    simpa using norm_sub_norm_le (1 : ℂ) u
  have hc : ‖u‖ - 1 ≤ ‖u - 1‖ := by simpa using norm_sub_norm_le u 1
  have he : (4 : ℝ) ≤ Real.exp (Real.pi / 2) := by
    have h1 := Real.sum_le_exp_of_nonneg (x := Real.pi / 2) (by positivity) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    have h2 : (3 / 2 : ℝ) ≤ Real.pi / 2 := by linarith
    have h3 : (3 / 2 : ℝ) ^ 2 ≤ (Real.pi / 2) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    have h4 : (3 / 2 : ℝ) ^ 3 ≤ (Real.pi / 2) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
    linarith
  rcases le_or_gt (1 / 2) |w.im| with him | him
  · rcases le_abs'.1 him with h | h
    · have h4 : 4 ≤ ‖u‖ := by
        rw [hnu]
        exact he.trans (Real.exp_le_exp.2 (by nlinarith))
      linarith
    · have h4 : ‖u‖ ≤ 1 / 4 := by
        rw [hnu]
        have h5 : Real.exp (-(Real.pi * w.im)) ≤ (Real.exp (Real.pi / 2))⁻¹ := by
          rw [← Real.exp_neg]
          exact Real.exp_le_exp.2 (by nlinarith)
        refine h5.trans ?_
        rw [one_div]
        exact inv_anti₀ four_pos he
      linarith
  · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hw' := abs_le.1 hw
    have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]
      ring
    have him2 : w.im ^ 2 ≤ 1 / 4 := by
      have := abs_lt.1 him
      nlinarith
    have hre1 : |w.re| ≤ ‖w‖ := abs_re_le_norm w
    have hre2 : ‖w‖ - 1 / 10 ≤ |w.re| := by
      have h0 : (0 : ℝ) ≤ ‖w‖ - 1 / 10 := by linarith
      refine abs_le_abs_of_nonneg h0 le_rfl |>.trans' (le_abs_self _) |> fun _ ↦ ?_
      have h1 : (‖w‖ - 1 / 10) ^ 2 ≤ |w.re| ^ 2 := by
        rw [sq_abs]
        nlinarith
      exact le_of_sq_le_sq h1 (abs_nonneg _)
    set d : ℝ := |w.re| - (2 * N + 1) with hd
    have hd' : |d| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hcos : Real.cos (Real.pi * w.re) ≤ 0 := by
      have h1 : Real.cos (Real.pi * w.re) = Real.cos (Real.pi * |w.re|) := by
        rw [← Real.cos_abs, abs_mul, abs_of_pos Real.pi_pos]
      have h2 : Real.pi * |w.re| = (Real.pi * d + Real.pi) + N * (2 * Real.pi) := by
        rw [hd]
        ring
      rw [h1, h2, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, neg_nonpos]
      obtain ⟨_, _⟩ := abs_le.1 hd'
      exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
    have hure : u.re ≤ 0 := by
      have h1 : u.re = ‖u‖ * Real.cos (Real.pi * w.re) := by
        rw [hnu, hu, Complex.exp_re, hx]
        congr 2
        · simp
          ring
        · simp
          ring
      rw [h1]
      exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hcos
    have h1 : ‖u + 1‖ ≤ ‖u - 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        normSq_apply, normSq_apply]
      simp only [add_re, one_re, add_im, one_im, add_zero, sub_re, sub_im, sub_zero]
      nlinarith
    linarith [norm_nonneg (u - 1)]

/-- The logarithmic derivative of `Φ` as a cotangent plus an absolutely convergent series. -/
private theorem logDeriv_eq_cot_add (ht : IsAdmissible τ)
    {z : ℂ} (hz : twistedProd τ z ≠ 0) (hz' : (z + 1 / 2) / 2 ∈ Complex.integerComplement)
    (hs : Summable fun n ↦ ‖1 / (z - (-1) ^ n * τ n) - 1 / (z - (-1) ^ n * node n)‖) :
    deriv (twistedProd τ) z / twistedProd τ z =
      Real.pi / 2 * cot (Real.pi * ((z + 1 / 2) / 2)) - 1 / (z + 1 / 2) +
        ∑' n, (1 / (z - (-1) ^ n * τ n) - 1 / (z - (-1) ^ n * node n)) := by
  have h := (ht.hasSum_logDeriv_twistedProd hz).sub (hasSum_inv_sub_node hz')
  have h' := hs.of_norm.hasSum.tendsto_sum_nat
  rw [HasSum, conditional_filter_eq_map_range, tendsto_map'_iff] at h
  have := tendsto_nhds_unique h h'
  rw [← this]
  ring

private theorem norm_term_le {z x y : ℂ} {δ A B : ℝ} (hxy : ‖x - y‖ ≤ δ) (hA : 0 < A)
    (hB : 0 < B) (hx : A ≤ ‖z - x‖) (hy : B ≤ ‖z - y‖) :
    ‖1 / (z - x) - 1 / (z - y)‖ ≤ δ / (A * B) := by
  have h1 : z - x ≠ 0 := norm_pos_iff.1 (hA.trans_le hx)
  have h2 : z - y ≠ 0 := norm_pos_iff.1 (hB.trans_le hy)
  have h3 : 1 / (z - x) - 1 / (z - y) = (x - y) / ((z - x) * (z - y)) := by
    rw [div_sub_div _ _ h1 h2]
    ring
  rw [h3, norm_div, norm_mul]
  exact div_le_div₀ ((norm_nonneg _).trans hxy) hxy (mul_pos hA hB)
    (mul_le_mul hx hy hB.le (norm_nonneg _))

private theorem norm_zero_sub_node_le (hd : ∀ n, |node n - τ n| ≤ 0.13) (n : ℕ) :
    ‖(-1 : ℂ) ^ n * τ n - (-1) ^ n * node n‖ ≤ 0.13 := by
  rw [← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact hd n

/-- The logarithmic derivative of `Φ` is bounded on the annuli around `|z + 1/2| = 2N + 1`. -/
private theorem exists_logDeriv_le (ht : IsAdmissible τ) (hd : ∀ n, |node n - τ n| ≤ 0.13) :
    ∃ K : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ z : ℂ, |‖z + 1 / 2‖ - (2 * N + 1)| ≤ 1 / 4 →
      twistedProd τ z ≠ 0 ∧ ‖deriv (twistedProd τ) z / twistedProd τ z‖ ≤ K := by
  set g : ℤ → ℝ := fun k ↦ 1 / (|(k : ℝ)| + 1) ^ 2 with hg
  have hgs : Summable g := by
    have h : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      simpa using this
    refine Summable.of_nat_of_neg ?_ ?_ <;> simpa [hg] using h
  refine ⟨Real.pi / 2 * 2 + 1 + 5 * ∑' k, g k, fun N hN z hz ↦ ?_⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hv := fun n ↦ le_norm_sub_node n N hz
  have hzn : ∀ n : ℕ, ‖z - (-1) ^ n * node n‖ / 2 ≤ ‖z - (-1) ^ n * τ n‖ := by
    intro n
    have h1 := norm_sub_le_norm_sub_add_norm_sub z ((-1) ^ n * τ n) ((-1) ^ n * node n)
    have h2 := norm_zero_sub_node_le hd n
    linarith [(hv n).2]
  have hΦ : twistedProd τ z ≠ 0 := by
    rw [Ne, ht.twistedProd_eq_zero_iff]
    rintro ⟨n, hn⟩
    have h1 := hzn n
    rw [← hn, sub_self, norm_zero] at h1
    linarith [(hv n).2]
  refine ⟨hΦ, ?_⟩
  have hw := abs_le.1 hz
  have hz' : (z + 1 / 2) / 2 ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    have h1 : z + 1 / 2 = ((2 * k : ℤ) : ℂ) := by
      push_cast
      linear_combination (-2 : ℂ) * hk
    rw [h1, Complex.norm_intCast] at hz
    have h2 : (1 : ℤ) ≤ abs (|2 * k| - (2 * N + 1)) := by
      rw [le_abs]
      rcases abs_cases (2 * k) with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    have h3 : (1 : ℝ) ≤ abs (|((2 * k : ℤ) : ℝ)| - (2 * N + 1)) := by exact_mod_cast h2
    linarith
  have hterm : ∀ n : ℕ, ‖1 / (z - (-1) ^ n * τ n) - 1 / (z - (-1) ^ n * node n)‖ ≤
      5 * g ((n : ℤ) - (2 * N : ℕ)) := by
    intro n
    obtain ⟨h1, _⟩ := hv n
    set D : ℝ := |(n : ℝ) - 2 * N| + 1 with hD
    have hD0 : 0 < D := by positivity
    have h3 : g ((n : ℤ) - (2 * N : ℕ)) = 1 / D ^ 2 := by
      simp [hg, hD]
    rw [h3]
    refine (norm_term_le (A := D / 8) (B := D / 4) (norm_zero_sub_node_le hd n) (by positivity)
      (by positivity) (by linarith [hzn n]) h1).trans (le_of_eq_of_le
      (b := (4.16 : ℝ) * (1 / D ^ 2)) ?_ ?_)
    · field_simp
      ring
    · exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hinj : Function.Injective fun n : ℕ ↦ (n : ℤ) - (2 * N : ℕ) := fun a b h ↦ by
    simpa using h
  have hgs' : Summable fun n : ℕ ↦ 5 * g ((n : ℤ) - (2 * N : ℕ)) :=
    (hgs.comp_injective hinj).mul_left 5
  have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgs'
  have hD : ‖∑' n, (1 / (z - (-1) ^ n * τ n) - 1 / (z - (-1) ^ n * node n))‖ ≤
      5 * ∑' k, g k := by
    refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hterm hgs').trans ?_)
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact tsum_comp_le_tsum_of_inj hgs (fun _ ↦ by positivity) hinj
  rw [logDeriv_eq_cot_add ht hΦ hz' hs]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) hD)
  · rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      RCLike.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (norm_cot_le hN hz) (by positivity)
  · rw [norm_div, norm_one]
    exact div_le_self zero_le_one (by linarith)

/-- The zeros of `Φ` are real. -/
private theorem twistedProd_ne_zero_of_im (ht : IsAdmissible τ) {z : ℂ} (hz : z.im ≠ 0) :
    twistedProd τ z ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := (ht.twistedProd_eq_zero_iff z).1 h
  refine hz (hn ▸ ?_)
  rcases neg_one_pow_eq_or ℂ n with h | h <;> simp [h]

/-- The logarithmic derivative of `Φ` tends to `-iπ/2` in the upper part of the strip
`|Re z| ≤ 1`. -/
private theorem tendsto_logDeriv_strip (ht : IsAdmissible τ) (hd : ∀ n, |node n - τ n| ≤ 0.13) :
    Tendsto (fun z ↦ deriv (twistedProd τ) z / twistedProd τ z)
      (comap Complex.im atTop ⊓ 𝓟 {z : ℂ | |z.re| ≤ 1}) (𝓝 (-(I * Real.pi / 2))) := by
  set l := comap Complex.im atTop ⊓ 𝓟 {z : ℂ | |z.re| ≤ 1}
  have him : Tendsto Complex.im l atTop := tendsto_comap.mono_left inf_le_left
  have hev : ∀ᶠ z in l, 2 ≤ z.im ∧ |z.re| ≤ 1 :=
    (him.eventually_ge_atTop 2).and (mem_inf_of_right (mem_principal_self _))
  have hnorm : Tendsto (fun z : ℂ ↦ ‖z + 1 / 2‖) l atTop := by
    refine tendsto_atTop_mono (fun z ↦ ?_) him
    simpa using Complex.im_le_norm (z + 1 / 2)
  have hcot : Tendsto (fun z : ℂ ↦ cot (Real.pi * ((z + 1 / 2) / 2))) l (𝓝 (-I)) := by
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
    refine (h1.comp hu).congr' ?_
    filter_upwards [hev] with z _
    have h4 : exp (I * Real.pi * (z + 1 / 2)) =
        exp (2 * I * (Real.pi * ((z + 1 / 2) / 2))) := by
      congr 1
      ring
    rw [Function.comp_apply, h4, Complex.cot_eq_exp_ratio]
    set u := exp (2 * I * (Real.pi * ((z + 1 / 2) / 2)))
    rw [show I * (1 - u) = -(I * (u - 1)) by ring, div_neg, ← div_div, div_right_comm, div_I]
    ring
  have hlow : ∀ z : ℂ, 2 ≤ z.im → |z.re| ≤ 1 → ∀ (n : ℕ) (x : ℝ), (n : ℝ) + 1 ≤ |x| →
      ((n : ℝ) + 1) / 2 ≤ ‖z - x‖ ∧ z.im ≤ ‖z - x‖ := by
    intro z h2 h1 n x hx
    have h3 : z.im ≤ ‖z - x‖ := by simpa using Complex.im_le_norm (z - x)
    refine ⟨?_, h3⟩
    have h4 : |x| - 1 ≤ |z.re - x| := by
      have := abs_sub_abs_le_abs_sub x z.re
      rw [abs_sub_comm x] at this
      linarith
    have h5 : ‖z - x‖ ^ 2 = (z.re - x) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]
      simp
      ring
    have h6 : (|x| / 2) ^ 2 ≤ ‖z - x‖ ^ 2 := by
      rw [h5, ← sq_abs (z.re - x)]
      rcases le_total 1 |x| with _ | _
      · have h7 : (|x| - 1) ^ 2 ≤ |z.re - x| ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
        nlinarith [sq_nonneg (3 * |x| - 4)]
      · nlinarith [sq_nonneg |z.re - x|, abs_nonneg x]
    have h7 := le_of_sq_le_sq h6 (norm_nonneg _)
    linarith
  have hnode : ∀ n : ℕ, (n : ℝ) + 1 ≤ |(-1) ^ n * node n| ∧
      (n : ℝ) + 1 ≤ |(-1) ^ n * τ n| := by
    intro n
    have h1 := abs_le.1 (hd n)
    have h2 : node n = (n : ℝ) + 1 + 1 / 2 := rfl
    have _ : (0 : ℝ) ≤ n := n.cast_nonneg
    have h3 : (n : ℝ) + 1 ≤ τ n := by linarith
    simp only [abs_mul, abs_neg_one_pow, one_mul]
    exact ⟨(by linarith : (n : ℝ) + 1 ≤ node n).trans (le_abs_self _), h3.trans (le_abs_self _)⟩
  set g : ℕ → ℝ := fun n ↦ 0.13 / (((n : ℝ) + 1) / 2 * (((n : ℝ) + 1) / 2)) with hg
  have hgs : Summable g := by
    have h : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      simpa using this
    refine (h.mul_left 0.52).congr fun n ↦ ?_
    simp only [hg]
    field_simp
    ring
  have hterm : ∀ᶠ z : ℂ in l, ∀ n : ℕ,
      ‖1 / (z - (-1) ^ n * τ n) - 1 / (z - (-1) ^ n * node n)‖ ≤ g n := by
    filter_upwards [hev] with z hz n
    have h1 := (hlow z hz.1 hz.2 n _ (hnode n).2).1
    have h2 := (hlow z hz.1 hz.2 n _ (hnode n).1).1
    push_cast at h1 h2
    exact norm_term_le (norm_zero_sub_node_le hd n) (by positivity) (by positivity) h1 h2
  have hD : Tendsto (fun z : ℂ ↦
      ∑' n, (1 / (z - (-1) ^ n * τ n) - 1 / (z - (-1) ^ n * node n))) l (𝓝 0) := by
    have h0 : ∀ x : ℕ → ℝ, (∀ n : ℕ, (n : ℝ) + 1 ≤ |x n|) → ∀ n,
        Tendsto (fun z : ℂ ↦ 1 / (z - x n)) l (𝓝 0) := by
      intro x hx n
      simp only [one_div]
      refine tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
      refine tendsto_atTop_mono' l ?_ him
      filter_upwards [hev] with z hz using (hlow z hz.1 hz.2 n _ (hx n)).2
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := l) (g := fun _ : ℕ ↦ (0 : ℂ))
      (f := fun z n ↦ 1 / (z - (-1) ^ n * τ n) - 1 / (z - (-1) ^ n * node n)) hgs
      (fun n ↦ by
        have h1 := h0 _ (fun n ↦ (hnode n).2) n
        have h2 := h0 _ (fun n ↦ (hnode n).1) n
        push_cast at h1 h2
        simpa using h1.sub h2) hterm
    simpa using h
  have hinv : Tendsto (fun z : ℂ ↦ 1 / (z + 1 / 2)) l (𝓝 0) := by
    simp only [one_div (_ + _)]
    exact tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 hnorm)
  have hlim := ((hcot.const_mul ((Real.pi : ℂ) / 2)).sub hinv).add hD
  have hval : (Real.pi : ℂ) / 2 * -I - 0 + 0 = -(I * Real.pi / 2) := by ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev, hterm] with z hz ht'
  have hΦ : twistedProd τ z ≠ 0 := twistedProd_ne_zero_of_im ht (by linarith [hz.1])
  have hz' : (z + 1 / 2) / 2 ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    have := congrArg Complex.im hk
    simp at this
    linarith [hz.1]
  exact (logDeriv_eq_cot_add ht hΦ hz'
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ht' hgs)).symm

/-- The left hand side `𝓛Φ` of the differential equation. -/
private noncomputable def lPhi (τ : ℕ → ℝ) (z : ℂ) : ℂ :=
  z ^ 2 * deriv (deriv (twistedProd τ)) z + (2 * z - 1 / C₁ / 2) * deriv (twistedProd τ) z +
    (Real.pi ^ 2 / 4 * z ^ 2 + 1 / C₁ * altSum τ / 2) * twistedProd τ z

/-- The derivative of the quadratic equation. -/
private theorem deriv_quadraticEq (ht : IsAdmissible τ) (hQ : QuadraticEq τ (1 / C₁)) (z : ℂ) :
    2 * z * (deriv (twistedProd τ) z * twistedProd τ (-z) +
        deriv (twistedProd τ) (-z) * twistedProd τ z) +
      z ^ 2 * (deriv (deriv (twistedProd τ)) z * twistedProd τ (-z) -
        deriv (deriv (twistedProd τ)) (-z) * twistedProd τ z) =
      1 / C₁ / 2 * (deriv (twistedProd τ) z * twistedProd τ (-z) -
        twistedProd τ z * deriv (twistedProd τ) (-z)) := by
  set F := twistedProd τ with hF
  set c : ℂ := 1 / (C₁ : ℂ) with hc
  have hQ' : ∀ z : ℂ, z ^ 2 * (deriv F z * F (-z) + deriv F (-z) * F z) =
      c / 2 * (F z * F (-z) - 1) := by
    intro z
    have h := hQ z
    rw [← hF] at h
    rw [h, hc]
    push_cast
    ring
  have hFd : Differentiable ℂ F := ht.differentiable_twistedProd
  have hFd1 : Differentiable ℂ (deriv F) := fun z ↦ (hFd.analyticAt z).deriv.differentiableAt
  have hQ1 : ∀ z : ℂ, 2 * z * (deriv F z * F (-z) + deriv F (-z) * F z) +
      z ^ 2 * (deriv (deriv F) z * F (-z) - deriv (deriv F) (-z) * F z) =
      c / 2 * (deriv F z * F (-z) - F z * deriv F (-z)) := by
    intro z
    have h0 : HasDerivAt F (deriv F z) z := (hFd z).hasDerivAt
    have h1 : HasDerivAt (deriv F) (deriv (deriv F) z) z := (hFd1 z).hasDerivAt
    have g0 : HasDerivAt (fun w ↦ F (-w)) (-deriv F (-z)) z := by
      simpa [Function.comp_def] using (hFd (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
    have g1 : HasDerivAt (fun w ↦ deriv F (-w)) (-deriv (deriv F) (-z)) z := by
      simpa [Function.comp_def] using (hFd1 (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
    have hl := (hasDerivAt_pow 2 z).mul ((h1.mul g0).add (g1.mul h0))
    have hr := ((h0.mul g0).sub_const 1).const_mul (c / 2)
    have he := hl.unique (hr.congr_of_eventuallyEq (Eventually.of_forall hQ'))
    simp only [Pi.add_apply, Pi.mul_apply] at he
    push_cast at he
    linear_combination he
  exact hQ1 z

/-- `𝓛Φ = z Φ M` with `M` entire. -/
private theorem exists_lPhi_eq (ht : IsAdmissible τ) (hQ : QuadraticEq τ (1 / C₁)) :
    ∃ M : ℂ → ℂ, Differentiable ℂ M ∧ ∀ z, lPhi τ z = z * twistedProd τ z * M z := by
  have hQ1 := deriv_quadraticEq ht hQ
  unfold lPhi
  set F := twistedProd τ
  set L : ℂ := (altSum τ : ℂ)
  set c : ℂ := 1 / (C₁ : ℂ)
  have hFd : Differentiable ℂ F := ht.differentiable_twistedProd
  have hF0 : F 0 = 1 := twistedProd_zero τ
  have hF1 : deriv F 0 = L := ht.deriv_twistedProd_zero
  set Lf : ℂ → ℂ := fun z ↦ z ^ 2 * deriv (deriv F) z + (2 * z - c / 2) * deriv F z +
    (Real.pi ^ 2 / 4 * z ^ 2 + c * L / 2) * F z with hLf
  have hLfd : Differentiable ℂ Lf := by
    rw [hLf]
    fun_prop
  have hgd : Differentiable ℂ (fun z ↦ z * F z) := differentiable_id.mul hFd
  have hgder : ∀ z : ℂ, deriv (fun z ↦ z * F z) z = F z + z * deriv F z := by
    intro z
    have h := (hasDerivAt_id z).mul (hFd z).hasDerivAt
    simp only [id_eq, one_mul] at h
    exact h.deriv
  -- the zeros of `z Φ(z)` are simple and `𝓛Φ` vanishes there
  have hzeros : ∀ z : ℂ, z * F z = 0 → deriv (fun z ↦ z * F z) z ≠ 0 ∧ Lf z = 0 := by
    intro z hz
    rcases mul_eq_zero.1 hz with h | h
    · subst h
      refine ⟨by simp [hgder, hF0], ?_⟩
      simp only [hLf, hF0, hF1]
      ring
    have hz0 : z ≠ 0 := fun h0 ↦ by
      rw [h0, hF0] at h
      exact one_ne_zero h
    refine ⟨by
      rw [hgder, h, zero_add]
      exact mul_ne_zero hz0 (ht.deriv_twistedProd_ne_zero h), ?_⟩
    have hneg : F (-z) ≠ 0 := by
      intro h'
      obtain ⟨n, hn⟩ := (ht.twistedProd_eq_zero_iff z).1 h
      obtain ⟨m, hm⟩ := (ht.twistedProd_eq_zero_iff (-z)).1 h'
      have h1 := congrArg (‖·‖) hn
      have h2 := congrArg (‖·‖) hm
      simp only [norm_neg, norm_mul, norm_pow, norm_one, one_pow, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (ht.pos _)] at h1 h2
      have hnm : n = m := ht.1.injective (h1.symm.trans h2)
      rw [← hnm, ← hn] at hm
      exact hz0 (by linear_combination (-1 / 2 : ℂ) * hm)
    have h1 := hQ1 z
    rw [h] at h1
    have h2 : F (-z) * (z ^ 2 * deriv (deriv F) z + (2 * z - c / 2) * deriv F z) = 0 := by
      linear_combination h1
    simp only [hLf, h, mul_zero, add_zero]
    exact (mul_eq_zero.1 h2).resolve_left hneg
  exact exists_entire_eq_mul hLfd hgd (fun z hz ↦ (hzeros z hz).1) (fun z hz ↦ (hzeros z hz).2)

/-- `S' → 0` on the imaginary axis, `S = Φ'/Φ`. -/
private theorem tendsto_deriv_logDeriv (ht : IsAdmissible τ) (hd : ∀ n, |node n - τ n| ≤ 0.13) :
    Tendsto (fun y : ℝ ↦ deriv (fun z ↦ deriv (twistedProd τ) z / twistedProd τ z) (I * y))
      atTop (𝓝 0) := by
  have hstrip := tendsto_logDeriv_strip ht hd
  set F := twistedProd τ
  set S : ℂ → ℂ := fun z ↦ deriv F z / F z
  change Tendsto S _ _ at hstrip
  have hFd : Differentiable ℂ F := ht.differentiable_twistedProd
  have hFd1 : Differentiable ℂ (deriv F) := fun z ↦ (hFd.analyticAt z).deriv.differentiableAt
  have hSder : ∀ z, F z ≠ 0 → DifferentiableAt ℂ S z := fun z hz ↦
    (hFd1 z).div (hFd z) hz
  have hFne : ∀ z : ℂ, z.im ≠ 0 → F z ≠ 0 := fun z hz ↦ twistedProd_ne_zero_of_im ht hz
  have hS'lim : Tendsto (fun y : ℝ ↦ deriv S (I * y)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h := Metric.tendsto_nhds.1 hstrip (ε / 2) (half_pos hε)
    rw [eventually_inf_principal, eventually_comap, eventually_atTop] at h
    obtain ⟨Y, hY⟩ := h
    refine ⟨max Y 1 + 2, fun y hy ↦ ?_⟩
    have hy1 := le_max_left Y 1
    have hy2 := le_max_right Y 1
    have hw : ∀ w ∈ Metric.closedBall (I * y) 1, Y ≤ w.im ∧ |w.re| ≤ 1 ∧ 0 < w.im := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have h1 := (abs_im_le_norm (w - I * y)).trans hw
      have h2 := (abs_re_le_norm (w - I * y)).trans hw
      simp only [sub_im, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add,
        sub_re, mul_re, zero_mul, sub_self, sub_zero] at h1 h2
      have h3 := (abs_le.1 h1).1
      exact ⟨by linarith, h2, by linarith⟩
    have hd' : ‖deriv (fun w ↦ S w - -(I * Real.pi / 2)) (I * y)‖ ≤ ε / 2 / 1 := by
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos ?_ fun w hw' ↦ ?_
      · refine DifferentiableOn.diffContOnCl fun w hw' ↦ ?_
        have h := hw w (Metric.closure_ball_subset_closedBall hw')
        exact ((hSder w (hFne w h.2.2.ne')).sub_const _).differentiableWithinAt
      · have h := hw w (Metric.sphere_subset_closedBall hw')
        rw [← dist_eq_norm]
        exact (hY w.im h.1 w rfl h.2.1).le
    rw [deriv_sub_const] at hd'
    rw [dist_zero_right]
    linarith
  exact hS'lim

/-- The function `M = 𝓛Φ/(zΦ)` is constant. -/
private theorem lPhi_quotient_const (ht : IsAdmissible τ) (hd : ∀ n, |node n - τ n| ≤ 0.13)
    {M : ℂ → ℂ} (hMd : Differentiable ℂ M)
    (hM : ∀ z, lPhi τ z = z * twistedProd τ z * M z) (z : ℂ) : M z = M 0 := by
  unfold lPhi at hM
  have hstrip := tendsto_logDeriv_strip ht hd
  have hS'lim := tendsto_deriv_logDeriv ht hd
  obtain ⟨K, hK⟩ := exists_logDeriv_le ht hd
  have hFne : ∀ z : ℂ, z.im ≠ 0 → twistedProd τ z ≠ 0 := fun z hz ↦
    twistedProd_ne_zero_of_im ht hz
  set F := twistedProd τ
  set L : ℂ := (altSum τ : ℂ)
  set c : ℂ := 1 / (C₁ : ℂ)
  have hFd : Differentiable ℂ F := ht.differentiable_twistedProd
  have hFd1 : Differentiable ℂ (deriv F) := fun z ↦ (hFd.analyticAt z).deriv.differentiableAt
  set Lf : ℂ → ℂ := fun z ↦ z ^ 2 * deriv (deriv F) z + (2 * z - c / 2) * deriv F z +
    (Real.pi ^ 2 / 4 * z ^ 2 + c * L / 2) * F z with hLf
  change ∀ z, Lf z = z * F z * M z at hM
  -- `M` in terms of the logarithmic derivative
  set S : ℂ → ℂ := fun z ↦ deriv F z / F z with hS
  have hSder : ∀ z, F z ≠ 0 → HasDerivAt S (deriv (deriv F) z / F z - S z ^ 2) z := by
    intro z hz
    refine ((hFd1 z).hasDerivAt.div (hFd z).hasDerivAt hz).congr_deriv ?_
    simp only [hS]
    field_simp
  have hMS : ∀ z, z ≠ 0 → F z ≠ 0 → M z = z * (deriv S z + S z ^ 2) + (2 - c / (2 * z)) * S z +
      Real.pi ^ 2 / 4 * z + c * L / (2 * z) := by
    intro z hz hFz
    have h : M z = Lf z / (z * F z) := by
      rw [hM z, mul_div_cancel_left₀ _ (mul_ne_zero hz hFz)]
    rw [h, (hSder z hFz).deriv]
    simp only [hLf, hS]
    field_simp
    ring
  -- `M` is bounded by a multiple of `|z|` on the circles
  set E : ℂ → ℂ := dslope M 0 with hE
  have hEd : Differentiable ℂ E := differentiableOn_univ.1
    ((differentiableOn_dslope univ_mem).2 hMd.differentiableOn)
  have hEne : ∀ z : ℂ, z ≠ 0 → E z = (M z - M 0) / z := by
    intro z hz
    rw [hE, dslope_of_ne _ hz, slope_def_field, sub_zero]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ z : ℂ, ‖z + 1 / 2‖ = 2 * N + 1 → ‖E z‖ ≤ B := by
    refine ⟨(4 * K + K ^ 2) + (2 + ‖c‖) * K + Real.pi ^ 2 / 4 + ‖c * L‖ + ‖M 0‖,
      fun N hN z hz ↦ ?_⟩
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hzn : 2 ≤ ‖z‖ := by
      have h := norm_add_le z (1 / 2)
      rw [hz, norm_div, norm_one, RCLike.norm_ofNat] at h
      linarith
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have hon : |‖z + 1 / 2‖ - (2 * N + 1)| ≤ 1 / 4 := by
      rw [hz, sub_self, abs_zero]
      norm_num
    obtain ⟨hFz, hSz⟩ := hK N hN z hon
    have hK0 : 0 ≤ K := (norm_nonneg _).trans hSz
    have hball : ∀ w ∈ Metric.closedBall z (1 / 4), |‖w + 1 / 2‖ - (2 * N + 1)| ≤ 1 / 4 := by
      intro w hw
      rw [← hz]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [add_sub_add_right_eq_sub, ← dist_eq_norm]
      exact hw
    have hS' : ‖deriv S z‖ ≤ K / (1 / 4) := by
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) ?_
        fun w hw ↦ (hK N hN w (hball w (Metric.sphere_subset_closedBall hw))).2
      refine DifferentiableOn.diffContOnCl fun w hw ↦ ?_
      refine (hSder w (hK N hN w (hball w ?_)).1).differentiableAt.differentiableWithinAt
      exact Metric.closure_ball_subset_closedBall hw
    change ‖S z‖ ≤ K at hSz
    have hinv : ‖(2 * z)⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_mul, RCLike.norm_ofNat]
      exact inv_le_one_of_one_le₀ (by linarith)
    have h1 : ‖z * (deriv S z + S z ^ 2)‖ ≤ ‖z‖ * (4 * K + K ^ 2) := by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_))
        (norm_nonneg _)
      · linarith
      · rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hSz 2
    have h2 : ‖(2 - c / (2 * z)) * S z‖ ≤ (2 + ‖c‖) * K := by
      rw [norm_mul]
      refine mul_le_mul ((norm_sub_le _ _).trans (add_le_add (by simp) ?_)) hSz (norm_nonneg _)
        (by positivity)
      rw [div_eq_mul_inv, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hinv
    have h3 : ‖(Real.pi : ℂ) ^ 2 / 4 * z‖ = Real.pi ^ 2 / 4 * ‖z‖ := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, RCLike.norm_ofNat]
    have h4 : ‖c * L / (2 * z)‖ ≤ ‖c * L‖ := by
      rw [div_eq_mul_inv, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hinv
    have h5 : ‖M z‖ ≤ ‖z‖ * (4 * K + K ^ 2) + (2 + ‖c‖) * K + Real.pi ^ 2 / 4 * ‖z‖ + ‖c * L‖ := by
      rw [hMS z hz0 hFz]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add h1 h2)) h3.le)) h4)
    rw [hEne z hz0, norm_div, div_le_iff₀ (by linarith)]
    refine (norm_sub_le _ _).trans ?_
    have h6 : 0 ≤ (2 + ‖c‖) * K + ‖c * L‖ + ‖M 0‖ := by positivity
    nlinarith [mul_nonneg h6 (by linarith : (0 : ℝ) ≤ ‖z‖ - 1)]
  have hEb : ∀ z, ‖E z‖ ≤ B := by
    intro z
    obtain ⟨N, hN⟩ := exists_nat_ge (‖z + 1 / 2‖ + 1)
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ N := le_trans (by simp) hN
      exact_mod_cast this
    have hr : (2 * N + 1 : ℝ) ≠ 0 := by positivity
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := Metric.ball (-(1 / 2)) (2 * N + 1)) Metric.isBounded_ball hEd.diffContOnCl
      (fun w hw ↦ ?_) (subset_closure ?_)
    · rw [frontier_ball _ hr, mem_sphere_iff_norm, sub_neg_eq_add] at hw
      exact hB N hN1 w hw
    · rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]
      have := norm_nonneg (z + 1 / 2)
      linarith
  have hEc : ∀ z, E z = E 0 := fun z ↦ hEd.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨B, by rintro _ ⟨w, rfl⟩; exact hEb w⟩) z 0
  -- the limit on the imaginary axis
  change Tendsto S _ _ at hstrip
  have haxis : Tendsto (fun y : ℝ ↦ I * y) atTop
      (comap Complex.im atTop ⊓ 𝓟 {z : ℂ | |z.re| ≤ 1}) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
    · exact tendsto_id.congr fun y ↦ by simp
    · exact Eventually.of_forall fun y ↦ by simp
  have hSlim : Tendsto (fun y : ℝ ↦ S (I * y)) atTop (𝓝 (-(I * Real.pi / 2))) :=
    hstrip.comp haxis
  have hFne : ∀ z : ℂ, z.im ≠ 0 → F z ≠ 0 := by
    intro z hz h
    obtain ⟨n, hn⟩ := (ht.twistedProd_eq_zero_iff z).1 h
    refine hz (hn ▸ ?_)
    rcases neg_one_pow_eq_or ℂ n with h | h <;> simp [h]
  have hyinv : Tendsto (fun y : ℝ ↦ (I * y)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 ?_)
    refine tendsto_abs_atTop_atTop.congr fun y ↦ ?_
    simp
  have hElim : Tendsto (fun y : ℝ ↦ E (I * y)) atTop (𝓝 0) := by
    have h := (((hS'lim.add (hSlim.pow 2)).add
      (((tendsto_const_nhds (x := (2 : ℂ))).sub ((hyinv.const_mul (c / 2)))).mul
        (hSlim.mul hyinv))).add_const ((Real.pi : ℂ) ^ 2 / 4)).add
      ((hyinv.pow 2).const_mul (c * L / 2)) |>.sub (hyinv.const_mul (M 0))
    have hval : (0 : ℂ) + (-(I * Real.pi / 2)) ^ 2 + (2 - c / 2 * 0) * (-(I * Real.pi / 2) * 0) +
        Real.pi ^ 2 / 4 + c * L / 2 * 0 ^ 2 - M 0 * 0 = 0 := by
      linear_combination ((Real.pi : ℂ) ^ 2 / 4) * I_sq
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hz : I * (y : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hy.ne')
    have hFz : F (I * y) ≠ 0 := hFne _ (by simpa using hy.ne')
    rw [hEne _ hz, hMS _ hz hFz]
    generalize I * (y : ℂ) = w at hz ⊢
    field_simp
  have hE0 : E 0 = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun y : ℝ ↦ ?_) hElim
    exact (hEc _).symm
  have h := sub_smul_dslope M 0 z
  rw [← hE, hEc z, hE0, smul_zero] at h
  exact sub_eq_zero.1 h.symm

/-- The equation `𝓛Φ = 0`. -/
private theorem diffEq_twistedProd (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (z : ℂ) :
    z ^ 2 * deriv (deriv (twistedProd τ)) z + (2 * z - 1 / (2 * C₁)) * deriv (twistedProd τ) z +
      (Real.pi ^ 2 / 4 * z ^ 2 + altSum τ / (2 * C₁)) * twistedProd τ z = 0 := by
  have ht := isAdmissible_of_isExtremal hφ hτ
  have hd := abs_node_sub_le hφ hτ
  have hQ := quadraticEq_of_isExtremal hφ hτ
  obtain ⟨M, hMd, hM⟩ := exists_lPhi_eq ht hQ
  have hMc := lPhi_quotient_const ht hd hMd hM
  have hQ1 := deriv_quadraticEq ht hQ
  set F := twistedProd τ
  set L : ℂ := (altSum τ : ℂ)
  set c : ℂ := 1 / (C₁ : ℂ) with hc
  have hFd : Differentiable ℂ F := ht.differentiable_twistedProd
  have hFd1 : Differentiable ℂ (deriv F) := fun z ↦ (hFd.analyticAt z).deriv.differentiableAt
  have hFd2 : Differentiable ℂ (deriv (deriv F)) := fun z ↦
    (hFd.analyticAt z).deriv.deriv.differentiableAt
  have hF0 : F 0 = 1 := twistedProd_zero τ
  have hF1 : deriv F 0 = L := ht.deriv_twistedProd_zero
  set Lf : ℂ → ℂ := lPhi τ
  have hLf0 : Lf = fun z ↦ z ^ 2 * deriv (deriv F) z + (2 * z - c / 2) * deriv F z +
    (Real.pi ^ 2 / 4 * z ^ 2 + c * L / 2) * F z := rfl
  -- `M(0) = 0`
  have hM0 : M 0 = 0 := by
    have h2 : c / 2 * (deriv (deriv F) 0 - L ^ 2) = 2 * L := by
      have h0 : HasDerivAt F (deriv F 0) 0 := (hFd 0).hasDerivAt
      have h1 : HasDerivAt (deriv F) (deriv (deriv F) 0) 0 := (hFd1 0).hasDerivAt
      have h11 : HasDerivAt (deriv (deriv F)) (deriv (deriv (deriv F)) 0) 0 := (hFd2 0).hasDerivAt
      have hneg : HasDerivAt (fun w : ℂ ↦ -w) (-1) 0 := hasDerivAt_neg 0
      have g0 : HasDerivAt (fun w ↦ F (-w)) (-deriv F 0) 0 := by
        have h := (hFd (-0)).hasDerivAt.comp 0 hneg
        simpa [Function.comp_def] using h
      have g1 : HasDerivAt (fun w ↦ deriv F (-w)) (-deriv (deriv F) 0) 0 := by
        have h := (hFd1 (-0)).hasDerivAt.comp 0 hneg
        simpa [Function.comp_def] using h
      have g2 : HasDerivAt (fun w ↦ deriv (deriv F) (-w)) (-deriv (deriv (deriv F)) 0) 0 := by
        have h := (hFd2 (-0)).hasDerivAt.comp 0 hneg
        simpa [Function.comp_def] using h
      have hl := (((hasDerivAt_id (0 : ℂ)).const_mul 2).mul ((h1.mul g0).add (g1.mul h0))).add
        ((hasDerivAt_pow 2 (0 : ℂ)).mul ((h11.mul g0).sub (g2.mul h0)))
      have hr := ((h1.mul g0).sub (h0.mul g1)).const_mul (c / 2)
      have he := hl.unique (hr.congr_of_eventuallyEq (Eventually.of_forall hQ1))
      simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq, neg_zero, hF0, hF1] at he
      push_cast at he
      linear_combination (-1 / 2 : ℂ) * he
    have hLf' : HasDerivAt Lf (M 0) 0 := by
      have h := (hasDerivAt_id (0 : ℂ)).mul ((hFd 0).hasDerivAt.mul_const (M 0))
      simp only [id_eq, one_mul, zero_mul, add_zero, hF0] at h
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
      simp only [Pi.mul_apply, id_eq]
      rw [hM z, hMc z, mul_assoc]
    have h0 : HasDerivAt F (deriv F 0) 0 := (hFd 0).hasDerivAt
    have h1 : HasDerivAt (deriv F) (deriv (deriv F) 0) 0 := (hFd1 0).hasDerivAt
    have h11 : HasDerivAt (deriv (deriv F)) (deriv (deriv (deriv F)) 0) 0 := (hFd2 0).hasDerivAt
    have h := (((hasDerivAt_pow 2 (0 : ℂ)).mul h11).add
      ((((hasDerivAt_id (0 : ℂ)).const_mul 2).sub_const (c / 2)).mul h1)).add
      ((((hasDerivAt_pow 2 (0 : ℂ)).const_mul ((Real.pi : ℂ) ^ 2 / 4)).add_const
        (c * L / 2)).mul h0)
    rw [hLf0] at hLf'
    have he := hLf'.unique h
    simp only [id_eq, hF0, hF1] at he
    push_cast at he
    linear_combination he - h2
  have h : Lf z = 0 := by rw [hM z, hMc z, hM0, mul_zero]
  have e1 : (1 : ℂ) / (2 * C₁) = c / 2 := by
    rw [hc]
    ring
  have e2 : L / (2 * C₁) = c * L / 2 := by
    rw [hc]
    ring
  rw [e1, e2]
  exact h

/-- `Φ` is a solution of the differential equation `SolvesDiffEq`. -/
theorem solvesDiffEq_twistedProd (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    SolvesDiffEq τ (twistedProd τ) := by
  exact diffEq_twistedProd hφ hτ

/-- `Φ` is an eigenfunction of `𝓛_{a,b}` for `a = 1/(2 𝒞₁)`, `b = π/2`, with the eigenvalue
`-L_τ(1)/(2 𝒞₁)`. -/
theorem isEigenfunction_twistedProd (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    IsEigenfunction (1 / (2 * C₁)) (Real.pi / 2) (-altSum τ / (2 * C₁)) (twistedProd τ) := by
  refine ⟨(isAdmissible_of_isExtremal hφ hτ).differentiable_twistedProd, fun h ↦ ?_, fun z ↦ ?_⟩
  · simpa using congrFun h 0
  · have h := diffEq_twistedProd hφ hτ z
    rw [diffOp]
    linear_combination h

/-- An entire solution of `SolvesDiffEq` is a multiple of `Φ`. -/
theorem SolvesDiffEq.eq_mul (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (h : SolvesDiffEq τ f) : ∃ k : ℂ, ∀ z, f z = k * twistedProd τ z := by
  have hΦ := isEigenfunction_twistedProd hφ hτ
  have ha : (1 / (2 * C₁) : ℂ) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 C₁_pos.ne'))
  by_cases hf0 : f = 0
  · exact ⟨0, fun z ↦ by simp [hf0]⟩
  have hf' : IsEigenfunction (1 / (2 * C₁)) (Real.pi / 2) (-altSum τ / (2 * C₁)) f := by
    refine ⟨hf, hf0, fun z ↦ ?_⟩
    have h := h z
    rw [diffOp]
    linear_combination h
  exact ⟨f 0 / twistedProd τ 0, hΦ.eq_mul ha hf'⟩

/-- The third order differential equation of `φ₁`. -/
theorem thirdOrder (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z : ℂ} (hz : z ≠ 0) :
    iteratedDeriv 3 φ z + 6 / z * iteratedDeriv 2 φ z +
      (Real.pi ^ 2 + (6 * C₁ + 2 * altSum τ) / (C₁ * z ^ 2) - 1 / (4 * C₁ ^ 2 * z ^ 4)) *
        deriv φ z +
      (2 * Real.pi ^ 2 / z + 2 * altSum τ / (C₁ * z ^ 3)) * φ z = 0 := by
  have ht := isAdmissible_of_isExtremal hφ hτ
  have hC : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 C₁_pos.ne'
  have hE := diffEq_twistedProd hφ hτ
  have hφ' : φ = fun z ↦ twistedProd τ z * twistedProd τ (-z) := by
    funext w
    rw [← zeroProd_eq_of_isExtremal hφ hτ, ht.zeroProd_eq]
  set F := twistedProd τ
  set a : ℂ := 1 / (2 * C₁) with ha
  set q : ℂ := (altSum τ : ℂ) / (2 * C₁) with hq
  have hFd : Differentiable ℂ F := ht.differentiable_twistedProd
  have hFd1 : Differentiable ℂ (deriv F) := fun z ↦ (hFd.analyticAt z).deriv.differentiableAt
  have hFd2 : Differentiable ℂ (deriv (deriv F)) := fun z ↦
    (hFd.analyticAt z).deriv.deriv.differentiableAt
  set F1 := deriv F
  set F2 := deriv F1
  set F3 := deriv F2
  have hE' : ∀ w : ℂ, w ^ 2 * deriv F2 w + (4 * w - a) * F2 w +
      (Real.pi ^ 2 / 4 * w ^ 2 + q + 2) * F1 w + Real.pi ^ 2 / 2 * w * F w = 0 := by
    intro w
    have h0 : HasDerivAt F (F1 w) w := (hFd w).hasDerivAt
    have h1 : HasDerivAt F1 (F2 w) w := (hFd1 w).hasDerivAt
    have h2 : HasDerivAt F2 (deriv F2 w) w := (hFd2 w).hasDerivAt
    have h := (((hasDerivAt_pow 2 w).mul h2).add
      ((((hasDerivAt_id w).const_mul 2).sub_const a).mul h1)).add
      ((((hasDerivAt_pow 2 w).const_mul ((Real.pi : ℂ) ^ 2 / 4)).add_const q).mul h0)
    have he := h.unique ((hasDerivAt_const w (0 : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall hE))
    simp only [id_eq] at he
    push_cast at he
    linear_combination he
  have hneg : ∀ (g g' : ℂ → ℂ), (∀ w, HasDerivAt g (g' w) w) → ∀ w,
      HasDerivAt (fun x ↦ g (-x)) (-g' (-w)) w := by
    intro g g' h w
    simpa [Function.comp_def] using (h (-w)).comp w (hasDerivAt_neg w)
  have d0 : ∀ w, HasDerivAt F (F1 w) w := fun w ↦ (hFd w).hasDerivAt
  have d1 : ∀ w, HasDerivAt F1 (F2 w) w := fun w ↦ (hFd1 w).hasDerivAt
  have d2 : ∀ w, HasDerivAt F2 (F3 w) w := fun w ↦ (hFd2 w).hasDerivAt
  have e0 := hneg _ _ d0
  have e1 := hneg _ _ d1
  have e2 := hneg _ _ d2
  have p1 : deriv φ = fun w ↦ F1 w * F (-w) - F w * F1 (-w) := by
    funext w
    rw [hφ']
    exact (((d0 w).mul (e0 w)).congr_deriv (by ring)).deriv
  have p2 : deriv (deriv φ) = fun w ↦
      F2 w * F (-w) - 2 * (F1 w * F1 (-w)) + F w * F2 (-w) := by
    funext w
    rw [p1]
    exact ((((d1 w).mul (e0 w)).sub ((d0 w).mul (e1 w))).congr_deriv (by ring)).deriv
  have p3 : deriv (deriv (deriv φ)) z =
      F3 z * F (-z) - 3 * (F2 z * F1 (-z)) + 3 * (F1 z * F2 (-z)) - F z * F3 (-z) := by
    rw [p2]
    exact (((((d2 z).mul (e0 z)).sub (((d1 z).mul (e1 z)).const_mul 2)).add
      ((d0 z).mul (e2 z))).congr_deriv (by ring)).deriv
  have s2 : ∀ w : ℂ, w ≠ 0 → F2 w =
      -((2 * w - a) * F1 w + (Real.pi ^ 2 / 4 * w ^ 2 + q) * F w) / w ^ 2 := by
    intro w hw
    rw [eq_div_iff (pow_ne_zero 2 hw)]
    linear_combination hE w
  have s3 : ∀ w : ℂ, w ≠ 0 → F3 w = -((4 * w - a) * F2 w +
      (Real.pi ^ 2 / 4 * w ^ 2 + q + 2) * F1 w + Real.pi ^ 2 / 2 * w * F w) / w ^ 2 := by
    intro w hw
    rw [eq_div_iff (pow_ne_zero 2 hw)]
    linear_combination hE' w
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [p3, p2, p1, hφ']
  dsimp only
  rw [s3 z hz, s3 (-z) (neg_ne_zero.2 hz), s2 z hz, s2 (-z) (neg_ne_zero.2 hz), ha, hq]
  field_simp
  ring

/-- The first Taylor coefficients of `Φ`. -/
theorem taylor_twistedProd (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    twistedProd τ 0 = 1 ∧ deriv (twistedProd τ) 0 = altSum τ ∧
      iteratedDeriv 2 (twistedProd τ) 0 / 2 = altSum τ ^ 2 / 2 + 2 * altSum τ * C₁ ∧
      iteratedDeriv 3 (twistedProd τ) 0 / 6 = altSum τ ^ 3 / 6 + 8 / 3 * altSum τ ^ 2 * C₁ +
        8 * altSum τ * C₁ ^ 2 + Real.pi ^ 2 * C₁ / 6 := by
  have ht := isAdmissible_of_isExtremal hφ hτ
  have hC : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 C₁_pos.ne'
  obtain ⟨_, h2, h3⟩ := (isEigenfunction_twistedProd hφ hτ).taylor_recursion
  have h0 := ht.deriv_twistedProd_zero
  have h3' := h3 0
  have e2 : iteratedDeriv 2 (twistedProd τ) 0 = altSum τ ^ 2 + 4 * altSum τ * C₁ := by
    rw [h0] at h2
    field_simp at h2
    exact h2.trans (by ring)
  refine ⟨twistedProd_zero τ, h0, by rw [e2]; ring, ?_⟩
  simp only [Nat.cast_zero, zero_add, iteratedDeriv_zero, twistedProd_zero,
    Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat,
    Nat.cast_one, e2] at h3' ⊢
  linear_combination (norm := (field_simp; ring)) (2 * (C₁ : ℂ) / 3) * h3'

/-- The Taylor coefficients of `φ₁` as a Cauchy product of those of `Φ`. -/
private theorem taylor_extremal_eq_sum (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (n : ℕ) :
    iteratedDeriv n φ 0 / n.factorial = ∑ k ∈ Finset.range (n + 1), (-1) ^ k *
      (iteratedDeriv (n - k) (twistedProd τ) 0 / (n - k).factorial) *
      (iteratedDeriv k (twistedProd τ) 0 / k.factorial) := by
  have ht := isAdmissible_of_isExtremal hφ hτ
  have hφ' : φ = (fun z ↦ twistedProd τ (-z)) * twistedProd τ := by
    funext w
    rw [← zeroProd_eq_of_isExtremal hφ hτ, ht.zeroProd_eq, Pi.mul_apply, mul_comm]
  have hF : ContDiff ℂ n (twistedProd τ) := ht.differentiable_twistedProd.contDiff
  have hG : ContDiff ℂ n (fun z ↦ twistedProd τ (-z)) := hF.comp contDiff_neg
  rw [hφ', iteratedDeriv_mul hG.contDiffAt hF.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Finset.mem_range_succ_iff.1 hk
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hk' : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hnk : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (n - k).factorial_ne_zero
  rw [iteratedDeriv_comp_neg, neg_zero, smul_eq_mul, Nat.cast_choose ℂ hkn]
  field_simp

/-- The polynomials in `π`, `𝒞₁`, `L_τ(1)` giving the Taylor coefficients of `Φ`. -/
private noncomputable def taylorPoly : ℕ → MvPolynomial (Fin 3) ℚ
  | 0 => 1
  | 1 => .X 2
  | 2 => .C (1 / 2) * (4 * .X 1 + .X 2) * .X 2
  | n + 3 => .C (1 / (n + 3)) *
      ((2 * .X 1 * ((n + 2) * (n + 3)) + .X 2) * taylorPoly (n + 2) +
        .C (1 / 2) * .X 0 ^ 2 * .X 1 * taylorPoly n)

private theorem taylor_eq_taylorPoly (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (n : ℕ) :
    iteratedDeriv n (twistedProd τ) 0 / n.factorial =
      MvPolynomial.aeval ![(Real.pi : ℂ), (C₁ : ℂ), (altSum τ : ℂ)] (taylorPoly n) := by
  have hC : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 C₁_pos.ne'
  obtain ⟨h0, h1, h2, -⟩ := taylor_twistedProd hφ hτ
  have h3 := (isEigenfunction_twistedProd hφ hτ).taylor_recursion.2.2
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [taylorPoly, h0]
    | 1 => simp [taylorPoly, h1]
    | 2 =>
      rw [Nat.factorial_two, Nat.cast_ofNat, h2]
      simp [taylorPoly, map_ofNat]
      ring
    | n + 3 =>
      have h := h3 n
      rw [ih (n + 2) (by omega), ih n (by omega)] at h
      have hn : (n : ℂ) + 3 ≠ 0 := by exact_mod_cast (n + 2).succ_ne_zero
      simp only [taylorPoly, map_mul, map_add, map_pow, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, map_natCast, map_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [map_div₀, map_one, map_add, map_natCast, map_ofNat, map_div₀, map_one, map_ofNat]
      generalize iteratedDeriv (n + 3) (twistedProd τ) 0 / ((n + 3).factorial : ℂ) = x at h ⊢
      field_simp at h ⊢
      linear_combination h

/-- The first Taylor coefficients of `φ₁`; the odd ones are zero. -/
theorem taylor_extremal (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    φ 0 = 1 ∧ (∀ n, Odd n → iteratedDeriv n φ 0 = 0) ∧
      iteratedDeriv 2 φ 0 / 2 = 4 * C₁ * altSum τ ∧
      iteratedDeriv 4 φ 0 / 24 =
        96 * altSum τ * C₁ ^ 3 + (24 * altSum τ ^ 2 + 2 * Real.pi ^ 2) * C₁ ^ 2 := by
  have ht := isAdmissible_of_isExtremal hφ hτ
  have hC : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 C₁_pos.ne'
  obtain ⟨h0, h1, h2, h3⟩ := taylor_twistedProd hφ hτ
  have h4 := (isEigenfunction_twistedProd hφ hτ).taylor_recursion.2.2 1
  have hsum := taylor_extremal_eq_sum hφ hτ
  have e1 : iteratedDeriv 1 (twistedProd τ) 0 = altSum τ := by rw [iteratedDeriv_one, h1]
  have e2 : iteratedDeriv 2 (twistedProd τ) 0 =
      2 * (altSum τ ^ 2 / 2 + 2 * altSum τ * C₁) := by
    rw [← h2]
    ring
  have e3 : iteratedDeriv 3 (twistedProd τ) 0 = 6 * (altSum τ ^ 3 / 6 +
      8 / 3 * altSum τ ^ 2 * C₁ + 8 * altSum τ * C₁ ^ 2 + Real.pi ^ 2 * C₁ / 6) := by
    rw [← h3]
    ring
  have heven : φ = fun z ↦ φ (-z) := by
    funext w
    rw [← zeroProd_eq_of_isExtremal hφ hτ, ht.zeroProd_eq, ht.zeroProd_eq, neg_neg, mul_comm]
  refine ⟨?_, fun n hn ↦ ?_, ?_, ?_⟩
  · have h := hsum 0
    simpa [h0] using h
  · have h := iteratedDeriv_comp_neg n φ 0
    rw [← heven, neg_zero, hn.neg_one_pow, neg_one_smul] at h
    linear_combination (1 / 2 : ℂ) * h
  · have h := hsum 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero,
      iteratedDeriv_zero, h0, e1, e2, Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd,
      Nat.reduceMul, Nat.cast_ofNat, Nat.cast_one] at h
    rw [h]
    ring
  · have h := hsum 4
    simp only [Nat.cast_one, Nat.reduceAdd, Nat.reduceMul, Nat.factorial, Nat.succ_eq_add_one,
      Nat.cast_ofNat, iteratedDeriv_one, h1, e3] at h4
    have e4 : iteratedDeriv 4 (twistedProd τ) 0 / 24 = C₁ / 2 *
        ((12 + altSum τ / (2 * C₁)) * (altSum τ ^ 3 / 6 + 8 / 3 * altSum τ ^ 2 * C₁ +
          8 * altSum τ * C₁ ^ 2 + Real.pi ^ 2 * C₁ / 6) + Real.pi ^ 2 / 4 * altSum τ) := by
      linear_combination (norm := (field_simp; ring)) ((C₁ : ℂ) / 2) * h4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero,
      iteratedDeriv_zero, h0, e1, e2, e3, Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd,
      Nat.reduceMul, Nat.cast_ofNat, Nat.cast_one] at h
    rw [h, e4]
    field_simp
    ring

/-- The Taylor coefficients of `Φ` and `φ₁` are polynomials in `π`, `𝒞₁` and `L_τ(1)` with rational
coefficients. -/
theorem exists_polynomial_taylor : ∃ P Q : ℕ → MvPolynomial (Fin 3) ℚ,
    ∀ (φ : ℂ → ℂ) (τ : ℕ → ℝ), IsExtremal 1 φ → IsZeroSeq φ τ → ∀ n,
      iteratedDeriv n (twistedProd τ) 0 / n.factorial =
        MvPolynomial.aeval ![(Real.pi : ℂ), (C₁ : ℂ), (altSum τ : ℂ)] (P n) ∧
      iteratedDeriv n φ 0 / n.factorial =
        MvPolynomial.aeval ![(Real.pi : ℂ), (C₁ : ℂ), (altSum τ : ℂ)] (Q n) := by
  refine ⟨taylorPoly, fun n ↦ ∑ k ∈ Finset.range (n + 1),
    (-1) ^ k * taylorPoly (n - k) * taylorPoly k, fun φ τ hφ hτ n ↦
      ⟨taylor_eq_taylorPoly hφ hτ n, ?_⟩⟩
  rw [taylor_extremal_eq_sum hφ hτ, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one, ← taylor_eq_taylorPoly hφ hτ,
    ← taylor_eq_taylorPoly hφ hτ]

end HBFunction
