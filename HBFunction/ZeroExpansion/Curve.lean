/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.ZeroPhase
public import HBFunction.ZeroExpansion.Poisson

/-!
# The curve `Re H = 1` and the domain above it

The points `i/(kν(y))`, `k = 2π𝒞₁`, of the curve `Re H(ν(y)) = 1`: the values of `H` on them, the
boundary density that they define, and the domain `{w : Im w > 0, Re H(i/(kw)) < 1}`. This is the
curve used for Theorem 5.4 of the paper.

Module document: `blueprint/M08_ZeroExpansion.md`.
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {φ : ℂ → ℂ} {τ : ℕ → ℝ} {ν : ℝ → ℂ}

/-- `τ_1 > 1`. -/
theorem one_lt_tau_zero (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) : 1 < τ 0 :=
  lt_of_lt_of_le (by norm_num) (le_tau_zero hφ hτ)

/-- Points off the imaginary axis are in the domain of `H`. -/
theorem mem_phaseDomain_of_re_ne {z : ℂ} (hz : z.re ≠ 0) : z ∈ phaseDomain τ :=
  Or.inl hz

/-- The real part of `i/(kz)`. -/
theorem re_I_div (z : ℂ) : (I / (invConst * z)).re = z.im / (invConst * normSq z) := by
  have h := invConst_pos.ne'
  rw [div_re]
  simp only [I_re, zero_mul, zero_div, I_im, one_mul, mul_im, ofReal_re, ofReal_im, zero_add,
    map_mul, normSq_ofReal]
  field_simp
  rw [add_zero]

/-- The imaginary part of `i/(kz)`. -/
theorem im_I_div (z : ℂ) : (I / (invConst * z)).im = z.re / (invConst * normSq z) := by
  have h := invConst_pos.ne'
  rw [div_im]
  simp only [I_re, zero_mul, zero_div, I_im, one_mul, mul_re, ofReal_re, ofReal_im, sub_zero,
    map_mul, normSq_ofReal]
  field_simp

/-- `z ↦ i/(kz)` is an involution. -/
theorem I_div_I_div (w : ℂ) : I / (invConst * (I / (invConst * w))) = w := by
  have h : (invConst : ℂ) ≠ 0 := ofReal_ne_zero.2 invConst_pos.ne'
  have hI := I_ne_zero
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · field_simp

/-- A point `w` with `z = i/(kw)` in the strip `0 < Re z < 1` is in the domain of `H`. -/
theorem I_div_mem_phaseDomain (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z : ℂ}
    (h0 : 0 < z.re) (h1 : z.re < 1) : I / (invConst * z) ∈ phaseDomain τ := by
  have hk := invConst_pos
  by_cases hz : z.im = 0
  · refine Or.inr ?_
    have hzr : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hz])
    have h2 : (I / (invConst * z)).im = 1 / (invConst * z.re) := by
      have h3 := h0.ne'
      rw [im_I_div, ← hzr, normSq_ofReal, ofReal_re]
      field_simp
    rw [h2, abs_of_pos (by positivity)]
    exact one_div_lt_one_div_of_lt (by positivity)
      (mul_lt_mul_of_pos_left (h1.trans (one_lt_tau_zero hφ hτ)) hk)
  · refine Or.inl ?_
    rw [re_I_div]
    exact div_ne_zero hz (mul_ne_zero hk.ne' (normSq_pos.2 fun h ↦ hz (by simp [h])).ne')

/-- `H` is real on the real line. -/
theorem phase_im_ofReal (hτ : IsZeroSeq φ τ) {x : ℝ} (hx : x ≠ 0) :
    (phase τ x).im = 0 := by
  have h := phase_conj hτ (mem_phaseDomain_of_re_ne (τ := τ) (z := x) (by simpa using hx))
  rw [conj_ofReal] at h
  exact conj_eq_iff_im.1 h.symm

/-- The value `x` of `H` at the point `i/(k ν(y))`, as a function of `y`. -/
noncomputable def xcurve (y : ℝ) : ℝ :=
  1 / 2 - 2 / Real.pi * Real.arctan (Real.exp (-(Real.pi * y)))

/-- The inverse of `xcurve`. -/
noncomputable def ycurve (x : ℝ) : ℝ :=
  -Real.log (Real.tan (Real.pi * (1 - 2 * x) / 4)) / Real.pi

/-- The angle used in `ycurve` is in `(0, π/2)`. -/
theorem angle_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    Real.pi * (1 - 2 * x) / 4 ∈ Ioo 0 (Real.pi / 2) := by
  have := Real.pi_pos
  constructor
  · have : 0 < 1 - 2 * x := by linarith [hx.2]
    positivity
  · nlinarith [hx.1]

/-- `ycurve` is a right inverse of `xcurve`. -/
theorem xcurve_ycurve {x : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    xcurve (ycurve x) = x := by
  have h := angle_mem_Ioo hx
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two h.1 h.2
  have hpi := Real.pi_ne_zero
  have h1 : -(Real.pi * ycurve x) = Real.log (Real.tan (Real.pi * (1 - 2 * x) / 4)) := by
    rw [ycurve]
    field_simp
  rw [xcurve, h1, Real.exp_log ht,
    Real.arctan_tan (by linarith [h.1, Real.pi_pos]) h.2]
  field_simp
  ring

/-- `xcurve` takes its values in `(-1/2, 1/2)`. -/
theorem xcurve_mem (y : ℝ) : xcurve y ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  have hpi := Real.pi_pos
  have : 0 < Real.arctan (Real.exp (-(Real.pi * y))) :=
    Real.arctan_pos.2 (Real.exp_pos _)
  have h2 := Real.arctan_lt_pi_div_two (Real.exp (-(Real.pi * y)))
  have h3 : 2 / Real.pi * Real.arctan (Real.exp (-(Real.pi * y))) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one hpi]
    linarith
  have h4 : 0 < 2 / Real.pi * Real.arctan (Real.exp (-(Real.pi * y))) := by positivity
  unfold xcurve
  constructor <;> linarith

/-- `ycurve` is a left inverse of `xcurve`. -/
theorem ycurve_xcurve (y : ℝ) : ycurve (xcurve y) = y := by
  have hpi := Real.pi_ne_zero
  have h1 : Real.pi * (1 - 2 * xcurve y) / 4 = Real.arctan (Real.exp (-(Real.pi * y))) := by
    rw [xcurve]
    field_simp
    ring
  rw [ycurve, h1, Real.tan_arctan, Real.log_exp]
  field_simp

/-- `xcurve 0 = 0`. -/
theorem xcurve_zero : xcurve 0 = 0 := by
  have hpi := Real.pi_ne_zero
  rw [xcurve, mul_zero, neg_zero, Real.exp_zero, Real.arctan_one]
  field_simp
  ring

/-- `xcurve` is odd. -/
theorem xcurve_neg (y : ℝ) : xcurve (-y) = -xcurve y := by
  have hpi := Real.pi_ne_zero
  have h : Real.exp (-(Real.pi * -y)) = (Real.exp (-(Real.pi * y)))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  rw [xcurve, xcurve, h, Real.arctan_inv_of_pos (Real.exp_pos _)]
  field_simp
  ring

/-- `ycurve` is odd. -/
theorem ycurve_neg {x : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    ycurve (-x) = -ycurve x := by
  conv_lhs => rw [← xcurve_ycurve hx]
  rw [← xcurve_neg, ycurve_xcurve]

/-- `ycurve` is continuous on `(-1/2, 1/2)`. -/
theorem continuousAt_ycurve {x : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    ContinuousAt ycurve x := by
  have h := angle_mem_Ioo hx
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two h.1 h.2
  have hc : Real.cos (Real.pi * (1 - 2 * x) / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1, Real.pi_pos], h.2⟩).ne'
  have h1 : ContinuousAt (fun x : ℝ ↦ Real.tan (Real.pi * (1 - 2 * x) / 4)) x :=
    (Real.continuousAt_tan.2 hc).comp (f := fun x : ℝ ↦ Real.pi * (1 - 2 * x) / 4)
      (by fun_prop)
  exact (h1.log ht.ne').neg.div_const _

/-- `ycurve x → ∞` when `x → 1/2`. -/
theorem tendsto_ycurve : Tendsto ycurve (𝓝[<] (1 / 2)) atTop := by
  have hpi := Real.pi_pos
  have hmem : ∀ᶠ x : ℝ in 𝓝[<] (1 / 2), x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
    Ioo_mem_nhdsLT (by norm_num)
  have h1 : Tendsto (fun x : ℝ ↦ Real.tan (Real.pi * (1 - 2 * x) / 4)) (𝓝[<] (1 / 2))
      (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hmem.mono fun x hx ↦
      Real.tan_pos_of_pos_of_lt_pi_div_two (angle_mem_Ioo hx).1 (angle_mem_Ioo hx).2⟩
    have h2 : ContinuousAt (fun x : ℝ ↦ Real.tan (Real.pi * (1 - 2 * x) / 4)) (1 / 2) := by
      refine (Real.continuousAt_tan.2 ?_).comp (f := fun x : ℝ ↦ Real.pi * (1 - 2 * x) / 4)
        (by fun_prop)
      norm_num
    have h3 := h2.tendsto
    norm_num at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have h4 := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  exact h4.atTop_div_const hpi

/-- The properties of the curve `Re H = 1` given by `exists_curve`. -/
structure IsCurve (τ : ℕ → ℝ) (ν : ℝ → ℂ) : Prop where
  continuous : Continuous ν
  mem : ∀ y, 1 / 2 < (ν y).re ∧ (ν y).re < 1 ∧ phase τ (ν y) = 1 + y * I
  unique : ∀ z : ℂ, 0 < z.re → ∀ y : ℝ, phase τ z = 1 + y * I → z = ν y
  neg : ∀ y, ν (-y) = starRingEnd ℂ (ν y)

/-- The boundary density of the curve `ν`. -/
noncomputable def density (ν : ℝ → ℂ) (x : ℝ) : ℝ :=
  if |x| < 1 / 2 then (I / (invConst * ν (ycurve x))).im else 0


/-- The curve does not pass through `0`. -/
theorem IsCurve.ne_zero (hν : IsCurve τ ν) (y : ℝ) : ν y ≠ 0 := fun h ↦ by
  have := (hν.mem y).1
  rw [h, zero_re] at this
  norm_num at this

/-- The image of the curve is in the upper half plane. -/
theorem IsCurve.im_pos (hν : IsCurve τ ν) (y : ℝ) : 0 < (I / (invConst * ν y)).im := by
  rw [im_I_div]
  have h1 : 0 < (ν y).re := one_half_pos.trans (hν.mem y).1
  exact div_pos h1 (mul_pos invConst_pos (normSq_pos.2 (hν.ne_zero y)))

/-- The curve goes to infinity. -/
theorem IsCurve.tendsto_norm (hν : IsCurve τ ν) (hφ : IsExtremal 1 φ)
    (hτ : IsZeroSeq φ τ) : Tendsto (fun y ↦ ‖ν y‖) atTop atTop := by
  set C := ‖phase τ 1 - 1‖
  have h : ∀ y, 0 ≤ y → (y - C - 9 / 10) * (10 / 19) ≤ ‖ν y‖ := by
    intro y hy
    have h1 := norm_phase_sub_le hφ hτ (z := ν y) (w := 1) (hν.mem y).1.le
      (by rw [one_re]; norm_num)
    rw [(hν.mem y).2.2] at h1
    have h2 : ‖ν y - 1‖ ≤ ‖ν y‖ + 1 := by simpa using norm_sub_le (ν y) 1
    have h3 : y ≤ ‖(1 : ℂ) + y * I‖ := by
      have := Complex.abs_im_le_norm (1 + y * I)
      simpa [abs_of_nonneg hy] using this
    have h4 : (1 : ℂ) + y * I =
        ((1 + y * I - ν y) - (phase τ 1 - 1)) + (ν y + (phase τ 1 - 1)) := by ring
    have h5 : ‖(1 : ℂ) + y * I‖ ≤ ‖(1 + y * I - ν y) - (phase τ 1 - 1)‖ + (‖ν y‖ + C) := by
      conv_lhs => rw [h4]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    linarith
  refine tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono h) ?_
  refine Tendsto.atTop_mul_const (by norm_num) ?_
  simp only [sub_eq_add_neg]
  exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_id)

/-- `|e^{iπs}| < 1` means `Im s > 0`. -/
theorem norm_exp_I_pi (s : ℂ) : ‖exp (I * Real.pi * s)‖ = Real.exp (-(Real.pi * s.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [mul_re, mul_im]

/-- The solution `u` of the Cayley equation with `V = -e^{-πy}` is `u = e^{iπ xcurve y}`. -/
private theorem eq_exp_xcurve {u : ℂ} {y : ℝ}
    (h : -(Real.exp (-(Real.pi * y)) : ℂ) * (1 - I * u) = I * (1 + I * u)) :
    u = exp (I * Real.pi * xcurve y) := by
  set r := Real.exp (-(Real.pi * y)) with hr
  have h0 : (1 : ℂ) + I * r ≠ 0 := fun h ↦ by
    have := congrArg re h
    simp at this
  have hu : u = (r + I) / (1 + I * r) := by
    rw [eq_div_iff h0]
    linear_combination h + u * I_sq
  set θ := Real.arctan r
  have h1 : I * Real.pi * (xcurve y : ℂ) = Real.pi / 2 * I - θ * I - θ * I := by
    have h2 : Real.pi * xcurve y = Real.pi / 2 - θ - θ := by
      rw [xcurve, ← hr]
      have := Real.pi_ne_zero
      field_simp
      ring
    have h3 := congrArg (fun t : ℝ ↦ (t : ℂ) * I) h2
    push_cast at h3
    linear_combination h3
  have hc : 0 < Real.cos θ := Real.cos_arctan_pos r
  have hs : Real.sin θ = r * Real.cos θ := by
    have h := Real.tan_arctan r
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hc.ne'] at h
    exact h
  have h4 : exp (-(θ * I)) = Real.cos θ * (1 - I * r) := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← ofReal_cos,
      ← ofReal_sin, hs]
    push_cast
    ring
  have h7 : exp (Real.pi / 2 * I) = I := by rw [exp_mul_I]; simp
  have h8 : (Real.cos θ : ℂ) ^ 2 * (1 + (r : ℂ) ^ 2) = 1 := by
    have h : Real.cos θ ^ 2 * (1 + r ^ 2) = 1 := by
      rw [Real.cos_sq_arctan, one_div_mul_cancel (by positivity)]
    exact_mod_cast h
  rw [h1, sub_eq_add_neg, sub_eq_add_neg, Complex.exp_add, Complex.exp_add, h7, hu,
    div_eq_iff h0, h4]
  linear_combination (-(I * (1 - I * r))) * h8 +
    ((r : ℂ) + I * (Real.cos θ : ℂ) ^ 2 * (1 - I * r) * (r : ℂ) ^ 2) * I_sq

/-- The values of `H` on the curve `i/(kν)`, for `Re w > 0` or `y = 0`. -/
theorem IsCurve.phase_eq_of_pos (hν : IsCurve τ ν) (hφ : IsExtremal 1 φ)
    (hτ : IsZeroSeq φ τ) (y : ℝ) (hw : 0 < (I / (invConst * ν y)).re ∨ y = 0) :
    phase τ (I / (invConst * ν y)) = xcurve y := by
  have hk := invConst_pos
  set z := ν y with hz
  set w := I / (invConst * z) with hwdef
  obtain ⟨hz1, hz2, hz3⟩ := hν.mem y
  rw [← hz] at hz1 hz2 hz3
  have hz0 : 0 < z.re := one_half_pos.trans hz1
  have hwmem : w ∈ phaseDomain τ := I_div_mem_phaseDomain hφ hτ hz0 hz2
  have hC := exp_phase_mul hφ hτ (mem_phaseDomain_of_re_ne hz0.ne') hwmem
  rw [← hwdef, hz3] at hC
  set r := Real.exp (-(Real.pi * y)) with hr
  have hV : exp (I * Real.pi * (1 + y * I)) = -(r : ℂ) := by
    have : I * Real.pi * (1 + y * I) = Real.pi * I + ((-(Real.pi * y) : ℝ) : ℂ) := by
      push_cast
      linear_combination (Real.pi * y : ℂ) * I_sq
    rw [this, Complex.exp_add, exp_pi_mul_I, ← ofReal_exp, neg_one_mul]
  rw [hV] at hC
  set u := exp (I * Real.pi * phase τ w) with hu
  have hu2 : u = exp (I * Real.pi * xcurve y) := eq_exp_xcurve hC
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hu.symm.trans hu2)
  have hn' : phase τ w = xcurve y + 2 * n := by
    have h : (I * Real.pi : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
    refine mul_left_cancel₀ h ?_
    rw [hn]
    ring
  rcases hw with hw | rfl
  · have hwn : ‖w‖ < 2 / Real.pi := by
      have h1 : 1 / 2 < ‖z‖ := hz1.trans_le (re_le_norm z)
      rw [hwdef, norm_div, norm_I, norm_mul, norm_real, Real.norm_of_nonneg hk.le,
        div_lt_div_iff₀ (mul_pos hk (one_half_pos.trans h1)) Real.pi_pos, one_mul]
      have := pi_le_invConst
      nlinarith [Real.pi_pos]
    have h2 : 2 / Real.pi < 1 := by
      rw [div_lt_one Real.pi_pos]
      linarith [Real.pi_gt_three]
    have h3 : (phase τ w).re = xcurve y + 2 * n := by
      rw [hn']
      simp
    have h4 := phase_re_pos hτ hw
    have h5 : (phase τ w).re < 3 / 2 := by
      rcases le_or_gt w.re (1 / 2) with h | h
      · linarith [phase_re_lt_one hφ hτ hw h]
      · have := phase_re_lt_add hφ hτ h.le
        linarith [re_le_norm w]
    have h6 := xcurve_mem y
    have h7 : -1 < n := by
      have : (-1 : ℝ) < n := by linarith [h6.2]
      exact_mod_cast this
    have h8 : n < 1 := by
      have : (n : ℝ) < 1 := by linarith [h6.1]
      exact_mod_cast this
    have h9 : n = 0 := by omega
    rw [hn', h9, Int.cast_zero, mul_zero, add_zero]
  · have hzr : z.im = 0 := by
      have h := hν.neg 0
      rw [neg_zero, ← hz] at h
      exact conj_eq_iff_im.1 h.symm
    have hwre : w.re = 0 := by rw [hwdef, re_I_div, hzr, zero_div]
    have h1 : starRingEnd ℂ w = -w :=
      Complex.ext (by simp [hwre]) (by simp)
    have h2 := phase_conj hτ hwmem
    rw [h1, phase_neg hτ hwmem] at h2
    have h3 : (phase τ w).re = 0 := by
      have := congrArg re h2
      rw [neg_re, conj_re] at this
      linarith
    have h4 : (phase τ w).im = 0 := by
      rw [hn']
      simp
    rw [xcurve_zero, ofReal_zero]
    exact Complex.ext h3 h4

/-- The values of `H` on the curve `i/(kν)`. -/
theorem IsCurve.phase_eq (hν : IsCurve τ ν) (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ)
    (y : ℝ) : phase τ (I / (invConst * ν y)) = xcurve y := by
  have hk := invConst_pos
  obtain ⟨hz1, hz2, hz3⟩ := hν.mem y
  have hz0 : 0 < (ν y).re := one_half_pos.trans hz1
  have hwre : (I / (invConst * ν y)).re = (ν y).im / (invConst * normSq (ν y)) := re_I_div _
  have hn : 0 < invConst * normSq (ν y) := mul_pos hk (normSq_pos.2 (hν.ne_zero y))
  rcases lt_trichotomy (ν y).im 0 with h | h | h
  · have hwmem := I_div_mem_phaseDomain hφ hτ hz0 hz2
    have h1 : I / (invConst * ν (-y)) = -starRingEnd ℂ (I / (invConst * ν y)) := by
      rw [hν.neg, map_div₀, map_mul, conj_I, conj_ofReal, neg_div, neg_neg]
    have h2 : 0 < (I / (invConst * ν (-y))).re := by
      rw [h1, neg_re, conj_re, hwre, ← neg_div]
      exact div_pos (neg_pos.2 h) hn
    have h3 := hν.phase_eq_of_pos hφ hτ (-y) (Or.inl h2)
    have hcm : starRingEnd ℂ (I / (invConst * ν y)) ∈ phaseDomain τ := by
      rcases hwmem with h | h
      exacts [Or.inl (by rwa [conj_re]), Or.inr (by rwa [conj_im, abs_neg])]
    rw [h1, phase_neg hτ hcm, phase_conj hτ hwmem, xcurve_neg, ofReal_neg, neg_inj] at h3
    have h4 := congrArg (starRingEnd ℂ) h3
    rwa [conj_conj, conj_ofReal] at h4
  · have hzr : ((ν y).re : ℂ) = ν y := Complex.ext (by simp) (by simp [h])
    have h1 := phase_im_ofReal hτ hz0.ne'
    rw [hzr, hz3] at h1
    exact hν.phase_eq_of_pos hφ hτ y (Or.inr (by simpa using h1))
  · exact hν.phase_eq_of_pos hφ hτ y (Or.inl (hwre ▸ div_pos h hn))

/-- The density at the point `xcurve y`. -/
theorem IsCurve.density_xcurve (ν : ℝ → ℂ) (y : ℝ) :
    density ν (xcurve y) = (I / (invConst * ν y)).im := by
  rw [density, ite_eq_left (abs_lt.2 (xcurve_mem y)), ycurve_xcurve]

/-- The domain above the curve: the points `w` of the upper half plane with `Re H(i/(kw)) < 1`. -/
def upperDomain (τ : ℕ → ℝ) : Set ℂ :=
  {w | 0 < w.im ∧ (phase τ (I / (invConst * w))).re < 1}

/-- `i/(kw)` is in the right half plane for `Im w > 0`. -/
theorem re_I_div_pos {w : ℂ} (hw : 0 < w.im) : 0 < (I / (invConst * w)).re := by
  rw [re_I_div]
  exact div_pos hw (mul_pos invConst_pos (normSq_pos.2 fun h ↦ by simp [h] at hw))

/-- `w ↦ H(i/(kw))` is continuous in the upper half plane. -/
theorem continuousAt_phase_I_div (hτ : IsZeroSeq φ τ) {w : ℂ}
    (hw : 0 < w.im) : ContinuousAt (fun w ↦ phase τ (I / (invConst * w))) w := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have h1 : ContinuousAt (phase τ) (I / (invConst * w)) :=
    ((differentiableOn_phase hτ).differentiableAt ((isOpen_phaseDomain τ).mem_nhds
      (mem_phaseDomain_of_re_ne (re_I_div_pos hw).ne'))).continuousAt
  exact h1.comp (f := fun w : ℂ ↦ I / (invConst * w)) (continuousAt_const.div
    (continuousAt_const.mul continuousAt_id)
    (mul_ne_zero (ofReal_ne_zero.2 invConst_pos.ne') hw0))

/-- The upper domain is open. -/
theorem isOpen_upperDomain (hτ : IsZeroSeq φ τ) :
    IsOpen (upperDomain τ) := by
  have h : ContinuousOn (fun w ↦ (phase τ (I / (invConst * w))).re) {w | 0 < w.im} :=
    fun w hw ↦ (Complex.continuous_re.continuousAt.comp
      (continuousAt_phase_I_div hτ hw)).continuousWithinAt
  exact h.isOpen_inter_preimage (isOpen_lt continuous_const Complex.continuous_im) isOpen_Iio

/-- The upper domain is contained in the domain of `H`. -/
theorem upperDomain_subset (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {w : ℂ}
    (hw : w ∈ upperDomain τ) : w ∈ phaseDomain τ := by
  by_cases h : w.re = 0
  · set z := I / (invConst * w) with hz
    have hz0 : 0 < z.re := re_I_div_pos hw.1
    have h1 := phase_re_pos hτ hz0
    have := I_div_mem_phaseDomain hφ hτ hz0 (h1.trans hw.2)
    rwa [hz, I_div_I_div] at this
  · exact mem_phaseDomain_of_re_ne h

/-- On the upper domain `u = e^{iπH(w)}` is the Cayley transform of `V = e^{iπH(i/(kw))}`, and
`Im V > 0`. -/
theorem cayley_of_mem (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {w : ℂ}
    (hw : w ∈ upperDomain τ) :
    0 < (exp (I * Real.pi * phase τ (I / (invConst * w)))).im ∧
      exp (I * Real.pi * phase τ w) *
          (1 - I * exp (I * Real.pi * phase τ (I / (invConst * w)))) =
        I - exp (I * Real.pi * phase τ (I / (invConst * w))) := by
  set z := I / (invConst * w) with hz
  have hz0 : 0 < z.re := re_I_div_pos hw.1
  have h1 := phase_re_pos hτ hz0
  have hwz : I / (invConst * z) = w := by rw [hz, I_div_I_div]
  constructor
  · rw [Complex.exp_im]
    refine mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · simpa [mul_im, mul_re] using mul_pos Real.pi_pos (hz0.trans h1)
    · simpa [mul_im, mul_re] using mul_lt_mul_of_pos_left hw.2 Real.pi_pos
  · have h := exp_phase_mul hφ hτ (mem_phaseDomain_of_re_ne hz0.ne')
      (hwz.symm ▸ upperDomain_subset hφ hτ hw)
    rw [hwz] at h
    linear_combination h + exp (I * Real.pi * phase τ w) * I_sq

/-- `H` maps the upper domain to the upper half plane. -/
theorem phase_im_pos (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {w : ℂ}
    (hw : w ∈ upperDomain τ) : 0 < (phase τ w).im := by
  obtain ⟨hV, h⟩ := cayley_of_mem hφ hτ hw
  set V := exp (I * Real.pi * phase τ (I / (invConst * w)))
  set u := exp (I * Real.pi * phase τ w) with hu
  have h1 : normSq (I - V) < normSq (1 - I * V) := by
    simp only [normSq_apply, sub_re, sub_im, I_re, I_im, one_re, one_im, mul_re, mul_im]
    nlinarith
  have h2 : normSq u * normSq (1 - I * V) = normSq (I - V) := by rw [← map_mul, h]
  have h3 : normSq u < 1 := by
    by_contra h4
    have := mul_le_mul_of_nonneg_right (not_lt.1 h4) (normSq_nonneg (1 - I * V))
    linarith
  have h4 : ‖u‖ < 1 := by
    rw [normSq_eq_norm_sq] at h3
    nlinarith [norm_nonneg u]
  rw [hu, norm_exp_I_pi, Real.exp_lt_one_iff, neg_lt_zero] at h4
  exact pos_of_mul_pos_right h4 Real.pi_pos.le

/-- The density is even. -/
theorem IsCurve.density_neg (hν : IsCurve τ ν) (x : ℝ) : density ν (-x) = density ν x := by
  unfold density
  rw [abs_neg]
  split_ifs with h
  · rw [ycurve_neg (abs_lt.1 h), hν.neg, im_I_div, im_I_div, conj_re, normSq_conj]
  · rfl

/-- The density vanishes outside `(-1/2, 1/2)`. -/
theorem density_eq_zero (ν : ℝ → ℂ) {x : ℝ} (hx : 1 / 2 ≤ |x|) : density ν x = 0 := by
  rw [density, ite_eq_right (not_lt.2 hx)]

/-- The density is positive on `(-1/2, 1/2)`. -/
theorem IsCurve.density_pos (hν : IsCurve τ ν) {x : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    0 < density ν x := by
  rw [density, ite_eq_left (abs_lt.2 hx)]
  exact hν.im_pos _

/-- The density is continuous. -/
theorem IsCurve.continuous_density (hν : IsCurve τ ν) (hφ : IsExtremal 1 φ)
    (hτ : IsZeroSeq φ τ) : Continuous (density ν) := by
  have hk := invConst_pos
  have hin : ∀ x, |x| < 1 / 2 → ContinuousAt (density ν) x := by
    intro x hx
    have h1 : density ν =ᶠ[𝓝 x] fun x ↦ (I / (invConst * ν (ycurve x))).im := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt_const hx] with y hy
      rw [density, ite_eq_left hy]
    refine ContinuousAt.congr ?_ h1.symm
    have h2 : ContinuousAt (fun x ↦ ν (ycurve x)) x :=
      hν.continuous.continuousAt.comp (continuousAt_ycurve (abs_lt.1 hx))
    exact Complex.continuous_im.continuousAt.comp (continuousAt_const.div
      (continuousAt_const.mul h2) (mul_ne_zero (ofReal_ne_zero.2 hk.ne') (hν.ne_zero _)))
  have hhalf : ContinuousAt (density ν) (1 / 2) := by
    have h0 : density ν (1 / 2) = 0 := density_eq_zero ν (le_abs_self _)
    rw [ContinuousAt, h0, ← nhdsLT_sup_nhdsGE, tendsto_sup]
    constructor
    · have h1 : Tendsto (fun x ↦ 1 / (invConst * ‖ν (ycurve x)‖)) (𝓝[<] (1 / 2)) (𝓝 0) := by
        have := ((hν.tendsto_norm hφ hτ).comp tendsto_ycurve).const_mul_atTop hk
        exact this.inv_tendsto_atTop.congr fun x ↦ (one_div _).symm
      refine squeeze_zero_norm' ?_ h1
      refine Eventually.of_forall fun x ↦ ?_
      unfold density
      split_ifs
      · refine (Complex.abs_im_le_norm _).trans_eq ?_
        rw [norm_div, norm_I, norm_mul, norm_real, Real.norm_of_nonneg hk.le]
      · rw [norm_zero]
        positivity
    · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
      exact (density_eq_zero ν ((mem_Ici.1 hx).trans (le_abs_self _))).symm
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases lt_trichotomy |x| (1 / 2) with h | h | h
  · exact hin x h
  · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 h with rfl | rfl
    · exact hhalf
    · have h1 : density ν = density ν ∘ Neg.neg := funext fun x ↦ (hν.density_neg x).symm
      rw [h1]
      refine ContinuousAt.comp ?_ continuousAt_neg
      rwa [neg_neg]
  · have h1 : (fun _ ↦ (0 : ℝ)) =ᶠ[𝓝 x] density ν := by
      filter_upwards [continuous_abs.continuousAt.eventually_const_lt h] with y hy
      exact (density_eq_zero ν hy.le).symm
    exact continuousAt_const.congr h1

/-- `|Im H(i/(kw))| → ∞` when `w → 0` in the upper domain. -/
private theorem tendsto_abs_im_phase_I_div (hτ : IsZeroSeq φ τ) :
    Tendsto (fun w ↦ |(phase τ (I / (invConst * w))).im|) (𝓝[upperDomain τ] 0) atTop := by
  set F := 𝓝[upperDomain τ] (0 : ℂ)
  have hk := invConst_pos
  have hz : Tendsto (fun w ↦ I / (invConst * w)) F (Bornology.cobounded ℂ) := by
    have h1 : F ≤ 𝓝[≠] (0 : ℂ) := nhdsWithin_mono _ fun w hw h ↦ by
      rw [mem_singleton_iff] at h
      have := hw.1
      simp [h] at this
    have h2 := (tendsto_inv₀_nhdsNE_zero (α := ℂ)).mono_left h1
    rw [← tendsto_norm_atTop_iff_cobounded] at h2 ⊢
    have h3 := h2.const_mul_atTop (inv_pos.2 hk)
    refine h3.congr fun w ↦ ?_
    rw [norm_div, norm_I, norm_mul, norm_real, Real.norm_of_nonneg hk.le, norm_inv, one_div,
      mul_inv]
  have hHz := tendsto_norm_cobounded_atTop.comp ((tendsto_phase_cobounded hτ).comp hz)
  refine tendsto_atTop_mono' F ?_ (tendsto_atTop_add_const_right F (-1) hHz)
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hz0 := re_I_div_pos hw.1
  have h1 := hz0.trans (phase_re_pos hτ hz0)
  have := norm_le_abs_re_add_abs_im (phase τ (I / (invConst * w)))
  rw [abs_of_pos h1] at this
  have := hw.2
  simp only [Function.comp_apply]
  linarith

/-- If `u (1 - iV) = i - V` with `|V| = e^{-πt}` and `|t| ≥ 1`, then `u² + 1` is small. -/
private theorem norm_sq_add_one_le {u V : ℂ} {t : ℝ} (h : u * (1 - I * V) = I - V)
    (hVn : ‖V‖ = Real.exp (-(Real.pi * t))) (h1 : 1 ≤ |t|) :
    ‖u ^ 2 + 1‖ ≤ 4 / (Real.exp (Real.pi * |t|) - 2) := by
  have h3 : 2 < Real.exp (Real.pi * |t|) := by
    have h4 := Real.add_one_le_exp (Real.pi * |t|)
    have h5 : Real.pi * 1 ≤ Real.pi * |t| := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
    have := Real.pi_gt_three
    linarith
  have h4 : |‖V‖ - 1| ≤ ‖1 - I * V‖ := by
    have := abs_norm_sub_norm_le 1 (I * V)
    rwa [norm_one, norm_mul, norm_I, one_mul, abs_sub_comm] at this
  have h5 : ‖V‖ * (Real.exp (Real.pi * |t|) - 2) ≤ (‖V‖ - 1) ^ 2 := by
    have h6 : ‖V‖ * Real.exp (Real.pi * |t|) ≤ ‖V‖ ^ 2 + 1 := by
      rw [hVn, ← Real.exp_add, ← Real.exp_natCast_mul]
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h, neg_add_cancel, Real.exp_zero]
        linarith [Real.exp_pos ((2 : ℕ) * -(Real.pi * t))]
      · rw [abs_of_nonpos h]
        have : -(Real.pi * t) + Real.pi * -t = (2 : ℕ) * -(Real.pi * t) := by
          push_cast
          ring
        rw [this]
        linarith
    nlinarith
  have hV0 : 0 < ‖V‖ := hVn ▸ Real.exp_pos _
  have h6 : 0 < (‖V‖ - 1) ^ 2 := (mul_pos hV0 (by linarith)).trans_le h5
  have h7 : (‖V‖ - 1) ^ 2 ≤ ‖1 - I * V‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  have h0 : (1 : ℂ) - I * V ≠ 0 := norm_pos_iff.1 <| by
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by simpa using h6.trans_le h7)
  have h2 : u ^ 2 + 1 = -4 * I * V / (1 - I * V) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 h0)]
    have h3 : (u ^ 2 + 1) * (1 - I * V) ^ 2 = (I - V) ^ 2 + (1 - I * V) ^ 2 := by
      rw [← h]
      ring
    rw [h3]
    linear_combination (1 + V ^ 2) * I_sq
  rw [h2, norm_div, norm_pow, norm_mul, norm_mul, norm_neg, norm_I, mul_one]
  rw [show ‖(4 : ℂ)‖ = 4 by norm_num, div_le_div_iff₀ (h6.trans_le h7) (by linarith)]
  nlinarith

/-- `e^{2πiH(w)} + 1 → 0` when `w → 0` in the upper domain. -/
private theorem tendsto_exp_sq_add_one (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    Tendsto (fun w ↦ exp (I * Real.pi * phase τ w) ^ 2 + 1) (𝓝[upperDomain τ] 0) (𝓝 0) := by
  have him := tendsto_abs_im_phase_I_div (φ := φ) hτ
  have hb : Tendsto (fun w ↦ 4 / (Real.exp (Real.pi * |(phase τ (I / (invConst * w))).im|) - 2))
      (𝓝[upperDomain τ] 0) (𝓝 0) := by
    refine Tendsto.const_div_atTop ?_ 4
    exact tendsto_atTop_add_const_right _ (-2)
      (Real.tendsto_exp_atTop.comp (him.const_mul_atTop Real.pi_pos))
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [self_mem_nhdsWithin, him.eventually_ge_atTop 1] with w hw h1
  exact norm_sq_add_one_le (cayley_of_mem hφ hτ hw).2 (norm_exp_I_pi _) h1

/-- On the level set `P ≥ ε` of the closed upper half plane, `e^{2πis} + 1` stays away from `0`. -/
private theorem exists_pos_le_norm_exp_sq_add_one {m : ℝ → ℝ} (hm : IsDensity m) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ s : ℂ, ε ≤ poisson m s → 0 ≤ s.im → δ ≤ ‖exp (I * Real.pi * s) ^ 2 + 1‖ := by
  have hg : Continuous (fun s : ℂ ↦ ‖exp (I * Real.pi * s) ^ 2 + 1‖) := by fun_prop
  obtain ⟨δ, hδ, hK⟩ := (hm.isCompact_le_poisson hε).exists_forall_le' hg.continuousOn
    (a := 0) (fun s hs ↦ by
      refine norm_pos_iff.2 fun h ↦ ?_
      have h1 : ‖exp (I * Real.pi * s) ^ 2‖ = 1 := by
        rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_one]
      rw [norm_pow, norm_exp_I_pi] at h1
      have h2 := (pow_eq_one_iff_of_nonneg (Real.exp_pos _).le two_ne_zero).1 h1
      rw [Real.exp_eq_one_iff, neg_eq_zero, mul_eq_zero] at h2
      have h3 : (s.re : ℂ) = s :=
        Complex.ext (by simp) (by simpa using (h2.resolve_left Real.pi_ne_zero).symm)
      have h4 : ε ≤ m s.re := by
        rw [← IsDensity.poisson_ofReal (m := m), h3]
        exact hs.1
      have h5 : |s.re| < 1 / 2 := by
        by_contra h6
        rw [hm.eq_zero _ (not_lt.1 h6)] at h4
        linarith
      rw [← h3, ← Complex.exp_natCast_mul] at h
      have h6 := congrArg re h
      have h7 : ((2 : ℕ) : ℂ) * (I * Real.pi * s.re) = ((2 * Real.pi * s.re : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [h7, add_re, exp_ofReal_mul_I_re, one_re, zero_re] at h6
      have h8 : Real.cos (Real.pi * s.re) = 0 := by
        have h9 := Real.cos_two_mul (Real.pi * s.re)
        rw [← mul_assoc] at h9
        exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
      refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' h8
      · nlinarith [(abs_lt.1 h5).1, Real.pi_pos]
      · nlinarith [(abs_lt.1 h5).2, Real.pi_pos])
  exact ⟨δ, hδ, fun s h1 h2 ↦ hK s ⟨h1, h2⟩⟩

/-- The limit `Im H → 0`, `P(H) → 0` at the point `0` of the boundary of the upper domain. -/
theorem tendsto_at_zero (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {m : ℝ → ℝ}
    (hm : IsDensity m) :
    Tendsto (fun w ↦ (phase τ w).im) (𝓝[upperDomain τ] 0) (𝓝 0) ∧
      Tendsto (fun w ↦ poisson m (phase τ w)) (𝓝[upperDomain τ] 0) (𝓝 0) := by
  have hsq := tendsto_exp_sq_add_one hφ hτ
  constructor
  · have h1 : Tendsto (fun w ↦ ‖exp (I * Real.pi * phase τ w) ^ 2‖) (𝓝[upperDomain τ] 0)
        (𝓝 1) := by
      simpa using (hsq.sub_const 1).norm
    have h2 := (h1.log one_ne_zero).div_const (-(2 * Real.pi))
    rw [Real.log_one, zero_div] at h2
    refine h2.congr fun w ↦ ?_
    rw [norm_pow, norm_exp_I_pi, Real.log_pow, Real.log_exp]
    have := Real.pi_ne_zero
    push_cast
    field_simp
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hK⟩ := exists_pos_le_norm_exp_sq_add_one hm hε
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_zero_iff_norm_tendsto_zero.1 hsq).eventually_lt_const hδ] with w hw h1
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hm.poisson_nonneg _)]
    by_contra h2
    exact (hK _ (not_lt.1 h2) (phase_im_pos hφ hτ hw).le).not_gt h1

end HBFunction
