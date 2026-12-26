/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.FunctionalEq
public import HBFunction.Spectrum
public import HBFunction.Kappa.Condition

/-!
# The condition that determines `𝒞₁` and `L_τ(1)`

Section 5.3 of the survey. If the constants of the functional equation of an eigenfunction `f` of
`𝓛_{a,b}` with real simple zeros satisfy `κ₊ e^{iπ/4} + κ₋ e^{-iπ/4} = 0`, then
`ab = π/(4 𝒞₁)` and `f` is a multiple of `Φ(2bz/π)` (`kappa_condition`); `Φ` satisfies the
condition (`kappa_condition_twistedProd`). The condition is written in terms of the density of the
Fourier transform of `f` (`kappa_condition_iff_density`) and of its Legendre coefficients
(`kappa_condition_iff_series`).

The proofs are Section M13 of the blueprint. `kappa_condition` is reduced by a dilation to
`b = π/2`, `f(0) = 1`, where the helper files in `HBFunction/Kappa/` give `a = 1/(2 𝒞₁)`.

## Implementation notes

* NOTEBOOK: the survey says that the condition is equivalent to `ab = π/(4 𝒞₁)`; only one
  implication is true.
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {φ : ℂ → ℂ} {τ : ℕ → ℝ}

/-- The functional equation of `Φ`, written with the constants `κ_±`. -/
private theorem functionalEq_twistedProd (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {z : ℂ}
    (hz : z ≠ 0) : z * exp (1 / (2 * C₁) / (2 * z)) * twistedProd τ z =
      exp (I * Real.pi / 4) / (2 * √(Real.pi * C₁)) * exp (-(I * (Real.pi / 2) * z)) *
          twistedProd τ (I * (1 / (2 * C₁)) / (2 * (Real.pi / 2) * z)) +
        exp (-(I * Real.pi / 4)) / (2 * √(Real.pi * C₁)) * exp (I * (Real.pi / 2) * z) *
          twistedProd τ (-(I * (1 / (2 * C₁)) / (2 * (Real.pi / 2) * z))) := by
  have hC : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 C₁_pos.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : (√(Real.pi * C₁) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (mul_pos Real.pi_pos C₁_pos))
  have h := solvesFunctionalEq_twistedProd hφ hτ z hz
  have e1 : I * (1 / (2 * (C₁ : ℂ))) / (2 * ((Real.pi : ℂ) / 2) * z) =
      -(1 / (2 * Real.pi * I * C₁ * z)) := by
    field_simp
    rw [I_sq]
  have e2 : (1 : ℂ) / (2 * C₁) / (2 * z) = 1 / (4 * C₁ * z) := by field_simp; ring
  rw [e1, neg_neg, e2, mul_assoc, mul_comm (exp _), h]
  have x1 : exp (-(I * Real.pi / 4) + I * Real.pi / 2 * z) =
      exp (-(I * Real.pi / 4)) * exp (I * (Real.pi / 2) * z) := by
    rw [← Complex.exp_add]; ring_nf
  have x2 : exp (I * Real.pi / 4 - I * Real.pi / 2 * z) =
      exp (I * Real.pi / 4) * exp (-(I * (Real.pi / 2) * z)) := by
    rw [← Complex.exp_add]; ring_nf
  rw [x1, x2]
  field_simp
  ring

/-- The condition holds for the constants of `Φ`. -/
private theorem cond_exp (d : ℂ) :
    exp (I * Real.pi / 4) / d * exp (I * Real.pi / 4) +
      exp (-(I * Real.pi / 4)) / d * exp (-(I * Real.pi / 4)) = 0 := by
  have h1 : exp (I * Real.pi / 4) * exp (I * Real.pi / 4) = I := by
    rw [← Complex.exp_add, show I * Real.pi / 4 + I * Real.pi / 4 = Real.pi / 2 * I by ring,
      exp_pi_div_two_mul_I]
  have h2 : exp (-(I * Real.pi / 4)) * exp (-(I * Real.pi / 4)) = -I := by
    rw [← Complex.exp_add, show -(I * Real.pi / 4) + -(I * Real.pi / 4) =
      -(Real.pi / 2) * I by ring, ← neg_div, exp_neg_pi_div_two_mul_I]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, h1, h2]
  ring

/-- Two exponentials of opposite frequencies cannot cancel at infinity. -/
private theorem eq_zero_of_tendsto_exp {A B : ℂ}
    (h : Tendsto (fun x : ℝ ↦ A * exp (I * x) + B * exp (-(I * x))) atTop (𝓝 0)) :
    A = 0 ∧ B = 0 := by
  have key : ∀ x0 : ℝ, A * exp (I * x0) + B * exp (-(I * x0)) = 0 := by
    intro x0
    have hu : Tendsto (fun n : ℕ ↦ x0 + n * (2 * Real.pi)) atTop atTop :=
      tendsto_atTop_add_const_left _ _
        (tendsto_natCast_atTop_atTop.atTop_mul_const Real.two_pi_pos)
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ ?_) (h.comp hu)
    have e : exp (I * ((x0 + n * (2 * Real.pi) : ℝ) : ℂ)) = exp (I * x0) := by
      rw [show I * ((x0 + n * (2 * Real.pi) : ℝ) : ℂ) = I * x0 + n * (2 * Real.pi * I) by
        push_cast; ring, Complex.exp_add, exp_nat_mul_two_pi_mul_I, mul_one]
    simp only [Function.comp, Complex.exp_neg, e]
  have h0 := key 0
  have h1 := key (Real.pi / 2)
  rw [show I * ((Real.pi / 2 : ℝ) : ℂ) = Real.pi / 2 * I by push_cast; ring, ← neg_mul,
    exp_pi_div_two_mul_I, ← neg_div, exp_neg_pi_div_two_mul_I] at h1
  simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h0
  have h2 : A - B = 0 := by
    have : (A - B) * I = 0 := by linear_combination h1
    simpa [I_ne_zero] using this
  exact ⟨by linear_combination (h0 + h2) / 2, by linear_combination (h0 - h2) / 2⟩

/-- Integration by parts for a density of class `C¹`. -/
private theorem mul_integral_exp {u u' : ℝ → ℂ} (hu : ContinuousOn u (Icc (-1) 1))
    (hu' : ContinuousOn u' (Icc (-1) 1)) (hd : ∀ ξ ∈ Ioo (-1 : ℝ) 1, HasDerivAt u (u' ξ) ξ)
    (x : ℝ) :
    I * x * (∫ ξ in (-1 : ℝ)..1, u ξ * exp (I * ξ * x)) =
      u 1 * exp (I * x) - u (-1) * exp (-(I * x)) -
        ∫ ξ in (-1 : ℝ)..1, u' ξ * exp (I * ξ * x) := by
  have huIcc : uIcc (-1 : ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
  have hv : ∀ ξ : ℝ, HasDerivAt (fun η : ℝ ↦ exp (I * η * x)) (I * x * exp (I * ξ * x)) ξ := by
    intro ξ
    have h1 : HasDerivAt (fun η : ℝ ↦ I * η * x) (I * x) ξ := by
      simpa using ((hasDerivAt_id ξ).ofReal_comp.const_mul I).mul_const (x : ℂ)
    rw [mul_comm]
    exact h1.cexp
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -1) (b := 1) (u := u) (u' := u') (v := fun η : ℝ ↦ exp (I * η * x))
    (v' := fun ξ : ℝ ↦ I * x * exp (I * ξ * x)) (huIcc ▸ hu) (by fun_prop)
    (by simpa using hd) (fun ξ _ ↦ hv ξ)
    (huIcc ▸ hu').intervalIntegrable (Continuous.intervalIntegrable (by fun_prop) _ _)
  have e : (∫ ξ in (-1 : ℝ)..1, u ξ * (I * x * exp (I * ξ * x))) =
      I * x * ∫ ξ in (-1 : ℝ)..1, u ξ * exp (I * ξ * x) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1 with ξ
    ring
  rw [e] at h
  rw [h]
  simp

/-- The Fourier integral of a density of class `C¹` tends to zero at infinity. -/
private theorem tendsto_integral_exp {u u' : ℝ → ℂ} (hu : ContinuousOn u (Icc (-1) 1))
    (hu' : ContinuousOn u' (Icc (-1) 1)) (hd : ∀ ξ ∈ Ioo (-1 : ℝ) 1, HasDerivAt u (u' ξ) ξ) :
    Tendsto (fun x : ℝ ↦ ∫ ξ in (-1 : ℝ)..1, u ξ * exp (I * ξ * x)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun x : ℝ ↦
    (‖u 1‖ + ‖u (-1)‖ + ∫ ξ in (-1 : ℝ)..1, ‖u' ξ‖) / x) ?_
    (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [le_div_iff₀ hx]
  have h := congrArg (‖·‖) (mul_integral_exp hu hu' hd x)
  simp only [norm_mul, norm_I, one_mul, Complex.norm_of_nonneg hx.le] at h
  rw [mul_comm, h]
  have hn : ∀ ξ : ℝ, ‖exp (I * ξ * x)‖ = 1 := fun ξ ↦ by
    rw [mul_assoc, ← ofReal_mul, norm_exp_I_mul_ofReal]
  have h1 : ‖exp (I * x)‖ = 1 := norm_exp_I_mul_ofReal x
  have h2 : ‖exp (-(I * x))‖ = 1 := by
    rw [show -(I * x) = I * ((-x : ℝ) : ℂ) by push_cast; ring, norm_exp_I_mul_ofReal]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans_eq ?_) ?_)
  · rw [norm_mul, norm_mul, h1, h2, mul_one, mul_one]
  · refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans_eq ?_
    simp only [norm_mul, hn, mul_one]

/-- `kappa_condition` for `b = π/2` and `f(0) = 1`. -/
private theorem kappa_condition_normalized (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {a : ℝ}
    (ha : 0 < a) {ev : ℂ} {f : ℂ → ℂ} (hf : IsEigenfunction a (Real.pi / 2) ev f) (h0 : f 0 = 1)
    (hz : ∀ z, f z = 0 → z.im = 0) {κp κm : ℂ}
    (hκ : ∀ z : ℂ, z ≠ 0 → z * exp (a / (2 * z)) * f z =
      κp * exp (-(I * (Real.pi / 2) * z)) * f (I * a / (2 * (Real.pi / 2) * z)) +
        κm * exp (I * (Real.pi / 2) * z) * f (-(I * a / (2 * (Real.pi / 2) * z))))
    (h : κp * exp (I * Real.pi / 4) + κm * exp (-(I * Real.pi / 4)) = 0) :
    a = 1 / (2 * C₁) ∧ ev = -altSum τ / (2 * C₁) ∧ ∀ z, f z = twistedProd τ z := by
  have h2a := two_mul_eq_of_kappa_cond ha hf h0 hz hκ h
  have hC0 := C₁_pos
  have haC : a = 1 / (2 * C₁) := by
    field_simp at h2a ⊢
    linear_combination h2a
  have hC : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hC0.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have ha' : (1 / (2 * C₁) : ℂ) ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hC)
  have hb : (Real.pi / 2 : ℂ) ≠ 0 := div_ne_zero hpi two_ne_zero
  have eac : (a : ℂ) = 1 / (2 * C₁) := by
    rw [haC]
    push_cast
    rfl
  obtain ⟨r, hr2, hp, hm⟩ := exists_kappa_eq ha hf hκ h
  set d : ℝ := 2 * √(Real.pi * C₁) with hd
  have hd0 : 0 < d := mul_pos two_pos (Real.sqrt_pos.2 (mul_pos Real.pi_pos hC0))
  have hrd : (r * d) ^ 2 = 1 ^ 2 := by
    rw [mul_pow, hr2, hd, mul_pow, Real.sq_sqrt (mul_pos Real.pi_pos hC0).le, haC]
    have := Real.pi_ne_zero
    have := hC0.ne'
    field_simp
  have hΦ := isEigenfunction_twistedProd hφ hτ
  have hf' := hf
  rw [eac] at hf'
  have hfΦ : ∀ σ : ℂ, (r : ℂ) = σ * (d : ℂ)⁻¹ →
      (∃ k : ℂ, ∀ z, f z = k * twistedProd τ z) ∧ (σ ≠ 1 → ∀ z, f z = 0) := by
    intro σ hσ
    refine hΦ.eq_mul_of_functionalEq ha' hb (fun z hz ↦ functionalEq_twistedProd hφ hτ hz)
      hf.1 fun z hz ↦ ?_
    rw [← eac, hκ z hz, hp, hm, hσ, hd]
    push_cast
    ring
  have hd' : (d : ℂ) ≠ 0 := ofReal_ne_zero.2 hd0.ne'
  have hfeq : ∀ z, f z = twistedProd τ z := by
    have hrd1 : r * d = 1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hrd with h1 | h1
      · exact h1
      · exfalso
        have := (hfΦ (-1) (by
          have e : (r : ℂ) * d = -1 := by exact_mod_cast h1
          rw [← e, mul_inv_cancel_right₀ hd'])).2 (by norm_num) 0
        rw [h0] at this
        exact one_ne_zero this
    obtain ⟨k, hk⟩ := (hfΦ 1 (by
      have e : (r : ℂ) * d = 1 := by exact_mod_cast hrd1
      rw [← e, mul_inv_cancel_right₀ hd'])).1
    have hk1 : k = 1 := by
      have := hk 0
      rwa [h0, twistedProd_zero, mul_one, eq_comm] at this
    exact fun z ↦ by rw [hk z, hk1, one_mul]
  refine ⟨haC, ?_, hfeq⟩
  have e : f = twistedProd τ := funext hfeq
  have h1 := hf'.2.2 0
  have h2 := hΦ.2.2 0
  rw [e, h2, twistedProd_zero, mul_one, mul_one] at h1
  exact h1.symm

/-- Let `a, b > 0` and let `f` be an eigenfunction of `𝓛_{a,b}` whose zeros are
real and simple. If the constants of its functional equation satisfy
`κ₊ e^{iπ/4} + κ₋ e^{-iπ/4} = 0`, then `ab = π/(4 𝒞₁)`, the eigenvalue is `-L_τ(1)/(2 𝒞₁)`, and `f`
is a multiple of `Φ(2bz/π)`. The papers say that the condition is equivalent to `ab = π/(4 𝒞₁)`;
the converse is not true: see the notebook. The hypothesis `deriv f z ≠ 0` follows from the
others, by `IsEigenfunction.quadratic`; the survey assumes it and it is kept. -/
theorem kappa_condition (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {ev : ℂ} {f : ℂ → ℂ} (hf : IsEigenfunction a b ev f)
    (hz : ∀ z, f z = 0 → z.im = 0 ∧ deriv f z ≠ 0) {κp κm : ℂ}
    (hκ : ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * f z = κp * exp (-(I * b * z)) * f (I * a / (2 * b * z)) +
        κm * exp (I * b * z) * f (-(I * a / (2 * b * z))))
    (h : κp * exp (I * Real.pi / 4) + κm * exp (-(I * Real.pi / 4)) = 0) :
    a * b = Real.pi / (4 * C₁) ∧ ev = -altSum τ / (2 * C₁) ∧
      ∀ z, f z = f 0 * twistedProd τ (2 * b / Real.pi * z) := by
  have hpi := Real.pi_pos
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have h0 : f 0 ≠ 0 := hf.apply_zero_ne_zero ha'
  -- scaling to `b = π/2` and `f(0) = 1`
  set k : ℝ := Real.pi / (2 * b) with hk
  have hk0 : 0 < k := by positivity
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk0.ne'
  set g : ℂ → ℂ := fun z ↦ (f 0)⁻¹ * f (k * z) with hg
  have ea : ((a / k : ℝ) : ℂ) = (a : ℂ) / k := ofReal_div _ _
  have eb : (b : ℂ) * k = Real.pi / 2 := by
    have : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
    rw [hk]
    push_cast
    field_simp
  have g0 : g 0 = 1 := by simp [hg, h0]
  have hg' : IsEigenfunction ((a / k : ℝ) : ℂ) (Real.pi / 2) ev g := by
    have h1 := hf.comp_mul hk'
    rw [eb, ← ea] at h1
    refine ⟨h1.1.const_mul _, fun h ↦ ?_, fun z ↦ ?_⟩
    · have := congrFun h 0
      rw [g0] at this
      exact one_ne_zero this
    · have h2 := h1.2.2 z
      have d1 : deriv g = fun w ↦ (f 0)⁻¹ * deriv (fun z ↦ f (k * z)) w :=
        funext fun w ↦ deriv_const_mul_field _
      have d2 : deriv (deriv g) z = (f 0)⁻¹ * deriv (deriv fun z ↦ f (k * z)) z := by
        rw [d1, deriv_const_mul_field]
      unfold diffOp at h2 ⊢
      rw [d2, d1]
      simp only [hg]
      linear_combination (f 0)⁻¹ * h2
  have hz' : ∀ z, g z = 0 → z.im = 0 := by
    intro z h
    have h1 := (hz _ ((mul_eq_zero.1 h).resolve_left (inv_ne_zero h0))).1
    rw [im_ofReal_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left hk0.ne'
  have hκ' : ∀ z : ℂ, z ≠ 0 → z * exp (((a / k : ℝ) : ℂ) / (2 * z)) * g z =
      κp / k * exp (-(I * (Real.pi / 2) * z)) *
          g (I * ((a / k : ℝ) : ℂ) / (2 * (Real.pi / 2) * z)) +
        κm / k * exp (I * (Real.pi / 2) * z) *
          g (-(I * ((a / k : ℝ) : ℂ) / (2 * (Real.pi / 2) * z))) := by
    intro z hz0
    have h1 := hκ (k * z) (mul_ne_zero hk' hz0)
    have e1 : (a : ℂ) / (2 * (k * z)) = (a : ℂ) / k / (2 * z) := by field_simp
    have e2 : I * b * (k * z) = I * (Real.pi / 2) * z := by rw [← eb]; ring
    have e3 : I * a / (2 * b * (k * z)) = k * (I * ((a : ℂ) / k) / (2 * (Real.pi / 2) * z)) := by
      have : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
      rw [← eb]
      field_simp
    rw [e1, e2, e3, ← mul_neg] at h1
    rw [ea]
    simp only [hg]
    field_simp at h1 ⊢
    linear_combination h1
  have h' : κp / k * exp (I * Real.pi / 4) + κm / k * exp (-(I * Real.pi / 4)) = 0 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, h, zero_div]
  obtain ⟨r1, r2, r3⟩ := kappa_condition_normalized hφ hτ (div_pos ha hk0) hg' g0 hz' hκ' h'
  have hC := C₁_pos
  refine ⟨?_, r2, fun z ↦ ?_⟩
  · rw [hk, div_div_eq_mul_div, div_eq_div_iff hpi.ne' (mul_ne_zero two_ne_zero hC.ne')] at r1
    rw [eq_div_iff (mul_ne_zero four_ne_zero hC.ne')]
    linear_combination r1
  · have h1 := r3 (z / k)
    simp only [hg, mul_div_cancel₀ _ hk'] at h1
    rw [inv_mul_eq_iff_eq_mul₀ h0] at h1
    rw [h1]
    congr 2
    rw [hk]
    have : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
    push_cast
    field_simp

/-- The function `Φ` satisfies the condition, for `a = 1/(2 𝒞₁)` and `b = π/2`. -/
theorem kappa_condition_twistedProd (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {κp κm : ℂ}
    (hκ : ∀ z : ℂ, z ≠ 0 → z * exp (1 / (2 * C₁) / (2 * z)) * twistedProd τ z =
      κp * exp (-(I * (Real.pi / 2) * z)) *
          twistedProd τ (I * (1 / (2 * C₁)) / (2 * (Real.pi / 2) * z)) +
        κm * exp (I * (Real.pi / 2) * z) *
          twistedProd τ (-(I * (1 / (2 * C₁)) / (2 * (Real.pi / 2) * z)))) :
    κp * exp (I * Real.pi / 4) + κm * exp (-(I * Real.pi / 4)) = 0 := by
  have hC : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 C₁_pos.ne'
  have ha : (1 / (2 * C₁) : ℂ) ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hC)
  have hb : (Real.pi / 2 : ℂ) ≠ 0 :=
    div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) two_ne_zero
  have e := (isEigenfunction_twistedProd hφ hτ).kappa_unique ha hb (κp := κp) (κm := κm)
    (κp' := exp (I * Real.pi / 4) / (2 * √(Real.pi * C₁)))
    (κm' := exp (-(I * Real.pi / 4)) / (2 * √(Real.pi * C₁)))
    fun z hz ↦ (hκ z hz).symm.trans (functionalEq_twistedProd hφ hτ hz)
  rw [e.1, e.2]
  exact cond_exp _

/-- On the real line `e^{ix}` and `e^{-ix}` have modulus `1`. -/
private theorem norm_exp_I_mul_and_neg (x : ℝ) : ‖exp (I * x)‖ = 1 ∧ ‖exp (-(I * x))‖ = 1 := by
  refine ⟨norm_exp_I_mul_ofReal x, ?_⟩
  rw [show -(I * x) = I * ((-x : ℝ) : ℂ) by push_cast; ring, norm_exp_I_mul_ofReal]

/-- The behaviour of `x f(x)` at `+∞` from a density of class `C²` of `f`. -/
private theorem tendsto_mul_sub_of_density {f : ℂ → ℂ} {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ 2 g (Icc (-1) 1))
    (hfg : ∀ z, f z = ∫ ξ in (-1 : ℝ)..1, g ξ * exp (I * ξ * z)) :
    Tendsto (fun x : ℝ ↦ x * f x - (-I * (g 1 * exp (I * x) - g (-1) * exp (-(I * x)))))
      atTop (𝓝 0) := by
  have hI : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hg1 : ContDiffOn ℝ 1 (derivWithin g (Icc (-1) 1)) (Icc (-1) 1) :=
    hg.derivWithin hI (by norm_num)
  have hderiv : ∀ {u : ℝ → ℂ}, DifferentiableOn ℝ u (Icc (-1) 1) → ∀ ξ ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt u (derivWithin u (Icc (-1) 1) ξ) ξ := fun hu ξ hξ ↦
    (hu ξ (Ioo_subset_Icc_self hξ)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hξ.1 hξ.2)
  have hJ := tendsto_integral_exp hg1.continuousOn
    (hg1.continuousOn_derivWithin hI le_rfl) (hderiv (hg1.differentiableOn one_ne_zero))
  have := hJ.const_mul I
  rw [mul_zero] at this
  refine this.congr fun x ↦ ?_
  have h := mul_integral_exp hg.continuousOn hg1.continuousOn
    (hderiv (hg.differentiableOn two_ne_zero)) x
  rw [← hfg] at h
  linear_combination I * h - (x * f x) * I_sq

/-- The behaviour of `x f(x)` at `+∞` from the functional equation, if `x f(x)` is bounded. -/
private theorem tendsto_mul_sub_of_functionalEq {a : ℂ} {f : ℂ → ℂ} (hf : Continuous f)
    {κp κm : ℂ}
    (hκ : ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * f z = κp * exp (-(I * z)) * f (I * a / (2 * z)) +
        κm * exp (I * z) * f (-(I * a / (2 * z))))
    (hbd : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun x : ℝ ↦ (x : ℂ) * f x)) :
    Tendsto (fun x : ℝ ↦ x * f x - f 0 * (κp * exp (-(I * x)) + κm * exp (I * x)))
      atTop (𝓝 0) := by
  have hexp := norm_exp_I_mul_and_neg
  have hinv : Tendsto (fun x : ℝ ↦ ((x : ℂ))⁻¹) atTop (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa [Function.comp_def] using this
  have hw : Tendsto (fun x : ℝ ↦ I * a / (2 * x)) atTop (𝓝 0) := by
    have := hinv.const_mul (I * a / 2)
    rw [mul_zero] at this
    exact this.congr fun x ↦ by ring
  have he : Tendsto (fun x : ℝ ↦ exp (a / (2 * x)) - 1) atTop (𝓝 0) := by
    have h := hinv.const_mul (a / 2)
    rw [mul_zero] at h
    have h' := ((continuous_exp.tendsto 0).comp h).sub_const 1
    rw [Complex.exp_zero, sub_self] at h'
    exact h'.congr fun x ↦ by simp only [Function.comp]; ring_nf
  have hsmall : ∀ {v : ℝ → ℂ}, Tendsto v atTop (𝓝 0) → ∀ e : ℝ → ℂ, (∀ x, ‖e x‖ = 1) →
      Tendsto (fun x ↦ e x * v x) atTop (𝓝 0) := fun hv e he ↦
    squeeze_zero_norm (fun x ↦ by rw [norm_mul, he, one_mul]) (by simpa using hv.norm)
  have hp : Tendsto (fun x : ℝ ↦ f (I * a / (2 * x)) - f 0) atTop (𝓝 0) := by
    simpa using ((hf.tendsto 0).comp hw).sub_const (f 0)
  have hm : Tendsto (fun x : ℝ ↦ f (-(I * a / (2 * x))) - f 0) atTop (𝓝 0) := by
    have hw' := hw.neg
    rw [neg_zero] at hw'
    simpa using ((hf.tendsto 0).comp hw').sub_const (f 0)
  have hA := (hsmall hp _ fun x ↦ (hexp x).2).const_mul κp
  have hB := (hsmall hm _ fun x ↦ (hexp x).1).const_mul κm
  have hC := he.zero_mul_isBoundedUnder_le hbd
  have := (hA.add hB).sub hC
  simp only [mul_zero, add_zero, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with x hx
  have h := hκ x (ofReal_ne_zero.2 hx)
  linear_combination -h

/-- The condition in terms of the density: if `f(z) = ∫_{-1}^{1} g(ξ) e^{iξz} dξ` with `g` of class
`C²`, then the condition is `g(1) = i g(-1)`. The Fourier transform of `f` is `2π g`. -/
theorem kappa_condition_iff_density {a : ℂ} (ha : a ≠ 0) {ev : ℂ} {f : ℂ → ℂ} {g : ℝ → ℂ}
    (hf : IsEigenfunction a 1 ev f) (hg : ContDiffOn ℝ 2 g (Icc (-1) 1))
    (hfg : ∀ z, f z = ∫ ξ in (-1 : ℝ)..1, g ξ * exp (I * ξ * z)) {κp κm : ℂ}
    (hκ : ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * f z = κp * exp (-(I * z)) * f (I * a / (2 * z)) +
        κm * exp (I * z) * f (-(I * a / (2 * z)))) :
    κp * exp (I * Real.pi / 4) + κm * exp (-(I * Real.pi / 4)) = 0 ↔ g 1 = I * g (-1) := by
  have h0 : f 0 ≠ 0 := hf.apply_zero_ne_zero ha
  have hexp := norm_exp_I_mul_and_neg
  have h1 := tendsto_mul_sub_of_density hg hfg
  have hbd : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun x : ℝ ↦ (x : ℂ) * f x) := by
    refine isBoundedUnder_of_eventually_le (a := ‖g 1‖ + ‖g (-1)‖ + 1) ?_
    filter_upwards [(Metric.tendsto_nhds.1 h1) 1 one_pos] with x hx
    rw [dist_zero_right] at hx
    refine (norm_le_norm_add_norm_sub' _
      (-I * (g 1 * exp (I * x) - g (-1) * exp (-(I * x))))).trans (add_le_add ?_ hx.le)
    rw [norm_mul, norm_neg, norm_I, one_mul]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, (hexp x).1, (hexp x).2, mul_one, mul_one]
  have h2 := tendsto_mul_sub_of_functionalEq hf.1.continuous hκ hbd
  have h3 := h2.sub h1
  rw [sub_zero] at h3
  obtain ⟨hA, hB⟩ := eq_zero_of_tendsto_exp (A := -I * g 1 - f 0 * κm)
    (B := I * g (-1) - f 0 * κp) (h3.congr fun x ↦ by ring)
  have e1 : exp (I * Real.pi / 4) = exp (-(I * Real.pi / 4)) * I := by
    conv_lhs => rw [show I * Real.pi / 4 = -(I * Real.pi / 4) + Real.pi / 2 * I by ring,
      Complex.exp_add, exp_pi_div_two_mul_I]
  have key : f 0 * (κp * exp (I * Real.pi / 4) + κm * exp (-(I * Real.pi / 4))) =
      -I * exp (-(I * Real.pi / 4)) * (g 1 - I * g (-1)) := by
    rw [e1]
    linear_combination -(exp (-(I * Real.pi / 4)) * I) * hB - exp (-(I * Real.pi / 4)) * hA +
      (0 : ℂ) * I_sq
  rw [← sub_eq_zero (a := g 1)]
  constructor
  · intro h
    rw [h, mul_zero, eq_comm, mul_eq_zero] at key
    exact key.resolve_left (mul_ne_zero (neg_ne_zero.2 I_ne_zero) (Complex.exp_ne_zero _))
  · intro h
    rw [h, mul_zero, mul_eq_zero] at key
    exact key.resolve_left h0

/-- The condition in terms of the Legendre coefficients `x_n` of the Fourier transform of `f`:
`∑ (-1)^⌊(n-1)/2⌋ x_n = 0`. The exponent is written here as `(n + 1)/2 + 1`, with the same
parity. -/
theorem kappa_condition_iff_series {a : ℂ} (ha : a ≠ 0) {ev : ℂ} {f : ℂ → ℂ} {x : ℕ → ℂ}
    (hf : IsEigenfunction a 1 ev f) (hx : Memℓp x 2) (hT : ∀ m, triMul a x m = ev * x m)
    (hfx : ∀ z, f z =
      ∫ ξ in (-1 : ℝ)..1, (∑' m, I ^ m * x m * legendreP m ξ) * exp (I * ξ * z)) {κp κm : ℂ}
    (hκ : ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * f z = κp * exp (-(I * z)) * f (I * a / (2 * z)) +
        κm * exp (I * z) * f (-(I * a / (2 * z)))) :
    κp * exp (I * Real.pi / 4) + κm * exp (-(I * Real.pi / 4)) = 0 ↔
      ∑' n : ℕ, (-1) ^ ((n + 1) / 2 + 1) * x n = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    refine hf.2.1 (funext fun z ↦ ?_)
    simp [hfx z]
  have hg := (isEigenfunction_of_triMul_eq ha hx hx0 hT).1
  rw [kappa_condition_iff_density ha hf hg hfx hκ]
  have hs : Summable fun m ↦ ‖x m‖ := by simpa using summable_of_triMul_eq hx hT 1
  have hsum : ∀ c : ℕ → ℂ, (∀ m, ‖c m‖ = 1) → Summable fun m ↦ c m * x m := fun c hc ↦
    Summable.of_norm (by simpa [hc] using hs)
  have s1 : Summable fun m ↦ I ^ m * x m := hsum _ fun m ↦ by simp
  have s2 : Summable fun m ↦ (-I) ^ m * x m := hsum _ fun m ↦ by simp
  have g1 : (∑' m, I ^ m * x m * legendreP m 1) = ∑' m, I ^ m * x m := by
    simp [legendreP_apply_one]
  have g2 : (∑' m, I ^ m * x m * legendreP m (-1)) = ∑' m, (-I) ^ m * x m := by
    refine tsum_congr fun m ↦ ?_
    rw [legendreP_apply_neg_one, neg_pow I]
    push_cast
    ring
  have hpow : ∀ m : ℕ, I ^ m - I * (-I) ^ m = -(1 - I) * (-1) ^ ((m + 1) / 2 + 1) := by
    intro m
    have h4 : ∀ k, I ^ (4 * k) = 1 := fun k ↦ by rw [pow_mul, I_pow_four, one_pow]
    have h4' : ∀ k, (-I) ^ (4 * k) = 1 := fun k ↦ by
      rw [pow_mul, Even.neg_pow (by decide), I_pow_four, one_pow]
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ m = 4 * k + r :=
      ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 4).symm⟩
    have e : (-1 : ℂ) ^ ((4 * k + r + 1) / 2 + 1) = (-1) ^ ((r + 1) / 2 + 1) := by
      rw [show (4 * k + r + 1) / 2 + 1 = 2 * k + ((r + 1) / 2 + 1) by lia, pow_add,
        pow_mul, neg_one_sq, one_pow, one_mul]
    rw [e, pow_add, pow_add, h4, h4', one_mul, one_mul]
    interval_cases r <;> norm_num [pow_succ] <;> ring_nf
  have key : (∑' m, I ^ m * x m) - I * ∑' m, (-I) ^ m * x m =
      -(1 - I) * ∑' n : ℕ, (-1) ^ ((n + 1) / 2 + 1) * x n := by
    rw [← tsum_mul_left, ← s1.tsum_sub (s2.mul_left I), ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    linear_combination x m * hpow m
  rw [g1, g2, ← sub_eq_zero, key, mul_eq_zero, or_iff_right]
  refine neg_ne_zero.2 (sub_ne_zero.2 fun h ↦ ?_)
  simpa using congrArg Complex.im h

end HBFunction
