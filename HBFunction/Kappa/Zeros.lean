/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Characterization
public import HBFunction.Commutation
public import HBFunction.Kappa.Basic
public import PointEvaluation.ConvexAux

/-!
# An eigenfunction that satisfies the condition on `κ_±`

The operator is normalized: `b = π/2` and `f(0) = 1`. Then `κ_±` are determined by `a`, `f` is real
on the real line and `x e^{a/(2x)} f(x)` behaves like a cosine. These are steps 1, 2 and 4 of
Section M13 of the blueprint.
-/

@[expose] public section

open Complex Filter Set Topology
open PointEval HB

namespace HBFunction

variable {a : ℝ} {ev : ℂ} {f : ℂ → ℂ} {κp κm : ℂ}

/-- The constants of the functional equation, under the condition on `κ_±`. -/
theorem exists_kappa_eq (ha : 0 < a) (hf : IsEigenfunction a (Real.pi / 2) ev f)
    (hκ : ∀ z : ℂ, z ≠ 0 → z * exp (a / (2 * z)) * f z =
      κp * exp (-(I * (Real.pi / 2) * z)) * f (I * a / (2 * (Real.pi / 2) * z)) +
        κm * exp (I * (Real.pi / 2) * z) * f (-(I * a / (2 * (Real.pi / 2) * z))))
    (h : κp * exp (I * Real.pi / 4) + κm * exp (-(I * Real.pi / 4)) = 0) :
    ∃ r : ℝ, r ^ 2 = a / (2 * Real.pi) ∧ κp = r * exp (I * Real.pi / 4) ∧
      κm = r * exp (-(I * Real.pi / 4)) := by
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hb : (Real.pi / 2 : ℂ) ≠ 0 := div_ne_zero hpi two_ne_zero
  obtain ⟨p, m, -, -, hrel, heq⟩ := hf.functionalEq ha' hb
  obtain ⟨e1, e2⟩ := hf.kappa_unique ha' hb (κp := p) (κm := m) (κp' := κp) (κm' := κm)
    fun z hz ↦ (heq z hz).symm.trans (hκ z hz)
  rw [e1, e2] at hrel
  set ω := exp (I * Real.pi / 4) with hω
  have hω' : exp (-(I * Real.pi / 4)) = ω⁻¹ := Complex.exp_neg _
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  have hω2 : ω ^ 2 = I := by
    rw [hω, ← Complex.exp_natCast_mul,
      show ((2 : ℕ) : ℂ) * (I * Real.pi / 4) = Real.pi / 2 * I by push_cast; ring,
      exp_pi_div_two_mul_I]
  rw [hω'] at h ⊢
  have hm : κm = -(κp * I) := by
    field_simp at h
    rw [hω2] at h
    linear_combination h
  obtain ⟨k, hp⟩ : ∃ k, κp = k * ω := ⟨κp * ω⁻¹, by rw [inv_mul_cancel_right₀ hω0]⟩
  have hk2 : k ^ 2 = ((a / (2 * Real.pi) : ℝ) : ℂ) := by
    rw [hm, hp] at hrel
    have hrel' : 2 * (k ^ 2 * I) = I * a / Real.pi := by
      have e : I * (a : ℂ) / (2 * (Real.pi / 2)) = I * a / Real.pi := by
        rw [mul_div_cancel₀ (Real.pi : ℂ) two_ne_zero]
      rw [← e, ← hrel]
      linear_combination (-2 * k ^ 2) * hω2 + (k ^ 2 * ω ^ 2) * I_sq
    push_cast
    field_simp at hrel' ⊢
    linear_combination hrel'
  have hr : √(a / (2 * Real.pi)) ^ 2 = a / (2 * Real.pi) :=
    Real.sq_sqrt (by positivity)
  obtain ⟨r, hr2, hkr⟩ : ∃ r : ℝ, r ^ 2 = a / (2 * Real.pi) ∧ k = r := by
    have : k ^ 2 = (√(a / (2 * Real.pi)) : ℂ) ^ 2 := by
      rw [hk2, ← ofReal_pow, hr]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
    · exact ⟨_, hr, h⟩
    · exact ⟨-√(a / (2 * Real.pi)), by rw [neg_sq, hr], by rw [h, ofReal_neg]⟩
  refine ⟨r, hr2, hkr ▸ hp, ?_⟩
  rw [hm, hp, hkr, eq_mul_inv_iff_mul_eq₀ hω0]
  linear_combination (-(r : ℂ) * I) * hω2 - (r : ℂ) * I_sq

/-- Under the condition on `κ_±` the eigenfunction is real on the real line. -/
theorem conj_apply_of_kappa_cond (ha : 0 < a) (hf : IsEigenfunction a (Real.pi / 2) ev f)
    (h0 : f 0 = 1)
    (hκ : ∀ z : ℂ, z ≠ 0 → z * exp (a / (2 * z)) * f z =
      κp * exp (-(I * (Real.pi / 2) * z)) * f (I * a / (2 * (Real.pi / 2) * z)) +
        κm * exp (I * (Real.pi / 2) * z) * f (-(I * a / (2 * (Real.pi / 2) * z))))
    {r : ℝ} (hp : κp = r * exp (I * Real.pi / 4)) (hm : κm = r * exp (-(I * Real.pi / 4)))
    (z : ℂ) : f (starRingEnd ℂ z) = starRingEnd ℂ (f z) := by
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hb : (Real.pi / 2 : ℂ) ≠ 0 := div_ne_zero hpi two_ne_zero
  let F : ℂ → ℂ := fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))
  have dF : Differentiable ℂ F := fun z ↦ by
    have := (hf.1 (starRingEnd ℂ z)).conj_conj
    simpa [F, Function.comp_def] using this
  have h1 : starRingEnd ℂ κp = κm := by
    rw [hp, hm, map_mul, conj_ofReal, ← exp_conj, map_div₀, map_mul, conj_I, conj_ofReal,
      map_ofNat, neg_mul, neg_div]
  have h2 : starRingEnd ℂ κm = κp := by rw [← h1, conj_conj]
  have hF : ∀ z : ℂ, z ≠ 0 → z * exp (a / (2 * z)) * F z =
      1 * (κp * exp (-(I * (Real.pi / 2) * z)) * F (I * a / (2 * (Real.pi / 2) * z)) +
        κm * exp (I * (Real.pi / 2) * z) * F (-(I * a / (2 * (Real.pi / 2) * z)))) := by
    intro z hz
    have h := congrArg (starRingEnd ℂ) (hκ (starRingEnd ℂ z) ((map_ne_zero _).2 hz))
    simp only [map_mul, map_add, ← exp_conj, map_div₀, map_neg, conj_conj, conj_I, conj_ofReal,
      map_ofNat, h1, h2] at h
    rw [one_mul, add_comm]
    simp only [F, map_neg, map_div₀, map_mul, conj_I, conj_ofReal, map_ofNat]
    simpa only [neg_mul, neg_neg, neg_div] using h
  obtain ⟨⟨k, hk⟩, -⟩ := hf.eq_mul_of_functionalEq ha' hb hκ dF hF
  have hk1 : k = 1 := by
    have := hk 0
    simpa [F, h0] using this.symm
  have := congrArg (starRingEnd ℂ) (hk z)
  simpa [F, hk1] using this

/-- The right side of the functional equation under the condition on `κ_±`, with `ρ = a/π`. -/
private noncomputable def cosSum (f : ℂ → ℂ) (ρ r : ℝ) (z : ℂ) : ℂ :=
  r * (exp (-(I * (Real.pi / 2 * z - Real.pi / 4))) * f (I * ρ / z) +
    exp (I * (Real.pi / 2 * z - Real.pi / 4)) * f (-(I * ρ / z)))

/-- On the real line the exponential factors of `cosSum` have modulus `1` and the arguments of `f`
have modulus `ρ/|x|`. -/
private lemma norm_cosSum_factors {ρ : ℝ} (hρ0 : 0 < ρ) (x : ℝ) :
    ‖exp (-(I * (Real.pi / 2 * x - Real.pi / 4)))‖ = 1 ∧
      ‖exp (I * (Real.pi / 2 * x - Real.pi / 4))‖ = 1 ∧ ‖I * ρ / (x : ℂ)‖ = ρ / |x| := by
  set t : ℝ := Real.pi * x / 2 - Real.pi / 4 with ht
  have hθ : (Real.pi / 2 * x - Real.pi / 4 : ℂ) = t := by
    rw [ht]
    push_cast
    ring
  refine ⟨?_, ?_, by simp [abs_of_pos hρ0]⟩
  · rw [hθ, show -(I * (t : ℂ)) = I * ((-t : ℝ) : ℂ) by push_cast; ring, norm_exp_I_mul_ofReal]
  · rw [hθ, norm_exp_I_mul_ofReal]

/-- `cosSum` differs from `2 r cos (π x / 2 - π / 4)` by `O(1/x)`. -/
private lemma abs_re_cosSum_sub_le {ρ r M : ℝ} (hρ0 : 0 < ρ) (hM0 : 0 ≤ M)
    (hlip : ∀ w : ℂ, ‖w‖ ≤ ρ → ‖f w - 1‖ ≤ M * ‖w‖) {x : ℝ} (hx : 1 ≤ |x|) :
    |(cosSum f ρ r x).re - 2 * r * Real.cos (Real.pi * x / 2 - Real.pi / 4)| ≤
      |r| * ((Real.pi * M + 2 * M + 2 * M) * ρ) / |x| := by
  obtain ⟨n1, n2, nw⟩ := norm_cosSum_factors hρ0 x
  set t : ℝ := Real.pi * x / 2 - Real.pi / 4 with ht
  set θ : ℂ := Real.pi / 2 * x - Real.pi / 4 with hθdef
  set w : ℂ := I * ρ / x with hwdef
  have hθ : θ = t := by
    rw [hθdef, ht]
    push_cast
    ring
  have hwρ : ‖w‖ ≤ ρ := nw ▸ div_le_self hρ0.le hx
  have f1 := hlip _ hwρ
  have f2 := hlip (-w) (by rwa [norm_neg])
  rw [norm_neg] at f2
  have ecos : exp (-(I * θ)) + exp (I * θ) = 2 * Real.cos t := by
    rw [hθ, ofReal_cos, Complex.two_cos, add_comm, neg_mul, mul_comm I]
  have e : (cosSum f ρ r x).re - 2 * r * Real.cos t =
      (cosSum f ρ r x - r * (2 * Real.cos t)).re := by
    rw [sub_re]
    congr 1
    rw [show (r : ℂ) * (2 * Real.cos t) = ((2 * r * Real.cos t : ℝ) : ℂ) by push_cast; ring,
      ofReal_re]
  have e' : cosSum f ρ r x - r * (2 * Real.cos t) =
      r * (exp (-(I * θ)) * (f w - 1) + exp (I * θ) * (f (-w) - 1)) := by
    rw [← ecos]
    simp only [cosSum, ← hθdef, ← hwdef]
    ring
  rw [e]
  refine (abs_re_le_norm _).trans ?_
  rw [e', norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, n1, n2, one_mul, one_mul]
  refine (add_le_add f1 f2).trans ?_
  rw [nw]
  have : 0 ≤ Real.pi * M * ρ / |x| := by positivity
  have e2 : (Real.pi * M + 2 * M + 2 * M) * ρ / |x| =
      Real.pi * M * ρ / |x| + 2 * M * (ρ / |x|) + (M * (ρ / |x|) + M * (ρ / |x|)) := by ring
  have : 0 ≤ 2 * M * (ρ / |x|) := by positivity
  linarith

/-- The derivative of the real part of `cosSum` on the real line. -/
private lemma hasDerivAt_re_cosSum {ρ : ℝ} (r : ℝ) (hf : Differentiable ℂ f) {x : ℝ}
    (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (cosSum f ρ r y).re)
      ((r : ℂ) *
        (exp (-(I * (Real.pi / 2 * x - Real.pi / 4))) * -(I * (Real.pi / 2)) * f (I * ρ / x) +
            exp (-(I * (Real.pi / 2 * x - Real.pi / 4))) *
              (deriv f (I * ρ / x) * (-(I * ρ) / (x : ℂ) ^ 2)) +
          (exp (I * (Real.pi / 2 * x - Real.pi / 4)) * (I * (Real.pi / 2)) * f (-(I * ρ / x)) +
            exp (I * (Real.pi / 2 * x - Real.pi / 4)) *
              (deriv f (-(I * ρ / x)) * -(-(I * ρ) / (x : ℂ) ^ 2))))).re x := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx
  have hw : HasDerivAt (fun z : ℂ ↦ I * ρ / z) (-(I * ρ) / (x : ℂ) ^ 2) x := by
    have := (hasDerivAt_inv hx').const_mul (I * ρ)
    refine this.congr_deriv ?_
    ring
  have hθ' : HasDerivAt (fun z : ℂ ↦ Real.pi / 2 * z - Real.pi / 4) (Real.pi / 2) x := by
    have := ((hasDerivAt_id (x : ℂ)).const_mul (Real.pi / 2 : ℂ)).sub_const (Real.pi / 4 : ℂ)
    rwa [mul_one] at this
  have h1 := ((hθ'.const_mul I).neg.cexp).mul ((hf _).hasDerivAt.comp (x : ℂ) hw)
  have h2 := ((hθ'.const_mul I).cexp).mul ((hf _).hasDerivAt.comp (x : ℂ) hw.neg)
  exact ((h1.add h2).const_mul (r : ℂ)).real_of_complex

/-- The derivative of the real part of `cosSum` differs from `-π r sin (π x / 2 - π / 4)` by
`O(1/x)`. -/
private lemma exists_hasDerivAt_re_cosSum {ρ r M : ℝ} (hρ0 : 0 < ρ) (hM0 : 0 ≤ M)
    (hf : Differentiable ℂ f) (hM : ∀ w : ℂ, ‖w‖ ≤ ρ → ‖deriv f w‖ ≤ M)
    (hlip : ∀ w : ℂ, ‖w‖ ≤ ρ → ‖f w - 1‖ ≤ M * ‖w‖) {x : ℝ} (hx : 1 ≤ |x|) :
    ∃ d : ℝ, HasDerivAt (fun y : ℝ ↦ (cosSum f ρ r y).re) d x ∧
      |d + Real.pi * r * Real.sin (Real.pi * x / 2 - Real.pi / 4)| ≤
        |r| * ((Real.pi * M + 2 * M + 2 * M) * ρ) / |x| := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    norm_num at hx
  have hxpos : 0 < |x| := one_pos.trans_le hx
  refine ⟨_, hasDerivAt_re_cosSum r hf hx0, ?_⟩
  obtain ⟨n1, n2, nw⟩ := norm_cosSum_factors hρ0 x
  set t : ℝ := Real.pi * x / 2 - Real.pi / 4 with ht
  set θ : ℂ := Real.pi / 2 * x - Real.pi / 4 with hθdef
  set w : ℂ := I * ρ / x
  set w' : ℂ := -(I * ρ) / (x : ℂ) ^ 2 with hw'
  have hθ : θ = t := by
    rw [hθdef, ht]
    push_cast
    ring
  have hwρ : ‖w‖ ≤ ρ := nw ▸ div_le_self hρ0.le hx
  have f1 := hlip _ hwρ
  have f2 := hlip (-w) (by rwa [norm_neg])
  rw [norm_neg] at f2
  have d1 := hM w hwρ
  have d2 := hM (-w) (by rwa [norm_neg])
  have esin : -(I * (Real.pi / 2)) * exp (-(I * θ)) + I * (Real.pi / 2) * exp (I * θ) =
      -(Real.pi * Real.sin t) := by
    have h := Complex.two_sin (t : ℂ)
    rw [neg_mul] at h
    rw [hθ, ofReal_sin, mul_comm I (t : ℂ)]
    linear_combination (Real.pi / 2 : ℂ) * h
  set D : ℂ := (r : ℂ) *
    (exp (-(I * θ)) * -(I * (Real.pi / 2)) * f w + exp (-(I * θ)) * (deriv f w * w') +
      (exp (I * θ) * (I * (Real.pi / 2)) * f (-w) +
        exp (I * θ) * (deriv f (-w) * -w'))) with hD'
  have e : D.re + Real.pi * r * Real.sin t = (D + (Real.pi * r * Real.sin t : ℝ)).re := by
    rw [add_re, ofReal_re]
  have e' : D + (Real.pi * r * Real.sin t : ℝ) = r *
      (-(I * (Real.pi / 2)) * (exp (-(I * θ)) * (f w - 1)) +
        I * (Real.pi / 2) * (exp (I * θ) * (f (-w) - 1)) +
        (exp (-(I * θ)) * (deriv f w * w') + exp (I * θ) * (deriv f (-w) * -w'))) := by
    rw [hD']
    push_cast [-ofReal_sin] at esin ⊢
    linear_combination (r : ℂ) * esin
  have nw' : ‖w'‖ ≤ ρ / |x| := by
    have : ‖w'‖ = ρ / |x| ^ 2 := by
      simp [hw', abs_of_pos hρ0]
    rw [this]
    exact div_le_div_of_nonneg_left hρ0.le hxpos (le_self_pow₀ hx two_ne_zero)
  have nI : ‖I * (Real.pi / 2 : ℂ)‖ = Real.pi / 2 := by
    simp [abs_of_pos Real.pi_pos]
  rw [e]
  refine (abs_re_le_norm _).trans ?_
  rw [e', norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
  have b1 : ‖-(I * (Real.pi / 2)) * (exp (-(I * θ)) * (f w - 1))‖ ≤
      Real.pi / 2 * (M * (ρ / |x|)) := by
    rw [norm_mul, norm_neg, nI, norm_mul, n1, one_mul]
    exact mul_le_mul_of_nonneg_left (nw ▸ f1) (by positivity)
  have b2 : ‖I * (Real.pi / 2) * (exp (I * θ) * (f (-w) - 1))‖ ≤
      Real.pi / 2 * (M * (ρ / |x|)) := by
    rw [norm_mul, nI, norm_mul, n2, one_mul]
    exact mul_le_mul_of_nonneg_left (nw ▸ f2) (by positivity)
  have b3 : ‖exp (-(I * θ)) * (deriv f w * w')‖ ≤ M * (ρ / |x|) := by
    rw [norm_mul, n1, one_mul, norm_mul]
    exact mul_le_mul d1 nw' (norm_nonneg _) hM0
  have b4 : ‖exp (I * θ) * (deriv f (-w) * -w')‖ ≤ M * (ρ / |x|) := by
    rw [norm_mul, n2, one_mul, norm_mul, norm_neg]
    exact mul_le_mul d2 nw' (norm_nonneg _) hM0
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2))
    ((norm_add_le _ _).trans (add_le_add b3 b4))).trans ?_)
  have e2 : (Real.pi * M + 2 * M + 2 * M) * ρ / |x| =
      Real.pi / 2 * (M * (ρ / |x|)) + Real.pi / 2 * (M * (ρ / |x|)) +
        (M * (ρ / |x|) + M * (ρ / |x|)) + 2 * M * (ρ / |x|) := by ring
  have : 0 ≤ 2 * M * (ρ / |x|) := by positivity
  linarith

/-- The two real functions `x e^{a/(2x)} f(x)`, at `x` and at `-x`, behave like cosines. -/
theorem exists_cosLike_of_kappa_cond (ha : 0 < a) (hf : Differentiable ℂ f) (h0 : f 0 = 1)
    (hκ : ∀ z : ℂ, z ≠ 0 → z * exp (a / (2 * z)) * f z =
      κp * exp (-(I * (Real.pi / 2) * z)) * f (I * a / (2 * (Real.pi / 2) * z)) +
        κm * exp (I * (Real.pi / 2) * z) * f (-(I * a / (2 * (Real.pi / 2) * z))))
    {r : ℝ} (hp : κp = r * exp (I * Real.pi / 4)) (hm : κm = r * exp (-(I * Real.pi / 4))) :
    ∃ C : ℝ, ∀ q : ℝ → ℝ, (∀ x : ℝ, q x = ((x : ℂ) * exp (a / (2 * x)) * f x).re) →
      CosLike q r (-(Real.pi / 4)) C ∧ CosLike (fun x ↦ q (-x)) r (Real.pi / 4) C := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set ρ := a / Real.pi with hρ
  have hρ0 : 0 < ρ := div_pos ha Real.pi_pos
  have dd : Differentiable ℂ (deriv f) := fun z ↦ (hf.analyticAt z).deriv.differentiableAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    dd.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self hρ0.le))
  have hlip : ∀ w : ℂ, ‖w‖ ≤ ρ → ‖f w - 1‖ ≤ M * ‖w‖ := by
    intro w hw
    have := (convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hf z) hM (Metric.mem_closedBall_self hρ0.le) (by simpa using hw)
    simpa [h0] using this
  refine ⟨|r| * ((Real.pi * M + 2 * M + 2 * M) * ρ), fun q hq ↦ ?_⟩
  have hG : ∀ x : ℝ, x ≠ 0 → q x = (cosSum f ρ r x).re := by
    intro x hx
    have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx
    have ew : I * a / (2 * (Real.pi / 2) * x) = I * ρ / x := by
      rw [hρ]
      push_cast
      field_simp
    have e1 : exp (I * Real.pi / 4) * exp (-(I * (Real.pi / 2) * x)) =
        exp (-(I * (Real.pi / 2 * x - Real.pi / 4))) := by
      rw [← Complex.exp_add]
      ring_nf
    have e2 : exp (-(I * Real.pi / 4)) * exp (I * (Real.pi / 2) * x) =
        exp (I * (Real.pi / 2 * x - Real.pi / 4)) := by
      rw [← Complex.exp_add]
      ring_nf
    rw [hq, hκ x hx', ew, hp, hm]
    congr 1
    simp only [cosSum, ← e1, ← e2]
    ring
  have key : ∀ x : ℝ, 1 ≤ |x| →
      |q x - 2 * r * Real.cos (Real.pi * x / 2 - Real.pi / 4)| ≤
        |r| * ((Real.pi * M + 2 * M + 2 * M) * ρ) / |x| ∧
      ∃ d : ℝ, HasDerivAt q d x ∧
        |d + Real.pi * r * Real.sin (Real.pi * x / 2 - Real.pi / 4)| ≤
          |r| * ((Real.pi * M + 2 * M + 2 * M) * ρ) / |x| := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      norm_num at hx
    refine ⟨hG x hx0 ▸ abs_re_cosSum_sub_le hρ0 hM0 hlip hx, ?_⟩
    obtain ⟨d, hd, hdb⟩ := exists_hasDerivAt_re_cosSum (r := r) hρ0 hM0 hf
      (fun w hw ↦ hM w (by simpa using hw)) hlip hx
    refine ⟨d, hd.congr_of_eventuallyEq ?_, hdb⟩
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
    exact hG y hy
  constructor
  · intro x hx
    have hx' : |x| = x := abs_of_pos (one_pos.trans_le hx)
    simpa only [hx', ← sub_eq_add_neg] using key x (hx'.symm ▸ hx)
  · intro x hx
    have hx' : |-x| = x := by rw [abs_neg, abs_of_pos (one_pos.trans_le hx)]
    obtain ⟨h1, d, hd, h2⟩ := key (-x) (hx'.symm ▸ hx)
    have e : Real.pi * -x / 2 - Real.pi / 4 = -(Real.pi * x / 2 + Real.pi / 4) := by ring
    rw [hx', e, Real.cos_neg] at h1
    rw [hx', e, Real.sin_neg] at h2
    refine ⟨h1, -d, ?_, ?_⟩
    · simpa [Function.comp_def] using hd.comp x (hasDerivAt_neg x)
    · rw [← abs_neg]
      convert h2 using 2
      ring

end HBFunction
