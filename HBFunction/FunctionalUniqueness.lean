/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Commutation

/-!
# Uniqueness for the functional equation with general constants

Let `a, b ≠ 0` and `κ₊² - κ₋² = ia/(2b)`. The entire solutions of the functional equation
`z e^{a/(2z)} f(z) = κ₊ e^{-ibz} f(ia/(2bz)) + κ₋ e^{ibz} f(-ia/(2bz))` are a space of dimension at
most one, and a nonzero solution is an eigenfunction of `𝓛_{a,b}`. The paper on the
Hörmander–Bernhardsson function asks for such a proof at the end of its Section 5.

The proof: for two solutions `f`, `F` the function `Δ(z) = f(z) F(-z) - f(-z) F(z)` satisfies
`-z² Δ(z) = c Δ(c/z)`, `c = ia/(2b)`, so `Δ = 0` by Liouville's theorem. The space of the solutions
is invariant under `𝓛_{a,b}`; for `F = 𝓛_{a,b} f` the equation `Δ = 0` is the derivative of
`z² (f'(z) f(-z) + f'(-z) f(z)) = a (f(z) f(-z) - f(0)²)`. This identity shows that a solution with
`f(0) = 0` vanishes: the order of the zero at `0` is larger on the left side. So a solution is
determined by its value at `0`.
-/

@[expose] public section

open Complex Filter Set Topology

namespace HBFunction

variable {a b κp κm : ℂ} {f F : ℂ → ℂ}

/-- The functional equation in terms of the operators `U_±`. -/
private theorem equation_iff {z : ℂ} (hz : z ≠ 0) :
    z * exp (a / (2 * z)) * f z = κp * exp (-(I * b * z)) * f (I * a / (2 * b * z)) +
        κm * exp (I * b * z) * f (-(I * a / (2 * b * z))) ↔
      f z = κp * opUPlus a b f z + κm * opUMinus a b f z := by
  have he : exp (a / (2 * z)) ≠ 0 := exp_ne_zero _
  rw [opUPlus, opUMinus, sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add, exp_neg (a / (2 * z))]
  generalize f (I * a / (2 * b * z)) = u, f (-(I * a / (2 * b * z))) = v,
    exp (-(I * b * z)) = X, exp (I * b * z) = Y, exp (a / (2 * z)) = P at he ⊢
  constructor <;> intro h
  · field_simp
    linear_combination h
  · rw [h]
    field_simp

private theorem differentiableOn_opU (hb : b ≠ 0) (hf : Differentiable ℂ f) :
    DifferentiableOn ℂ (opUPlus a b f) {0}ᶜ ∧ DifferentiableOn ℂ (opUMinus a b f) {0}ᶜ := by
  constructor <;> intro z hz <;> have hz0 : z ≠ 0 := hz <;>
    have h1 : 2 * b * z ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) hz0 <;>
    have h2 : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz0 <;>
    refine DifferentiableAt.differentiableWithinAt ?_
  · unfold opUPlus
    fun_prop (disch := assumption)
  · unfold opUMinus
    fun_prop (disch := assumption)

private theorem diffOp_combination {u v : ℂ → ℂ} (hu : DifferentiableOn ℂ u {0}ᶜ)
    (hv : DifferentiableOn ℂ v {0}ᶜ) (p q : ℂ) {z : ℂ} (hz : z ≠ 0) :
    diffOp a b (fun w ↦ p * u w + q * v w) z = p * diffOp a b u z + q * diffOp a b v z := by
  have ho : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have h1 : ∀ w : ℂ, w ≠ 0 → deriv (fun w ↦ p * u w + q * v w) w = p * deriv u w + q * deriv v w :=
    fun w hw ↦ (((hu.differentiableAt (ho.mem_nhds hw)).hasDerivAt.const_mul p).add
      ((hv.differentiableAt (ho.mem_nhds hw)).hasDerivAt.const_mul q)).deriv
  have h2 : deriv (deriv fun w ↦ p * u w + q * v w) z =
      p * deriv (deriv u) z + q * deriv (deriv v) z := by
    have he : deriv (fun w ↦ p * u w + q * v w) =ᶠ[𝓝 z] fun w ↦ p * deriv u w + q * deriv v w :=
      eventually_of_mem (ho.mem_nhds hz) h1
    rw [he.deriv_eq]
    exact ((((hu.deriv ho).differentiableAt (ho.mem_nhds hz)).hasDerivAt.const_mul p).add
      (((hv.deriv ho).differentiableAt (ho.mem_nhds hz)).hasDerivAt.const_mul q)).deriv
  rw [diffOp, h1 z hz, h2, diffOp, diffOp]
  ring

private theorem differentiable_diffOp (hf : Differentiable ℂ f) :
    Differentiable ℂ (diffOp a b f) := by
  unfold diffOp
  fun_prop

/-- The space of the entire solutions is invariant under `𝓛_{a,b}`. -/
private theorem diffOp_solves (ha : a ≠ 0) (hb : b ≠ 0) (hf : Differentiable ℂ f)
    (h : ∀ z : ℂ, z ≠ 0 → f z = κp * opUPlus a b f z + κm * opUMinus a b f z) {z : ℂ}
    (hz : z ≠ 0) : diffOp a b f z =
      κp * opUPlus a b (diffOp a b f) z + κm * opUMinus a b (diffOp a b f) z := by
  obtain ⟨h1, h2⟩ := differentiableOn_opU (a := a) hb hf
  have he : f =ᶠ[𝓝 z] fun w ↦ κp * opUPlus a b f w + κm * opUMinus a b f w :=
    eventually_of_mem (isOpen_compl_singleton.mem_nhds hz) h
  rw [← diffOp_opUPlus ha hb hf.differentiableOn hz, ← diffOp_opUMinus ha hb hf.differentiableOn hz,
    ← diffOp_combination h1 h2 κp κm hz, diffOp, diffOp, he.deriv.deriv_eq, he.deriv_eq,
    he.eq_of_nhds]

/-- `f(z) F(-z) = f(-z) F(z)` for two entire solutions of the functional equation. -/
private theorem mul_comp_neg_eq (ha : a ≠ 0) (hb : b ≠ 0) (hκ : κp ^ 2 - κm ^ 2 = I * a / (2 * b))
    (hf : Differentiable ℂ f) (hF : Differentiable ℂ F)
    (h1 : ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * f z = κp * exp (-(I * b * z)) * f (I * a / (2 * b * z)) +
        κm * exp (I * b * z) * f (-(I * a / (2 * b * z))))
    (h2 : ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * F z = κp * exp (-(I * b * z)) * F (I * a / (2 * b * z)) +
        κm * exp (I * b * z) * F (-(I * a / (2 * b * z)))) (z : ℂ) :
    f z * F (-z) = f (-z) * F z := by
  set c := I * a / (2 * b) with hc
  have hc0 : c ≠ 0 := div_ne_zero (mul_ne_zero I_ne_zero ha) (mul_ne_zero two_ne_zero hb)
  have ea : ∀ w : ℂ, I * a / (2 * b * w) = c / w := fun w ↦ by rw [hc, div_div]
  simp only [ea] at h1 h2
  set Δ : ℂ → ℂ := fun z ↦ f z * F (-z) - f (-z) * F z with hΔ
  have hΔd : Differentiable ℂ Δ := by fun_prop
  have hinvol : ∀ z : ℂ, z ≠ 0 → z ^ 2 * Δ z = -c * Δ (c / z) := by
    intro z hz
    have A := h1 z hz
    have B := h1 (-z) (neg_ne_zero.2 hz)
    have C := h2 z hz
    have D := h2 (-z) (neg_ne_zero.2 hz)
    have n1 : c / -z = -(c / z) := div_neg c
    have n2 : -(I * b * -z) = I * b * z := by ring
    have n3 : I * b * -z = -(I * b * z) := by ring
    have n4 : a / (2 * -z) = -(a / (2 * z)) := by rw [mul_neg, div_neg]
    rw [n1, n2, n3, n4, neg_neg] at B D
    have ee : exp (a / (2 * z)) * exp (-(a / (2 * z))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have eb : exp (I * b * z) * exp (-(I * b * z)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    set X := exp (-(I * b * z))
    set Y := exp (I * b * z)
    set P := exp (a / (2 * z))
    set Q := exp (-(a / (2 * z)))
    set w := c / z
    have H : (z * P * f z) * (-z * Q * F (-z)) - (-z * Q * f (-z)) * (z * P * F z) =
        (κp ^ 2 - κm ^ 2) * (X * Y) * (f w * F (-w) - f (-w) * F w) := by
      rw [A, B, C, D]
      ring
    rw [hκ, mul_comm X, eb] at H
    simp only [hΔ]
    linear_combination -H - z ^ 2 * (f z * F (-z) - f (-z) * F z) * ee
  have hinv : Tendsto (fun z : ℂ ↦ c / z) (cocompact ℂ) (𝓝 0) := by
    have h : Tendsto (fun z : ℂ ↦ z⁻¹) (cocompact ℂ) (𝓝 0) :=
      tendsto_inv₀_cobounded.mono_left Metric.cobounded_eq_cocompact.ge
    simpa [div_eq_mul_inv] using h.const_mul c
  have ht : Tendsto Δ (cocompact ℂ) (𝓝 0) := by
    have h : Tendsto (fun z : ℂ ↦ -c * Δ (c / z) * (c / z) ^ 2 / c ^ 2) (cocompact ℂ)
        (𝓝 (-c * Δ 0 * 0 ^ 2 / c ^ 2)) :=
      (((((hΔd.continuous.tendsto 0).comp hinv).const_mul _).mul (hinv.pow 2)).div_const _)
    rw [zero_pow two_ne_zero, mul_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    have hz0 : z ≠ 0 := hz
    rw [← hinvol z hz0]
    field_simp
  exact sub_eq_zero.1 (hΔd.apply_eq_of_tendsto_cocompact z ht)

/-- The quadratic identity, from the invariance under `𝓛_{a,b}`. -/
private theorem quadratic_of_diffOp (hf : Differentiable ℂ f)
    (h : ∀ z, f z * diffOp a b f (-z) = f (-z) * diffOp a b f z) (z : ℂ) :
    z ^ 2 * (deriv f z * f (-z) + deriv f (-z) * f z) = a * (f z * f (-z) - f 0 ^ 2) := by
  have h1 : Differentiable ℂ (deriv f) :=
    differentiableOn_univ.1 (hf.differentiableOn.deriv isOpen_univ)
  have n0 : ∀ {g : ℂ → ℂ}, Differentiable ℂ g → ∀ w,
      HasDerivAt (fun w ↦ g (-w)) (-deriv g (-w)) w := fun {g} hg w ↦
    ((hg (-w)).hasDerivAt.comp w (hasDerivAt_neg w)).congr_deriv (by ring)
  set W : ℂ → ℂ := fun w ↦
    w ^ 2 * (deriv f w * f (-w) + deriv f (-w) * f w) - a * (f w * f (-w)) with hW
  have hd : ∀ w, HasDerivAt W 0 w := by
    intro w
    refine (((hasDerivAt_pow 2 w).mul (((h1 w).hasDerivAt.mul (n0 hf w)).add
      ((n0 h1 w).mul (hf w).hasDerivAt))).sub
      (((hf w).hasDerivAt.mul (n0 hf w)).const_mul a)).congr_deriv ?_
    have e := h w
    unfold diffOp at e
    simp only [Pi.add_apply, Pi.mul_apply]
    push_cast
    linear_combination -e
  have hc := is_const_of_deriv_eq_zero (fun w ↦ (hd w).differentiableAt) (fun w ↦ (hd w).deriv) z 0
  simp only [hW, neg_zero] at hc
  linear_combination hc

/-- A solution that vanishes at `0` is zero. -/
private theorem eq_zero_of_apply_zero (ha : a ≠ 0) (hf : Differentiable ℂ f) (h0 : f 0 = 0)
    (h : ∀ z, z ^ 2 * (deriv f z * f (-z) + deriv f (-z) * f z) = a * (f z * f (-z) - f 0 ^ 2)) :
    f = 0 := by
  by_contra hne
  have hfa : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.analyticAt z
  have h1 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z = 0 := fun h1 ↦
    hne (hfa.eq_of_eventuallyEq (g := 0) (fun z _ ↦ analyticAt_const) h1)
  obtain ⟨m, g, hg, hg0, hfg⟩ :=
    ((hf.analyticAt 0).exists_eventuallyEq_pow_smul_ne_zero_iff).2 h1
  simp only [sub_zero, smul_eq_mul] at hfg
  -- `z f'(z) = z^m (m g(z) + z g'(z))` near `0`
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), z * deriv f z = z ^ m * (m * g z + z * deriv g z) := by
    filter_upwards [hfg.eventually_nhds, hg.eventually_analyticAt] with z hz hgz
    have e : f =ᶠ[𝓝 z] fun w ↦ w ^ m * g w := hz
    have e' : HasDerivAt (fun w ↦ w ^ m * g w) (m * z ^ (m - 1) * g z + z ^ m * deriv g z) z :=
      (hasDerivAt_pow m z).mul hgz.differentiableAt.hasDerivAt
    rw [e.deriv_eq, e'.deriv]
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel]
      ring
  have hneg : Tendsto (fun z : ℂ ↦ -z) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℂ)).tendsto 0
  have key : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      z ^ 2 * (deriv g z * g (-z) + deriv g (-z) * g z) = a * (g z * g (-z)) := by
    filter_upwards [nhdsWithin_le_nhds hfg, nhdsWithin_le_nhds (hneg.eventually hfg),
      nhdsWithin_le_nhds hd, nhdsWithin_le_nhds (hneg.eventually hd), self_mem_nhdsWithin]
      with z e1 e2 e3 e4 hz
    have hz0 : z ≠ 0 := hz
    have hp : z ^ m * (-z) ^ m ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ (neg_ne_zero.2 hz0))
    refine mul_left_cancel₀ hp ?_
    have e := h z
    rw [h0] at e
    have e5 : z * (z * deriv f z * f (-z) - (-z * deriv f (-z)) * f z) = a * (f z * f (-z)) := by
      linear_combination e
    rw [e3, e4, e1, e2] at e5
    linear_combination e5
  have hgc := hg.continuousAt
  have hdc := hg.deriv.continuousAt
  have hgn : Tendsto (fun z ↦ g (-z)) (𝓝 0) (𝓝 (g 0)) := hgc.tendsto.comp hneg
  have hdn : Tendsto (fun z ↦ deriv g (-z)) (𝓝 0) (𝓝 (deriv g 0)) := hdc.tendsto.comp hneg
  have l1 := ((tendsto_id (α := ℂ) (x := 𝓝 0)).pow 2).mul
    ((hdc.tendsto.mul hgn).add (hdn.mul hgc.tendsto))
  have l2 := (hgc.tendsto.mul hgn).const_mul a
  have e := tendsto_nhds_unique ((l1.mono_left nhdsWithin_le_nhds).congr' key)
    (l2.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at e
  exact mul_ne_zero ha (mul_ne_zero hg0 hg0) e.symm

/-- **Uniqueness for the functional equation**, for all the constants with
`κ₊² - κ₋² = ia/(2b)`: a nonzero entire solution is an eigenfunction of `𝓛_{a,b}`, and all the
entire solutions are its multiples. -/
theorem isEigenfunction_of_functionalEq (ha : a ≠ 0) (hb : b ≠ 0)
    (hκ : κp ^ 2 - κm ^ 2 = I * a / (2 * b)) (hf : Differentiable ℂ f) (hf0 : f ≠ 0)
    (h : ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * f z = κp * exp (-(I * b * z)) * f (I * a / (2 * b * z)) +
        κm * exp (I * b * z) * f (-(I * a / (2 * b * z)))) :
    (∃ ev, IsEigenfunction a b ev f) ∧ ∀ F : ℂ → ℂ, Differentiable ℂ F →
      (∀ z : ℂ, z ≠ 0 →
        z * exp (a / (2 * z)) * F z = κp * exp (-(I * b * z)) * F (I * a / (2 * b * z)) +
          κm * exp (I * b * z) * F (-(I * a / (2 * b * z)))) →
      ∃ k : ℂ, ∀ z, F z = k * f z := by
  -- `𝓛_{a,b} g` is a solution if `g` is one
  have hL : ∀ g : ℂ → ℂ, Differentiable ℂ g → (∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * g z = κp * exp (-(I * b * z)) * g (I * a / (2 * b * z)) +
        κm * exp (I * b * z) * g (-(I * a / (2 * b * z)))) → ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * diffOp a b g z =
        κp * exp (-(I * b * z)) * diffOp a b g (I * a / (2 * b * z)) +
          κm * exp (I * b * z) * diffOp a b g (-(I * a / (2 * b * z))) := fun g hg h z hz ↦
    (equation_iff hz).2 (diffOp_solves ha hb hg (fun w hw ↦ (equation_iff hw).1 (h w hw)) hz)
  -- a solution is determined by its value at `0`
  have hz : ∀ g : ℂ → ℂ, Differentiable ℂ g → (∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * g z = κp * exp (-(I * b * z)) * g (I * a / (2 * b * z)) +
        κm * exp (I * b * z) * g (-(I * a / (2 * b * z)))) → g 0 = 0 → g = 0 := fun g hg h h0 ↦
    eq_zero_of_apply_zero ha hg h0 (quadratic_of_diffOp hg
      (mul_comp_neg_eq ha hb hκ hg (differentiable_diffOp hg) h (hL g hg h)))
  have hf00 : f 0 ≠ 0 := fun h0 ↦ hf0 (hz f hf h h0)
  have hF : ∀ F : ℂ → ℂ, Differentiable ℂ F → (∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * F z = κp * exp (-(I * b * z)) * F (I * a / (2 * b * z)) +
        κm * exp (I * b * z) * F (-(I * a / (2 * b * z)))) → ∀ z, F z = F 0 / f 0 * f z := by
    intro F hF h' z
    have e := hz (fun w ↦ F w - F 0 / f 0 * f w) (hF.sub (hf.const_mul _)) (fun w hw ↦ by
      linear_combination h' w hw - F 0 / f 0 * h w hw) (by rw [div_mul_cancel₀ _ hf00, sub_self])
    exact sub_eq_zero.1 (congrFun e z)
  exact ⟨⟨diffOp a b f 0 / f 0, hf, hf0, hF _ (differentiable_diffOp hf) (hL f hf h)⟩,
    fun F hd h' ↦ ⟨_, hF F hd h'⟩⟩

end HBFunction
