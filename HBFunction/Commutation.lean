/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Defs
public import HBFunction.EntireQuotient

/-!
# The operators `𝓛_{a,b}`: commutation and the functional equation of the eigenfunctions

The operators `U_±` commute with `𝓛_{a,b}`. The eigenfunctions (entire solutions) have
one-dimensional eigenspaces, satisfy a quadratic identity (a Wronskian) and a functional equation
`z e^{a/(2z)} f(z) = κ₊ e^{-ibz} f(c/z) + κ₋ e^{ibz} f(-c/z)`, `c = ia/(2b)`, with
`κ₊² - κ₋² = c`, and this equation determines them. Also the third order equation of
`f(z) f(-z)`, and the invariance under dilations. Reference: Section 5 of the survey;
Bondarenko, Ortega-Cerdà, Radchenko and Seip, *The Hörmander–Bernhardsson extremal function*,
arXiv 2504.05205.

Module document: `blueprint/M05_Commutation.md`.

## Implementation notes

* `U₋` for `b` is `U₊` for `-b`, and `𝓛_{a,b}` depends on `b²` only.
* The bracket of two solutions is taken for the functions themselves, with the weight
  `z² e^{a/z}`; it is the Wronskian of `e^{a/(2z)} u`, `e^{a/(2z)} v` of the written proof.
-/

@[expose] public section

open Complex Filter Set Topology
open PointEval HB

namespace HBFunction

variable {a b ev : ℂ} {f g : ℂ → ℂ}

private theorem hasDerivAt_const_div (c : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w ↦ c / w) (-c / z ^ 2) z := by
  refine ((hasDerivAt_const z c).div (hasDerivAt_id z) hz).congr_deriv ?_
  simp

private theorem hasDerivAt_opExp (a b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w ↦ exp (-(I * b * w) - a / (2 * w)))
      (exp (-(I * b * z) - a / (2 * z)) * (-(I * b) + a / (2 * z ^ 2))) z := by
  have h1 : HasDerivAt (fun w ↦ a / (2 * w)) (-a / (2 * z ^ 2)) z := by
    have e : (fun w : ℂ ↦ a / (2 * w)) = fun w ↦ (a / 2) / w := by
      funext w
      rw [div_div]
    rw [e]
    refine (hasDerivAt_const_div (a / 2) hz).congr_deriv ?_
    ring
  refine (((hasDerivAt_id z).const_mul (I * b)).neg.sub h1).cexp.congr_deriv ?_
  simp only [id_eq, Pi.sub_apply, Pi.neg_apply]
  ring

private theorem opUPlus_eq (a b : ℂ) (f : ℂ → ℂ) :
    opUPlus a b f =
      fun w ↦ w⁻¹ * exp (-(I * b * w) - a / (2 * w)) * f (I * a / (2 * b) / w) := by
  funext w
  rw [opUPlus, div_div]

private theorem opUMinus_eq_opUPlus (a b : ℂ) (f : ℂ → ℂ) : opUMinus a b f = opUPlus a (-b) f := by
  funext w
  have h1 : -(I * -b * w) - a / (2 * w) = I * b * w - a / (2 * w) := by ring
  have h2 : I * a / (2 * -b * w) = -(I * a / (2 * b * w)) := by
    rw [mul_neg, neg_mul, div_neg]
  rw [opUMinus, opUPlus, h1, h2]

/-- The derivative of `U₊ f`. -/
private noncomputable def derivU (a b : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  exp (-(I * b * z) - a / (2 * z)) *
    ((-(z ^ 2)⁻¹ - I * b * z⁻¹ + a / 2 * (z ^ 3)⁻¹) * f (I * a / (2 * b) / z) +
      -(I * a / (2 * b)) * (z ^ 3)⁻¹ * deriv f (I * a / (2 * b) / z))

private theorem hasDerivAt_opUPlus (ha : a ≠ 0) (hb : b ≠ 0) (hf : DifferentiableOn ℂ f {0}ᶜ)
    {z : ℂ} (hz : z ≠ 0) : HasDerivAt (opUPlus a b f) (derivU a b f z) z := by
  have hc : I * a / (2 * b) ≠ 0 :=
    div_ne_zero (mul_ne_zero I_ne_zero ha) (mul_ne_zero two_ne_zero hb)
  have h1 : HasDerivAt (fun w ↦ f (I * a / (2 * b) / w))
      (deriv f (I * a / (2 * b) / z) * (-(I * a / (2 * b)) / z ^ 2)) z :=
    ((hf.differentiableAt (isOpen_compl_singleton.mem_nhds
      (div_ne_zero hc hz))).hasDerivAt).comp z (hasDerivAt_const_div _ hz)
  rw [opUPlus_eq]
  refine (((hasDerivAt_inv hz).mul (hasDerivAt_opExp a b hz)).mul h1).congr_deriv ?_
  unfold derivU
  simp only [Pi.mul_apply]
  field_simp
  ring

private theorem deriv_deriv_opUPlus (ha : a ≠ 0) (hb : b ≠ 0) (hf : DifferentiableOn ℂ f {0}ᶜ)
    {z : ℂ} (hz : z ≠ 0) : deriv (deriv (opUPlus a b f)) z =
      exp (-(I * b * z) - a / (2 * z)) * ((-(I * b) + a / (2 * z ^ 2)) *
        ((-(z ^ 2)⁻¹ - I * b * z⁻¹ + a / 2 * (z ^ 3)⁻¹) * f (I * a / (2 * b) / z) +
          -(I * a / (2 * b)) * (z ^ 3)⁻¹ * deriv f (I * a / (2 * b) / z)) +
        ((2 * (z ^ 3)⁻¹ + I * b * (z ^ 2)⁻¹ - 3 * a / 2 * (z ^ 4)⁻¹) * f (I * a / (2 * b) / z) +
          (-(z ^ 2)⁻¹ - I * b * z⁻¹ + a / 2 * (z ^ 3)⁻¹) *
            (deriv f (I * a / (2 * b) / z) * (-(I * a / (2 * b)) / z ^ 2)) +
          3 * (I * a / (2 * b)) * (z ^ 4)⁻¹ * deriv f (I * a / (2 * b) / z) +
          -(I * a / (2 * b)) * (z ^ 3)⁻¹ *
            (deriv (deriv f) (I * a / (2 * b) / z) * (-(I * a / (2 * b)) / z ^ 2)))) := by
  have hc : I * a / (2 * b) ≠ 0 :=
    div_ne_zero (mul_ne_zero I_ne_zero ha) (mul_ne_zero two_ne_zero hb)
  have he : deriv (opUPlus a b f) =ᶠ[𝓝 z] derivU a b f := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
    exact (hasDerivAt_opUPlus ha hb hf hw).deriv
  rw [he.deriv_eq]
  refine HasDerivAt.deriv ?_
  have hmem : {(0 : ℂ)}ᶜ ∈ 𝓝 (I * a / (2 * b) / z) :=
    isOpen_compl_singleton.mem_nhds (div_ne_zero hc hz)
  have h0 : HasDerivAt (fun w ↦ f (I * a / (2 * b) / w))
      (deriv f (I * a / (2 * b) / z) * (-(I * a / (2 * b)) / z ^ 2)) z :=
    ((hf.differentiableAt hmem).hasDerivAt).comp z (hasDerivAt_const_div _ hz)
  have h1 : HasDerivAt (fun w ↦ deriv f (I * a / (2 * b) / w))
      (deriv (deriv f) (I * a / (2 * b) / z) * (-(I * a / (2 * b)) / z ^ 2)) z :=
    (((hf.deriv isOpen_compl_singleton).differentiableAt hmem).hasDerivAt).comp z
      (hasDerivAt_const_div _ hz)
  have hp : ∀ n : ℕ, HasDerivAt (fun w : ℂ ↦ (w ^ n)⁻¹) (-(n * z ^ (n - 1)) / (z ^ n) ^ 2) z :=
    fun n ↦ (hasDerivAt_pow n z).inv (pow_ne_zero n hz)
  have hP := (((hp 2).neg).sub ((hasDerivAt_inv hz).const_mul (I * b))).add
    ((hp 3).const_mul (a / 2))
  have hQ := (hp 3).const_mul (-(I * a / (2 * b)))
  refine ((hasDerivAt_opExp a b hz).mul ((hP.mul h0).add (hQ.mul h1))).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]
  push_cast
  field_simp
  ring

/-- `U₊` commutes with `𝓛_{a,b}` on the functions holomorphic in `ℂ ∖ {0}`. -/
theorem diffOp_opUPlus (ha : a ≠ 0) (hb : b ≠ 0) (hf : DifferentiableOn ℂ f {0}ᶜ) {z : ℂ}
    (hz : z ≠ 0) : diffOp a b (opUPlus a b f) z = opUPlus a b (diffOp a b f) z := by
  unfold diffOp
  rw [deriv_deriv_opUPlus ha hb hf hz, (hasDerivAt_opUPlus ha hb hf hz).deriv]
  simp only [opUPlus_eq, derivU]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

/-- `U₋` commutes with `𝓛_{a,b}` on the functions holomorphic in `ℂ ∖ {0}`. -/
theorem diffOp_opUMinus (ha : a ≠ 0) (hb : b ≠ 0) (hf : DifferentiableOn ℂ f {0}ᶜ) {z : ℂ}
    (hz : z ≠ 0) : diffOp a b (opUMinus a b f) z = opUMinus a b (diffOp a b f) z := by
  rw [opUMinus_eq_opUPlus, opUMinus_eq_opUPlus]
  have e : diffOp a b = diffOp a (-b) := by
    funext g w
    simp only [diffOp, neg_sq]
  rw [e]
  exact diffOp_opUPlus ha (neg_ne_zero.2 hb) hf hz

private theorem hasDerivAt_iteratedDeriv (hf : Differentiable ℂ f) (n : ℕ) (z : ℂ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f z) z := by
  rw [iteratedDeriv_succ]
  exact (hf.contDiff.differentiable_iteratedDeriv n (WithTop.coe_lt_top _) z).hasDerivAt

/-- The equation of an eigenfunction, differentiated `n` times. -/
private theorem IsEigenfunction.iterated (hf : IsEigenfunction a b ev f) (n : ℕ) : ∀ z : ℂ,
    z ^ 2 * iteratedDeriv (n + 2) f z + (2 * (n + 1) * z - a) * iteratedDeriv (n + 1) f z +
      (n * (n + 1) - ev) * iteratedDeriv n f z +
      b ^ 2 * (z ^ 2 * iteratedDeriv n f z + 2 * n * z * iteratedDeriv (n - 1) f z +
        n * (n - 1) * iteratedDeriv (n - 2) f z) = 0 := by
  induction n with
  | zero =>
    intro z
    have h := hf.2.2 z
    unfold diffOp at h
    simp only [iteratedDeriv_succ, zero_add, iteratedDeriv_zero, Nat.cast_zero]
    linear_combination h
  | succ n ih =>
    intro z
    have hD := hasDerivAt_iteratedDeriv hf.1
    have h1 : (n : ℂ) * iteratedDeriv (n - 1 + 1) f z = n * iteratedDeriv n f z := by
      rcases n with _ | n <;> simp
    have h2 : (n : ℂ) * (n - 1) * iteratedDeriv (n - 2 + 1) f z =
        n * (n - 1) * iteratedDeriv (n - 1) f z := by
      rcases n with _ | _ | n <;> simp
    have h := (((((hasDerivAt_pow 2 z).mul (hD (n + 2) z)).add
      ((((hasDerivAt_id z).const_mul (2 * ((n : ℂ) + 1))).sub_const a).mul (hD (n + 1) z))).add
      ((hD n z).const_mul ((n : ℂ) * (n + 1) - ev))).add
      (((((hasDerivAt_pow 2 z).mul (hD n z)).add
        (((hasDerivAt_id z).const_mul (2 * (n : ℂ))).mul (hD (n - 1) z))).add
        ((hD (n - 2) z).const_mul ((n : ℂ) * (n - 1)))).const_mul (b ^ 2)))
    have h0 := h.unique ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall ih))
    have e1 : n + 1 - 1 = n := by lia
    have e2 : n + 1 - 2 = n - 1 := by lia
    rw [e1, e2]
    simp only [id_eq] at h0
    push_cast at h0 ⊢
    linear_combination h0 - 2 * b ^ 2 * z * h1 - b ^ 2 * h2

private theorem IsEigenfunction.iterated_zero (hf : IsEigenfunction a b ev f) (n : ℕ) :
    a * iteratedDeriv (n + 1) f 0 =
      (n * (n + 1) - ev) * iteratedDeriv n f 0 +
        b ^ 2 * (n * (n - 1) * iteratedDeriv (n - 2) f 0) := by
  linear_combination -hf.iterated n 0

/-- The recursion for the Taylor coefficients `α_n = f^{(n)}(0)/n!` of an eigenfunction. -/
theorem IsEigenfunction.taylor_recursion (hf : IsEigenfunction a b ev f) :
    a * deriv f 0 = -ev * f 0 ∧ a * iteratedDeriv 2 f 0 = (2 - ev) * deriv f 0 ∧
      ∀ n : ℕ, a * (n + 3) * (iteratedDeriv (n + 3) f 0 / (n + 3).factorial) =
        ((n + 2) * (n + 3) - ev) * (iteratedDeriv (n + 2) f 0 / (n + 2).factorial) +
          b ^ 2 * (iteratedDeriv n f 0 / n.factorial) := by
  refine ⟨?_, ?_, fun n ↦ ?_⟩
  · simpa using hf.iterated_zero 0
  · have h := hf.iterated_zero 1
    simp only [iteratedDeriv_one, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero] at h
    linear_combination h
  · have h := hf.iterated_zero (n + 2)
    rw [Nat.add_sub_cancel] at h
    have e1 : ((n + 3).factorial : ℂ) = (n + 3) * (n + 2).factorial := by
      rw [Nat.factorial_succ (n + 2)]
      push_cast
      ring
    have e2 : ((n + 2).factorial : ℂ) = (n + 2) * (n + 1) * n.factorial := by
      rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
      push_cast
      ring
    have h3 : (n : ℂ) + 3 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 2)
    have h2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h0 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [e1, e2]
    push_cast at h
    field_simp
    linear_combination h

/-- An eigenfunction does not vanish at `0`. -/
theorem IsEigenfunction.apply_zero_ne_zero (ha : a ≠ 0) (hf : IsEigenfunction a b ev f) :
    f 0 ≠ 0 := by
  intro h0
  have H : ∀ n, iteratedDeriv n f 0 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · simpa using h0
      · have h := hf.iterated_zero n
        rw [ih n (by lia), ih (n - 2) (by lia)] at h
        simp only [mul_zero, add_zero] at h
        exact (mul_eq_zero.1 h).resolve_left ha
  refine hf.2.1 (funext fun z ↦ ?_)
  rw [← Complex.taylorSeries_eq_of_entire' 0 z hf.1]
  simp [H]

/-- The eigenspaces have dimension one. -/
theorem IsEigenfunction.eq_mul (ha : a ≠ 0) (hf : IsEigenfunction a b ev f)
    (hg : IsEigenfunction a b ev g) (z : ℂ) : g z = g 0 / f 0 * f z := by
  have h0 := hf.apply_zero_ne_zero ha
  set h : ℂ → ℂ := fun w ↦ f 0 * g w - g 0 * f w with hh
  have hd : Differentiable ℂ h := (hg.1.const_mul _).sub (hf.1.const_mul _)
  have d1 : deriv h = fun w ↦ f 0 * deriv g w - g 0 * deriv f w := by
    funext w
    exact (((hg.1 w).hasDerivAt.const_mul _).sub ((hf.1 w).hasDerivAt.const_mul _)).deriv
  have d2 : ∀ w, deriv (deriv h) w = f 0 * deriv (deriv g) w - g 0 * deriv (deriv f) w := by
    intro w
    rw [d1]
    exact (((hg.1.deriv w).hasDerivAt.const_mul _).sub
      ((hf.1.deriv w).hasDerivAt.const_mul _)).deriv
  have he : ∀ w, diffOp a b h w = ev * h w := by
    intro w
    have h1 := hf.2.2 w
    have h2 := hg.2.2 w
    unfold diffOp at h1 h2 ⊢
    rw [d2, d1]
    simp only [hh]
    linear_combination f 0 * h2 - g 0 * h1
  have hz : h = 0 := by
    by_contra hne
    exact IsEigenfunction.apply_zero_ne_zero ha ⟨hd, hne, he⟩ (by simp only [hh]; ring)
  have h3 := congrFun hz z
  simp only [hh, Pi.zero_apply, sub_eq_zero] at h3
  field_simp
  linear_combination h3

/-- The Wronskian of `e^{a/(2z)} f(z)` and `e^{-a/(2z)} f(-z)` is `-a f(0)² / z²`. -/
theorem IsEigenfunction.quadratic (hf : IsEigenfunction a b ev f) (z : ℂ) :
    z ^ 2 * (deriv f z * f (-z) + deriv f (-z) * f z) = a * (f z * f (-z) - f 0 ^ 2) := by
  set W : ℂ → ℂ := fun w ↦
    w ^ 2 * (deriv f w * f (-w) + deriv f (-w) * f w) - a * (f w * f (-w)) with hW
  have hd : ∀ w, HasDerivAt W 0 w := by
    intro w
    have u := (hf.1 w).hasDerivAt
    have v := (hf.1 (-w)).hasDerivAt.comp w (hasDerivAt_neg w)
    have u' := (hf.1.deriv w).hasDerivAt
    have v' := (hf.1.deriv (-w)).hasDerivAt.comp w (hasDerivAt_neg w)
    refine (((hasDerivAt_pow 2 w).mul ((u'.mul v).add (v'.mul u))).sub
      ((u.mul v).const_mul a)).congr_deriv ?_
    have h1 := hf.2.2 w
    have h2 := hf.2.2 (-w)
    unfold diffOp at h1 h2
    simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply]
    push_cast
    linear_combination f (-w) * h1 - f w * h2
  have h := is_const_of_deriv_eq_zero (fun w ↦ (hd w).differentiableAt) (fun w ↦ (hd w).deriv) z 0
  simp only [hW, neg_zero] at h
  linear_combination h

/-- `z² e^{a/z}` times the Wronskian; it is constant for two solutions of the equation. -/
private noncomputable def wr (a : ℂ) (u v : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ 2 * exp (a / z) * (deriv u z * v z - u z * deriv v z)

/-- A solution of `𝓛_{a,b} u = ev u` in `ℂ ∖ {0}`. -/
private def IsSol (a b ev : ℂ) (u : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ u {0}ᶜ ∧ ∀ z : ℂ, z ≠ 0 → diffOp a b u z = ev * u z

private theorem tendsto_const_div_cocompact (c : ℂ) :
    Tendsto (fun z : ℂ ↦ c / z) (cocompact ℂ) (𝓝 0) := by
  have h : Tendsto (fun z : ℂ ↦ z⁻¹) (cocompact ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded.mono_left Metric.cobounded_eq_cocompact.ge
  simpa [div_eq_mul_inv] using h.const_mul c

private theorem eventually_ne_zero_cocompact : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 :=
  (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact

/-- A continuous function with `f 0 ≠ 0` does not vanish at some point `z ≠ 0`. -/
private theorem exists_ne_zero_apply_ne_zero (hf : Continuous f) (h0 : f 0 ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ f z ≠ 0 := by
  have h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0 :=
    (hf.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds
  obtain ⟨z, hz1, hz2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨z, hz2, hz1⟩

private theorem isPreconnected_compl_zero : IsPreconnected ({0}ᶜ : Set ℂ) :=
  (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected

private theorem exists_wr_eq {u v : ℂ → ℂ} (hu : IsSol a b ev u) (hv : IsSol a b ev v) :
    ∃ c : ℂ, ∀ z : ℂ, z ≠ 0 → wr a u v z = c := by
  have hd : ∀ z ∈ ({0}ᶜ : Set ℂ), HasDerivAt (wr a u v) 0 z := by
    intro z hz
    have hz0 : z ≠ 0 := hz
    have hm : {(0 : ℂ)}ᶜ ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds hz
    have u0 := (hu.1.differentiableAt hm).hasDerivAt
    have v0 := (hv.1.differentiableAt hm).hasDerivAt
    have u1 := ((hu.1.deriv isOpen_compl_singleton).differentiableAt hm).hasDerivAt
    have v1 := ((hv.1.deriv isOpen_compl_singleton).differentiableAt hm).hasDerivAt
    have e : HasDerivAt (fun w ↦ exp (a / w)) (exp (a / z) * (-a / z ^ 2)) z :=
      (hasDerivAt_const_div a hz0).cexp
    refine (((hasDerivAt_pow 2 z).mul e).mul ((u1.mul v0).sub (u0.mul v1))).congr_deriv ?_
    have h1 := hu.2 z hz0
    have h2 := hv.2 z hz0
    unfold diffOp at h1 h2
    simp only [Pi.sub_apply, Pi.mul_apply]
    push_cast
    field_simp
    linear_combination exp (a / z) * (v z * h1 - u z * h2)
  exact isOpen_compl_singleton.exists_is_const_of_deriv_eq_zero isPreconnected_compl_zero
    (fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz ↦ (hd z hz).deriv)

private theorem differentiableOn_opUPlus (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : DifferentiableOn ℂ f {0}ᶜ) : DifferentiableOn ℂ (opUPlus a b f) {0}ᶜ := fun _ hz ↦
  (hasDerivAt_opUPlus ha hb hf hz).differentiableAt.differentiableWithinAt

private theorem IsEigenfunction.isSol (hf : IsEigenfunction a b ev f) : IsSol a b ev f :=
  ⟨hf.1.differentiableOn, fun z _ ↦ hf.2.2 z⟩

private theorem isSol_opUPlus (ha : a ≠ 0) (hb : b ≠ 0) (hf : IsEigenfunction a b ev f) :
    IsSol a b ev (opUPlus a b f) := by
  refine ⟨differentiableOn_opUPlus ha hb hf.1.differentiableOn, fun z hz ↦ ?_⟩
  rw [diffOp_opUPlus ha hb hf.1.differentiableOn hz]
  simp only [opUPlus, hf.2.2]
  ring

private theorem isSol_opUMinus (ha : a ≠ 0) (hb : b ≠ 0) (hf : IsEigenfunction a b ev f) :
    IsSol a b ev (opUMinus a b f) := by
  have hf' : IsEigenfunction a (-b) ev f := by
    refine ⟨hf.1, hf.2.1, fun z ↦ ?_⟩
    have h := hf.2.2 z
    simpa only [diffOp, neg_sq] using h
  have h := isSol_opUPlus ha (neg_ne_zero.2 hb) hf'
  rw [opUMinus_eq_opUPlus]
  refine ⟨h.1, fun z hz ↦ ?_⟩
  have h2 := h.2 z hz
  simpa only [diffOp, neg_sq] using h2

private theorem wr_opU (ha : a ≠ 0) (hb : b ≠ 0) (hf : IsEigenfunction a b ev f) {z : ℂ}
    (hz : z ≠ 0) : wr a (opUPlus a b f) (opUMinus a b f) z = -(2 * I * b * f 0 ^ 2) := by
  have hd := hf.1.differentiableOn (s := {0}ᶜ)
  have q := hf.quadratic (I * a / (2 * b) / z)
  have e1 : I * a / (2 * -b) / z = -(I * a / (2 * b) / z) := by
    rw [mul_neg, div_neg, neg_div]
  have e2 : -(I * a / (2 * -b)) = I * a / (2 * b) := by
    rw [mul_neg, div_neg, neg_neg]
  have hexp : exp (a / z) * exp (-(I * b * z) - a / (2 * z)) *
      exp (-(I * -b * z) - a / (2 * z)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    field_simp
    ring
  unfold wr
  rw [opUMinus_eq_opUPlus, (hasDerivAt_opUPlus ha hb hd hz).deriv,
    (hasDerivAt_opUPlus ha (neg_ne_zero.2 hb) hd hz).deriv]
  simp only [opUPlus_eq, derivU, e1, e2]
  set X := exp (-(I * b * z) - a / (2 * z))
  set Y := exp (-(I * -b * z) - a / (2 * z))
  set c := I * a / (2 * b) with hc
  have hc0 : c ≠ 0 := div_ne_zero (mul_ne_zero I_ne_zero ha) (mul_ne_zero two_ne_zero hb)
  have hac : a = -(2 * I * b) * c := by
    rw [hc]
    field_simp
    rw [I_sq]
    ring
  set u := f (c / z)
  set v := f (-(c / z))
  set u' := deriv f (c / z)
  set v' := deriv f (-(c / z))
  have key : c * (u' * v + v' * u) = -(2 * I * b) * z ^ 2 * (u * v - f 0 ^ 2) := by
    have h : c ^ 2 * (u' * v + v' * u) = a * z ^ 2 * (u * v - f 0 ^ 2) := by
      field_simp at q
      linear_combination q
    refine mul_left_cancel₀ hc0 ?_
    linear_combination h + z ^ 2 * (u * v - f 0 ^ 2) * hac
  have expand : ∀ p r s t : ℂ, z ^ 2 * exp (a / z) *
      (X * (p * u + r * u') * (z⁻¹ * Y * v) - z⁻¹ * X * u * (Y * (s * v + t * v'))) =
      z * ((p - s) * (u * v) + r * (u' * v) - t * (v' * u)) := by
    intro p r s t
    have h : z ^ 2 * z⁻¹ = z := by field_simp
    linear_combination (z ^ 2 * z⁻¹ * (p * u * v + r * u' * v - s * u * v - t * u * v')) * hexp +
      ((p - s) * (u * v) + r * (u' * v) - t * (v' * u)) * h
  rw [expand]
  field_simp
  rw [hc] at key
  linear_combination (-2 : ℂ) * key

/-- The constants of a functional equation of `f` satisfy `κ₊² - κ₋² = i a / (2b)`: apply the
equation at `z`, `c/z` and `-c/z`, `c = i a / (2b)`. -/
private theorem kappa_sq_sub_sq (ha : a ≠ 0) (hb : b ≠ 0) (hf : IsEigenfunction a b ev f)
    {κp κm : ℂ}
    (hκ : ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * f z = κp * exp (-(I * b * z)) * f (I * a / (2 * b * z)) +
        κm * exp (I * b * z) * f (-(I * a / (2 * b * z)))) :
    κp ^ 2 - κm ^ 2 = I * a / (2 * b) := by
  have h0 := hf.apply_zero_ne_zero ha
  set c := I * a / (2 * b) with hc
  have hc0 : c ≠ 0 := div_ne_zero (mul_ne_zero I_ne_zero ha) (mul_ne_zero two_ne_zero hb)
  obtain ⟨z, hz, hfz⟩ := exists_ne_zero_apply_ne_zero hf.1.continuous h0
  have ea : ∀ w : ℂ, I * a / (2 * b * w) = c / w := fun w ↦ by rw [hc, div_div]
  have hwz : c / (c / z) = z := by field_simp
  have hwz' : c / -(c / z) = -z := by rw [div_neg, hwz]
  have hib : I * b * (c / z) = -(a / (2 * z)) := by
    rw [hc]
    field_simp
    rw [I_sq]
  have haw : a / (2 * (c / z)) = -(I * b * z) := by
    rw [hc]
    field_simp
    rw [I_sq]
    ring
  have E1 := hκ (c / z) (div_ne_zero hc0 hz)
  have E2 := hκ (-(c / z)) (neg_ne_zero.2 (div_ne_zero hc0 hz))
  have E := hκ z hz
  simp only [ea] at E1 E2 E
  have haw' : a / (2 * -(c / z)) = I * b * z := by
    rw [mul_neg, div_neg, haw, neg_neg]
  have hib1 : -(I * b * (c / z)) = a / (2 * z) := by rw [hib, neg_neg]
  have hib2 : -(I * b * -(c / z)) = -(a / (2 * z)) := by rw [mul_neg, neg_neg, hib]
  have hib3 : I * b * -(c / z) = a / (2 * z) := by rw [mul_neg, hib, neg_neg]
  rw [haw, hwz, hib1, hib] at E1
  rw [haw', hwz', hib2, hib3, neg_neg] at E2
  have hne : exp (a / (2 * z)) * f z ≠ 0 := mul_ne_zero (exp_ne_zero _) hfz
  refine mul_right_cancel₀ hne ?_
  have hzz : c / z * z = c := div_mul_cancel₀ c hz
  linear_combination (-(c / z)) * E - κp * E1 + κm * E2 + exp (a / (2 * z)) * f z * hzz

/-- An eigenfunction does not satisfy a functional equation with only one term: the function
`e^{-sz} f(z)` would tend to `0` at infinity, so it would vanish by Liouville. -/
private theorem IsEigenfunction.not_functionalEq_single (ha : a ≠ 0)
    (hf : IsEigenfunction a b ev f) {s κ : ℂ} (h : ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * f z = κ * exp (s * z) * f (s * I * (I * a / (2 * b)) / b / z)) :
    False := by
  have h0 := hf.apply_zero_ne_zero ha
  set c := I * a / (2 * b)
  have hd : Differentiable ℂ (fun z ↦ exp (-(s * z)) * f z) := by
    have := hf.1
    fun_prop
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cocompact ℂ) (𝓝 0) := by
    simpa using tendsto_const_div_cocompact 1
  have ht : Tendsto (fun z ↦ exp (-(s * z)) * f z) (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ ↦ z⁻¹ * (κ * exp (-(a / 2 * z⁻¹)) *
        f (s * I * c / b * z⁻¹))) (cocompact ℂ)
        (𝓝 (0 * (κ * exp (-(a / 2 * 0)) * f (s * I * c / b * 0)))) := by
      refine hinv.mul ((tendsto_const_nhds.mul ?_).mul ?_)
      · exact (hinv.const_mul (a / 2)).neg.cexp
      · exact (hf.1.continuous.tendsto _).comp (hinv.const_mul _)
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_zero_cocompact] with z hz
    have e : exp (-(a / 2 * z⁻¹)) * exp (a / (2 * z)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      ring
    have e' : exp (-(s * z)) * exp (s * z) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have h2 := h z hz
    rw [← div_eq_mul_inv (s * I * c / b)]
    have hz' : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
    linear_combination (-(z⁻¹ * exp (-(a / 2 * z⁻¹)) * exp (-(s * z)))) * h2 -
      z⁻¹ * κ * exp (-(a / 2 * z⁻¹)) * f (s * I * c / b / z) * e' +
      exp (-(s * z)) * f z * hz' +
      z⁻¹ * z * exp (-(s * z)) * f z * e
  have h4 := hd.apply_eq_of_tendsto_cocompact (c := 0) 0 ht
  simp only [mul_zero, neg_zero, Complex.exp_zero, one_mul] at h4
  exact h0 h4

/-- **The functional equation of the eigenfunctions**, with the relation between the two
constants. -/
theorem IsEigenfunction.functionalEq (ha : a ≠ 0) (hb : b ≠ 0) (hf : IsEigenfunction a b ev f) :
    ∃ κp κm : ℂ, κp ≠ 0 ∧ κm ≠ 0 ∧ κp ^ 2 - κm ^ 2 = I * a / (2 * b) ∧ ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * f z = κp * exp (-(I * b * z)) * f (I * a / (2 * b * z)) +
        κm * exp (I * b * z) * f (-(I * a / (2 * b * z))) := by
  have h0 := hf.apply_zero_ne_zero ha
  set c := I * a / (2 * b) with hc
  set W := -(2 * I * b * f 0 ^ 2) with hW
  have hW0 : W ≠ 0 := neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
    hb) (pow_ne_zero 2 h0))
  have s1 := hf.isSol
  have s2 := isSol_opUPlus ha hb hf
  have s3 := isSol_opUMinus ha hb hf
  obtain ⟨c2, h2⟩ := exists_wr_eq s3 s1
  obtain ⟨c3, h3⟩ := exists_wr_eq s1 s2
  have main : ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * f z = -c2 / W * exp (-(I * b * z)) * f (I * a / (2 * b * z)) +
        -c3 / W * exp (I * b * z) * f (-(I * a / (2 * b * z))) := by
    intro z hz
    have d : f z * W + opUPlus a b f z * c2 + opUMinus a b f z * c3 = 0 := by
      rw [hW, ← wr_opU ha hb hf hz, ← h2 z hz, ← h3 z hz]
      unfold wr
      ring
    have e1 : exp (-(I * b * z) - a / (2 * z)) * exp (a / (2 * z)) = exp (-(I * b * z)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have e2 : exp (I * b * z - a / (2 * z)) * exp (a / (2 * z)) = exp (I * b * z) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    simp only [opUPlus, opUMinus] at d
    rw [← e1, ← e2]
    have hz' : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    have k : z * exp (a / (2 * z)) * f z * W =
        -c2 * (exp (-(I * b * z) - a / (2 * z)) * exp (a / (2 * z))) * f (I * a / (2 * b * z)) +
        -c3 * (exp (I * b * z - a / (2 * z)) * exp (a / (2 * z))) *
          f (-(I * a / (2 * b * z))) := by
      linear_combination z * exp (a / (2 * z)) * d -
        (exp (a / (2 * z)) * exp (-(I * b * z) - a / (2 * z)) * f (I * a / (2 * b * z)) * c2 +
          exp (a / (2 * z)) * exp (I * b * z - a / (2 * z)) * f (-(I * a / (2 * b * z))) * c3) *
          hz'
    rw [← mul_div_cancel_right₀ (z * exp (a / (2 * z)) * f z) hW0, k]
    ring
  have h1 := kappa_sq_sub_sq ha hb hf main
  refine ⟨-c2 / W, -c3 / W, fun hk ↦ ?_, fun hk ↦ ?_, h1, main⟩
  · refine hf.not_functionalEq_single ha (s := I * b) (κ := -c3 / W) fun z hz ↦ ?_
    have e : I * b * I * c / b / z = -(I * a / (2 * b * z)) := by
      rw [hc]
      field_simp
      rw [I_sq]
    rw [main z hz, hk, e]
    ring
  · refine hf.not_functionalEq_single ha (s := -(I * b)) (κ := -c2 / W) fun z hz ↦ ?_
    have e : -(I * b) * I * c / b / z = I * a / (2 * b * z) := by
      rw [hc]
      field_simp
      rw [I_sq]
      ring
    rw [main z hz, hk, e, neg_mul (I * b)]
    ring

/-- The constants of the functional equation are determined by the eigenfunction. -/
theorem IsEigenfunction.kappa_unique (ha : a ≠ 0) (hb : b ≠ 0) (hf : IsEigenfunction a b ev f)
    {κp κm κp' κm' : ℂ} (h : ∀ z : ℂ, z ≠ 0 →
      κp * exp (-(I * b * z)) * f (I * a / (2 * b * z)) +
        κm * exp (I * b * z) * f (-(I * a / (2 * b * z))) =
      κp' * exp (-(I * b * z)) * f (I * a / (2 * b * z)) +
        κm' * exp (I * b * z) * f (-(I * a / (2 * b * z)))) : κp = κp' ∧ κm = κm' := by
  have s2 := isSol_opUPlus ha hb hf
  have s3 := isSol_opUMinus ha hb hf
  have h0 := hf.apply_zero_ne_zero ha
  have lin : ∀ z : ℂ, z ≠ 0 →
      (κp - κp') * opUPlus a b f z + (κm - κm') * opUMinus a b f z = 0 := by
    intro z hz
    have e1 : exp (-(I * b * z) - a / (2 * z)) = exp (-(I * b * z)) * exp (-(a / (2 * z))) := by
      rw [sub_eq_add_neg, Complex.exp_add]
    have e2 : exp (I * b * z - a / (2 * z)) = exp (I * b * z) * exp (-(a / (2 * z))) := by
      rw [sub_eq_add_neg, Complex.exp_add]
    simp only [opUPlus, opUMinus, e1, e2]
    linear_combination z⁻¹ * exp (-(a / (2 * z))) * h z hz
  have hm : {(0 : ℂ)}ᶜ ∈ 𝓝 (1 : ℂ) := isOpen_compl_singleton.mem_nhds one_ne_zero
  have u := (s2.1.differentiableAt hm).hasDerivAt
  have v := (s3.1.differentiableAt hm).hasDerivAt
  have lin' : (κp - κp') * deriv (opUPlus a b f) 1 + (κm - κm') * deriv (opUMinus a b f) 1 = 0 := by
    refine ((u.const_mul _).add (v.const_mul _)).unique
      ((hasDerivAt_const (1 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [hm] with w hw
    exact lin w hw
  have hw : wr a (opUPlus a b f) (opUMinus a b f) 1 ≠ 0 := by
    rw [wr_opU ha hb hf one_ne_zero]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero)
      hb) (pow_ne_zero 2 h0))
  have l1 := lin 1 one_ne_zero
  constructor
  · have : (κp - κp') * wr a (opUPlus a b f) (opUMinus a b f) 1 = 0 := by
      unfold wr
      linear_combination (1 ^ 2 * exp (a / 1)) * (opUMinus a b f 1 * lin' -
        deriv (opUMinus a b f) 1 * l1)
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hw)
  · have : (κm - κm') * wr a (opUPlus a b f) (opUMinus a b f) 1 = 0 := by
      unfold wr
      linear_combination (1 ^ 2 * exp (a / 1)) * (deriv (opUPlus a b f) 1 * l1 -
        opUPlus a b f 1 * lin')
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hw)

/-- The determinant `Δ(z) = f(z) F(-z) - f(-z) F(z)`, for `F` with the functional equation of `f`
up to the factor `σ`, satisfies `z² Δ(z) = -σ c Δ(c/z)`, `c = i a / (2b)`. -/
private theorem sq_mul_det_eq {κp κm σ c : ℂ} (hrel : κp ^ 2 - κm ^ 2 = c) {F : ℂ → ℂ}
    (hκ : ∀ z : ℂ, z ≠ 0 → z * exp (a / (2 * z)) * f z =
      κp * exp (-(I * b * z)) * f (c / z) + κm * exp (I * b * z) * f (-(c / z)))
    (h : ∀ z : ℂ, z ≠ 0 → z * exp (a / (2 * z)) * F z =
      σ * (κp * exp (-(I * b * z)) * F (c / z) + κm * exp (I * b * z) * F (-(c / z))))
    {z : ℂ} (hz : z ≠ 0) : z ^ 2 * (f z * F (-z) - f (-z) * F z) =
      -(σ * c) * (f (c / z) * F (-(c / z)) - f (-(c / z)) * F (c / z)) := by
  have A := hκ z hz
  have B := hκ (-z) (neg_ne_zero.2 hz)
  have C := h z hz
  have D := h (-z) (neg_ne_zero.2 hz)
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
      σ * (κp ^ 2 - κm ^ 2) * (X * Y) * (f w * F (-w) - f (-w) * F w) := by
    rw [A, B, C, D]
    ring
  rw [hrel, mul_comm X, eb] at H
  linear_combination -H - z ^ 2 * (f z * F (-z) - f (-z) * F z) * ee

/-- The determinant `Δ(z) = f(z) F(-z) - f(-z) F(z)` vanishes: it tends to `0` at infinity. -/
theorem det_eq_zero {κp κm σ c : ℂ} (hrel : κp ^ 2 - κm ^ 2 = c) (hc0 : c ≠ 0)
    (hf : Differentiable ℂ f) {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hκ : ∀ z : ℂ, z ≠ 0 → z * exp (a / (2 * z)) * f z =
      κp * exp (-(I * b * z)) * f (c / z) + κm * exp (I * b * z) * f (-(c / z)))
    (h : ∀ z : ℂ, z ≠ 0 → z * exp (a / (2 * z)) * F z =
      σ * (κp * exp (-(I * b * z)) * F (c / z) + κm * exp (I * b * z) * F (-(c / z))))
    (z : ℂ) : f z * F (-z) - f (-z) * F z = 0 := by
  have hinv := tendsto_const_div_cocompact c
  set Δ : ℂ → ℂ := fun z ↦ f z * F (-z) - f (-z) * F z with hΔ
  have hΔd : Differentiable ℂ Δ := by fun_prop
  have hΔ0 : Δ 0 = 0 := by simp [hΔ]
  have ht : Tendsto Δ (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ ↦ -(σ * c) * Δ (c / z) * (c / z) ^ 2 / c ^ 2) (cocompact ℂ)
        (𝓝 (-(σ * c) * Δ 0 * 0 ^ 2 / c ^ 2)) :=
      (((((hΔd.continuous.tendsto 0).comp hinv).const_mul _).mul (hinv.pow 2)).div_const _)
    rw [hΔ0, mul_zero, zero_mul, zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ne_zero_cocompact] with z hz
    have h2 : z ^ 2 * Δ z = -(σ * c) * Δ (c / z) := sq_mul_det_eq hrel hκ h hz
    rw [← h2]
    field_simp
  exact hΔd.apply_eq_of_tendsto_cocompact z ht

/-- If `F = G f` has the functional equation of `f` up to the factor `σ` and `G` is even, then
`G(z) = σ G(c/z)`, so `G` is bounded and `G = σ G(0)`. -/
private theorem eq_mul_apply_zero_of_even {κp κm σ c : ℂ}
    (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (heven : ∀ z, G (-z) = G z)
    (hκ : ∀ z : ℂ, z ≠ 0 → z * exp (a / (2 * z)) * f z =
      κp * exp (-(I * b * z)) * f (c / z) + κm * exp (I * b * z) * f (-(c / z)))
    (h : ∀ z : ℂ, z ≠ 0 → z * exp (a / (2 * z)) * (G z * f z) =
      σ * (κp * exp (-(I * b * z)) * (G (c / z) * f (c / z)) +
        κm * exp (I * b * z) * (G (-(c / z)) * f (-(c / z))))) (z : ℂ) : G z = σ * G 0 := by
  have key : ∀ z : ℂ, z ≠ 0 → f z ≠ 0 → G z = σ * G (c / z) := by
    intro z hz hfz
    have A := hκ z hz
    have B := h z hz
    rw [heven] at B
    have h1 : z * exp (a / (2 * z)) * f z * (G z - σ * G (c / z)) = 0 := by
      linear_combination B - σ * G (c / z) * A
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left
      (mul_ne_zero (mul_ne_zero hz (exp_ne_zero _)) hfz))
  have hGa : AnalyticOnNhd ℂ G univ := fun z _ ↦ hG.analyticAt z
  have heq : ∀ z : ℂ, z ≠ 0 → G z = σ * G (c / z) := by
    intro z hz
    have hd : DifferentiableOn ℂ (fun z ↦ σ * G (c / z)) {0}ᶜ := fun w hw ↦
      ((hG _).comp w (hasDerivAt_const_div c hw).differentiableAt
        |>.const_mul σ).differentiableWithinAt
    obtain ⟨w, hw, hfw⟩ := exists_ne_zero_apply_ne_zero hf.continuous h0
    refine (hGa.mono (subset_univ _)).eqOn_of_preconnected_of_eventuallyEq
      (hd.analyticOnNhd isOpen_compl_singleton) isPreconnected_compl_zero (z₀ := w) hw ?_ hz
    filter_upwards [isOpen_compl_singleton.mem_nhds hw, (hf w).continuousAt.eventually_ne hfw]
      with u hu hfu
    exact key u hu hfu
  have ht : Tendsto G (cocompact ℂ) (𝓝 (σ * G 0)) := by
    refine (((hG.continuous.tendsto 0).comp (tendsto_const_div_cocompact c)).const_mul σ).congr' ?_
    filter_upwards [eventually_ne_zero_cocompact] with z hz
    exact (heq z hz).symm
  exact hG.apply_eq_of_tendsto_cocompact z ht

/-- **The functional equation determines the eigenfunction**, up to a factor. The entire solutions
of the equation with the constants `κ₊`, `κ₋` of `f` are the multiples of `f`, and the only entire
solution with the constants `σκ₊`, `σκ₋`, `σ ≠ 1`, is zero. -/
theorem IsEigenfunction.eq_mul_of_functionalEq (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : IsEigenfunction a b ev f) {κp κm σ : ℂ}
    (hκ : ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * f z = κp * exp (-(I * b * z)) * f (I * a / (2 * b * z)) +
        κm * exp (I * b * z) * f (-(I * a / (2 * b * z))))
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h : ∀ z : ℂ, z ≠ 0 →
      z * exp (a / (2 * z)) * F z = σ * (κp * exp (-(I * b * z)) * F (I * a / (2 * b * z)) +
        κm * exp (I * b * z) * F (-(I * a / (2 * b * z))))) :
    (∃ k : ℂ, ∀ z, F z = k * f z) ∧ (σ ≠ 1 → ∀ z, F z = 0) := by
  have h0 := hf.apply_zero_ne_zero ha
  have hrel := kappa_sq_sub_sq ha hb hf hκ
  set c := I * a / (2 * b) with hc
  have hc0 : c ≠ 0 := div_ne_zero (mul_ne_zero I_ne_zero ha) (mul_ne_zero two_ne_zero hb)
  have ea : ∀ w : ℂ, I * a / (2 * b * w) = c / w := fun w ↦ by rw [hc, div_div]
  simp only [ea] at hκ h
  have hΔz := det_eq_zero hrel hc0 hf.1 hF hκ h
  have hzero : ∀ ζ, f ζ = 0 → F ζ = 0 ∧ deriv f ζ ≠ 0 := by
    intro ζ hζ
    have q := hf.quadratic ζ
    rw [hζ] at q
    have hq : ζ ^ 2 * (deriv f ζ * f (-ζ)) ≠ 0 := by
      have : ζ ^ 2 * (deriv f ζ * f (-ζ)) = -(a * f 0 ^ 2) := by linear_combination q
      rw [this]
      exact neg_ne_zero.2 (mul_ne_zero ha (pow_ne_zero 2 h0))
    have h1 := right_ne_zero_of_mul hq
    refine ⟨?_, left_ne_zero_of_mul h1⟩
    have h2 := hΔz ζ
    simp only [hζ, zero_mul, zero_sub, neg_eq_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (right_ne_zero_of_mul h1)
  obtain ⟨G, hGd, hFG'⟩ := exists_entire_eq_mul hF hf.1 (fun ζ hζ ↦ (hzero ζ hζ).2)
    fun ζ hζ ↦ (hzero ζ hζ).1
  have hFG : ∀ z, F z = G z * f z := fun z ↦ (hFG' z).trans (mul_comm _ _)
  have heven : ∀ z, G (-z) = G z := by
    have hGa : AnalyticOnNhd ℂ G univ := fun z _ ↦ hGd.analyticAt z
    have hGn : AnalyticOnNhd ℂ (fun z ↦ G (-z)) univ := fun z _ ↦
      (hGd.comp differentiable_neg).analyticAt z
    refine fun z ↦ congrFun (hGn.eq_of_eventuallyEq hGa (z₀ := 0) ?_) z
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), f z ≠ 0 := (hf.1 0).continuousAt.eventually_ne h0
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), f (-z) ≠ 0 :=
      (hf.1.comp differentiable_neg 0).continuousAt.eventually_ne (by simpa using h0)
    filter_upwards [h1, h2] with z hz1 hz2
    have h3 := hΔz z
    rw [hFG, hFG z] at h3
    have h4 : f z * f (-z) * (G (-z) - G z) = 0 := by linear_combination h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (mul_ne_zero hz1 hz2))
  have hconst : ∀ z, G z = σ * G 0 :=
    eq_mul_apply_zero_of_even hf.1 h0 hGd heven hκ fun z hz ↦ by
      simpa only [hFG] using h z hz
  refine ⟨⟨G 0, fun z ↦ ?_⟩, fun hs z ↦ ?_⟩
  · rw [hFG, hconst z, ← hconst 0]
  · have h1 := hconst 0
    have h2 : G 0 = 0 := (mul_eq_zero.1 (by linear_combination h1 :
      (1 - σ) * G 0 = 0)).resolve_left (sub_ne_zero.2 hs.symm)
    rw [hFG, hconst z, h2, mul_zero, zero_mul]

/-- The third order differential equation of `f(z) f(-z)`, for an eigenfunction `f`. -/
theorem IsEigenfunction.thirdOrder (hf : IsEigenfunction a b ev f) {z : ℂ} (hz : z ≠ 0) :
    iteratedDeriv 3 (fun w ↦ f w * f (-w)) z +
      6 / z * iteratedDeriv 2 (fun w ↦ f w * f (-w)) z +
      (4 * b ^ 2 + (6 - 4 * ev) / z ^ 2 - a ^ 2 / z ^ 4) * deriv (fun w ↦ f w * f (-w)) z +
      (8 * b ^ 2 / z - 4 * ev / z ^ 3) * (f z * f (-z)) = 0 := by
  have d1 : ∀ w, HasDerivAt f (deriv f w) w := fun w ↦ (hf.1 w).hasDerivAt
  have d2 : ∀ w, HasDerivAt (deriv f) (deriv (deriv f) w) w := fun w ↦
    (hf.1.deriv w).hasDerivAt
  have d3 : ∀ w, HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) w) w := fun w ↦
    (hf.1.deriv.deriv w).hasDerivAt
  have n0 : ∀ {g g' : ℂ → ℂ}, (∀ w, HasDerivAt g (g' w) w) → ∀ w,
      HasDerivAt (fun w ↦ g (-w)) (-g' (-w)) w := by
    intro g g' h w
    exact ((h (-w)).comp w (hasDerivAt_neg w)).congr_deriv (by ring)
  have m1 := n0 d1
  have m2 := n0 d2
  have m3 := n0 d3
  set h : ℂ → ℂ := fun w ↦ f w * f (-w) with hh
  have D1 : deriv h = fun w ↦ deriv f w * f (-w) - f w * deriv f (-w) := by
    funext w
    refine (((d1 w).mul (m1 w)).congr_deriv ?_).deriv
    ring
  have D2 : deriv (deriv h) = fun w ↦ deriv (deriv f) w * f (-w) -
      2 * (deriv f w * deriv f (-w)) + f w * deriv (deriv f) (-w) := by
    rw [D1]
    funext w
    refine ((((d2 w).mul (m1 w)).sub ((d1 w).mul (m2 w))).congr_deriv ?_).deriv
    ring
  have D3 : deriv (deriv (deriv h)) z = deriv (deriv (deriv f)) z * f (-z) -
      3 * (deriv (deriv f) z * deriv f (-z)) + 3 * (deriv f z * deriv (deriv f) (-z)) -
      f z * deriv (deriv (deriv f)) (-z) := by
    rw [D2]
    refine (((((d3 z).mul (m1 z)).sub (((d2 z).mul (m2 z)).const_mul 2)).add
      ((d1 z).mul (m3 z))).congr_deriv ?_).deriv
    ring
  have E : ∀ w, w ^ 2 * deriv (deriv f) w + (2 * w - a) * deriv f w +
      (b ^ 2 * w ^ 2 - ev) * f w = 0 := by
    intro w
    have h1 := hf.2.2 w
    unfold diffOp at h1
    linear_combination h1
  have E' : ∀ w, w ^ 2 * deriv (deriv (deriv f)) w + (4 * w - a) * deriv (deriv f) w +
      (2 + b ^ 2 * w ^ 2 - ev) * deriv f w + 2 * b ^ 2 * w * f w = 0 := by
    intro w
    have h1 := (((hasDerivAt_pow 2 w).mul (d3 w)).add
      ((((hasDerivAt_id w).const_mul 2).sub_const a).mul (d2 w))).add
      ((((hasDerivAt_pow 2 w).const_mul (b ^ 2)).sub_const ev).mul (d1 w))
    have h2 := h1.unique ((hasDerivAt_const w (0 : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall E))
    simp only [id_eq] at h2
    push_cast at h2
    linear_combination h2
  have i3 : iteratedDeriv 3 h z = deriv (deriv (deriv h)) z := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have i2 : iteratedDeriv 2 h z = deriv (deriv h) z := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have hv : f z * f (-z) = h z := rfl
  rw [hv, i3, i2, D3, D2, D1]
  simp only [hh]
  field_simp
  linear_combination (z ^ 2 * f (-z)) * E' z - (z ^ 2 * f z) * E' (-z) +
    (-3 * z ^ 2 * deriv f (-z) + (2 * z + a) * f (-z)) * E z +
    (3 * z ^ 2 * deriv f z + (2 * z - a) * f z) * E (-z)

/-- The operator `𝓛_{a,b}` is conjugate to `𝓛_{a/k,kb}`, `k ≠ 0`. -/
theorem IsEigenfunction.comp_mul {k : ℂ} (hk : k ≠ 0) (hf : IsEigenfunction a b ev f) :
    IsEigenfunction (a / k) (b * k) ev (fun z ↦ f (k * z)) := by
  have d1 : deriv (fun z ↦ f (k * z)) = fun z ↦ k * deriv f (k * z) := by
    funext z
    rw [deriv_comp_mul_left, smul_eq_mul]
  have d2 : ∀ z, deriv (deriv (fun z ↦ f (k * z))) z = k * (k * deriv (deriv f) (k * z)) := by
    intro z
    rw [d1, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  refine ⟨?_, fun h ↦ hf.2.1 (funext fun z ↦ ?_), fun z ↦ ?_⟩
  · have := hf.1
    fun_prop
  · have h1 := congrFun h (z / k)
    simpa [mul_div_cancel₀ z hk] using h1
  · have h1 := hf.2.2 (k * z)
    unfold diffOp at h1 ⊢
    rw [d2, d1]
    have e : a / k * k = a := div_mul_cancel₀ a hk
    linear_combination h1 - deriv f (k * z) * e

/-- `𝓛_{a,b}` and `𝓛_{ab,1}` have the same eigenvalues. -/
theorem spectrumOp_eq (hb : b ≠ 0) : spectrumOp a b = spectrumOp (a * b) 1 := by
  ext ev
  constructor
  · rintro ⟨f, hf⟩
    have h := hf.comp_mul (inv_ne_zero hb)
    rw [div_inv_eq_mul, mul_inv_cancel₀ hb] at h
    exact ⟨_, h⟩
  · rintro ⟨f, hf⟩
    have h := hf.comp_mul hb
    rw [mul_div_cancel_right₀ a hb, one_mul] at h
    exact ⟨_, h⟩

end HBFunction
