/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Quotients of entire functions

If the zeros of an entire function `g` are simple and the entire function `f` vanishes at them, then
`f = g M` with `M` entire. This is used for the differential equation of `Φ`, for the uniqueness in
the functional equation, and for the condition on the constants `κ_±`. The quotient is defined as
`f' / g'` at the zeros of `g`; near a zero it is the quotient of the two difference quotients.
-/

@[expose] public section

open Complex Filter Set Topology

namespace HBFunction

/-- Removable singularities: if the zeros of `g` are simple and `f` vanishes at them, then
`f = g M` with `M` entire. -/
theorem exists_entire_eq_mul {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hs : ∀ z, g z = 0 → deriv g z ≠ 0) (h0 : ∀ z, g z = 0 → f z = 0) :
    ∃ M : ℂ → ℂ, Differentiable ℂ M ∧ ∀ z, f z = g z * M z := by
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

end HBFunction
