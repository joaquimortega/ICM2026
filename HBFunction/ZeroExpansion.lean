/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.ZeroExpansion.Curve

/-!
# The power series of the zeros of `φ₁`

The inverse of the phase function `H` has a Herglotz representation
`E(s) = s - (1/π) ∫_{-1/2}^{1/2} m(x)/(s - x) dx` with `m > 0`, and `τ_n = E(n + 1/2)`. The
coefficients of `ρ` are the moments of `m`.

## Implementation notes

The Poisson integral `P` of `m` is written as `(1/π) ∫ m(Re s + t Im s)/(1 + t²) dt`, which is
defined and continuous in the whole plane and equals `m` on the real line. So the boundary values
of `E`, and the uniform continuity used at `0` and at infinity, need no separate extension.
The facts about the curve are in `HBFunction.ZeroExpansion.Curve`.
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

/-- `m` is a *boundary density*: continuous, even, positive on `(-1/2, 1/2)` and zero outside. -/
structure IsBoundaryDensity (m : ℝ → ℝ) : Prop where
  continuous : Continuous m
  even : ∀ x, m (-x) = m x
  pos : ∀ x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), 0 < m x
  eq_zero : ∀ x, 1 / 2 ≤ |x| → m x = 0

/-- The function `E(s) = s - (1/π) ∫ m(x)/(s - x) dx`. -/
noncomputable def herglotz (m : ℝ → ℝ) (s : ℂ) : ℂ :=
  s - 1 / Real.pi * ∫ x in (-(1 / 2) : ℝ)..(1 / 2), (m x : ℂ) / (s - x)

/-- A maximum principle: if `q` is holomorphic on the open set `Ω` and `Im q` tends to `0` at each
point of the boundary and at infinity, then `Im q = 0`. -/
theorem im_eq_zero_of_tendsto_frontier {Ω : Set ℂ} (hΩ : IsOpen Ω) {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q Ω)
    (hb : ∀ w ∈ frontier Ω, Tendsto (fun z ↦ (q z).im) (𝓝[Ω] w) (𝓝 0))
    (hi : Tendsto (fun z ↦ (q z).im) (Bornology.cobounded ℂ ⊓ 𝓟 Ω) (𝓝 0)) {z : ℂ} (hz : z ∈ Ω) :
    (q z).im = 0 := by
  -- it is enough to show `Im q ≤ 0` for all such `q`
  have key : ∀ p : ℂ → ℂ, DifferentiableOn ℂ p Ω →
      (∀ w ∈ frontier Ω, Tendsto (fun z ↦ (p z).im) (𝓝[Ω] w) (𝓝 0)) →
      Tendsto (fun z ↦ (p z).im) (Bornology.cobounded ℂ ⊓ 𝓟 Ω) (𝓝 0) → (p z).im ≤ 0 := by
    intro p hp hpb hpi
    by_contra hpos
    rw [not_le] at hpos
    set ε := (p z).im / 2 with hε
    have hε0 : 0 < ε := by positivity
    set S := {w | w ∈ Ω ∧ ε ≤ (p w).im}
    have hpc : ∀ w ∈ Ω, ContinuousAt (fun z ↦ (p z).im) w := fun w hw ↦
      Complex.continuous_im.continuousAt.comp
        (hp.differentiableAt (hΩ.mem_nhds hw)).continuousAt
    have hSclosed : IsClosed S := by
      refine isClosed_of_closure_subset fun w hw ↦ ?_
      have hne : (𝓝[S] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hw
      have hle : 𝓝[S] w ≤ 𝓝[Ω] w := nhdsWithin_mono _ fun x hx ↦ hx.1
      have hev : ∀ᶠ x in 𝓝[S] w, ε ≤ (p x).im :=
        eventually_nhdsWithin_of_forall fun x hx ↦ hx.2
      have hwΩ : w ∈ Ω := by
        by_contra hwΩ
        have hfr : w ∈ frontier Ω := by
          rw [hΩ.frontier_eq]
          exact ⟨closure_mono (show S ⊆ Ω from fun _ h ↦ h.1) hw, hwΩ⟩
        have := ge_of_tendsto ((hpb w hfr).mono_left hle) hev
        linarith
      exact ⟨hwΩ, ge_of_tendsto ((hpc w hwΩ).tendsto.mono_left nhdsWithin_le_nhds) hev⟩
    have hSbdd : Bornology.IsBounded S := by
      have h1 : ∀ᶠ w in Bornology.cobounded ℂ ⊓ 𝓟 Ω, (p w).im < ε := hpi.eventually_lt_const hε0
      rw [eventually_inf_principal] at h1
      rw [Bornology.isBounded_def]
      filter_upwards [h1] with w hw hwS
      exact absurd (hw hwS.1) (not_lt.2 hwS.2)
    have hScompact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hSclosed hSbdd
    have hzS : z ∈ S := ⟨hz, by linarith⟩
    obtain ⟨w₀, hw₀, hmax⟩ := hScompact.exists_isMaxOn ⟨z, hzS⟩
      (fun w hw ↦ (hpc w hw.1).continuousWithinAt)
    set M := (p w₀).im
    have hMε : ε ≤ M := hw₀.2
    have hle : ∀ w ∈ Ω, (p w).im ≤ M := by
      intro w hw
      by_cases h : ε ≤ (p w).im
      · exact hmax ⟨hw, h⟩
      · linarith
    set T := {w | w ∈ Ω ∧ (p w).im = M}
    have hTS : T = S ∩ (fun w ↦ (p w).im) ⁻¹' Ici M := by
      ext w
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2 ▸ hMε⟩, h2.ge⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1.1, le_antisymm (hle w h1.1) h2⟩
    have hTclosed : IsClosed T := by
      rw [hTS]
      exact ContinuousOn.preimage_isClosed_of_isClosed
        (fun w hw ↦ (hpc w hw.1).continuousWithinAt) hSclosed isClosed_Ici
    have hTopen : IsOpen T := by
      rw [isOpen_iff_mem_nhds]
      intro w hw
      set f : ℂ → ℂ := fun x ↦ exp (-I * p x) with hf
      have hnf : ∀ x, ‖f x‖ = Real.exp (p x).im := fun x ↦ by
        simp [hf, Complex.norm_exp]
      have hd : ∀ᶠ x in 𝓝 w, DifferentiableAt ℂ f x := by
        filter_upwards [hΩ.mem_nhds hw.1] with x hx
        exact ((hp.differentiableAt (hΩ.mem_nhds hx)).const_mul (-I)).cexp
      have hlm : IsLocalMax (norm ∘ f) w := by
        filter_upwards [hΩ.mem_nhds hw.1] with x hx
        simp only [Function.comp_apply, hnf, hw.2]
        exact Real.exp_le_exp.2 (hle x hx)
      filter_upwards [Complex.eventually_eq_of_isLocalMax_norm hd hlm, hΩ.mem_nhds hw.1]
        with x hx hxΩ
      refine ⟨hxΩ, ?_⟩
      have := congrArg norm hx
      rw [hnf, hnf, Real.exp_eq_exp] at this
      rw [this, hw.2]
    have huniv : T = univ := IsClopen.eq_univ ⟨hTclosed, hTopen⟩ ⟨w₀, hw₀.1, rfl⟩
    have hcu : IsCompact (univ : Set ℂ) :=
      huniv ▸ hScompact.of_isClosed_subset hTclosed (hTS ▸ inter_subset_left)
    exact NormedSpace.unbounded_univ ℝ ℂ hcu.isBounded
  have h1 := key q hq hb hi
  have h2 := key (fun w ↦ -q w) hq.neg (fun w hw ↦ by simpa using (hb w hw).neg)
    (by simpa using hi.neg)
  simp only [neg_im] at h2
  linarith

private theorem IsBoundaryDensity.isDensity {m : ℝ → ℝ} (hm : IsBoundaryDensity m) :
    IsDensity m := by
  refine ⟨hm.continuous, fun x ↦ ?_, hm.eq_zero⟩
  by_cases h : |x| < 1 / 2
  · exact (hm.pos x (abs_lt.1 h)).le
  · exact (hm.eq_zero x (not_lt.1 h)).ge

/-- The boundary values of the Poisson integral of a boundary density. -/
theorem IsBoundaryDensity.tendsto_im {m : ℝ → ℝ} (hm : IsBoundaryDensity m) (x : ℝ) :
    Tendsto (fun s : ℂ ↦ (1 / Real.pi * ∫ y in (-(1 / 2) : ℝ)..(1 / 2), (m y : ℂ) / (s - y)).im)
      (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (-m x)) := by
  have h : Tendsto (fun s ↦ -poisson m s) (𝓝[{s : ℂ | 0 < s.im}] (x : ℂ)) (𝓝 (-m x)) := by
    rw [← IsDensity.poisson_ofReal (m := m) x]
    exact (hm.isDensity.continuous_poisson.neg.tendsto _).mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  exact eventually_nhdsWithin_of_forall fun s hs ↦ (hm.isDensity.im_eq_neg_poisson hs).symm

private theorem IsBoundaryDensity.tendsto_herglotz_sub {m : ℝ → ℝ} (hm : IsBoundaryDensity m) :
    Tendsto (fun s ↦ herglotz m s - s) (Bornology.cobounded ℂ) (𝓝 0) := by
  obtain ⟨B, hB⟩ := hm.isDensity.norm_integral_le
  refine squeeze_zero_norm' ?_ (IsDensity.tendsto_div_norm_sub B)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with s hs
  rw [herglotz, sub_sub_cancel_left, norm_neg]
  exact hB s hs

private theorem IsBoundaryDensity.differentiableAt_herglotz {m : ℝ → ℝ}
    (hm : IsBoundaryDensity m) {s : ℂ}
    (hs : ∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), s ≠ x) : DifferentiableAt ℂ (herglotz m) s :=
  differentiableAt_id.sub ((hm.isDensity.differentiableAt_integral hs).const_mul _)

section

variable {φ : ℂ → ℂ} {τ : ℕ → ℝ}

private theorem herglotz_im {m : ℝ → ℝ} (hm : IsBoundaryDensity m) {s : ℂ} (hs : 0 < s.im) :
    (herglotz m s).im = s.im + poisson m s := by
  rw [herglotz, sub_im, hm.isDensity.im_eq_neg_poisson hs, sub_neg_eq_add]

/-- `Im (E(H(w)) - w) → 0` at infinity in the upper domain. -/
private theorem tendsto_im_at_infty (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {m : ℝ → ℝ}
    (hm : IsBoundaryDensity m) :
    Tendsto (fun w ↦ (herglotz m (phase τ w) - w).im)
      (Bornology.cobounded ℂ ⊓ 𝓟 (upperDomain τ)) (𝓝 0) := by
  set F := Bornology.cobounded ℂ ⊓ 𝓟 (upperDomain τ)
  have hmem : ∀ᶠ w in F, w ∈ upperDomain τ :=
    mem_inf_of_right (mem_principal_self _)
  have hsub : Tendsto (fun w ↦ phase τ w - w) F (𝓝 0) :=
    (tendsto_phase_sub hτ).mono_left inf_le_left
  have hH : Tendsto (fun w ↦ ‖phase τ w‖) F atTop := by
    have h2 : Tendsto (fun w : ℂ ↦ ‖w‖) F atTop :=
      tendsto_norm_cobounded_atTop.mono_left inf_le_left
    refine tendsto_atTop_mono' F ?_ (tendsto_atTop_add_const_right F (-1) h2)
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 hsub).eventually_le_const
      one_pos] with w hw
    have := norm_sub_norm_le w (phase τ w)
    rw [norm_sub_rev] at this
    linarith
  obtain ⟨B, hB⟩ := hm.isDensity.norm_integral_le
  have hP : Tendsto (fun w ↦ poisson m (phase τ w)) F (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun w ↦ hm.isDensity.poisson_nonneg _)
      (g := fun w ↦ B / (‖phase τ w‖ - 1 / 2)) ?_
      ((tendsto_atTop_add_const_right F _ hH).const_div_atTop B)
    filter_upwards [hmem, hH.eventually_ge_atTop 1] with w hw h1
    have h2 := (Complex.abs_im_le_norm _).trans (hB _ h1)
    rw [hm.isDensity.im_eq_neg_poisson (phase_im_pos hφ hτ hw), abs_neg] at h2
    exact (le_abs_self _).trans h2
  have h3 := ((Complex.continuous_im.tendsto' 0 0 zero_im).comp hsub).add hP
  rw [add_zero] at h3
  refine h3.congr' (hmem.mono fun w hw ↦ ?_)
  beta_reduce
  rw [Function.comp_apply, sub_im, sub_im, herglotz_im hm (phase_im_pos hφ hτ hw)]
  ring

/-- The density given by the curve `Re H = 1`, and the inversion formula on the positive half
line. -/
theorem exists_boundaryDensity (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    ∃ m : ℝ → ℝ, IsBoundaryDensity m ∧ ∀ w : ℝ, 0 < w → herglotz m (phase τ w) = w := by
  obtain ⟨ν, hνc, h1, h2, h3⟩ := exists_curve hφ hτ
  have hν : IsCurve τ ν := ⟨hνc, h1, h2, h3⟩
  have hm : IsBoundaryDensity (density ν) := ⟨hν.continuous_density hφ hτ, hν.density_neg,
    fun x hx ↦ hν.density_pos hx, fun x hx ↦ density_eq_zero ν hx⟩
  set m := density ν with hmd
  refine ⟨m, hm, fun w₀ hw₀ ↦ ?_⟩
  have hk := invConst_pos
  have hΩ := isOpen_upperDomain hτ
  set q : ℂ → ℂ := fun w ↦ herglotz m (phase τ w) - w with hq
  have hHd : ∀ w ∈ phaseDomain τ, DifferentiableAt ℂ (phase τ) w := fun w hw ↦
    (differentiableOn_phase hτ).differentiableAt ((isOpen_phaseDomain τ).mem_nhds hw)
  have hE : ∀ s : ℂ, (∀ x ∈ Icc (-(1 / 2) : ℝ) (1 / 2), s ≠ x) →
      DifferentiableAt ℂ (herglotz m) s := fun s hs ↦ hm.differentiableAt_herglotz hs
  have hqd : DifferentiableOn ℂ q (upperDomain τ) := by
    intro w hw
    have h4 := phase_im_pos hφ hτ hw
    have h5 : DifferentiableAt ℂ (herglotz m) (phase τ w) :=
      hE _ fun x _ h ↦ by simp [h] at h4
    exact ((h5.comp w (hHd w (upperDomain_subset hφ hτ hw))).sub
      differentiableAt_id).differentiableWithinAt
  have hqim : ∀ w ∈ upperDomain τ,
      (q w).im = (phase τ w).im + poisson m (phase τ w) - w.im := fun w hw ↦ by
    simp only [hq, sub_im, herglotz_im hm (phase_im_pos hφ hτ hw)]
  -- the limit of `Im q` at a boundary point where `H` is continuous and real
  have hlim : ∀ w₁ ∈ phaseDomain τ, ∀ s : ℝ, phase τ w₁ = s → m s = w₁.im →
      Tendsto (fun w ↦ (q w).im) (𝓝[upperDomain τ] w₁) (𝓝 0) := by
    intro w₁ hw₁ s hs hms
    have h4 : ContinuousAt (fun w ↦ (phase τ w).im + poisson m (phase τ w) - w.im) w₁ := by
      have h5 := (hHd w₁ hw₁).continuousAt
      exact ((Complex.continuous_im.continuousAt.comp h5).add
        (hm.isDensity.continuous_poisson.continuousAt.comp h5)).sub
          Complex.continuous_im.continuousAt
    have h6 : (phase τ w₁).im + poisson m (phase τ w₁) - w₁.im = 0 := by
      rw [hs, IsDensity.poisson_ofReal (m := m), hms, ofReal_im]
      ring
    have h7 := h4.tendsto.mono_left (nhdsWithin_le_nhds (s := upperDomain τ))
    rw [h6] at h7
    exact h7.congr' (eventually_nhdsWithin_of_forall fun w hw ↦ (hqim w hw).symm)
  have hbd : ∀ w₁ ∈ frontier (upperDomain τ),
      Tendsto (fun w ↦ (q w).im) (𝓝[upperDomain τ] w₁) (𝓝 0) := by
    intro w₁ hw₁
    rw [hΩ.frontier_eq] at hw₁
    obtain ⟨hcl, hnot⟩ := hw₁
    have hge : 0 ≤ w₁.im :=
      closure_minimal (s := upperDomain τ) (fun w hw ↦ hw.1.le)
        (isClosed_le continuous_const Complex.continuous_im) hcl
    rcases hge.lt_or_eq with him | him
    · set z := I / (invConst * w₁) with hz
      have hz0 : 0 < z.re := re_I_div_pos him
      have h4 : (phase τ z).re = 1 := by
        refine le_antisymm ?_ (not_lt.1 fun h ↦ hnot ⟨him, h⟩)
        have : (𝓝[upperDomain τ] w₁).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
        exact le_of_tendsto ((Complex.continuous_re.continuousAt.comp
            (continuousAt_phase_I_div hτ him)).tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall (s := upperDomain τ) (a := w₁) fun w hw ↦ hw.2.le)
      have h5 : z = ν (phase τ z).im := hν.unique z hz0 _ (Complex.ext (by simp [h4]) (by simp))
      set y := (phase τ z).im
      have h6 : w₁ = I / (invConst * ν y) := by rw [← h5, hz, I_div_I_div]
      have h7 : w₁ ∈ phaseDomain τ := h6 ▸ I_div_mem_phaseDomain hφ hτ
        (one_half_pos.trans (hν.mem y).1) (hν.mem y).2.1
      refine hlim w₁ h7 (xcurve y) (h6 ▸ hν.phase_eq hφ hτ y) ?_
      rw [h6, hmd, IsCurve.density_xcurve]
    · have h4 : (w₁.re : ℂ) = w₁ := Complex.ext (by simp) (by simpa using him)
      rcases eq_or_ne w₁.re 0 with h | h
      · have h5 : w₁ = 0 := by rw [← h4, h, ofReal_zero]
        subst h5
        obtain ⟨t1, t2⟩ := tendsto_at_zero hφ hτ hm.isDensity
        have t3 : Tendsto (fun w : ℂ ↦ w.im) (𝓝[upperDomain τ] 0) (𝓝 0) :=
          (Complex.continuous_im.tendsto' 0 0 zero_im).mono_left nhdsWithin_le_nhds
        have t4 := (t1.add t2).sub t3
        rw [add_zero, sub_zero] at t4
        exact t4.congr' (eventually_nhdsWithin_of_forall fun w hw ↦ (hqim w hw).symm)
      · have h5 : w₁ ∈ phaseDomain τ := mem_phaseDomain_of_re_ne h
        obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, phase τ w₁ = s ∧ 1 / 2 < |s| := by
          rcases h.lt_or_gt with h | h
          · obtain ⟨s, hs, hs2⟩ := phase_ofReal hφ hτ (neg_pos.2 h)
            refine ⟨-s, ?_, by rw [abs_neg]; exact hs2.trans_le (le_abs_self s)⟩
            have h6 : ((-w₁.re : ℝ) : ℂ) = -w₁ := by rw [ofReal_neg, h4]
            rw [h6, phase_neg hτ h5, neg_eq_iff_eq_neg] at hs
            rw [hs, ofReal_neg]
          · obtain ⟨s, hs, hs2⟩ := phase_ofReal hφ hτ h
            rw [h4] at hs
            exact ⟨s, hs, hs2.trans_le (le_abs_self s)⟩
        exact hlim w₁ h5 s hs (by rw [← him, hm.eq_zero s hs2.le])
  have hzero : ∀ w ∈ upperDomain τ, (q w).im = 0 := fun w hw ↦
    im_eq_zero_of_tendsto_frontier hΩ hqd hbd (tendsto_im_at_infty hφ hτ hm) hw
  have hder : ∀ w ∈ upperDomain τ, HasDerivAt q 0 w := by
    intro w hw
    have h4 : AnalyticAt ℂ q w := hqd.analyticAt (hΩ.mem_nhds hw)
    rcases h4.eventually_constant_or_nhds_le_map_nhds with h | h
    · exact (hasDerivAt_const w (q w)).congr_of_eventuallyEq h
    · exfalso
      have h5 : q '' upperDomain τ ∈ 𝓝 (q w) := h (image_mem_map (hΩ.mem_nhds hw))
      have h6 : Tendsto (fun t : ℝ ↦ q w + t * I) (𝓝[>] 0) (𝓝 (q w)) := by
        refine (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
      obtain ⟨t, ⟨v, hv, hvt⟩, ht⟩ := ((h6.eventually_mem h5).and self_mem_nhdsWithin).exists
      have h7 := congrArg im hvt
      rw [hzero v hv, add_im, hzero w hw, zero_add] at h7
      rw [mul_I_im, ofReal_re] at h7
      exact (mem_Ioi.1 ht).ne h7
  have hray : ∀ ε : ℝ, 0 < ε → ε ≤ invConst * w₀ ^ 2 / 2 → q (w₀ + ε * I) = 0 := by
    intro ε hε hε2
    set γ : ℝ → ℂ := fun t ↦ w₀ + ε * I + t with hγ
    have hγim : ∀ t, (γ t).im = ε := fun t ↦ by simp [hγ]
    have hγre : ∀ t, (γ t).re = w₀ + t := fun t ↦ by simp [hγ]
    have hγmem : ∀ t : ℝ, 0 ≤ t → γ t ∈ upperDomain τ := by
      intro t ht
      have h4 : 0 < (γ t).im := hγim t ▸ hε
      refine ⟨h4, phase_re_lt_one hφ hτ (re_I_div_pos h4) ?_⟩
      have h5 : w₀ ^ 2 ≤ normSq (γ t) := by
        rw [normSq_apply, hγre, hγim]
        nlinarith
      have h6 : 0 < invConst * normSq (γ t) := mul_pos hk ((pow_pos hw₀ 2).trans_le h5)
      rw [re_I_div, hγim, div_le_iff₀ h6]
      have := mul_le_mul_of_nonneg_left h5 hk.le
      linarith
    have hgd : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t ↦ q (γ t)) 0 t := by
      intro t ht
      have h4 : HasDerivAt γ 1 t := by
        simpa [hγ] using ((hasDerivAt_id t).ofReal_comp.const_add (w₀ + ε * I : ℂ))
      have := (hder _ (hγmem t ht)).comp t h4
      simpa [Function.comp_def] using this
    have hconst : ∀ T : ℝ, 0 ≤ T → q (γ T) = q (γ 0) := by
      intro T hT
      refine constant_of_has_deriv_right_zero (a := 0) (b := T)
        (fun t ht ↦ (hgd t ht.1).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hgd t ht.1).hasDerivWithinAt) T ⟨hT, le_rfl⟩
    have hγc : Tendsto γ atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun t ↦ ?_) (tendsto_atTop_add_const_left atTop w₀ tendsto_id)
      exact (hγre t).symm.le.trans (re_le_norm _)
    have hsub := (tendsto_phase_sub hτ).comp hγc
    have hHc : Tendsto (fun t ↦ phase τ (γ t)) atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      have h2 := tendsto_norm_atTop_iff_cobounded.2 hγc
      refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1) h2)
      filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 hsub).eventually_le_const
        one_pos] with t ht
      have := norm_sub_norm_le (γ t) (phase τ (γ t))
      rw [norm_sub_rev] at this
      simp only [Function.comp_apply] at ht
      linarith
    have hq0 : Tendsto (fun t ↦ q (γ t)) atTop (𝓝 0) := by
      have := (hm.tendsto_herglotz_sub.comp hHc).add hsub
      rw [add_zero] at this
      refine this.congr fun t ↦ ?_
      simp only [Function.comp_apply, hq]
      ring
    have h4 : Tendsto (fun t ↦ q (γ t)) atTop (𝓝 (q (γ 0))) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht ↦ (hconst t ht).symm)
    have h5 := tendsto_nhds_unique h4 hq0
    simpa [hγ] using h5
  obtain ⟨s, hs, hs2⟩ := phase_ofReal hφ hτ hw₀
  have hcont : ContinuousAt q w₀ := by
    have h4 : DifferentiableAt ℂ (herglotz m) (phase τ w₀) := by
      refine hE _ fun x hx h ↦ ?_
      rw [hs, ofReal_inj] at h
      linarith [hx.2]
    exact ((h4.comp (w₀ : ℂ) (hHd _ (mem_phaseDomain_of_re_ne (by simpa using hw₀.ne')))).sub
      differentiableAt_id).continuousAt
  have h4 : Tendsto (fun ε : ℝ ↦ q (w₀ + ε * I)) (𝓝[>] 0) (𝓝 (q w₀)) := by
    have h5 : Tendsto (fun ε : ℝ ↦ (w₀ : ℂ) + ε * I) (𝓝[>] 0) (𝓝 w₀) :=
      (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    exact hcont.tendsto.comp h5
  have h5 : Tendsto (fun ε : ℝ ↦ q (w₀ + ε * I)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    have h6 : (0 : ℝ) < invConst * w₀ ^ 2 / 2 := by positivity
    filter_upwards [Ioc_mem_nhdsGT h6] with ε hε
    exact (hray ε hε.1 hε.2).symm
  exact sub_eq_zero.1 (tendsto_nhds_unique h4 h5)

/-- The moments of the density: the coefficients of `ρ`. -/
private noncomputable def moment (m : ℝ → ℝ) (j : ℕ) : ℝ :=
  1 / Real.pi * ∫ x in (-(1 / 2) : ℝ)..(1 / 2), x ^ j * m x

/-- The coefficients of `ρ`. -/
private noncomputable def rhoCoeff (m : ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => moment m j

private theorem moment_odd {m : ℝ → ℝ} (hm : IsBoundaryDensity m) {j : ℕ} (hj : Odd j) :
    moment m j = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-(1 / 2) : ℝ)) (b := 1 / 2)
    (fun x : ℝ ↦ x ^ j * m x)
  simp only [hj.neg_pow, hm.even, neg_mul, intervalIntegral.integral_neg, neg_neg] at h
  have h0 : ∫ x in (-(1 / 2) : ℝ)..(1 / 2), x ^ j * m x = 0 := by linarith
  rw [moment, h0, mul_zero]

private theorem intervalIntegrable_moment {m : ℝ → ℝ} (hm : IsBoundaryDensity m) (j : ℕ)
    (a b : ℝ) : IntervalIntegrable (fun x ↦ x ^ j * m x) volume a b :=
  ((continuous_pow j).mul hm.continuous).intervalIntegrable _ _

/-- `∫_r^{1/2} x^{2i} m` bounds the even moments from below. -/
private theorem le_moment {m : ℝ → ℝ} (hm : IsBoundaryDensity m) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r < 1 / 2) (i : ℕ) :
    r ^ (2 * i) * (1 / Real.pi * ∫ x in r..(1 / 2), m x) ≤ moment m (2 * i) := by
  have h1 : r ^ (2 * i) * ∫ x in r..(1 / 2), m x ≤ ∫ x in r..(1 / 2), x ^ (2 * i) * m x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hr'.le
      ((hm.continuous.const_mul _).intervalIntegrable _ _)
      (intervalIntegrable_moment hm _ _ _) fun x hx ↦ ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hx.1 _) (hm.isDensity.nonneg x)
  have h2 : ∫ x in r..(1 / 2), x ^ (2 * i) * m x ≤
      ∫ x in (-(1 / 2) : ℝ)..(1 / 2), x ^ (2 * i) * m x :=
    intervalIntegral.integral_mono_interval (by linarith) hr'.le le_rfl
      (ae_of_all _ fun x ↦ mul_nonneg ((even_two_mul i).pow_nonneg x) (hm.isDensity.nonneg x))
      (intervalIntegrable_moment hm _ _ _)
  rw [moment, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)

private theorem integral_pos_of_density {m : ℝ → ℝ} (hm : IsBoundaryDensity m) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1 / 2) : 0 < ∫ x in r..(1 / 2), m x :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (hm.continuous.intervalIntegrable _ _)
    (fun x hx ↦ hm.pos x ⟨by linarith [hx.1], hx.2⟩) hr'

private theorem moment_even_pos {m : ℝ → ℝ} (hm : IsBoundaryDensity m) (i : ℕ) :
    0 < moment m (2 * i) := by
  have h1 := integral_pos_of_density hm (r := 1 / 4) (by norm_num) (by norm_num)
  refine lt_of_lt_of_le ?_ (le_moment hm (r := 1 / 4) (by norm_num) (by norm_num) i)
  have := Real.pi_pos
  positivity

private theorem moment_nonneg {m : ℝ → ℝ} (hm : IsBoundaryDensity m) (j : ℕ) :
    0 ≤ moment m j := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · exact (moment_even_pos hm i).le
  · exact (moment_odd hm (odd_two_mul_add_one i)).ge

/-- The expansion of `E` in powers of `1/s`. -/
private theorem hasSum_moment {m : ℝ → ℝ} (hm : IsBoundaryDensity m) {s : ℝ} (hs : 1 / 2 < s) :
    HasSum (fun j ↦ moment m j * (1 / s) ^ (j + 1)) (s - (herglotz m s).re) := by
  have hs0 : 0 < s := one_half_pos.trans hs
  obtain ⟨M, hM⟩ := hm.isDensity.exists_le
  set r := 1 / 2 / s with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rwa [hr, div_lt_one hs0]
  have h : HasSum (fun j ↦ ∫ x in (-(1 / 2) : ℝ)..(1 / 2), x ^ j * m x * (1 / s) ^ (j + 1))
      (∫ x in (-(1 / 2) : ℝ)..(1 / 2), m x / (s - x)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun j _ ↦ r ^ j * (M / s)) (fun j ↦ ?_) (fun j ↦ ae_of_all _ fun x hx ↦ ?_)
      (ae_of_all _ fun _ _ ↦ (summable_geometric_of_lt_one hr0 hr1).mul_right _)
      intervalIntegrable_const (ae_of_all _ fun x hx ↦ ?_)
    · have := hm.continuous
      exact (Continuous.aestronglyMeasurable (by fun_prop))
    all_goals
      rw [uIoc_of_le (by norm_num)] at hx
      have hx' : |x| ≤ 1 / 2 := abs_le.2 ⟨hx.1.le, hx.2⟩
    · have h1 : x ^ j * m x * (1 / s) ^ (j + 1) = (x / s) ^ j * (m x / s) := by
        rw [div_pow, div_pow, one_pow, pow_succ]
        field_simp
      rw [h1, norm_mul, norm_pow, Real.norm_eq_abs, abs_div, abs_of_pos hs0,
        Real.norm_of_nonneg (div_nonneg (hm.isDensity.nonneg x) hs0.le)]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hx' hs0.le) _)
        (div_le_div_of_nonneg_right (hM x) hs0.le) (div_nonneg (hm.isDensity.nonneg x) hs0.le)
        (pow_nonneg hr0 _)
    · have h1 : |x / s| < 1 := by
        rw [abs_div, abs_of_pos hs0, div_lt_one hs0]
        linarith
      have h2 := (hasSum_geometric_of_abs_lt_one h1).mul_left (m x / s)
      have h3 : m x / s * (1 - x / s)⁻¹ = m x / (s - x) := by
        have : s - x ≠ 0 := by linarith [hx.2]
        field_simp
      rw [h3] at h2
      refine h2.congr_fun fun j ↦ ?_
      rw [div_pow, div_pow, one_pow, pow_succ]
      field_simp
  have h2 : s - (herglotz m s).re =
      1 / Real.pi * ∫ x in (-(1 / 2) : ℝ)..(1 / 2), m x / (s - x) := by
    have h3 : (∫ x in (-(1 / 2) : ℝ)..(1 / 2), (m x : ℂ) / (s - x)) =
        ((∫ x in (-(1 / 2) : ℝ)..(1 / 2), m x / (s - x) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      push_cast
      rfl
    have h4 : (1 / (Real.pi : ℂ)) = ((1 / Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [herglotz, h3, h4, ← ofReal_mul, ← ofReal_sub, ofReal_re, sub_sub_cancel]
  rw [h2]
  refine (h.mul_left (1 / Real.pi)).congr_fun fun j ↦ ?_
  rw [intervalIntegral.integral_mul_const, moment, mul_assoc]

/-- `zeroExpansion`, with `a_1 > 0`. -/
private theorem exists_coeff (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    ∃ a : ℕ → ℝ, (∀ m, 0 ≤ a m) ∧ (∀ m, Even m → a m = 0) ∧ 0 < a 1 ∧
      (∀ z : ℂ, (Summable fun m ↦ (a m : ℂ) * z ^ m) ↔ ‖z‖ ≤ 2) ∧
      ∀ n : ℕ, HasSum (fun m ↦ a m * (1 / node n) ^ m) (node n - τ n) := by
  obtain ⟨m, hm, hE⟩ := exists_boundaryDensity hφ hτ
  have hnn : ∀ k, 0 ≤ rhoCoeff m k
    | 0 => le_rfl
    | j + 1 => moment_nonneg hm j
  have hshift : ∀ x : ℝ, ∀ S : ℝ, HasSum (fun j ↦ moment m j * x ^ (j + 1)) S →
      HasSum (fun k ↦ rhoCoeff m k * x ^ k) S := by
    intro x S h
    have := (hasSum_nat_add_iff (f := fun k ↦ rhoCoeff m k * x ^ k) 1).1 h
    simpa [rhoCoeff] using this
  -- `E` is positive on `(1/2, ∞)`, since `H` maps `(0, ∞)` onto this half line
  have hbound : ∀ J : ℕ, ∑ j ∈ Finset.range J, moment m j * 2 ^ (j + 1) ≤ 1 / 2 := by
    intro J
    have hle : ∀ s : ℝ, 1 / 2 < s → ∑ j ∈ Finset.range J, moment m j * (1 / s) ^ (j + 1) ≤ s := by
      intro s hs
      have hs0 : 0 < s := one_half_pos.trans hs
      have hHc : ContinuousOn (fun w : ℝ ↦ (phase τ w).re) (Ioi 0) := by
        intro w hw
        have h1 : ContinuousAt (phase τ) w :=
          ((differentiableOn_phase hτ).differentiableAt ((isOpen_phaseDomain τ).mem_nhds
            (mem_phaseDomain_of_re_ne (by simpa using (mem_Ioi.1 hw).ne')))).continuousAt
        exact (Complex.continuous_re.continuousAt.comp
          (h1.comp continuous_ofReal.continuousAt)).continuousWithinAt
      obtain ⟨w₁, h1, h2⟩ : ∃ w₁, (phase τ (w₁ : ℝ)).re < s ∧ w₁ ∈ Ioo 0 s :=
        (((tendsto_phase_zero hφ hτ).eventually_lt_const hs).and (Ioo_mem_nhdsGT hs0)).exists
      have h3 : s ≤ (phase τ (s : ℝ)).re := by
        have := phase_re_pos hτ (z := s) (by simpa using hs0)
        rw [ofReal_re] at this
        exact this.le
      obtain ⟨w, hw, hws⟩ := intermediate_value_Icc h2.2.le
        (hHc.mono fun x hx ↦ h2.1.trans_le hx.1) ⟨h1.le, h3⟩
      have hw0 : 0 < w := h2.1.trans_le hw.1
      obtain ⟨t, ht, -⟩ := phase_ofReal hφ hτ hw0
      have hts : t = s := by
        simp only [ht, ofReal_re] at hws
        exact hws
      have h4 : (herglotz m s).re = w := by
        rw [← hts, ← ht, hE w hw0, ofReal_re]
      have h5 := sum_le_hasSum (Finset.range J)
        (fun j _ ↦ mul_nonneg (moment_nonneg hm j) (by positivity)) (hasSum_moment hm hs)
      linarith
    have h1 : Tendsto (fun s : ℝ ↦ ∑ j ∈ Finset.range J, moment m j * (1 / s) ^ (j + 1))
        (𝓝[>] (1 / 2)) (𝓝 (∑ j ∈ Finset.range J, moment m j * 2 ^ (j + 1))) := by
      refine tendsto_finsetSum _ fun j _ ↦ ?_
      have h2 : ContinuousAt (fun s : ℝ ↦ 1 / s) (1 / 2) :=
        continuousAt_const.div continuousAt_id (by norm_num)
      have h3 := h2.tendsto
      rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num] at h3
      exact ((h3.pow _).const_mul _).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto h1 (tendsto_id.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s hs ↦ hle s hs)
  have hsum2 : Summable fun j ↦ moment m j * 2 ^ (j + 1) :=
    summable_of_sum_range_le (fun j ↦ mul_nonneg (moment_nonneg hm j) (by positivity)) hbound
  refine ⟨rhoCoeff m, hnn, fun k hk ↦ ?_, by simpa [rhoCoeff] using moment_even_pos hm 0,
    fun z ↦ ?_, fun n ↦ ?_⟩
  · cases k with
    | zero => rfl
    | succ j => exact moment_odd hm (Nat.not_even_iff_odd.1 (Nat.even_add_one.1 hk))
  · constructor
    · intro h
      by_contra hz
      rw [not_le] at hz
      have hz0 : 0 < ‖z‖ := two_pos.trans hz
      obtain ⟨r, hr1, hr2⟩ := exists_between (one_div_lt_one_div_of_lt two_pos hz)
      have hr0 : 0 < r := (one_div_pos.2 hz0).trans hr1
      have hrz : 1 ≤ r * ‖z‖ := ((div_lt_iff₀ hz0).1 hr1).le
      set c := 1 / Real.pi * ∫ x in r..(1 / 2), m x with hc
      have hc0 : 0 < c := by
        have := integral_pos_of_density hm hr0.le hr2
        have := Real.pi_pos
        positivity
      have h1 := h.tendsto_atTop_zero.norm
      rw [norm_zero] at h1
      have h2 : Tendsto (fun i : ℕ ↦ 2 * i + 1) atTop atTop :=
        tendsto_atTop_mono (fun i ↦ show i ≤ 2 * i + 1 by omega) tendsto_id
      have h3 : c * ‖z‖ ≤ 0 := by
        refine ge_of_tendsto (h1.comp h2) (Eventually.of_forall fun i ↦ ?_)
        have h4 := le_moment hm hr0.le hr2 i
        rw [← hc] at h4
        rw [Function.comp_apply, norm_mul, norm_pow, norm_real,
          Real.norm_of_nonneg (hnn _)]
        calc c * ‖z‖ ≤ c * ‖z‖ * (r * ‖z‖) ^ (2 * i) :=
              le_mul_of_one_le_right (by positivity) (one_le_pow₀ hrz)
          _ = r ^ (2 * i) * c * ‖z‖ ^ (2 * i + 1) := by
              rw [mul_pow, pow_succ]
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
      exact (mul_pos hc0 hz0).not_ge h3
    · intro hz
      refine (summable_nat_add_iff 1).1 (Summable.of_norm_bounded hsum2 fun j ↦ ?_)
      rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (hnn _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (moment_nonneg hm j)
  · have hu : 1 / 2 < node n := by
      rw [node]
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    have hτ0 : 0 < τ n := hτ.2.1.trans_le (hτ.1.monotone n.zero_le)
    have h1 := hE (τ n) hτ0
    rw [phase_zero hφ hτ n] at h1
    have h2 := hasSum_moment hm hu
    rw [h1, ofReal_re] at h2
    exact hshift _ _ h2

/-- `n + 1/2 - τ_n = ρ(1/(n + 1/2))`, where `ρ(z) = ∑ a_m z^m` is an odd power
series with `a_m ≥ 0` that converges exactly for `|z| ≤ 2`. -/
theorem zeroExpansion (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    ∃ a : ℕ → ℝ, (∀ m, 0 ≤ a m) ∧ (∀ m, Even m → a m = 0) ∧
      (∀ z : ℂ, (Summable fun m ↦ (a m : ℂ) * z ^ m) ↔ ‖z‖ ≤ 2) ∧
      ∀ n : ℕ, HasSum (fun m ↦ a m * (1 / node n) ^ m) (node n - τ n) := by
  obtain ⟨a, h1, h2, -, h3, h4⟩ := exists_coeff hφ hτ
  exact ⟨a, h1, h2, h3, h4⟩

/-- The differences `n + 1/2 - τ_n` are positive and decrease, and they are `O(1/n)`. -/
theorem node_sub_zero (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    (∀ n, 0 < node n - τ n) ∧ StrictAnti (fun n ↦ node n - τ n) ∧
      ∃ K : ℝ, (∀ n, node n - τ n ≤ K / node n) ∧
        ∀ n, (node n - τ n) - (node (n + 1) - τ (n + 1)) ≤ K / node n ^ 2 := by
  obtain ⟨a, hnn, heven, h1, hsumm, hs⟩ := exists_coeff hφ hτ
  have h0 : a 0 = 0 := heven 0 ⟨0, rfl⟩
  have hu : ∀ n, 3 / 2 ≤ node n := fun n ↦ by
    rw [node]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hu0 : ∀ n, 0 < node n := fun n ↦ by linarith [hu n]
  have hx0 : ∀ n, 0 < 1 / node n := fun n ↦ one_div_pos.2 (hu0 n)
  have hx1 : ∀ n, 1 / node n ≤ 2 / 3 := fun n ↦ by
    rw [div_le_iff₀ (hu0 n)]
    linarith [hu n]
  have hnode : ∀ n, node (n + 1) = node n + 1 := fun n ↦ by
    rw [node, node]
    push_cast
    ring
  have hxlt : ∀ n, 1 / node (n + 1) < 1 / node n := fun n ↦
    one_div_lt_one_div_of_lt (hu0 n) (by linarith [hnode n])
  have hreal : ∀ y : ℝ, |y| ≤ 2 → Summable fun m ↦ a m * y ^ m := by
    intro y hy
    have := (hsumm y).2 (by rwa [norm_real, Real.norm_eq_abs])
    exact_mod_cast this
  have ha : Summable a := by simpa using hreal 1 (by norm_num)
  have ha2 : Summable fun m ↦ a m * 2 ^ m := hreal 2 (by norm_num)
  set B := ∑' m, a m * 2 ^ m
  have hB : ∀ m, a m * 2 ^ m ≤ B := fun m ↦
    ha2.le_tsum m fun k _ ↦ mul_nonneg (hnn k) (by positivity)
  have hd : Summable fun m : ℕ ↦ a m * (m * (2 / 3) ^ (m - 1)) := by
    have h2 : Summable fun m : ℕ ↦ 3 / 2 * B * ((m : ℝ) ^ 1 * (1 / 3) ^ m) :=
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (r := 1 / 3) (by norm_num)).mul_left _
    refine h2.of_nonneg_of_le (fun m ↦ mul_nonneg (hnn m) (by positivity)) fun m ↦ ?_
    cases m with
    | zero => simp
    | succ k =>
      have h3 : a (k + 1) * (((k + 1 : ℕ) : ℝ) * (2 / 3) ^ (k + 1 - 1)) =
          3 / 2 * (a (k + 1) * 2 ^ (k + 1)) * ((k + 1 : ℕ) * (1 / 3) ^ (k + 1)) := by
        have h4 : (2 : ℝ) ^ (k + 1) * (1 / 3) ^ (k + 1) = (2 / 3) ^ (k + 1) := by
          rw [← mul_pow]
          norm_num
        rw [Nat.add_sub_cancel]
        calc _ = 3 / 2 * a (k + 1) * (k + 1 : ℕ) * (2 / 3 : ℝ) ^ (k + 1) := by
              rw [pow_succ]
              ring
          _ = _ := by rw [← h4]; ring
      rw [h3, pow_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB _) (by norm_num))
        (by positivity)
  set K₁ := ∑' m, a m
  set K₂ := ∑' m : ℕ, a m * (m * (2 / 3) ^ (m - 1))
  refine ⟨fun n ↦ ?_, strictAnti_nat_of_succ_lt fun n ↦ ?_, max K₁ K₂, fun n ↦ ?_, fun n ↦ ?_⟩
  · refine lt_of_lt_of_le (mul_pos h1 (pow_pos (hx0 n) 1)) ?_
    exact le_hasSum (hs n) 1 fun k _ ↦ mul_nonneg (hnn k) (pow_nonneg (hx0 n).le _)
  · refine hasSum_lt (i := 1) (fun k ↦ ?_) ?_ (hs (n + 1)) (hs n)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx0 _).le (hxlt n).le _) (hnn k)
    · simpa using mul_lt_mul_of_pos_left (hxlt n) h1
  · have h2 : node n - τ n ≤ K₁ * (1 / node n) := by
      refine hasSum_le (fun k ↦ ?_) (hs n) (ha.hasSum.mul_right _)
      cases k with
      | zero => simp [h0]
      | succ j =>
        refine mul_le_mul_of_nonneg_left ?_ (hnn _)
        exact pow_le_of_le_one (hx0 n).le ((hx1 n).trans (by norm_num)) j.succ_ne_zero
    refine h2.trans ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (le_max_left _ _) (hu0 n).le
  · set x := 1 / node n with hx
    set y := 1 / node (n + 1) with hy
    have hxy : 0 ≤ x - y := sub_nonneg.2 (hxlt n).le
    have h2 : (node n - τ n) - (node (n + 1) - τ (n + 1)) ≤ K₂ * (x - y) := by
      refine hasSum_le (fun k ↦ ?_) ((hs n).sub (hs (n + 1))) (hd.hasSum.mul_right _)
      rw [← hx, ← hy, ← mul_sub, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hnn k)
      have h3 := abs_pow_sub_pow_le x y k
      rw [abs_of_nonneg hxy, abs_of_pos (hx0 n), abs_of_pos (hx0 (n + 1)), ← hx, ← hy,
        max_eq_left (hxlt n).le] at h3
      refine (le_abs_self _).trans (h3.trans ?_)
      rw [mul_comm (k : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hx0 n).le (hx1 n) _) k.cast_nonneg) hxy |>.trans_eq (by ring)
    have h3 : x - y ≤ 1 / node n ^ 2 := by
      have h4 : x - y = 1 / (node n * node (n + 1)) := by
        rw [hx, hy, hnode]
        have := (hu0 n).ne'
        have : node n + 1 ≠ 0 := by linarith [hu0 n]
        field_simp
        ring
      rw [h4, sq]
      exact one_div_le_one_div_of_le (mul_pos (hu0 n) (hu0 n))
        (mul_le_mul_of_nonneg_left (by linarith [hnode n]) (hu0 n).le)
    have hK2 : 0 ≤ K₂ := tsum_nonneg fun k ↦ mul_nonneg (hnn k) (by positivity)
    calc _ ≤ K₂ * (x - y) := h2
      _ ≤ K₂ * (1 / node n ^ 2) := mul_le_mul_of_nonneg_left h3 hK2
      _ ≤ max K₁ K₂ * (1 / node n ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := mul_one_div _ _

end

end HBFunction
