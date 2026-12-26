/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Characterization.Sign
public import TauCeti.Analysis.Contour.Residue.Theorem
public import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# The series over the zeros from the values of `ψ_t'`

Section M03.7 of the blueprint.
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {t : ℕ → ℝ} {c : ℝ}

/-- The residue of `F(w) / (w² ψ(w))` at the double pole `0`, when `ψ(0) = 1` and
`ψ'(0) = 0`. -/
private lemma residue_div_sq_mul_zero {F ψ : ℂ → ℂ} (hFd : Differentiable ℂ F)
    (hψd : Differentiable ℂ ψ) (hψ0 : ψ 0 = 1) (hψ'0 : deriv ψ 0 = 0) :
    TauCeti.Contour.residue (fun w ↦ F w / (w ^ 2 * ψ w)) 0 = deriv F 0 := by
  have hg0 : AnalyticAt ℂ (fun w ↦ F w / ψ w) 0 :=
    (hFd.analyticAt 0).div (hψd.analyticAt 0) (by simp [hψ0])
  rw [TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -2)
    (g := fun w ↦ F w / ψ w) (by norm_num) hg0]
  · have h1 : (-1 - (-2) : ℤ).toNat = 1 := by decide
    rw [h1, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, iteratedDeriv_one]
    have h2 := (hFd 0).hasDerivAt.div (hψd 0).hasDerivAt (by simp [hψ0])
    refine h2.deriv.trans ?_
    rw [hψ0, hψ'0]
    ring
  · refine .of_forall fun w ↦ ?_
    simp only [sub_zero, smul_eq_mul]
    rw [zpow_neg, zpow_ofNat]
    simp only [div_eq_mul_inv, mul_inv]
    ring

/-- The residue of `F(w) / (w² ψ(w))` at a simple zero `s ≠ 0` of `ψ`. -/
private lemma residue_div_sq_mul_of_zero {F ψ : ℂ → ℂ} (hFd : Differentiable ℂ F)
    (hψd : Differentiable ℂ ψ) {s : ℂ} (hs : s ≠ 0) (hψs : ψ s = 0) (hψ's : deriv ψ s ≠ 0) :
    TauCeti.Contour.residue (fun w ↦ F w / (w ^ 2 * ψ w)) s = F s / (s ^ 2 * deriv ψ s) := by
  have hmer : MeromorphicAt (fun w ↦ F w / (w ^ 2 * ψ w)) s :=
    (hFd.analyticAt s).meromorphicAt.div
      (((analyticAt_id.pow 2).mul (hψd.analyticAt s)).meromorphicAt)
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmer ?_
  have h1 := hasDerivAt_iff_tendsto_slope.1 (hψd s).hasDerivAt
  have h2 : Tendsto (fun w ↦ F w / w ^ 2) (𝓝[≠] s) (𝓝 (F s / s ^ 2)) :=
    ((hFd s).continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero 2 hs)).tendsto.mono_left
      nhdsWithin_le_nhds
  have h3 := h2.mul (h1.inv₀ hψ's)
  rw [← div_eq_mul_inv, div_div] at h3
  refine h3.congr fun w ↦ ?_
  rw [slope_def_field, hψs, sub_zero, inv_div]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The residue theorem for `F(w) / (w² ψ_t(w))` on a circle `|w| = R` without zeros of `ψ_t`:
the poles inside are `0` and `±t_n` for `n < M`, where `M` is the number of the `t_n` smaller than
`R`. -/
private lemma circleIntegral_eq_sum_residue (ht : IsAdmissible t) {F : ℂ → ℂ}
    (hFd : Differentiable ℂ F) {R : ℝ} (hR : 0 < R)
    (hcircle : ∀ w : ℂ, ‖w‖ = R → zeroProd t w ≠ 0) {M : ℕ} (hM : ∀ n, n < M ↔ t n < R) :
    ∮ w in C(0, R), F w / (w ^ 2 * zeroProd t w) = 2 * Real.pi * I *
      ∑ s ∈ insert 0 ((Finset.range M).image (fun n ↦ (t n : ℂ)) ∪
        (Finset.range M).image (fun n ↦ -(t n : ℂ))),
        TauCeti.Contour.residue (fun w ↦ F w / (w ^ 2 * zeroProd t w)) s := by
  set ψ : ℂ → ℂ := zeroProd t
  have hψd : Differentiable ℂ ψ := ht.zeroProd_mem_PW.1
  have hzero := ht.isZeroSeq_zeroProd.2.2.2
  have htR : ∀ n, t n ≠ R := by
    intro n h0
    refine hcircle (t n) ?_ ((hzero _).2 ⟨n, Or.inl rfl⟩)
    rw [norm_real, Real.norm_of_nonneg (ht.pos n).le, h0]
  set f : ℂ → ℂ := fun w ↦ F w / (w ^ 2 * ψ w)
  set P : Finset ℂ := (Finset.range M).image (fun n ↦ (t n : ℂ))
  set Q : Finset ℂ := (Finset.range M).image (fun n ↦ -(t n : ℂ))
  have hmer : ∀ w : ℂ, MeromorphicAt f w := fun w ↦
    (hFd.analyticAt w).meromorphicAt.div
      (((analyticAt_id.pow 2).mul (hψd.analyticAt w)).meromorphicAt)
  have hres := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    (f := f) (c := 0) (R := R) hR (insert 0 (P ∪ Q)) (fun w _ ↦ hmer w) ?_ ?_
  rotate_left
  · intro w hw
    rw [Finset.coe_insert] at hw
    rcases hw with rfl | hw
    · exact Metric.mem_ball_self hR
    have h1 : ∀ n ∈ Finset.range M, ‖(t n : ℂ)‖ < R := fun n hn ↦ by
      rw [norm_real, Real.norm_of_nonneg (ht.pos n).le]
      exact (hM n).1 (Finset.mem_range.1 hn)
    rw [Metric.mem_ball, dist_zero_right]
    rcases Finset.mem_union.1 hw with hw | hw
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hw
      exact h1 n hn
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hw
      rw [norm_neg]
      exact h1 n hn
  · intro w hw hord
    by_contra hwS
    rw [Finset.mem_insert, not_or] at hwS
    have hψw : ψ w ≠ 0 := by
      intro h0
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      obtain ⟨n, h1 | h1⟩ := (hzero w).1 h0
      all_goals
        have h2 : t n ≤ R := by
          rw [h1] at hw
          simpa [abs_of_pos (ht.pos n)] using hw
        have h3 : n ∈ Finset.range M :=
          Finset.mem_range.2 ((hM n).2 (lt_of_le_of_ne h2 (htR n)))
      · exact hwS.2 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨n, h3, h1.symm⟩))
      · exact hwS.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨n, h3, h1.symm⟩))
    have han : AnalyticAt ℂ f w := (hFd.analyticAt w).div
      ((analyticAt_id.pow 2).mul (hψd.analyticAt w)) (mul_ne_zero (pow_ne_zero 2 hwS.1) hψw)
    exact hord.not_ge han.meromorphicOrderAt_nonneg
  exact hres

/-- The residue theorem for `F(w) / (w² ψ_t(w))` on a circle `|w| = R` without zeros of `ψ_t`,
with the residues computed from the values of `ψ_t'` at the zeros. -/
private lemma circleIntegral_div_sq_mul_zeroProd (ht : IsAdmissible t) (hc : c ≠ 0)
    (h : ∀ n, deriv (zeroProd t) (t n) = (-1) ^ (n + 1) * c / (2 * t n ^ 2))
    {F : ℂ → ℂ} (hFd : Differentiable ℂ F) {R : ℝ} (hR : 0 < R)
    (hcircle : ∀ w : ℂ, ‖w‖ = R → zeroProd t w ≠ 0) {M : ℕ} (hM : ∀ n, n < M ↔ t n < R) :
    ∮ w in C(0, R), F w / (w ^ 2 * zeroProd t w) = 2 * Real.pi * I *
      (deriv F 0 - 2 / c * ∑ n ∈ Finset.range M, (-1) ^ n * (F (t n) - F (-t n))) := by
  rw [circleIntegral_eq_sum_residue ht hFd hR hcircle hM]
  congr 1
  set ψ : ℂ → ℂ := zeroProd t with hψdef
  have hψd : Differentiable ℂ ψ := ht.zeroProd_mem_PW.1
  have hψ0 : ψ 0 = 1 := zeroProd_zero t
  have hψ' : ∀ w, deriv ψ (-w) = -deriv ψ w := deriv_zeroProd_neg t
  have hψ'0 : deriv ψ 0 = 0 := by
    have h1 := hψ' 0
    rw [neg_zero] at h1
    linear_combination h1 / 2
  have hzero := ht.isZeroSeq_zeroProd.2.2.2
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  set f : ℂ → ℂ := fun w ↦ F w / (w ^ 2 * ψ w)
  set P : Finset ℂ := (Finset.range M).image (fun n ↦ (t n : ℂ)) with hP
  set Q : Finset ℂ := (Finset.range M).image (fun n ↦ -(t n : ℂ)) with hQ
  have hinj : Function.Injective fun n ↦ (t n : ℂ) := ofReal_injective.comp ht.1.injective
  have h0P : (0 : ℂ) ∉ P ∪ Q := by
    simp only [hP, hQ, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    refine ⟨fun n _ h0 ↦ ?_, fun n _ h0 ↦ ?_⟩
    · exact (ht.pos n).ne' (ofReal_eq_zero.1 h0)
    · exact (ht.pos n).ne' (ofReal_eq_zero.1 (neg_eq_zero.1 h0))
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    simp only [hP, hQ, Finset.mem_image]
    rintro _ ⟨n, -, rfl⟩ ⟨m, -, h0⟩
    have h1 : -t m = t n := by exact_mod_cast h0
    linarith [ht.pos n, ht.pos m]
  -- the residues
  have hd : ∀ n, deriv ψ (t n) ≠ 0 := by
    intro n
    rw [h n]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hc')
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.2 (ht.pos n).ne')))
  have hpair : ∀ n, TauCeti.Contour.residue f (t n) + TauCeti.Contour.residue f (-t n) =
      -(2 / c * ((-1) ^ n * (F (t n) - F (-t n)))) := by
    intro n
    have htn : (t n : ℂ) ≠ 0 := ofReal_ne_zero.2 (ht.pos n).ne'
    have hψt : ψ (t n) = 0 := (hzero _).2 ⟨n, Or.inl rfl⟩
    have hψt' : ψ (-(t n : ℂ)) = 0 := by rw [hψdef, zeroProd_neg]; exact hψt
    have hd' : deriv ψ (-(t n : ℂ)) ≠ 0 := by rw [hψ']; exact neg_ne_zero.2 (hd n)
    rw [residue_div_sq_mul_of_zero hFd hψd htn hψt (hd n),
      residue_div_sq_mul_of_zero hFd hψd (neg_ne_zero.2 htn) hψt' hd', hψ', h n, neg_sq]
    rcases neg_one_pow_eq_or ℂ n with hn | hn <;> rw [pow_succ (-1 : ℂ), hn] <;>
      field_simp <;> ring
  have hsum : ∑ s ∈ insert 0 (P ∪ Q), TauCeti.Contour.residue f s =
      deriv F 0 - 2 / c * ∑ n ∈ Finset.range M, (-1) ^ n * (F (t n) - F (-t n)) := by
    rw [Finset.sum_insert h0P, Finset.sum_union hPQ, hP, hQ,
      Finset.sum_image (fun a _ b _ hab ↦ hinj hab),
      Finset.sum_image (fun a _ b _ hab ↦ hinj (neg_injective hab)),
      ← Finset.sum_add_distrib, residue_div_sq_mul_zero hFd hψd hψ0 hψ'0, Finset.mul_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun n _ ↦ hpair n)
  exact hsum

/-- The series of the values of the transform of a test function at the zeros, from the values of
`ψ_t'` there: the residue theorem for `F(z) / (z² ψ_t(z))` on the circles `|z| = N`. -/
theorem hasSum_of_deriv_zeroProd (ht : IsAdmissible t) (hc : c ≠ 0)
    (h : ∀ n, deriv (zeroProd t) (t n) = (-1) ^ (n + 1) * c / (2 * t n ^ 2))
    {g : ℝ → ℂ} (hg : IsTest g) :
    HasSum (fun n ↦ (-1) ^ n * (fourierLaplace g (t n) - fourierLaplace g (-t n)))
      (c / 2 * deriv (fourierLaplace g) 0) := by
  set F : ℂ → ℂ := fourierLaplace g with hFdef
  have hFd : Differentiable ℂ F := hg.differentiable_fourierLaplace
  -- the growth of `F` and `ψ_t`
  set K : ℝ := ∫ ξ, ‖deriv (deriv g) ξ‖ with hKdef
  have hK0 : 0 ≤ K := integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨c₀, hc₀, N₀, hlow⟩ := ht.exists_le_norm_zeroProd
  have htop := ht.tendsto_atTop
  have hex : ∀ N : ℕ, ∃ n, (N : ℝ) ≤ t n := fun N ↦ (htop.eventually_ge_atTop _).exists
  set M : ℕ → ℕ := fun N ↦ Nat.find (hex N)
  have hM : ∀ N n, n < M N ↔ t n < N := by
    intro N n
    constructor
    · exact fun h1 ↦ not_le.1 (Nat.find_min (hex N) h1)
    · intro h1
      by_contra h2
      exact absurd ((Nat.find_spec (hex N)).trans (ht.1.monotone (not_lt.1 h2))) (not_le.2 h1)
  set D : ℕ → ℂ := fun n ↦ (-1) ^ n * (F (t n) - F (-t n))
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  have hkey : ∀ N : ℕ, N₀ ≤ N → 1 ≤ N →
      ‖deriv F 0 - 2 / c * ∑ n ∈ Finset.range (M N), D n‖ ≤ K / c₀ / N := by
    intro N hN hN1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hcircle : ∀ w : ℂ, ‖w‖ = N → zeroProd t w ≠ 0 := by
      intro w hw h0
      have h1 := hlow N hN w hw
      rw [h0, norm_zero] at h1
      exact (div_pos (mul_pos hc₀ (Real.exp_pos _)) (pow_pos hNpos 2)).not_ge h1
    have hbound : ∀ w ∈ Metric.sphere (0 : ℂ) N,
        ‖F w / (w ^ 2 * zeroProd t w)‖ ≤ K / c₀ / N ^ 2 := by
      intro w hw
      rw [mem_sphere_zero_iff_norm] at hw
      have h1 := hg.norm_fourierLaplace_mul_sq_le w
      rw [← hFdef, ← hKdef, hw] at h1
      have h2 := hlow N hN w hw
      rw [div_le_iff₀ (pow_pos hNpos 2)] at h2
      have h3 : 0 < ‖zeroProd t w‖ := norm_pos_iff.2 (hcircle w hw)
      rw [norm_div, norm_mul, norm_pow, hw, div_div,
        div_le_div_iff₀ (mul_pos (pow_pos hNpos 2) h3) (mul_pos hc₀ (pow_pos hNpos 2))]
      have h4 := mul_le_mul_of_nonneg_right h1 hc₀.le
      have h5 := mul_le_mul_of_nonneg_left h2 hK0
      nlinarith
    have h1 := circleIntegral.norm_integral_le_of_norm_le_const hNpos.le hbound
    rw [circleIntegral_div_sq_mul_zeroProd ht hc h hFd hNpos hcircle (hM N), norm_mul, norm_mul,
      norm_mul, RCLike.norm_ofNat, norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_I,
      mul_one] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) (by positivity : (0 : ℝ) < 2 * Real.pi)
    field_simp
  -- the limit
  have hsummable : Summable D := summable_fourierLaplace_sub_neg ht hg
  have hMtop : Tendsto M atTop atTop := by
    refine Filter.tendsto_atTop.2 fun n ↦ ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (t n)] with N hN
    exact ((hM N n).2 hN).le
  have h1 := hsummable.hasSum.tendsto_sum_nat.comp hMtop
  have h2 : Tendsto (fun N ↦ deriv F 0 - 2 / c * ∑ n ∈ Finset.range (M N), D n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (K / c₀))
    filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 1] with N hN hN1
      using hkey N hN hN1
  have h3 := tendsto_nhds_unique h2 ((h1.const_mul (2 / (c : ℂ))).const_sub (deriv F 0))
  have h4 : c / 2 * deriv F 0 = ∑' n, D n := by
    have h5 : deriv F 0 = 2 / c * ∑' n, D n := by linear_combination -h3
    rw [h5]
    field_simp
  rw [h4]
  exact hsummable.hasSum

end HBFunction
