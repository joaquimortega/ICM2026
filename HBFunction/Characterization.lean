/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Characterization.Dilation
public import HBFunction.Characterization.Quadratic
public import HBFunction.Characterization.Residues
public import HormanderBernhardsson.Main

/-!
# The characterization of the zeros of `φ₁`

Three properties of an admissible sequence `t` and a real number `c`: the formula for
`∫ f sgn ψ_t` on `PW¹` (`SignFormula`), the series of sines in the sense of distributions
(`SineFormula`) and the quadratic differential equation (`QuadraticEq`). They are equivalent, and
they hold only for the zeros of `φ₁`, with `c = 1/𝒞₁`.

The proofs are Section M03 of the blueprint; the helper files are in `HBFunction/Characterization/`.

## Implementation notes

* NOTEBOOK: the survey states the characterizations for positive `t_n` with `(n + 1/2 - t_n)` in
  `ℓ²`; they are false unless `t` increases (`exists_sineFormula_not_strictMono`).
* The primitive of `sgn ψ_t` is bounded by `A (1 + √|x|)`, by the Cauchy–Schwarz inequality for
  `(n + 1/2 - t_n)`; this is shorter than the `o(|x|)` argument of the blueprint.
* The test functions `F` are estimated directly, by two integrations by parts, and not through
  Schwartz spaces.
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {t : ℕ → ℝ} {c : ℝ}

/-- `c f(0) = ∫ f sgn ψ_t` for all `f` in `PW¹`. -/
def SignFormula (t : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ f ∈ PW 1, ∫ x : ℝ, f x * ((SignType.sign (zeroProd t x).re : ℝ) : ℂ) = c * f 0

/-- `∑ (-1)^n sin(t_n ξ) = -c ξ / 4` for `-π < ξ < π` in the sense of distributions: for every
smooth function `g` with compact support in `(-π, π)` the series of the integrals against `g`
converges absolutely, to the integral of `-c ξ / 4` against `g`. The condition
`HasCompactSupport g` follows from the condition on `tsupport g`; it is kept for readability. -/
def SineFormula (t : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ g : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
    tsupport g ⊆ Ioo (-Real.pi) Real.pi →
      HasSum (fun n ↦ (-1) ^ (n + 1) * ∫ ξ : ℝ, (Real.sin (t n * ξ) : ℂ) * g ξ)
        (∫ ξ : ℝ, ((-(c * ξ / 4) : ℝ) : ℂ) * g ξ)

/-- The quadratic differential equation, for `Φ = twistedProd t`:
`z² (Φ'(z) Φ(-z) + Φ'(-z) Φ(z)) = (c/2) (Φ(z) Φ(-z) - 1)`. -/
def QuadraticEq (t : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ z : ℂ, z ^ 2 * (deriv (twistedProd t) z * twistedProd t (-z) +
    deriv (twistedProd t) (-z) * twistedProd t z) =
      c / 2 * (twistedProd t z * twistedProd t (-z) - 1)

/-- A function has at most one sequence of positive zeros. Copied from
`HormanderBernhardsson/Main.lean`, where it is private. -/
private lemma isZeroSeq_unique {f : ℂ → ℂ} {s t : ℕ → ℝ} (hs : IsZeroSeq f s)
    (ht : IsZeroSeq f t) : s = t := by
  have key : ∀ s : ℕ → ℝ, IsZeroSeq f s → range s = {x : ℝ | 0 < x ∧ f x = 0} := by
    intro s hs
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨hs.pos n, hs.apply_eq_zero n⟩
    · rintro ⟨h0, hx⟩
      obtain ⟨n, h | h⟩ := (hs.2.2.2 _).1 hx
      · exact ⟨n, by exact_mod_cast h.symm⟩
      · have h' : x = -s n := by exact_mod_cast h
        linarith [hs.pos n]
  exact (StrictMono.range_inj_of_wellFoundedLT hs.1 ht.1).1 ((key s hs).trans (key t ht).symm)

/-- The zeros of `φ₁` are an admissible sequence (Theorem 4.2). -/
theorem isAdmissible_of_isExtremal {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hφ : IsExtremal 1 φ)
    (hτ : IsZeroSeq φ τ) : IsAdmissible τ := by
  refine ⟨hτ.1, hτ.2.1, (memℓp_gen_iff (by norm_num)).2 ?_⟩
  refine (theorem1_forall hφ hτ).1.congr fun n ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, node]
  ring

/-- The function `ψ_t` of the zeros `t = τ` of an extremal function `φ` for `p = 1` is `φ`. -/
theorem zeroProd_eq_of_isExtremal {φ : ℂ → ℂ} {τ : ℕ → ℝ} (hφ : IsExtremal 1 φ)
    (hτ : IsZeroSeq φ τ) : zeroProd τ = φ := by
  obtain ⟨s, hs, hprod⟩ := hφ.exists_zeros le_rfl
  obtain rfl := isZeroSeq_unique hs hτ
  exact funext fun z ↦ (hprod z).tprod_eq

/-- The constant `𝒞₁` is positive. -/
theorem C₁_pos : 0 < C₁ := by
  exact pointConst_pos one_pos

/-- Integration by parts against `sgn ψ_t`. -/
theorem IsAdmissible.hasSum_integral_deriv_mul_sign (ht : IsAdmissible t) {F : ℝ → ℂ}
    (hF : ContDiff ℝ 1 F) (hi : Integrable (deriv F)) (h0 : Tendsto F (cocompact ℝ) (𝓝 0)) :
    HasSum (fun n ↦ 2 * (-1) ^ n * (F (t n) - F (-t n)))
      (∫ x : ℝ, deriv F x * ((SignType.sign (zeroProd t x).re : ℝ) : ℂ)) (conditional ℕ) :=
  hasSum_integral_deriv_mul_sgn ht hF hi h0

private lemma re_eq_of_isExtremal {ψ : ℂ → ℂ} (h : IsExtremal 1 ψ) (x : ℝ) :
    ((ψ x).re : ℂ) = ψ x := by
  obtain ⟨s, -, hprod⟩ := h.exists_zeros le_rfl
  have h1 : HasProd (fun n ↦ 1 - (x : ℂ) ^ 2 / (s n : ℂ) ^ 2) (starRingEnd ℂ (ψ x)) := by
    have h2 := (hprod x).map (starRingEnd ℂ) continuous_conj
    simpa only [Function.comp_def, map_sub, map_one, map_div₀, map_pow, conj_ofReal] using h2
  exact conj_eq_iff_re.1 (h1.unique (hprod x))

/-- If `ψ_t` is extremal for `p = 1`, then `f(0)/𝒞₁ = ∫ f sgn ψ_t` for all `f` in `PW¹`. -/
theorem signFormula_of_isExtremal (h : IsExtremal 1 (zeroProd t)) : SignFormula t (1 / C₁) := by
  intro f hf
  have h0 : zeroProd t ≠ 0 := fun h0 ↦ by simpa [h0] using h.2.1
  have hN : 0 < normPow 1 (zeroProd t) := by
    have h1 := pointConst_pos (p := 1) one_pos
    rw [h.pointConst_eq one_pos] at h1
    exact inv_pos.1 h1
  have hC : 1 / C₁ = normPow 1 (zeroProd t) := by
    rw [C₁, h.pointConst_eq one_pos, one_div, inv_inv]
  have key := (isExtremal_iff_forall_integral_mul_dualFun le_rfl h.1 h0).1 h f hf
  have hd : ∀ x : ℝ, dualFun 1 (zeroProd t) x =
      (sgn t x : ℂ) / (normPow 1 (zeroProd t) : ℂ) := by
    intro x
    have hr : zeroProd t x = ((zeroProd t x).re : ℂ) :=
      (re_eq_of_isExtremal h x).symm
    rw [dualFun, sgn]
    conv_lhs => rw [hr]
    rw [norm_real, Real.norm_eq_abs, ← ofReal_mul, ← ofReal_div]
    congr 1
    rw [div_mul_eq_mul_div]
    congr 1
    rcases lt_trichotomy (zeroProd t x).re 0 with hr0 | hr0 | hr0
    · rw [abs_of_neg hr0, sign_neg hr0, show (1 : ℝ) - 2 = -1 by norm_num,
        Real.rpow_neg_one, SignType.coe_neg_one, inv_neg, neg_mul, inv_mul_cancel₀ hr0.ne]
    · simp [hr0]
    · rw [abs_of_pos hr0, sign_pos hr0, show (1 : ℝ) - 2 = -1 by norm_num,
        Real.rpow_neg_one, SignType.coe_one, inv_mul_cancel₀ hr0.ne']
  simp only [hd, ← mul_div_assoc] at key
  rw [integral_div, div_eq_iff (ofReal_ne_zero.2 hN.ne')] at key
  change ∫ x : ℝ, f x * (sgn t x : ℂ) = _
  rw [key, hC, mul_comm]

/-- If `c f(0) = ∫ f sgn ψ_t` on `PW¹` for an admissible `t`, then `c = 1/𝒞₁` and `ψ_t` is
extremal. -/
theorem SignFormula.isExtremal (ht : IsAdmissible t) (h : SignFormula t c) :
    c = 1 / C₁ ∧ IsExtremal 1 (zeroProd t) := by
  have hψ := ht.zeroProd_mem_PW
  have hψ0 : zeroProd t 0 = 1 := zeroProd_zero t
  have hnorm : ∀ x : ℝ, zeroProd t x * (sgn t x : ℂ) = (‖zeroProd t x‖ : ℂ) := by
    intro x
    have hr := (ofReal_re_zeroProd ht x).symm
    rw [sgn]
    conv_lhs => arg 1; rw [hr]
    conv_rhs => rw [hr]
    rw [← ofReal_mul, norm_real, Real.norm_eq_abs, mul_comm, sign_mul_self]
  have hc : c = normPow 1 (zeroProd t) := by
    have h1 : ∫ x : ℝ, zeroProd t x * (sgn t x : ℂ) = c * zeroProd t 0 := h _ hψ
    simp only [hnorm, hψ0, mul_one] at h1
    rw [integral_complex_ofReal] at h1
    simp only [normPow, Real.rpow_one]
    exact_mod_cast h1.symm
  have hext : IsExtremal 1 (zeroProd t) := by
    refine ⟨hψ, hψ0, fun f hf hf0 ↦ ?_⟩
    have h1 : ∫ x : ℝ, f x * (sgn t x : ℂ) = c * f 0 := h f hf
    rw [hf0, mul_one] at h1
    have hfi : Integrable fun x : ℝ ↦ f x := integrable_of_mem_PW_one hf
    have h2 : ‖∫ x : ℝ, f x * (sgn t x : ℂ)‖ ≤ ∫ x : ℝ, ‖f x‖ := by
      refine norm_integral_le_of_norm_le hfi.norm (.of_forall fun x ↦ ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_ofReal_sgn_le t x)
    rw [h1, norm_real, Real.norm_eq_abs] at h2
    rw [← hc]
    simpa only [normPow, Real.rpow_one] using (le_abs_self c).trans h2
  refine ⟨?_, hext⟩
  rw [C₁, hext.pointConst_eq one_pos, one_div, inv_inv, hc]

/-- The formula for the series of sines in terms of the transform of the test function. -/
private lemma sineFormula_iff : SineFormula t c ↔ ∀ g, IsTest g →
    HasSum (fun n ↦ (-1) ^ n * (fourierLaplace g (t n) - fourierLaplace g (-t n)))
      (c / 2 * deriv (fourierLaplace g) 0) := by
  have key : ∀ g, IsTest g →
      (HasSum (fun n ↦ (-1) ^ n * (fourierLaplace g (t n) - fourierLaplace g (-t n)))
        (c / 2 * deriv (fourierLaplace g) 0) ↔
      HasSum (fun n ↦ (-1) ^ (n + 1) * ∫ ξ : ℝ, (Real.sin (t n * ξ) : ℂ) * g ξ)
        (∫ ξ : ℝ, ((-(c * ξ / 4) : ℝ) : ℂ) * g ξ)) := by
    intro g hg
    have h1 : (fun n ↦ (-1) ^ n * (fourierLaplace g (t n) - fourierLaplace g (-t n))) =
        fun n ↦ (2 * I) * ((-1) ^ (n + 1) * ∫ ξ : ℝ, (Real.sin (t n * ξ) : ℂ) * g ξ) := by
      funext n
      rw [hg.fourierLaplace_sub_neg]
      ring
    have h2 : (c : ℂ) / 2 * deriv (fourierLaplace g) 0 =
        (2 * I) * ∫ ξ : ℝ, ((-(c * ξ / 4) : ℝ) : ℂ) * g ξ := by
      have h3 : ∫ ξ : ℝ, ((-(c * ξ / 4) : ℝ) : ℂ) * g ξ = -(c / 4) * ∫ ξ : ℝ, (ξ : ℂ) * g ξ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        push_cast
        ring
      rw [hg.deriv_fourierLaplace_zero, h3]
      ring
    rw [h1, h2]
    exact hasSum_mul_left_iff (mul_ne_zero two_ne_zero I_ne_zero)
  exact ⟨fun h g hg ↦ (key g hg).2 (h g hg.1 hg.2.1 hg.2.2),
    fun h g h1 h2 h3 ↦ (key g ⟨h1, h2, h3⟩).1 (h g ⟨h1, h2, h3⟩)⟩

/-- The formula for `∫ f sgn ψ_t` implies the formula for the series of sines. -/
theorem SignFormula.sineFormula (ht : IsAdmissible t) (h : SignFormula t c) : SineFormula t c := by
  refine sineFormula_iff.2 fun g hg ↦ ?_
  have h1 := hasSum_integral_deriv_fourierLaplace_mul_sgn ht hg
  have h2 : ∫ x : ℝ, deriv (fourierLaplace g) x * (sgn t x : ℂ) =
      c * deriv (fourierLaplace g) 0 := h _ (deriv_fourierLaplace_mem_PW hg)
  rw [h2] at h1
  have h3 := (summable_fourierLaplace_sub_neg ht hg).hasSum
  have h4 := TauCeti.hasSum_conditional_nat_iff.1 (h3.mul_left 2 |>.mono_left
    (SummationFilter.conditional ℕ).le_atTop)
  simp only [← mul_assoc] at h4
  have h5 := tendsto_nhds_unique (TauCeti.hasSum_conditional_nat_iff.1 h1) h4
  have h6 : (c : ℂ) / 2 * deriv (fourierLaplace g) 0 =
      ∑' n, (-1) ^ n * (fourierLaplace g (t n) - fourierLaplace g (-t n)) := by
    linear_combination h5 / 2
  rw [h6]
  exact h3

/-- The formula for the series of sines implies the formula for `∫ f sgn ψ_t` on `PW¹`. -/
theorem SineFormula.signFormula (ht : IsAdmissible t) (h : SineFormula t c) : SignFormula t c := by
  -- the formula for derivatives of test functions
  have hder : ∀ g, IsTest g → ∫ x : ℝ, deriv (fourierLaplace g) x * (sgn t x : ℂ) =
      c * deriv (fourierLaplace g) 0 := by
    intro g hg
    have h1 := TauCeti.hasSum_conditional_nat_iff.1
      (hasSum_integral_deriv_fourierLaplace_mul_sgn ht hg)
    have h2 := TauCeti.hasSum_conditional_nat_iff.1
      (((sineFormula_iff.1 h g hg).mul_left 2).mono_left (SummationFilter.conditional ℕ).le_atTop)
    simp only [← mul_assoc] at h2
    rw [tendsto_nhds_unique h1 h2]
    ring
  -- the formula for test functions
  have htest : ∀ g, IsTest g → ∫ x : ℝ, fourierLaplace g x * (sgn t x : ℂ) =
      c * fourierLaplace g 0 := by
    intro g hg
    have hstep : ∀ ε ∈ Ioc (0 : ℝ) 1,
        ∫ x : ℝ, fourierLaplace g x * (sgn t x : ℂ) = c * (1 - ε) * fourierLaplace g 0 +
          ∫ x : ℝ, fourierLaplace (fun ξ ↦ g (ξ / ε)) x * (sgn t x : ℂ) := by
      intro ε hε
      have hgε := hg.comp_div hε.1 hε.2
      obtain ⟨k, hk, hkg⟩ := (hg.sub hgε).exists_eq_mul (by simp)
      have h1 := hder k hk
      rw [hk.deriv_fourierLaplace, hkg] at h1
      simp only [hg.fourierLaplace_sub hgε, sub_mul] at h1
      rw [integral_sub (integrable_mul_sgn ht (integrable_of_mem_PW_one hg.fourierLaplace_mem_PW))
        (integrable_mul_sgn ht (integrable_of_mem_PW_one hgε.fourierLaplace_mem_PW)),
        IsTest.fourierLaplace_comp_div hε.1 0, mul_zero] at h1
      linear_combination h1
    have hlim : Tendsto (fun ε : ℝ ↦ c * (1 - ε) * fourierLaplace g 0 +
        ∫ x : ℝ, fourierLaplace (fun ξ ↦ g (ξ / ε)) x * (sgn t x : ℂ))
        (𝓝[Ioc 0 1] 0) (𝓝 (c * fourierLaplace g 0)) := by
      have h1 : Continuous fun ε : ℝ ↦ (c : ℂ) * (1 - ε) * fourierLaplace g 0 := by fun_prop
      have h2 := ((h1.tendsto 0).mono_left nhdsWithin_le_nhds).add
        (tendsto_integral_dilation ht hg)
      rwa [ofReal_zero, sub_zero, mul_one, add_zero] at h2
    have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [self_mem_nhdsWithin] with ε hε using hstep ε hε
  -- approximation
  intro f hf
  change ∫ x : ℝ, f x * (sgn t x : ℂ) = c * f 0
  obtain ⟨F, s, hF, hs, hsupp, hF0, hlim⟩ := exists_schwartz_approx le_rfl hf
  have hFn : ∀ n, ∫ x : ℝ, F n x * (sgn t x : ℂ) = c * f 0 := by
    intro n
    obtain ⟨g, hg, hgs⟩ := exists_isTest_fourierLaplace_eq (s n) (hsupp n)
    have h1 : ∀ x : ℝ, F n x = fourierLaplace g x := fun x ↦ by rw [hs, hgs]
    have h2 := h1 0
    rw [ofReal_zero, hF0] at h2
    simp only [h1]
    rw [htest g hg, h2]
  have h1 : Tendsto (fun n ↦ ∫ x : ℝ, F n x * (sgn t x : ℂ)) atTop
      (𝓝 (∫ x : ℝ, f x * (sgn t x : ℂ))) := by
    refine tendsto_integral_of_L1' _
      (.of_forall fun n ↦ integrable_mul_sgn ht (integrable_of_mem_PW_one (hF n))) ?_
    rw [ENNReal.ofReal_one] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun n ↦ eLpNorm_mono
        (((integrable_mul_sgn ht (integrable_of_mem_PW_one (hF n))).sub (integrable_mul_sgn ht
          (integrable_of_mem_PW_one hf))).aestronglyMeasurable) fun x ↦ ?_
    rw [Pi.sub_apply, ← sub_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_ofReal_sgn_le t x)
  simp only [hFn] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- The formula for `∫ f sgn ψ_t` implies the quadratic differential equation. -/
theorem SignFormula.quadraticEq (ht : IsAdmissible t) (h : SignFormula t c) : QuadraticEq t c := by
  have hd := ht.differentiable_twistedProd
  have hd' : Continuous (deriv (twistedProd t)) :=
    (hd.contDiff (n := 1)).continuous_deriv le_rfl
  have hc := hd.continuous
  have hdense : Dense {z : ℂ | z.im ≠ 0} := by
    have : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
    exact this.preimage isOpenMap_im
  have h1 : Continuous fun z : ℂ ↦ z ^ 2 * (deriv (twistedProd t) z * twistedProd t (-z) +
      deriv (twistedProd t) (-z) * twistedProd t z) := by fun_prop
  have h2 : Continuous fun z : ℂ ↦
      (c : ℂ) / 2 * (twistedProd t z * twistedProd t (-z) - 1) := by fun_prop
  intro z
  exact congrFun (Continuous.ext_on hdense h1 h2 fun z hz ↦ quadraticEq_of_im_ne_zero ht h hz) z

/-- The formula for the series of sines follows from the values of `ψ_t'` at the zeros. -/
theorem IsAdmissible.sineFormula_of_deriv (ht : IsAdmissible t) (hc : c ≠ 0)
    (h : ∀ n, deriv (zeroProd t) (t n) = (-1) ^ (n + 1) * c / (2 * t n ^ 2)) :
    SineFormula t c :=
  sineFormula_iff.2 fun _ hg ↦ hasSum_of_deriv_zeroProd ht hc h hg

/-- The quadratic differential equation implies the formula for the series of sines. -/
theorem QuadraticEq.sineFormula (ht : IsAdmissible t) (h : QuadraticEq t c) : SineFormula t c := by
  -- the equation at a zero of `Φ`
  have hΦ0 : ∀ n, twistedProd t ((-1) ^ n * t n) = 0 := fun n ↦
    (ht.twistedProd_eq_zero_iff _).2 ⟨n, rfl⟩
  have hne : ∀ n, twistedProd t (-((-1) ^ n * t n)) ≠ 0 := by
    intro n h0
    obtain ⟨m, hm⟩ := (ht.twistedProd_eq_zero_iff _).1 h0
    have h1 : -((-1) ^ n * t n) = (-1) ^ m * t m := by exact_mod_cast hm
    have h2 := congrArg abs h1
    simp only [abs_neg, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (ht.pos _)] at h2
    obtain rfl := ht.1.injective h2
    have h3 : (-1 : ℝ) ^ n * t n ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (ht.pos n).ne'
    exact h3 (by linarith)
  have heq : ∀ n, (t n : ℂ) ^ 2 * (deriv (twistedProd t) ((-1) ^ n * t n) *
      twistedProd t (-((-1) ^ n * t n))) = -(c / 2) := by
    intro n
    have h1 := h ((-1) ^ n * t n)
    rw [hΦ0, mul_zero, add_zero, zero_mul, zero_sub, mul_neg_one, mul_pow, ← pow_mul,
      pow_mul', neg_one_sq, one_pow, one_mul] at h1
    exact h1
  have hc : c ≠ 0 := by
    intro h0
    have h1 := heq 0
    rw [h0, ofReal_zero, zero_div, neg_zero] at h1
    refine mul_ne_zero (pow_ne_zero 2 (ofReal_ne_zero.2 (ht.pos 0).ne'))
      (mul_ne_zero ?_ (hne 0)) h1
    exact ht.deriv_twistedProd_ne_zero (hΦ0 0)
  refine ht.sineFormula_of_deriv hc fun n ↦ ?_
  have hd := ht.differentiable_twistedProd
  have hψ : zeroProd t = fun z ↦ twistedProd t z * twistedProd t (-z) := funext ht.zeroProd_eq
  have hψ' : ∀ w, deriv (zeroProd t) w = deriv (twistedProd t) w * twistedProd t (-w) -
      twistedProd t w * deriv (twistedProd t) (-w) := by
    intro w
    have h1 : HasDerivAt (fun z ↦ twistedProd t (-z)) (-deriv (twistedProd t) (-w)) w := by
      have h2 : DifferentiableAt ℂ (fun z ↦ twistedProd t (-z)) w :=
        (hd (-w)).comp w differentiableAt_id.neg
      rw [← deriv_comp_neg]
      exact h2.hasDerivAt
    rw [hψ]
    refine ((hd w).hasDerivAt.mul h1).deriv.trans ?_
    ring
  have h1 : deriv (zeroProd t) ((-1) ^ n * t n) = -(c / 2) / (t n : ℂ) ^ 2 := by
    rw [hψ', hΦ0, zero_mul, sub_zero, eq_div_iff (pow_ne_zero 2
      (ofReal_ne_zero.2 (ht.pos n).ne')), mul_comm]
    exact heq n
  have htn : (t n : ℂ) ≠ 0 := ofReal_ne_zero.2 (ht.pos n).ne'
  rcases neg_one_pow_eq_or ℂ n with hn | hn
  · rw [hn, one_mul] at h1
    rw [h1, pow_succ (-1 : ℂ), hn]
    field_simp
  · rw [hn, neg_one_mul] at h1
    rw [deriv_zeroProd_neg, neg_eq_iff_eq_neg] at h1
    rw [h1, pow_succ (-1 : ℂ), hn]
    field_simp

/-- The quadratic equations for `Φ` and for `A_t` at a point `z ≠ 0`. -/
private lemma expProd_iff (ht : IsAdmissible t) (z : ℂ) (hz : z ≠ 0) :
    deriv (expProd t) z * expProd t (-z) + deriv (expProd t) (-z) * expProd t z =
        -1 / (2 * C₁ * z ^ 2) ↔
      z ^ 2 * (deriv (twistedProd t) z * twistedProd t (-z) +
        deriv (twistedProd t) (-z) * twistedProd t z) =
          ((1 / C₁ : ℝ) : ℂ) / 2 * (twistedProd t z * twistedProd t (-z) - 1) := by
  have hd := ht.differentiable_twistedProd
  have hC : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 C₁_pos.ne'
  have hA : ∀ w : ℂ, w ≠ 0 → deriv (expProd t) w = cexp (1 / (4 * C₁ * w)) *
      (deriv (twistedProd t) w - twistedProd t w / (4 * C₁ * w ^ 2)) := by
    intro w hw
    have h1 : HasDerivAt (fun z : ℂ ↦ 1 / (4 * C₁ * z)) (-(1 / (4 * C₁ * w ^ 2))) w := by
      have h2 := (hasDerivAt_inv hw).const_mul (1 / (4 * (C₁ : ℂ)))
      have e : (fun z : ℂ ↦ 1 / (4 * C₁ * z)) = fun z ↦ 1 / (4 * (C₁ : ℂ)) * z⁻¹ := by
        funext z
        simp only [one_div, mul_inv]
      rw [e]
      refine h2.congr_deriv ?_
      simp only [one_div, mul_inv]
      ring
    have h3 := h1.cexp.mul (hd w).hasDerivAt
    refine h3.deriv.trans ?_
    ring
  have hexp : cexp (1 / (4 * C₁ * z)) * cexp (1 / (4 * C₁ * -z)) = 1 := by
    rw [← Complex.exp_add, mul_neg, div_neg, add_neg_cancel, Complex.exp_zero]
  have h1 : deriv (expProd t) z * expProd t (-z) + deriv (expProd t) (-z) * expProd t z =
      deriv (twistedProd t) z * twistedProd t (-z) +
        deriv (twistedProd t) (-z) * twistedProd t z -
        twistedProd t z * twistedProd t (-z) / (2 * C₁ * z ^ 2) := by
    rw [hA z hz, hA (-z) (neg_ne_zero.2 hz), neg_sq]
    unfold expProd
    linear_combination (deriv (twistedProd t) z * twistedProd t (-z) +
      deriv (twistedProd t) (-z) * twistedProd t z -
      twistedProd t z * twistedProd t (-z) / (2 * C₁ * z ^ 2)) * hexp
  rw [h1, ofReal_div, ofReal_one, ← sub_eq_zero]
  conv_rhs => rw [← sub_eq_zero]
  set Q := deriv (twistedProd t) z * twistedProd t (-z) +
    deriv (twistedProd t) (-z) * twistedProd t z
  set P := twistedProd t z * twistedProd t (-z)
  have e : z ^ 2 * Q - 1 / C₁ / 2 * (P - 1) =
      z ^ 2 * (Q - P / (2 * C₁ * z ^ 2) - -1 / (2 * C₁ * z ^ 2)) := by
    field_simp
    ring
  rw [e, mul_eq_zero, or_iff_right (pow_ne_zero 2 hz)]

/-- The quadratic equation in terms of `A_t`, for `c = 1/𝒞₁`. -/
theorem IsAdmissible.quadraticEq_iff_expProd (ht : IsAdmissible t) :
    QuadraticEq t (1 / C₁) ↔ ∀ z : ℂ, z ≠ 0 →
      deriv (expProd t) z * expProd t (-z) + deriv (expProd t) (-z) * expProd t z =
        -1 / (2 * C₁ * z ^ 2) := by
  constructor
  · intro h z hz
    exact (expProd_iff ht z hz).2 (h z)
  · intro h z
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · exact (expProd_iff ht z hz).1 (h z hz)

/-- The quadratic equation in terms of `Θ_t`, for `c = 1/𝒞₁`. -/
theorem IsAdmissible.quadraticEq_iff_theta (ht : IsAdmissible t) :
    QuadraticEq t (1 / C₁) ↔ ∀ z : ℂ, z ≠ 0 → zeroProd t z ≠ 0 →
      zeroProd t z * theta t z = -1 / (4 * C₁ * z) := by
  rw [ht.quadraticEq_iff_expProd]
  have hC : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 C₁_pos.ne'
  have key : ∀ z : ℂ, z ≠ 0 → zeroProd t z ≠ 0 →
      (deriv (expProd t) z * expProd t (-z) + deriv (expProd t) (-z) * expProd t z =
        -1 / (2 * C₁ * z ^ 2) ↔ zeroProd t z * theta t z = -1 / (4 * C₁ * z)) := by
    intro z hz hψ
    have hA := ht.zeroProd_eq_expProd_mul z
    have h1 : expProd t z ≠ 0 := left_ne_zero_of_mul (hA ▸ hψ)
    have h2 : expProd t (-z) ≠ 0 := right_ne_zero_of_mul (hA ▸ hψ)
    have h3 : zeroProd t z * theta t z = z / 2 *
        (deriv (expProd t) z * expProd t (-z) + deriv (expProd t) (-z) * expProd t z) := by
      rw [ht.theta_eq hz hψ, hA]
      field_simp
    have h4 : (-1 : ℂ) / (4 * C₁ * z) = z / 2 * (-1 / (2 * C₁ * z ^ 2)) := by
      field_simp
      ring
    rw [h3, h4]
    exact (mul_right_inj' (div_ne_zero hz two_ne_zero)).symm
  constructor
  · intro h z hz hψ
    exact (key z hz hψ).1 (h z hz)
  · intro h
    refine (ht.quadraticEq_iff_expProd).1 fun z ↦ ?_
    have hd := ht.differentiable_twistedProd
    have hd' : Continuous (deriv (twistedProd t)) :=
      (hd.contDiff (n := 1)).continuous_deriv le_rfl
    have hc := hd.continuous
    set Z : Set ℂ := insert 0 (range (fun n ↦ (t n : ℂ)) ∪ range (fun n ↦ -(t n : ℂ)))
    have hZc : Z.Countable := ((countable_range _).union (countable_range _)).insert 0
    have h1 : Continuous fun z : ℂ ↦ z ^ 2 * (deriv (twistedProd t) z * twistedProd t (-z) +
        deriv (twistedProd t) (-z) * twistedProd t z) := by fun_prop
    have h2 : Continuous fun z : ℂ ↦
        ((1 / C₁ : ℝ) : ℂ) / 2 * (twistedProd t z * twistedProd t (-z) - 1) := by fun_prop
    refine congrFun (Continuous.ext_on (hZc.dense_compl ℝ) h1 h2 fun w hw ↦ ?_) z
    have hw0 : w ≠ 0 := fun h0 ↦ hw (h0 ▸ mem_insert _ _)
    have hψ : zeroProd t w ≠ 0 := by
      intro h0
      obtain ⟨n, h3 | h3⟩ := (ht.isZeroSeq_zeroProd.2.2.2 w).1 h0
      · exact hw (mem_insert_of_mem _ (Or.inl ⟨n, h3.symm⟩))
      · exact hw (mem_insert_of_mem _ (Or.inr ⟨n, h3.symm⟩))
    exact (expProd_iff ht w hw0).1 ((key w hw0 hψ).2 (h w hw0 hψ))

section Main

variable {φ : ℂ → ℂ} {τ : ℕ → ℝ}

/-- The zeros of `φ₁` satisfy the series of sines. -/
private lemma sineFormula_of_isExtremal (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    SineFormula τ (1 / C₁) := by
  have ht := isAdmissible_of_isExtremal hφ hτ
  have h : IsExtremal 1 (zeroProd τ) := by rwa [zeroProd_eq_of_isExtremal hφ hτ]
  exact (signFormula_of_isExtremal h).sineFormula ht

/-- Only the zeros of `φ₁` satisfy the series of sines. -/
private lemma eq_of_sineFormula (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (ht : IsAdmissible t)
    (h : SineFormula t c) : t = τ := by
  have h1 := ((h.signFormula ht).isExtremal ht).2
  obtain rfl := hφ.unique le_rfl h1
  exact isZeroSeq_unique ht.isZeroSeq_zeroProd hτ

/-- The zeros of `φ₁` satisfy the quadratic equation. -/
theorem quadraticEq_of_isExtremal (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    QuadraticEq τ (1 / C₁) := by
  have ht := isAdmissible_of_isExtremal hφ hτ
  have h : IsExtremal 1 (zeroProd τ) := by rwa [zeroProd_eq_of_isExtremal hφ hτ]
  exact (signFormula_of_isExtremal h).quadraticEq ht

/-- Let `t` be an admissible sequence. Then `t = τ` if and only if
`∑ (-1)^n sin(t_n ξ) = -ξ/(4 𝒞₁)` for `-π < ξ < π` in the sense of distributions. -/
theorem eq_iff_sineFormula (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (ht : IsAdmissible t) :
    t = τ ↔ ∀ g : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ Ioo (-Real.pi) Real.pi →
        HasSum (fun n ↦ (-1) ^ (n + 1) * ∫ ξ : ℝ, (Real.sin (t n * ξ) : ℂ) * g ξ)
          (∫ ξ : ℝ, ((-(ξ / (4 * C₁)) : ℝ) : ℂ) * g ξ) := by
  have e : (∀ g : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ Ioo (-Real.pi) Real.pi →
        HasSum (fun n ↦ (-1) ^ (n + 1) * ∫ ξ : ℝ, (Real.sin (t n * ξ) : ℂ) * g ξ)
          (∫ ξ : ℝ, ((-(ξ / (4 * C₁)) : ℝ) : ℂ) * g ξ)) ↔ SineFormula t (1 / C₁) := by
    have h1 : ∀ ξ : ℝ, ξ / (4 * C₁) = 1 / C₁ * ξ / 4 := fun ξ ↦ by ring
    simp only [SineFormula, h1]
  rw [e]
  constructor
  · rintro rfl
    exact sineFormula_of_isExtremal hφ hτ
  · exact eq_of_sineFormula hφ hτ ht

/-- `eq_iff_sineFormula` is false without the condition that `t` increases, for positive `t_n` with
`(n + 1/2 - t_n)` in `ℓ²`: exchange `τ_1` and `τ_3`. The functions `Φ`, `ψ_t`, `Θ_t`, `A_t` do not
change, so the other two characterizations are false too. -/
theorem exists_sineFormula_not_strictMono (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Memℓp (fun n ↦ node n - t n) 2 ∧ t ≠ τ ∧
      SineFormula t (1 / C₁) ∧ twistedProd t = twistedProd τ := by
  have ht := isAdmissible_of_isExtremal hφ hτ
  set σ : Equiv.Perm ℕ := Equiv.swap 0 2 with hσ
  have hfix : ∀ n, 3 ≤ n → σ n = n := fun n hn ↦
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hpar : ∀ (R : Type) [Monoid R] [HasDistribNeg R] (n : ℕ),
      (-1 : R) ^ (σ n + 1) = (-1) ^ (n + 1) := by
    intro R _ _ n
    rcases eq_or_ne n 0 with rfl | h0
    · rw [hσ, Equiv.swap_apply_left, pow_succ, neg_one_sq, one_mul, zero_add, pow_one]
    rcases eq_or_ne n 2 with rfl | h2
    · rw [hσ, Equiv.swap_apply_right, pow_succ (-1 : R) 2, neg_one_sq, one_mul, zero_add, pow_one]
    rw [hσ, Equiv.swap_apply_of_ne_of_ne h0 h2]
  refine ⟨τ ∘ σ, fun n ↦ ht.pos _, ?_, ?_, ?_, ?_⟩
  · refine (memℓp_gen_iff (by norm_num)).2 (((memℓp_gen_iff (by norm_num)).1 ht.2.2).congr_cofinite
      ?_)
    rw [Filter.EventuallyEq, Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 3] with n hn
    rw [Function.comp_apply, hfix n hn]
  · intro h
    have h1 := congrFun h 0
    rw [Function.comp_apply, hσ, Equiv.swap_apply_left] at h1
    exact (ht.1 two_pos).ne' h1
  · intro g h1 h2 h3
    have h := sineFormula_of_isExtremal hφ hτ g h1 h2 h3
    rw [← σ.hasSum_iff] at h
    simpa only [Function.comp_def, hpar ℂ] using h
  · funext z
    refine (TauCeti.hasProd_conditional_nat_iff.2 ?_).tprod_eq
    refine (TauCeti.hasProd_conditional_nat_iff.1 (ht.hasProd_twistedProd z)).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with N hN
    refine (Finset.prod_equiv σ (fun n ↦ ?_) fun n _ ↦ ?_).symm
    · simp only [Finset.mem_range]
      rcases lt_or_ge n 3 with h | h
      · have : σ n < 3 := by
          rcases eq_or_ne n 0 with rfl | h0
          · rw [hσ, Equiv.swap_apply_left]; omega
          rcases eq_or_ne n 2 with rfl | h2
          · rw [hσ, Equiv.swap_apply_right]; omega
          rwa [hσ, Equiv.swap_apply_of_ne_of_ne h0 h2]
        omega
      · rw [hfix n h]
    · rw [Function.comp_apply, hpar ℂ]

/-- `t = τ` if and only if `ψ_t(z) Θ_t(z) = -1/(4 𝒞₁ z)`. -/
theorem eq_iff_zeroProd_mul_theta (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ)
    (ht : IsAdmissible t) : t = τ ↔ ∀ z : ℂ, z ≠ 0 → zeroProd t z ≠ 0 →
      zeroProd t z * theta t z = -1 / (4 * C₁ * z) := by
  rw [← ht.quadraticEq_iff_theta]
  constructor
  · rintro rfl
    exact quadraticEq_of_isExtremal hφ hτ
  · exact fun h ↦ eq_of_sineFormula hφ hτ ht (h.sineFormula ht)

/-- `t = τ` if and only if
`A_t'(z) A_t(-z) + A_t'(-z) A_t(z) = -1/(2 𝒞₁ z²)`. -/
theorem eq_iff_quadratic (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (ht : IsAdmissible t) :
    t = τ ↔ ∀ z : ℂ, z ≠ 0 →
      deriv (expProd t) z * expProd t (-z) + deriv (expProd t) (-z) * expProd t z =
        -1 / (2 * C₁ * z ^ 2) := by
  rw [← ht.quadraticEq_iff_expProd]
  constructor
  · rintro rfl
    exact quadraticEq_of_isExtremal hφ hτ
  · exact fun h ↦ eq_of_sineFormula hφ hτ ht (h.sineFormula ht)

end Main

end HBFunction
