/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Auxiliary lemmas for the condition on `κ_±`
-/

@[expose] public section

open Complex Filter Set Topology

namespace HBFunction

/-- All the zeros of `f` are simple. -/
def SimpleZeros (f : ℂ → ℂ) : Prop := ∀ z, f z = 0 → deriv f z ≠ 0

/-- A product of functions with simple zeros and no common zero has simple zeros. -/
theorem SimpleZeros.mul {f g : ℂ → ℂ} (hf : SimpleZeros f) (hg : SimpleZeros g)
    (df : Differentiable ℂ f) (dg : Differentiable ℂ g) (h : ∀ z, f z = 0 → g z ≠ 0) :
    SimpleZeros fun z ↦ f z * g z := by
  intro z hz
  rw [deriv_fun_mul (df z) (dg z)]
  rcases mul_eq_zero.1 hz with h0 | h0
  · rw [h0, zero_mul, add_zero]
    exact mul_ne_zero (hf z h0) (h z h0)
  · rw [h0, mul_zero, zero_add]
    exact mul_ne_zero (fun h1 ↦ h z h1 h0) (hg z h0)

/-- The finite product `∏ (1 - z² / c_i²)`. -/
noncomputable def evenPoly {k : ℕ} (c : Fin k → ℝ) (z : ℂ) : ℂ := ∏ i, (1 - z ^ 2 / (c i : ℂ) ^ 2)

theorem differentiable_evenPoly {k : ℕ} (c : Fin k → ℝ) : Differentiable ℂ (evenPoly c) := by
  unfold evenPoly
  fun_prop

theorem evenPoly_zero {k : ℕ} (c : Fin k → ℝ) : evenPoly c 0 = 1 := by simp [evenPoly]

theorem evenPoly_eq_zero_iff {k : ℕ} {c : Fin k → ℝ} (hc : ∀ i, 0 < c i) (z : ℂ) :
    evenPoly c z = 0 ↔ ∃ i, z = c i ∨ z = -c i := by
  rw [evenPoly, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and]
  refine exists_congr fun i ↦ ?_
  have hci : (c i : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.2 (hc i).ne')
  rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hci, sq_eq_sq_iff_eq_or_eq_neg]

theorem simpleZeros_evenPoly {k : ℕ} {c : Fin k → ℝ} (hc : ∀ i, 0 < c i)
    (hinj : Function.Injective c) : SimpleZeros (evenPoly c) := by
  have hfac : ∀ i, SimpleZeros fun z : ℂ ↦ 1 - z ^ 2 / (c i : ℂ) ^ 2 := by
    intro i z hz
    have hci : (c i : ℂ) ≠ 0 := ofReal_ne_zero.2 (hc i).ne'
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
    rw [deriv_const_sub, deriv_div_const, (hasDerivAt_pow 2 z).deriv]
    simp [hz0, hci]
  suffices ∀ s : Finset (Fin k), SimpleZeros fun z ↦ ∏ i ∈ s, (1 - z ^ 2 / (c i : ℂ) ^ 2) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => intro z hz; simp at hz
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    refine (hfac i).mul ih (by fun_prop) (by fun_prop) fun z hz h ↦ ?_
    obtain ⟨j, hj, h⟩ := Finset.prod_eq_zero_iff.1 h
    have e : (c i : ℂ) ^ 2 = (c j : ℂ) ^ 2 := by
      have hci : (c i : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.2 (hc i).ne')
      have hcj : (c j : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.2 (hc j).ne')
      rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hci] at hz
      rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hcj] at h
      rw [← hz, h]
    have : c i = c j := by
      have e' : c i ^ 2 = c j ^ 2 := by exact_mod_cast e
      exact (sq_eq_sq₀ (hc i).le (hc j).le).1 e'
    exact hi (hinj this ▸ hj)

/-- Two entire functions with the same zeros, all simple, differ by an entire factor without
zeros. -/
theorem exists_eq_mul_of_simpleZeros {g h : ℂ → ℂ} (dg : Differentiable ℂ g)
    (dh : Differentiable ℂ h) (sg : SimpleZeros g) (sh : SimpleZeros h)
    (hz : ∀ z, g z = 0 ↔ h z = 0) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ (∀ z, Q z ≠ 0) ∧ ∀ z, g z = Q z * h z := by
  classical
  let Q : ℂ → ℂ := fun z ↦ if h z = 0 then deriv g z / deriv h z else g z / h z
  refine ⟨Q, fun z0 ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · by_cases h0 : h z0 = 0
    · have g0 := (hz z0).2 h0
      have hd : ∀ {u : ℂ → ℂ}, Differentiable ℂ u → DifferentiableAt ℂ (dslope u z0) z0 :=
        fun du ↦ ((differentiableOn_dslope univ_mem).2 du.differentiableOn).differentiableAt
          univ_mem
      have h1 : dslope h z0 z0 ≠ 0 := by simpa using sh z0 h0
      refine ((hd dg).div (hd dh) h1).congr_of_eventuallyEq ?_
      have hne : ∀ᶠ z in 𝓝 z0, z ≠ z0 → h z ≠ 0 := by
        have := (dh z0).hasDerivAt.eventually_ne (sh z0 h0) (c := 0)
        exact eventually_nhdsWithin_iff.1 this
      filter_upwards [hne] with z hz1
      rcases eq_or_ne z z0 with rfl | hzz
      · simp [Q, h0]
      · have e : ∀ {u : ℂ → ℂ}, u z0 = 0 → dslope u z0 z = u z / (z - z0) := fun hu ↦ by
          rw [dslope_of_ne _ hzz, slope_def_field, hu, sub_zero]
        simp only [Q, ite_eq_right (hz1 hzz), Pi.div_apply, e g0, e h0]
        rw [div_div_div_cancel_right₀ (sub_ne_zero.2 hzz)]
    · refine ((dg z0).div (dh z0) h0).congr_of_eventuallyEq ?_
      filter_upwards [(dh z0).continuousAt.eventually_ne h0] with z hz1
      simp [Q, hz1]
  · by_cases h0 : h z = 0
    · simp only [Q, ite_eq_left h0]
      exact div_ne_zero (sg z ((hz z).2 h0)) (sh z h0)
    · simp only [Q, ite_eq_right h0]
      exact div_ne_zero (mt (hz z).1 h0) h0
  · by_cases h0 : h z = 0
    · rw [h0, mul_zero, (hz z).2 h0]
    · simp only [Q, ite_eq_right h0, div_mul_cancel₀ _ h0]

/-- Cauchy's estimate on the circles of integer radius. -/
private theorem norm_iteratedDeriv_le_circle {Q : ℂ → ℂ} (dQ : Differentiable ℂ Q) (n : ℕ)
    {R C : ℝ} (hR : 0 < R) (h : ∀ z : ℂ, ‖z‖ = R → ‖Q z‖ ≤ C) :
    ‖iteratedDeriv n Q 0‖ ≤ n.factorial * C / R ^ n :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR dQ.diffContOnCl
    fun z hz ↦ h z (by simpa using hz)

/-- An entire function without zeros, of polynomial growth on the circles `|z| = N`, is constant. -/
theorem eq_const_of_growth {Q : ℂ → ℂ} (dQ : Differentiable ℂ Q) (h0 : ∀ z, Q z ≠ 0) {K : ℝ}
    {d N0 : ℕ} (h : ∀ N : ℕ, N0 ≤ N → ∀ z : ℂ, ‖z‖ = N → ‖Q z‖ ≤ K * (N : ℝ) ^ d) (z : ℂ) :
    Q z = Q 0 := by
  have hD : ∀ n, d < n → iteratedDeriv n Q 0 = 0 := by
    intro n hn
    have hlim : Tendsto (fun N : ℕ ↦ (n.factorial * K) * ((N : ℝ) ^ (n - d))⁻¹) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop (α := ℝ) (n := n - d) (by lia)).comp
        tendsto_natCast_atTop_atTop
      simpa using this.inv_tendsto_atTop.const_mul (n.factorial * K)
    refine norm_le_zero_iff.1 (ge_of_tendsto hlim ?_)
    filter_upwards [eventually_ge_atTop N0, eventually_gt_atTop 0] with N hN hN0
    have hR : (0 : ℝ) < N := Nat.cast_pos.2 hN0
    refine (norm_iteratedDeriv_le_circle dQ n hR (h N hN)).trans_eq ?_
    rw [pow_sub₀ _ hR.ne' hn.le]
    field_simp
  let p : Polynomial ℂ := ∑ n ∈ Finset.range (d + 1),
    Polynomial.C ((n.factorial : ℂ)⁻¹ * iteratedDeriv n Q 0) * Polynomial.X ^ n
  have hp : ∀ w, p.eval w = Q w := by
    intro w
    rw [← Complex.taylorSeries_eq_of_entire' 0 w dQ, tsum_eq_sum (s := Finset.range (d + 1))]
    · simp [p, Polynomial.eval_finsetSum]
    · intro n hn
      rw [hD n (by simpa using hn), mul_zero, zero_mul]
  have hdeg : p.degree ≤ 0 := by
    by_contra hc
    obtain ⟨w, hw⟩ := Complex.exists_root (not_le.1 hc)
    exact h0 w (hp w ▸ hw)
  rw [← hp, ← hp 0, Polynomial.eq_C_of_degree_le_zero hdeg]
  simp

/-- An entire function that tends to zero on the circles `|z| = N` vanishes at `0`. -/
theorem apply_zero_eq_zero_of_growth {Q : ℂ → ℂ} (dQ : Differentiable ℂ Q) {K : ℝ} {d N0 : ℕ}
    (hd : d ≠ 0) (h : ∀ N : ℕ, N0 ≤ N → ∀ z : ℂ, ‖z‖ = N → ‖Q z‖ ≤ K / (N : ℝ) ^ d) :
    Q 0 = 0 := by
  have hlim : Tendsto (fun N : ℕ ↦ K / (N : ℝ) ^ d) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (α := ℝ) hd).comp tendsto_natCast_atTop_atTop).const_div_atTop K
  refine norm_le_zero_iff.1 (ge_of_tendsto hlim ?_)
  filter_upwards [eventually_ge_atTop N0, eventually_gt_atTop 0] with N hN hN0
  have hR : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  simpa using norm_iteratedDeriv_le_circle dQ 0 hR (h N hN)

/-- `h` behaves like `2 r cos (π x / 2 + φ)`, with its derivative. -/
def CosLike (h : ℝ → ℝ) (r φ C : ℝ) : Prop :=
  ∀ x : ℝ, 1 ≤ x → |h x - 2 * r * Real.cos (Real.pi * x / 2 + φ)| ≤ C / x ∧
    ∃ d : ℝ, HasDerivAt h d x ∧ |d + Real.pi * r * Real.sin (Real.pi * x / 2 + φ)| ≤ C / x

private theorem le_abs_sin_half {δ : ℝ} (hδ : |δ| ≤ 1) : |δ| ≤ |Real.sin (Real.pi * δ / 2)| := by
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ Real.sin (Real.pi * t / 2) := by
    intro t h0 h1
    have := Real.mul_le_sin (x := Real.pi * t / 2) (by positivity)
      (by nlinarith [Real.pi_pos])
    refine le_of_eq_of_le ?_ this
    field_simp
  rcases le_total 0 δ with h | h
  · rw [abs_of_nonneg h] at hδ ⊢
    exact (key δ h hδ).trans (le_abs_self _)
  · rw [abs_of_nonpos h] at hδ ⊢
    refine (key (-δ) (by linarith) hδ).trans ?_
    rw [mul_neg, neg_div, Real.sin_neg]
    exact neg_le_abs _

private theorem half_le_cos_half {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    1 / 2 ≤ Real.cos (Real.pi * δ / 2) := by
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  have h : |Real.pi * δ / 2| = Real.pi * |δ| / 2 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  rw [h]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · linarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- The zeros of two functions that behave like cosines in opposite phases: for each large `N`
exactly one of them vanishes, once, in `[N, N + 1)`, within `O(1/N)` of `N + 1/2`. -/
theorem exists_zeros_of_cosLike {h : ℕ → ℝ → ℝ} {r C : ℝ} {φ : ℕ → ℝ} (hr : r ≠ 0)
    (hcos : ∀ N : ℕ, CosLike (h N) r (φ N) C)
    (hphase : ∀ (N : ℕ) (δ : ℝ),
      |Real.cos (Real.pi * (N + 1 / 2 + δ) / 2 + φ N)| = |Real.sin (Real.pi * δ / 2)| ∧
      |Real.sin (Real.pi * (N + 1 / 2 + δ) / 2 + φ N)| = |Real.cos (Real.pi * δ / 2)| ∧
      |Real.cos (Real.pi * (N + 1 / 2 + δ) / 2 + φ (N + 1))| = |Real.cos (Real.pi * δ / 2)|) :
    ∃ (K : ℝ) (N0 : ℕ) (z : ℕ → ℝ), 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      z N ∈ Ico (N : ℝ) (N + 1) ∧ |z N - (N + 1 / 2)| ≤ K / N ∧
      ∀ x ∈ Ico (N : ℝ) (N + 1), h N x = 0 ∨ h (N + 1) x = 0 ↔ x = z N := by
  have hr' : 0 < |r| := abs_pos.2 hr
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hcos 0 1 le_rfl).1
    simpa using this
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * C / |r| + 4 * C + 1)
  have hdiv : 0 ≤ 4 * C / |r| := by positivity
  have hN1 : 1 ≤ N0 := by
    have : (1 : ℝ) < N0 := by linarith
    exact_mod_cast this.le
  have hsmall : ∀ N : ℕ, N0 ≤ N → ∀ x : ℝ, N ≤ x → 1 ≤ x ∧ C / x < |r| / 2 ∧ C / x ≤ 1 / 4 := by
    intro N hN x hx
    have hx' : 4 * C / |r| + 4 * C + 1 < x :=
      hN0.trans_le ((Nat.cast_le.2 hN).trans hx)
    have hx0 : 0 < x := by linarith
    refine ⟨by linarith, ?_, ?_⟩
    · have h1 : 4 * C / |r| < x := by linarith
      rw [div_lt_iff₀ hr'] at h1
      rw [div_lt_iff₀ hx0]
      nlinarith
    · rw [div_le_iff₀ hx0]
      linarith
  have main : ∀ N : ℕ, N0 ≤ N → ∃ y ∈ Ico (N : ℝ) (N + 1),
      |y - (N + 1 / 2)| ≤ C / (2 * |r|) * (1 / N) ∧
      ∀ x ∈ Ico (N : ℝ) (N + 1), h N x = 0 ∨ h (N + 1) x = 0 ↔ x = y := by
    intro N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (hN1.trans hN)
    -- the zeros of `h N` in the interval
    have hloc : ∀ x ∈ Icc (N : ℝ) (N + 1), h N x = 0 → |x - (N + 1 / 2)| ≤ C / (2 * |r|) / x := by
      intro x hx h0
      have hs := hsmall N hN x hx.1
      have hb := (hcos N x hs.1).1
      rw [h0, zero_sub, abs_neg, abs_mul, abs_mul, abs_two] at hb
      have hx' : x = N + 1 / 2 + (x - (N + 1 / 2)) := by ring
      rw [hx', (hphase N _).1, ← hx'] at hb
      have hδ : |x - (N + 1 / 2)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2]
      have := (mul_le_mul_of_nonneg_left (le_abs_sin_half hδ)
        (by positivity : 0 ≤ 2 * |r|)).trans hb
      rw [div_div, mul_comm (2 * |r|), ← div_div, le_div_iff₀ (by positivity), mul_comm]
      exact this
    have hother : ∀ x ∈ Ico (N : ℝ) (N + 1), h (N + 1) x ≠ 0 := by
      intro x hx h0
      have hs := hsmall N hN x hx.1
      have hb := (hcos (N + 1) x hs.1).1
      rw [h0, zero_sub, abs_neg, abs_mul, abs_mul, abs_two] at hb
      have hx' : x = N + 1 / 2 + (x - (N + 1 / 2)) := by ring
      rw [hx', (hphase N _).2.2, ← hx'] at hb
      have hδ : |x - (N + 1 / 2)| ≤ 1 / 2 := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2]
      have h1 := (half_le_cos_half hδ).trans (le_abs_self _)
      have := (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * |r|)).trans hb
      linarith [hs.2.1]
    -- the sign at the two ends
    have hend : ∀ x ∈ Icc (N : ℝ) (N + 1), |x - (N + 1 / 2)| = 1 / 2 → h N x ≠ 0 := by
      intro x hx he h0
      have h1 := hloc x hx h0
      have hs := hsmall N hN x hx.1
      rw [he, div_div, mul_comm, ← div_div] at h1
      have h2 : C / x / (2 * |r|) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [hs.2.1]
      linarith
    have hderiv : ∀ x : ℝ, N ≤ x → HasDerivAt (h N) (deriv (h N) x) x := by
      intro x hx
      obtain ⟨d, hd, -⟩ := (hcos N x (hsmall N hN x hx).1).2
      exact hd.differentiableAt.hasDerivAt
    have hcont : ContinuousOn (h N) (Icc (N : ℝ) (N + 1)) := fun x hx ↦
      (hderiv x hx.1).continuousAt.continuousWithinAt
    -- existence
    have hsgn : h N N * h N (N + 1) < 0 := by
      have hval : ∀ δ : ℝ, |δ| = 1 / 2 → ∀ x : ℝ, x = N + 1 / 2 + δ → N ≤ x →
          |h N x - 2 * r * Real.cos (Real.pi * x / 2 + φ N)| <
            |2 * r * Real.cos (Real.pi * x / 2 + φ N)| := by
        intro δ hδ x hx hNx
        have hs := hsmall N hN x hNx
        refine (hcos N x hs.1).1.trans_lt (hs.2.1.trans_le ?_)
        rw [abs_mul, abs_mul, abs_two, hx, (hphase N δ).1]
        have := le_abs_sin_half (δ := δ) (by rw [hδ]; norm_num)
        rw [hδ] at this
        nlinarith
      have h1 := hval (-(1 / 2)) (by norm_num) N (by ring) le_rfl
      have h2 := hval (1 / 2) (by norm_num) (N + 1) (by ring) (by linarith)
      have hopp : Real.cos (Real.pi * (N + 1) / 2 + φ N) *
          Real.cos (Real.pi * N / 2 + φ N) < 0 := by
        set θ := Real.pi * (N + 1 / 2) / 2 + φ N with hθ
        have e1 : Real.pi * (N + 1) / 2 + φ N = θ + Real.pi / 4 := by rw [hθ]; ring
        have e2 : Real.pi * N / 2 + φ N = θ - Real.pi / 4 := by rw [hθ]; ring
        have hθ0 : Real.cos θ = 0 := by
          have := (hphase N 0).1
          simpa [hθ] using this
        have hθ1 : Real.sin θ ^ 2 = 1 := by
          have := Real.sin_sq_add_cos_sq θ
          rw [hθ0] at this
          simpa using this
        have h2' : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        rw [e1, e2, Real.cos_add, Real.cos_sub, hθ0, Real.cos_pi_div_four,
          Real.sin_pi_div_four]
        nlinarith
      have hr2 : 0 < r ^ 2 := by positivity
      have hprod : 2 * r * Real.cos (Real.pi * N / 2 + φ N) *
          (2 * r * Real.cos (Real.pi * (N + 1) / 2 + φ N)) < 0 := by
        have := mul_neg_of_pos_of_neg hr2 hopp
        nlinarith
      have same : ∀ u v : ℝ, |u - v| < |v| → 0 < u * v := by
        intro u v huv
        have := sq_lt_sq.2 huv
        nlinarith [sq_nonneg u]
      have p1 := same _ _ h1
      have p2 := same _ _ h2
      by_contra hc
      rw [not_lt] at hc
      have := mul_pos p1 p2
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hc hprod.le]
    have hle : (N : ℝ) ≤ N + 1 := by linarith
    obtain ⟨y, hy, hy0⟩ : ∃ y ∈ Icc (N : ℝ) (N + 1), h N y = 0 := by
      have h0 : (0 : ℝ) ∈ uIcc (h N N) (h N (N + 1)) := by
        rcases mul_neg_iff.1 hsgn with ⟨a, b⟩ | ⟨a, b⟩
        · exact mem_uIcc.2 (Or.inr ⟨b.le, a.le⟩)
        · exact mem_uIcc.2 (Or.inl ⟨a.le, b.le⟩)
      rw [← uIcc_of_le hle] at hcont ⊢
      exact intermediate_value_uIcc hcont h0
    have hy' : y ∈ Ico (N : ℝ) (N + 1) := by
      refine ⟨hy.1, hy.2.lt_of_ne fun e ↦ hend y hy ?_ hy0⟩
      rw [e, show (N : ℝ) + 1 - (N + 1 / 2) = 1 / 2 by ring, abs_of_pos (by norm_num)]
    have hyloc := hloc y hy hy0
    refine ⟨y, hy', hyloc.trans ?_, fun x hx ↦ ⟨fun h0 ↦ ?_, fun e ↦ Or.inl (e ▸ hy0)⟩⟩
    · rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) hNpos hy.1
    · have hx0 : h N x = 0 := h0.resolve_right (hother x hx)
      -- uniqueness: the derivative does not vanish near `N + 1 / 2`
      have hnear : ∀ w ∈ Icc (N : ℝ) (N + 1), h N w = 0 → w ∈ Icc (N + 1 / 4 : ℝ) (N + 3 / 4) := by
        intro w hw hw0
        have h1 := hloc w hw hw0
        have hs := hsmall N hN w hw.1
        rw [div_div, mul_comm, ← div_div] at h1
        have h2 : C / w / (2 * |r|) ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity)]
          linarith [hs.2.1]
        have := abs_le.1 (h1.trans h2)
        constructor <;> linarith [this.1, this.2]
      have hinj : InjOn (h N) (Icc (N + 1 / 4 : ℝ) (N + 3 / 4)) := by
        have hsub : ∀ w ∈ Icc (N + 1 / 4 : ℝ) (N + 3 / 4), N ≤ w := fun w hw ↦ by
          linarith [hw.1]
        intro u hu v hv huv
        by_contra hne
        wlog hlt : u < v generalizing u v
        · exact this hv hu huv.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
        obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hlt
          (fun w hw ↦ (hderiv w ((hsub u hu).trans hw.1)).continuousAt.continuousWithinAt) huv
        have hcI : c ∈ Icc (N + 1 / 4 : ℝ) (N + 3 / 4) :=
          ⟨hu.1.trans hc.1.le, hc.2.le.trans hv.2⟩
        have hs := hsmall N hN c (hsub c hcI)
        obtain ⟨d, hd, hdb⟩ := (hcos N c hs.1).2
        rw [hd.deriv] at hc0
        rw [hc0, zero_add, abs_mul, abs_mul, abs_of_pos Real.pi_pos] at hdb
        have hc' : c = N + 1 / 2 + (c - (N + 1 / 2)) := by ring
        rw [hc', (hphase N _).2.1, ← hc'] at hdb
        have hδ : |c - (N + 1 / 2)| ≤ 1 / 2 := by
          rw [abs_le]
          constructor <;> linarith [hcI.1, hcI.2]
        have h1 := (half_le_cos_half hδ).trans (le_abs_self _)
        have h2 := (mul_le_mul_of_nonneg_left h1
          (by positivity : 0 ≤ Real.pi * |r|)).trans hdb
        have h3 : 2 * |r| ≤ Real.pi * |r| :=
          mul_le_mul_of_nonneg_right Real.two_le_pi hr'.le
        linarith [hs.2.1]
      have hxI : x ∈ Icc (N : ℝ) (N + 1) := Ico_subset_Icc_self hx
      exact hinj (hnear x hxI hx0) (hnear y hy hy0) (hx0.trans hy0.symm)
  choose! z hz using main
  exact ⟨C / (2 * |r|), N0, z, hN1, fun N hN ↦
    ⟨(hz N hN).1, (hz N hN).2.1.trans_eq (mul_one_div _ _), (hz N hN).2.2⟩⟩

end HBFunction
