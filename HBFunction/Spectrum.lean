/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Commutation
public import HBFunction.Legendre
public import HBFunction.Spectrum.Eigenvalues
public import HBFunction.FourierTransform.Taylor

/-!
# The spectrum of `𝓛_{a,b}`

The eigenvalues of `𝓛_{a,b}`, `a, b ≠ 0`, form an infinite discrete set, and the large ones are
`n (n + 1) + O(1/n)` (A. Bondarenko, J. Ortega-Cerdà, D. Radchenko, K. Seip, *The
Hörmander–Bernhardsson extremal function*, arXiv 2504.05205). An eigenfunction of `𝓛_{a,1}` is the
Fourier transform of a Legendre series `∑ i^m x_m P_m` on `(-1, 1)`, where `x ∈ ℓ²` is an
eigenvector of the tridiagonal matrix `triMul a`: the coefficients `x` of a given eigenfunction come
from the third order equation of `f(z) f(-z)`. The eigenvalues of the matrix are studied in
`HBFunction.Spectrum.Eigenvalues`.

Module document: `blueprint/M11_Spectrum.md`.
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology
open PointEval HB

namespace HBFunction

variable {a b ev : ℂ}

/-! ### The operator on the Fourier side -/

private theorem hasDerivAt_expIntegral {h : ℝ → ℂ} (hh : Continuous h) (w : ℂ) :
    HasDerivAt (fun w ↦ ∫ ξ in (-1 : ℝ)..1, h ξ * exp (I * ξ * w))
      (∫ ξ in (-1 : ℝ)..1, h ξ * (I * ξ) * exp (I * ξ * w)) w := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (ξ : ℝ) ↦ h ξ * exp (I * ξ * w))
    (F' := fun (w : ℂ) (ξ : ℝ) ↦ h ξ * (I * ξ) * exp (I * ξ * w))
    (bound := fun ξ : ℝ ↦ ‖h ξ‖ * |ξ| * Real.exp (|ξ| * (‖w‖ + 1)))
    (Metric.ball_mem_nhds w one_pos)
    (Eventually.of_forall fun x ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    (by fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun ξ _ x hx ↦ ?_)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    (Eventually.of_forall fun ξ _ x _ ↦ ?_)).2
  · have hx' : ‖x‖ ≤ ‖w‖ + 1 := by
      have h1 := norm_le_norm_add_norm_sub' x w
      have h2 : ‖x - w‖ < 1 := by simpa [dist_eq_norm] using hx
      linarith
    rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    gcongr
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    gcongr
  · have := (((hasDerivAt_id x).const_mul (I * ξ)).cexp).const_mul (h ξ)
    simp only [id_eq, mul_one] at this
    exact this.congr_deriv (by ring)

/-- The operator `𝓛_{a,1}` on the Fourier side is `L_a g = ((ξ² - 1) g')' - i a ξ g`. -/
theorem diffOp_integral_exp {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (a z : ℂ) :
    diffOp a 1 (fun w ↦ ∫ ξ in (-1 : ℝ)..1, g ξ * exp (I * ξ * w)) z =
      ∫ ξ in (-1 : ℝ)..1, (deriv (fun η : ℝ ↦ ((η : ℂ) ^ 2 - 1) * deriv g η) ξ - I * a * ξ * g ξ) *
        exp (I * ξ * z) := by
  have hg0 : Continuous g := hg.continuous
  have hg1 : ContDiff ℝ 1 (deriv g) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 (by simpa [one_add_one_eq_two] using hg)).2.2
  set p : ℝ → ℂ := fun η ↦ ((η : ℂ) ^ 2 - 1) * deriv g η with hp
  have hcast : ∀ x : ℝ, HasDerivAt (fun η : ℝ ↦ (η : ℂ)) 1 x := fun x ↦
    (hasDerivAt_id x).ofReal_comp
  have hsq : ∀ x : ℝ, HasDerivAt (fun η : ℝ ↦ (η : ℂ) ^ 2 - 1) (2 * (x : ℂ)) x := fun x ↦ by
    simpa using ((hcast x).pow 2).sub_const 1
  have hpc : ContDiff ℝ 1 p := by
    refine ContDiff.mul ?_ hg1
    exact ((ofRealCLM.contDiff).pow 2).sub contDiff_const
  have hpd : ∀ x, HasDerivAt p (deriv p x) x := fun x ↦
    (hpc.differentiable one_ne_zero x).hasDerivAt
  have hpd' : Continuous (deriv p) := hpc.continuous_deriv le_rfl
  have he : ∀ x : ℝ, HasDerivAt (fun η : ℝ ↦ exp (I * η * z)) (I * z * exp (I * x * z)) x := by
    intro x
    have := (((hcast x).const_mul I).mul_const z).cexp
    exact this.congr_deriv (by ring)
  have hgd : ∀ x, HasDerivAt g (deriv g x) x := fun x ↦
    (hg.differentiable two_ne_zero x).hasDerivAt
  have hg1c : Continuous (deriv g) := hg1.continuous
  -- the two integrations by parts
  have ibp1 : ∫ x in (-1 : ℝ)..1, deriv p x * exp (I * x * z) =
      -∫ x in (-1 : ℝ)..1, p x * (I * z * exp (I * x * z)) := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1) (u := p)
      (v := fun η : ℝ ↦ exp (I * η * z)) (fun x _ ↦ hpd x) (fun x _ ↦ he x)
      (hpd'.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp [hp]
  have ibp2 : ∫ x in (-1 : ℝ)..1, deriv g x * (((x : ℂ) ^ 2 - 1) * (I * z * exp (I * x * z))) =
      -∫ x in (-1 : ℝ)..1, g x * (2 * x * (I * z * exp (I * x * z)) +
        ((x : ℂ) ^ 2 - 1) * (I * z * (I * z * exp (I * x * z)))) := by
    have hv : ∀ x : ℝ, HasDerivAt (fun η : ℝ ↦ ((η : ℂ) ^ 2 - 1) * (I * z * exp (I * η * z)))
        (2 * (x : ℂ) * (I * z * exp (I * x * z)) +
          ((x : ℂ) ^ 2 - 1) * (I * z * (I * z * exp (I * x * z)))) x := fun x ↦
      (hsq x).mul ((he x).const_mul (I * z))
    have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1) (u := g)
      (v := fun η : ℝ ↦ ((η : ℂ) ^ 2 - 1) * (I * z * exp (I * η * z)))
      (fun x _ ↦ hgd x) (fun x _ ↦ hv x)
      (hg1c.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    rw [this]
    simp
  have hmain : ∫ x in (-1 : ℝ)..1, deriv p x * exp (I * x * z) =
      ∫ x in (-1 : ℝ)..1, g x * (2 * I * x * z + (1 - (x : ℂ) ^ 2) * z ^ 2) * exp (I * x * z) := by
    have e1 : ∫ x in (-1 : ℝ)..1, p x * (I * z * exp (I * x * z)) =
        ∫ x in (-1 : ℝ)..1, deriv g x * (((x : ℂ) ^ 2 - 1) * (I * z * exp (I * x * z))) :=
      intervalIntegral.integral_congr fun x _ ↦ by simp only [hp]; ring
    rw [ibp1, e1, ibp2, neg_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    linear_combination (g x * ((x : ℂ) ^ 2 - 1) * z ^ 2 * exp (I * x * z)) * I_sq
  -- the derivatives of the integral
  have d1 : deriv (fun w ↦ ∫ ξ in (-1 : ℝ)..1, g ξ * exp (I * ξ * w)) =
      fun w ↦ ∫ ξ in (-1 : ℝ)..1, g ξ * (I * ξ) * exp (I * ξ * w) :=
    funext fun w ↦ (hasDerivAt_expIntegral hg0 w).deriv
  have d2 := (hasDerivAt_expIntegral (h := fun ξ : ℝ ↦ g ξ * (I * ξ)) (by fun_prop) z).deriv
  have hint : ∀ h : ℝ → ℂ, Continuous h → IntervalIntegrable h volume (-1) 1 := fun h hh ↦
    hh.intervalIntegrable _ _
  have hR : ∫ ξ in (-1 : ℝ)..1, (deriv p ξ - I * a * ξ * g ξ) * exp (I * ξ * z) =
      (∫ x in (-1 : ℝ)..1, deriv p x * exp (I * x * z)) -
        ∫ x in (-1 : ℝ)..1, I * a * x * g x * exp (I * x * z) := by
    rw [← intervalIntegral.integral_sub (hint _ (by fun_prop)) (hint _ (by fun_prop))]
    simp only [sub_mul]
  rw [hR, hmain, diffOp, d1, d2, one_pow, one_mul]
  simp only [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add (hint _ (by fun_prop)) (hint _ (by fun_prop)),
    ← intervalIntegral.integral_add (hint _ (by fun_prop)) (hint _ (by fun_prop)),
    ← intervalIntegral.integral_sub (hint _ (by fun_prop)) (hint _ (by fun_prop))]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  linear_combination (g x * (x : ℂ) ^ 2 * z ^ 2 * exp (I * x * z)) * I_sq

/-- An eigenvector of the tridiagonal matrix decreases faster than each geometric sequence. -/
theorem summable_of_triMul_eq {x : ℕ → ℂ} (hx : Memℓp x 2) (h : ∀ m, triMul a x m = ev * x m)
    (r : ℝ) : Summable fun m ↦ ‖x m‖ * r ^ m :=
  summable_of_bounded (C := ‖(⟨x, hx⟩ : lp (fun _ : ℕ ↦ ℂ) 2)‖)
    (fun m ↦ lp.norm_apply_le_norm two_ne_zero (⟨x, hx⟩ : lp (fun _ : ℕ ↦ ℂ) 2) m)
    (M₀ := 0) (fun m _ ↦ h m) r

/-! ### From an eigenvector of the matrix to an eigenfunction -/

/-- The entries `x₀` of a nonzero solution of all the rows is not zero. -/
private theorem apply_zero_ne_of_triMul_eq (ha : a ≠ 0) {x : ℕ → ℂ} (h0 : x ≠ 0)
    (h : ∀ m, triMul a x m = ev * x m) : x 0 ≠ 0 := by
  intro hx0
  have hb : ∀ m : ℕ, a * (((m : ℂ) + 1) / (2 * m + 3)) ≠ 0 := fun m ↦ by
    refine mul_ne_zero ha (div_ne_zero (Nat.cast_add_one_ne_zero m) ?_)
    exact_mod_cast (show 2 * m + 3 ≠ 0 by omega)
  have key : ∀ m, x m = 0 ∧ x (m + 1) = 0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨hx0, ?_⟩
      have h1 := row_iff.1 (h 0)
      rw [hx0, mul_zero, offDiag, Nat.zero_sub, hx0, mul_zero, zero_sub, eq_comm,
        neg_eq_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left (hb 0)
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have h1 := row_iff.1 (h (m + 1))
      rw [ih.2, mul_zero, offDiag, Nat.add_sub_cancel, ih.1, mul_zero, zero_sub, eq_comm,
        neg_eq_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left (hb (m + 1))
  exact h0 (funext fun m ↦ (key m).1)

/-- The series `∑ i^m x_m P_m^{(k)}`. -/
private noncomputable def legSeries (x : ℕ → ℂ) (k : ℕ) (ξ : ℝ) : ℂ :=
  ∑' m, I ^ m * x m * ((iteratedDeriv k (legendreP m) ξ : ℝ) : ℂ)

private theorem legSeries_zero (x : ℕ → ℂ) :
    legSeries x 0 = fun ξ ↦ ∑' m, I ^ m * x m * legendreP m ξ := by
  funext ξ
  simp only [legSeries, iteratedDeriv_zero]

private theorem exists_legSeries_bound {x : ℕ → ℂ}
    (hx : ∀ r : ℝ, Summable fun m ↦ ‖x m‖ * r ^ m) (k : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ m, ∀ ξ ∈ Icc (-R) R,
      ‖I ^ m * x m * ((iteratedDeriv k (legendreP m) ξ : ℝ) : ℂ)‖ ≤ u m := by
  obtain ⟨K, hK⟩ := exists_abs_iteratedDeriv_legendreP_le_of_one_le k hR
  refine ⟨fun m ↦ K * (‖x m‖ * (16 * R) ^ m), (hx _).mul_left K, fun m ξ hξ ↦ ?_⟩
  dsimp only
  rw [norm_mul, norm_mul, norm_pow, norm_I, one_pow, one_mul, norm_real, Real.norm_eq_abs,
    show K * (‖x m‖ * (16 * R) ^ m) = ‖x m‖ * (K * (16 * R) ^ m) by ring]
  exact mul_le_mul_of_nonneg_left (hK m ξ hξ) (norm_nonneg _)

private theorem summable_legSeries {x : ℕ → ℂ} (hx : ∀ r : ℝ, Summable fun m ↦ ‖x m‖ * r ^ m)
    (k : ℕ) (ξ : ℝ) :
    Summable fun m ↦ I ^ m * x m * ((iteratedDeriv k (legendreP m) ξ : ℝ) : ℂ) := by
  obtain ⟨u, hu, h⟩ := exists_legSeries_bound hx k (R := |ξ| + 1) (by simp)
  refine Summable.of_norm_bounded hu fun m ↦ h m ξ ⟨?_, ?_⟩
  · linarith [neg_abs_le ξ]
  · linarith [le_abs_self ξ]

private theorem hasDerivAt_legSeries {x : ℕ → ℂ} (hx : ∀ r : ℝ, Summable fun m ↦ ‖x m‖ * r ^ m)
    (k : ℕ) (ξ : ℝ) : HasDerivAt (legSeries x k) (legSeries x (k + 1) ξ) ξ := by
  have hR : (1 : ℝ) ≤ |ξ| + 1 := by simp
  obtain ⟨u, hu, h⟩ := exists_legSeries_bound hx (k + 1) hR
  have hmem : ξ ∈ Ioo (-(|ξ| + 1)) (|ξ| + 1) :=
    ⟨by linarith [neg_abs_le ξ], by linarith [le_abs_self ξ]⟩
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioo (-(|ξ| + 1)) (|ξ| + 1)) (y₀ := ξ) hu
    isOpen_Ioo isPreconnected_Ioo (fun m y _ ↦ ?_) (fun m y hy ↦ h m y (Ioo_subset_Icc_self hy))
    hmem (summable_legSeries hx k ξ) hmem
  have hd : HasDerivAt (iteratedDeriv k (legendreP m))
      (iteratedDeriv (k + 1) (legendreP m) y) y := by
    rw [iteratedDeriv_succ]
    exact (((contDiff_legendreP m).of_le (mod_cast le_top) : ContDiff ℝ (k + 1 : ℕ) _)
      |>.differentiable_iteratedDeriv k (mod_cast k.lt_succ_self) y).hasDerivAt
  exact hd.ofReal_comp.const_mul _

private theorem contDiff_legSeries {x : ℕ → ℂ} (hx : ∀ r : ℝ, Summable fun m ↦ ‖x m‖ * r ^ m) :
    ContDiff ℝ 2 (legSeries x 0) := by
  have hd : ∀ k, deriv (legSeries x k) = legSeries x (k + 1) := fun k ↦
    funext fun ξ ↦ (hasDerivAt_legSeries hx k ξ).deriv
  have hdiff : ∀ k, Differentiable ℝ (legSeries x k) := fun k ξ ↦
    (hasDerivAt_legSeries hx k ξ).differentiableAt
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from one_add_one_eq_two.symm, contDiff_succ_iff_deriv, hd]
  refine ⟨hdiff 0, by simp, ?_⟩
  rw [contDiff_one_iff_deriv, hd]
  exact ⟨hdiff 1, (hdiff 2).continuous⟩

/-- The differential operator `g ↦ ((ξ² - 1) g')'` on the Legendre series, term by term. -/
private theorem hasSum_sturmLiouville_legSeries {x : ℕ → ℂ}
    (hx : ∀ r : ℝ, Summable fun m ↦ ‖x m‖ * r ^ m) (ξ : ℝ) :
    HasSum (fun m ↦ I ^ m * x m * diagE m * (legendreP m ξ : ℂ))
      (deriv (fun η : ℝ ↦ ((η : ℂ) ^ 2 - 1) * legSeries x 1 η) ξ) := by
  set c : ℕ → ℂ := fun m ↦ I ^ m * x m
  set P : ℕ → ℂ := fun m ↦ (legendreP m ξ : ℂ) with hP
  have hD : HasDerivAt (fun η : ℝ ↦ ((η : ℂ) ^ 2 - 1) * legSeries x 1 η)
      (2 * ξ * legSeries x 1 ξ + ((ξ : ℂ) ^ 2 - 1) * legSeries x 2 ξ) ξ := by
    have h1 : HasDerivAt (fun η : ℝ ↦ (η : ℂ) ^ 2 - 1) (2 * (ξ : ℂ)) ξ := by
      simpa using (((hasDerivAt_id ξ).ofReal_comp).pow 2).sub_const 1
    exact h1.mul (hasDerivAt_legSeries hx 1 ξ)
  have hterm : ∀ m : ℕ, 2 * (ξ : ℂ) * (c m * ((iteratedDeriv 1 (legendreP m) ξ : ℝ) : ℂ)) +
      ((ξ : ℂ) ^ 2 - 1) * (c m * ((iteratedDeriv 2 (legendreP m) ξ : ℝ) : ℂ)) =
      c m * diagE m * P m := by
    intro m
    have hsm : ContDiff ℝ 2 (legendreP m) := contDiff_infty.1 (contDiff_legendreP m) 2
    have h2 : HasDerivAt (deriv (legendreP m)) (iteratedDeriv 2 (legendreP m) ξ) ξ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have := hsm.differentiable_iteratedDeriv 1 (by norm_num) ξ
      rw [iteratedDeriv_one] at this
      exact this.hasDerivAt
    have h3 : HasDerivAt (fun η : ℝ ↦ (η ^ 2 - 1) * deriv (legendreP m) η)
        (2 * ξ * deriv (legendreP m) ξ + (ξ ^ 2 - 1) * iteratedDeriv 2 (legendreP m) ξ) ξ := by
      have h1 : HasDerivAt (fun η : ℝ ↦ η ^ 2 - 1) (2 * ξ) ξ := by
        simpa using ((hasDerivAt_id ξ).pow 2).sub_const 1
      exact h1.mul h2
    have h4 := h3.deriv.symm.trans (deriv_mul_deriv_legendreP m ξ)
    have h5 := congrArg (fun t : ℝ ↦ (t : ℂ)) h4
    push_cast at h5
    rw [iteratedDeriv_one]
    simp only [diagE, hP]
    linear_combination c m * h5
  have hs2 : HasSum (fun m ↦ c m * diagE m * P m)
      (2 * ξ * legSeries x 1 ξ + ((ξ : ℂ) ^ 2 - 1) * legSeries x 2 ξ) :=
    (((summable_legSeries hx 1 ξ).hasSum.mul_left (2 * (ξ : ℂ))).add
      ((summable_legSeries hx 2 ξ).hasSum.mul_left ((ξ : ℂ) ^ 2 - 1))).congr_fun
      fun m ↦ (hterm m).symm
  rw [hD.deriv]
  exact hs2

/-- Bonnet's recursion, solved for `ξ P_m`. -/
private theorem ofReal_mul_legendreP (m : ℕ) (ξ : ℝ) :
    (ξ : ℂ) * (legendreP m ξ : ℂ) = ((m : ℂ) + 1) / (2 * m + 1) * (legendreP (m + 1) ξ : ℂ) +
      (m : ℂ) / (2 * m + 1) * (legendreP (m - 1) ξ : ℂ) := by
  have hodd : (2 * (m : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (show 2 * m + 1 ≠ 0 by omega)
  have h : (2 * (m : ℂ) + 1) * ((ξ : ℂ) * (legendreP m ξ : ℂ)) =
      ((m : ℂ) + 1) * (legendreP (m + 1) ξ : ℂ) + (m : ℂ) * (legendreP (m - 1) ξ : ℂ) := by
    cases m with
    | zero => simp
    | succ k =>
      have := congrArg (fun t : ℝ ↦ (t : ℂ)) (legendreP_recursion k ξ)
      push_cast at this
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      linear_combination this
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hodd]
  linear_combination h

/-- Multiplication of the Legendre series by `ξ`, with the recursion of Bonnet. -/
private theorem hasSum_mul_legSeries {x : ℕ → ℂ}
    (hx : ∀ r : ℝ, Summable fun m ↦ ‖x m‖ * r ^ m) (ξ : ℝ) :
    HasSum (fun n : ℕ ↦
        I ^ (n - 1) * x (n - 1) * ((n : ℂ) / (2 * n - 1)) * (legendreP n ξ : ℂ) +
          I ^ (n + 1) * x (n + 1) * (((n : ℂ) + 1) / (2 * n + 3)) * (legendreP n ξ : ℂ))
      (ξ * legSeries x 0 ξ) := by
  set c : ℕ → ℂ := fun m ↦ I ^ m * x m with hc
  set P : ℕ → ℂ := fun m ↦ (legendreP m ξ : ℂ) with hP
  have hg : legSeries x 0 ξ = ∑' m, c m * P m := by rw [legSeries_zero]
  have hs0 : Summable fun m ↦ c m * P m := by
    simpa only [iteratedDeriv_zero] using summable_legSeries hx 0 ξ
  set u : ℕ → ℂ := fun n ↦ c (n - 1) * ((n : ℂ) / (2 * n - 1)) * P n with hu
  set v : ℕ → ℂ := fun n ↦ c (n + 1) * (((n : ℂ) + 1) / (2 * n + 3)) * P n with hv
  set u₁ : ℕ → ℂ := fun m ↦ c m * (((m : ℂ) + 1) / (2 * m + 1)) * P (m + 1) with hu₁
  set v₁ : ℕ → ℂ := fun m ↦ c m * ((m : ℂ) / (2 * m + 1)) * P (m - 1) with hv₁
  have hbon : ∀ m, (ξ : ℂ) * (c m * P m) = u₁ m + v₁ m := by
    intro m
    simp only [hu₁, hv₁, hP]
    linear_combination c m * ofReal_mul_legendreP m ξ
  obtain ⟨K, hK⟩ := exists_abs_iteratedDeriv_legendreP_le_of_one_le 0
    (R := |ξ| + 1) (by simp)
  have hPK : ∀ m, ‖P m‖ ≤ K * (16 * (|ξ| + 1)) ^ m := fun m ↦ by
    have := hK m ξ ⟨by linarith [neg_abs_le ξ], by linarith [le_abs_self ξ]⟩
    rwa [iteratedDeriv_zero, ← Real.norm_eq_abs, ← norm_real] at this
  have hcn : ∀ m, ‖c m‖ = ‖x m‖ := fun m ↦ by simp [hc]
  have hsu₁ : Summable u₁ := by
    refine Summable.of_norm_bounded ((hx (16 * (|ξ| + 1))).mul_left (K * (16 * (|ξ| + 1))))
      fun m ↦ ?_
    have h1 : ‖((m : ℂ) + 1) / (2 * m + 1)‖ ≤ 1 := by
      rw [show ((m : ℂ) + 1) / (2 * m + 1) = ((((m : ℝ) + 1) / (2 * m + 1) : ℝ) : ℂ) by
          push_cast; ring,
        norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    calc ‖u₁ m‖ ≤ ‖x m‖ * 1 * (K * (16 * (|ξ| + 1)) ^ (m + 1)) := by
          rw [hu₁, norm_mul, norm_mul, hcn]
          gcongr
          exact hPK _
      _ = K * (16 * (|ξ| + 1)) * (‖x m‖ * (16 * (|ξ| + 1)) ^ m) := by ring
  have hsv₁ : Summable v₁ := by
    refine ((hs0.mul_left (ξ : ℂ)).sub hsu₁).congr fun m ↦ ?_
    rw [hbon]
    ring
  have hu0 : u 0 = 0 := by simp [hu]
  have hus : (fun m ↦ u (m + 1)) = u₁ := by
    funext m
    simp only [hu, hu₁, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    congr 3
    ring
  have hHu : HasSum u (∑' m, u₁ m) := by
    have h1 : HasSum (fun m ↦ u (m + 1)) (∑' m, u₁ m) := hus ▸ hsu₁.hasSum
    have := (hasSum_nat_add_iff (f := u) 1).1 h1
    simpa [hu0] using this
  have hv0 : v₁ 0 = 0 := by simp [hv₁]
  have hvs : (fun m ↦ v₁ (m + 1)) = v := by
    funext m
    simp only [hv, hv₁, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    congr 3
    ring
  have hHv : HasSum v (∑' m, v₁ m) := by
    have := (hasSum_nat_add_iff' (f := v₁) 1).2 hsv₁.hasSum
    simpa [hv0, hvs] using this
  have hxg : (ξ : ℂ) * legSeries x 0 ξ = (∑' m, u₁ m) + ∑' m, v₁ m := by
    rw [hg, ← tsum_mul_left, ← hsu₁.tsum_add hsv₁]
    exact tsum_congr hbon
  rw [hxg]
  exact hHu.add hHv

/-- `L_a g = ev g` for the Legendre series `g` of an eigenvector of the matrix. -/
private theorem legSeries_ode {x : ℕ → ℂ} (hx : ∀ r : ℝ, Summable fun m ↦ ‖x m‖ * r ^ m)
    (h : ∀ m, triMul a x m = ev * x m) (ξ : ℝ) :
    deriv (fun η : ℝ ↦ ((η : ℂ) ^ 2 - 1) * deriv (legSeries x 0) η) ξ -
      I * a * ξ * legSeries x 0 ξ = ev * legSeries x 0 ξ := by
  have hs0 : HasSum (fun m ↦ I ^ m * x m * (legendreP m ξ : ℂ)) (legSeries x 0 ξ) := by
    rw [legSeries_zero]
    simpa only [iteratedDeriv_zero] using (summable_legSeries hx 0 ξ).hasSum
  -- the three terms together are the product with the matrix
  have htot := (hasSum_sturmLiouville_legSeries hx ξ).sub
    ((hasSum_mul_legSeries hx ξ).mul_left (I * a))
  have heq : ∀ m : ℕ, I ^ m * x m * diagE m * (legendreP m ξ : ℂ) -
      I * a * (I ^ (m - 1) * x (m - 1) * ((m : ℂ) / (2 * m - 1)) * (legendreP m ξ : ℂ) +
        I ^ (m + 1) * x (m + 1) * (((m : ℂ) + 1) / (2 * m + 3)) * (legendreP m ξ : ℂ)) =
      ev * (I ^ m * x m * (legendreP m ξ : ℂ)) := by
    intro m
    set P : ℂ := (legendreP m ξ : ℂ)
    have hrow := h m
    rw [triMul_eq_sub, offDiag] at hrow
    have hu : I * (I ^ (m - 1) * x (m - 1) * ((m : ℂ) / (2 * m - 1)) * P) =
        I ^ m * ((m : ℂ) / (2 * m - 1)) * x (m - 1) * P := by
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, pow_succ]
        ring
    rw [pow_succ I m]
    linear_combination (I ^ m * P) * hrow - a * hu -
      (a * I ^ m * x (m + 1) * (((m : ℂ) + 1) / (2 * m + 3)) * P) * I_sq
  have hfin := (htot.congr_fun fun m ↦ (heq m).symm).unique (hs0.mul_left ev)
  have hd1 : deriv (legSeries x 0) = legSeries x 1 :=
    funext fun η ↦ (hasDerivAt_legSeries hx 0 η).deriv
  rw [hd1, mul_assoc (I * a), hfin]

private theorem integral_legSeries {x : ℕ → ℂ}
    (hx : ∀ r : ℝ, Summable fun m ↦ ‖x m‖ * r ^ m) :
    ∫ ξ in (-1 : ℝ)..1, legSeries x 0 ξ = 2 * x 0 := by
  obtain ⟨u, hu, hub⟩ := exists_legSeries_bound hx 0 (R := 1) le_rfl
  have h2 := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := -1) (b := 1)
    (F := fun (m : ℕ) (ξ : ℝ) ↦ I ^ m * x m * (legendreP m ξ : ℂ)) (f := legSeries x 0)
    (fun m _ ↦ u m)
    (fun m ↦ (by
      have := (contDiff_legendreP m).continuous
      fun_prop : Continuous _).aestronglyMeasurable)
    (fun m ↦ Eventually.of_forall fun ξ hξ ↦ by
      rw [uIoc_of_le (by norm_num)] at hξ
      simpa only [iteratedDeriv_zero] using hub m ξ (Ioc_subset_Icc_self hξ))
    (Eventually.of_forall fun _ _ ↦ hu)
    intervalIntegrable_const
    (Eventually.of_forall fun ξ _ ↦ by
      rw [legSeries_zero]
      simpa only [iteratedDeriv_zero] using (summable_legSeries hx 0 ξ).hasSum)
  have h3 : ∀ m, (∫ ξ in (-1 : ℝ)..1, I ^ m * x m * (legendreP m ξ : ℂ)) =
      if m = 0 then 2 * x 0 else 0 := by
    intro m
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_legendreP]
    split_ifs with hm
    · subst hm
      push_cast
      ring
    · simp
  simp only [h3] at h2
  exact h2.unique (hasSum_ite_eq 0 (2 * x 0))

/-- An eigenvector `x` of the tridiagonal matrix gives an eigenfunction of `𝓛_{a,1}`: the function
with the density `∑ i^m x_m P_m` on `(-1, 1)`. -/
theorem isEigenfunction_of_triMul_eq (ha : a ≠ 0) {x : ℕ → ℂ} (hx : Memℓp x 2) (h0 : x ≠ 0)
    (h : ∀ m, triMul a x m = ev * x m) :
    ContDiffOn ℝ 2 (fun ξ : ℝ ↦ ∑' m, I ^ m * x m * legendreP m ξ) (Icc (-1) 1) ∧
      IsEigenfunction a 1 ev fun z ↦
        ∫ ξ in (-1 : ℝ)..1, (∑' m, I ^ m * x m * legendreP m ξ) * exp (I * ξ * z) := by
  have hs := summable_of_triMul_eq hx h
  have hg := contDiff_legSeries hs
  have hz := legSeries_zero x
  simp only [← congrFun hz]
  refine ⟨hg.contDiffOn, fun z ↦ (hasDerivAt_expIntegral hg.continuous z).differentiableAt,
    ?_, fun z ↦ ?_⟩
  · intro hf
    have h1 := congrFun hf 0
    simp only [mul_zero, Complex.exp_zero, mul_one, Pi.zero_apply] at h1
    rw [integral_legSeries hs, mul_eq_zero] at h1
    exact apply_zero_ne_of_triMul_eq ha h0 h (h1.resolve_left two_ne_zero)
  · rw [diffOp_integral_exp hg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    have := legSeries_ode hs h ξ
    linear_combination exp (I * ξ * z) * this

/-! ### From an eigenfunction to an eigenvector of the matrix -/

private theorem iteratedDeriv_id_mul {G : ℂ → ℂ} (hG : ContDiff ℂ (⊤ : ℕ∞) G) (N : ℕ) :
    iteratedDeriv N (fun z ↦ z * G z) =
      fun z ↦ z * iteratedDeriv N G z + N * iteratedDeriv (N - 1) G z := by
  have hd : ∀ n z, HasDerivAt (iteratedDeriv n G) (iteratedDeriv (n + 1) G z) z := by
    intro n z
    rw [iteratedDeriv_succ]
    exact ((contDiff_infty.1 hG (n + 1)).differentiable_iteratedDeriv n
      (mod_cast n.lt_succ_self) z).hasDerivAt
  induction N with
  | zero => simp
  | succ N ih =>
    funext z
    rw [iteratedDeriv_succ, ih]
    have h2 : HasDerivAt (fun z ↦ (N : ℂ) * iteratedDeriv (N - 1) G z)
        (N * iteratedDeriv N G z) z := by
      cases N with
      | zero => simpa using hasDerivAt_const z (0 : ℂ)
      | succ n => exact (hd n z).const_mul _
    rw [(((hasDerivAt_id' z).fun_mul (hd N z)).fun_add h2).deriv, Nat.add_sub_cancel,
      Nat.cast_add_one]
    ring

private theorem iteratedDeriv_pow_mul_zero {G : ℂ → ℂ} (hG : ContDiff ℂ (⊤ : ℕ∞) G) (k N : ℕ) :
    iteratedDeriv N (fun z ↦ z ^ k * G z) 0 = N.descFactorial k * iteratedDeriv (N - k) G 0 := by
  induction k generalizing N with
  | zero => simp
  | succ k ih =>
    rw [show (fun z ↦ z ^ (k + 1) * G z) = fun z ↦ z * (z ^ k * G z) by
      funext z; ring]
    have hk : ContDiff ℂ (⊤ : ℕ∞) fun z ↦ z ^ k * G z := (contDiff_id.pow k).mul hG
    rw [iteratedDeriv_id_mul hk]
    simp only [zero_mul, zero_add, ih]
    cases N with
    | zero => simp
    | succ N =>
      rw [Nat.add_sub_cancel, Nat.succ_descFactorial_succ, Nat.add_sub_add_right]
      push_cast
      ring

/-- The third order equation of `F(z) = f(z) f(-z)`, differentiated `N` times at `0`. -/
private theorem iteratedDeriv_thirdOrder_zero {f : ℂ → ℂ} (hf : IsEigenfunction a 1 ev f)
    {F : ℂ → ℂ} (hF : F = fun w ↦ f w * f (-w)) (N : ℕ) :
    (N.descFactorial 4 : ℂ) * iteratedDeriv (N - 4 + 3) F 0 +
      6 * (N.descFactorial 3 * iteratedDeriv (N - 3 + 2) F 0) +
      4 * (N.descFactorial 4 * iteratedDeriv (N - 4 + 1) F 0) +
      (6 - 4 * ev) * (N.descFactorial 2 * iteratedDeriv (N - 2 + 1) F 0) -
      a ^ 2 * iteratedDeriv (N + 1) F 0 +
      8 * (N.descFactorial 3 * iteratedDeriv (N - 3) F 0) -
      4 * ev * (N.descFactorial 1 * iteratedDeriv (N - 1) F 0) = 0 := by
  have hFd : Differentiable ℂ F := by
    rw [hF]
    exact hf.1.mul (hf.1.comp differentiable_neg)
  have hFc : ContDiff ℂ (⊤ : ℕ∞) F := hFd.contDiff
  have hDc : ∀ j, ContDiff ℂ (⊤ : ℕ∞) (iteratedDeriv j F) := fun j ↦ by
    rw [iteratedDeriv_eq_iterate]
    exact hFc.iterate_deriv j
  set t : ℕ → ℕ → ℂ → ℂ := fun k j z ↦ z ^ k * iteratedDeriv j F z with ht
  have htc : ∀ k j, ContDiff ℂ (⊤ : ℕ∞) (t k j) := fun k j ↦ (contDiff_id.pow k).mul (hDc j)
  have hE : (fun z ↦ t 4 3 z + 6 * t 3 2 z + 4 * t 4 1 z + (6 - 4 * ev) * t 2 1 z -
      a ^ 2 * t 0 1 z + 8 * t 3 0 z - 4 * ev * t 1 0 z) = fun _ ↦ 0 := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) ?_ continuous_const fun z hz ↦ ?_
    · have h := fun k j ↦ (htc k j).continuous
      have := h 4 3
      have := h 3 2
      have := h 4 1
      have := h 2 1
      have := h 0 1
      have := h 3 0
      have := h 1 0
      fun_prop
    · have hz0 : z ≠ 0 := hz
      have h := hf.thirdOrder hz0
      rw [← hF] at h
      have h0 : F z = f z * f (-z) := congrFun hF z
      rw [← h0, ← iteratedDeriv_one] at h
      simp only [ht, iteratedDeriv_zero, pow_zero, one_mul, pow_one]
      field_simp at h
      linear_combination h
  have hT : ∀ k j, iteratedDeriv N (t k j) 0 =
      N.descFactorial k * iteratedDeriv (N - k + j) F 0 := by
    intro k j
    rw [ht]
    dsimp only
    rw [iteratedDeriv_pow_mul_zero (hDc j)]
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  have hc : ∀ k j, ContDiffAt ℂ N (t k j) 0 := fun k j ↦
    (contDiff_infty.1 (htc k j) N).contDiffAt
  have h := congrArg (fun G ↦ iteratedDeriv N G 0) hE
  rw [iteratedDeriv_fun_sub, iteratedDeriv_fun_add, iteratedDeriv_fun_sub,
    iteratedDeriv_fun_add, iteratedDeriv_fun_add, iteratedDeriv_fun_add] at h
  · simp only [iteratedDeriv_const_mul_field, hT, iteratedDeriv_const] at h
    simpa using h
  all_goals
    have := hc 4 3
    have := hc 3 2
    have := hc 4 1
    have := hc 2 1
    have := hc 0 1
    have := hc 3 0
    have := hc 1 0
    fun_prop

/-- The recursion for the even Taylor coefficients `u_n` of `f(z) f(-z)`. -/
private theorem taylor_even {f : ℂ → ℂ} (hf : IsEigenfunction a 1 ev f) (u : ℕ → ℂ)
    (hu : ∀ n, u n = iteratedDeriv (2 * n) (fun w ↦ f w * f (-w)) 0 / (2 * n).factorial) :
    -2 * a ^ 2 * u 1 = 4 * ev * u 0 ∧ ∀ m : ℕ,
      (2 * m + 2) * (2 * m + 3) * (2 * m + 4) * u (m + 1) + 8 * (m + 1) * u m -
        a ^ 2 * (2 * m + 4) * u (m + 2) = 4 * ev * (2 * m + 3) * u (m + 1) := by
  set F : ℂ → ℂ := fun w ↦ f w * f (-w) with hF
  have key := iteratedDeriv_thirdOrder_zero hf hF
  have hD : ∀ n, iteratedDeriv (2 * n) F 0 = (2 * n).factorial * u n := fun n ↦ by
    have : ((2 * n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [hu, mul_div_cancel₀ _ this]
  refine ⟨?_, fun m ↦ ?_⟩
  · have h := key 1
    have h2 := hD 1
    have h0 := hD 0
    norm_num [Nat.descFactorial_succ] at h h2 h0
    rw [h2, h0] at h
    linear_combination h
  cases m with
  | zero =>
    have h := key 3
    have h4 := hD 2
    have h2 := hD 1
    have h0 := hD 0
    norm_num [Nat.descFactorial_succ, Nat.factorial_succ] at h h4 h2 h0 ⊢
    rw [h4, h2, h0] at h
    linear_combination h / 6
  | succ k =>
    have h := key (2 * k + 5)
    have e1 : 2 * k + 5 - 4 + 3 = 2 * (k + 2) := by omega
    have e2 : 2 * k + 5 - 3 + 2 = 2 * (k + 2) := by omega
    have e3 : 2 * k + 5 - 4 + 1 = 2 * (k + 1) := by omega
    have e4 : 2 * k + 5 - 2 + 1 = 2 * (k + 2) := by omega
    have e5 : 2 * k + 5 + 1 = 2 * (k + 3) := by omega
    have e6 : 2 * k + 5 - 3 = 2 * (k + 1) := by omega
    have e7 : 2 * k + 5 - 1 = 2 * (k + 2) := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, hD, hD, hD] at h
    have f2 : (2 * (k + 2)).factorial = (2 * k + 4) * (2 * k + 3) * (2 * k + 2).factorial := by
      rw [show 2 * (k + 2) = 2 * k + 2 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have f3 : (2 * (k + 3)).factorial = (2 * k + 6) * (2 * k + 5) *
        ((2 * k + 4) * (2 * k + 3) * (2 * k + 2).factorial) := by
      rw [show 2 * (k + 3) = 2 * k + 2 + 1 + 1 + 1 + 1 by ring]
      simp only [Nat.factorial_succ]
      ring
    have f1 : (2 * (k + 1)).factorial = (2 * k + 2).factorial := by congr 1
    have d4 : (2 * k + 5).descFactorial 4 =
        (2 * k + 5) * (2 * k + 4) * (2 * k + 3) * (2 * k + 2) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero,
        show 2 * k + 5 - 1 = 2 * k + 4 by omega, show 2 * k + 5 - 2 = 2 * k + 3 by omega,
        show 2 * k + 5 - 3 = 2 * k + 2 by omega, Nat.sub_zero]
      ring
    have d3 : (2 * k + 5).descFactorial 3 = (2 * k + 5) * (2 * k + 4) * (2 * k + 3) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero,
        show 2 * k + 5 - 1 = 2 * k + 4 by omega, show 2 * k + 5 - 2 = 2 * k + 3 by omega,
        Nat.sub_zero]
      ring
    have d2 : (2 * k + 5).descFactorial 2 = (2 * k + 5) * (2 * k + 4) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero,
        show 2 * k + 5 - 1 = 2 * k + 4 by omega, Nat.sub_zero]
      ring
    rw [f1, f2, f3, d4, d3, d2, Nat.descFactorial_one] at h
    have hne : ((2 * k + 5) * (2 * k + 4) * (2 * k + 3) * (2 * k + 2).factorial : ℂ) ≠ 0 := by
      have h1 : ∀ j : ℕ, j ≠ 0 → (2 * (k : ℂ) + j) ≠ 0 := fun j hj ↦ by
        exact_mod_cast (show 2 * k + j ≠ 0 by omega)
      have h2 : ((2 * k + 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mod_cast h1 5 (by norm_num))
        (mod_cast h1 4 (by norm_num))) (mod_cast h1 3 (by norm_num))) h2
    refine mul_left_cancel₀ hne ?_
    set q : ℂ := ((2 * k + 2).factorial : ℂ) with hq
    push_cast at h ⊢
    rw [← hq] at h
    linear_combination h

/-- The recursion for the even Taylor coefficients `u_n` says that `(2n + 1) (-a/2)^n u_n` is an
eigenvector of the tridiagonal matrix. -/
private theorem triMul_eq_of_taylor_rec {u y : ℕ → ℂ}
    (hy : y = fun n : ℕ ↦ (2 * (n : ℂ) + 1) * (-a / 2) ^ n * u n)
    (hr0 : -2 * a ^ 2 * u 1 = 4 * ev * u 0)
    (hr : ∀ m : ℕ, (2 * m + 2) * (2 * m + 3) * (2 * m + 4) * u (m + 1) + 8 * (m + 1) * u m -
      a ^ 2 * (2 * m + 4) * u (m + 2) = 4 * ev * (2 * m + 3) * u (m + 1)) (m : ℕ) :
    triMul a y m = ev * y m := by
  rw [triMul_eq_sub]
  cases m with
  | zero =>
    simp only [diagE, offDiag, hy, Nat.cast_zero, Nat.cast_one, zero_add, zero_div, mul_zero,
      zero_mul, zero_sub, pow_zero, pow_one, mul_one, one_mul]
    linear_combination (1 / 4 : ℂ) * hr0
  | succ m =>
    have h1 : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast (show 2 * m + 1 ≠ 0 by omega)
    have h2 : (2 * (m : ℂ) + 5) ≠ 0 := by exact_mod_cast (show 2 * m + 5 ≠ 0 by omega)
    have e1 : (((m + 1 : ℕ) : ℂ) / (2 * ((m + 1 : ℕ) : ℂ) - 1)) * y m =
        ((m : ℂ) + 1) * (-a / 2) ^ m * u m := by
      have : (2 * ((m + 1 : ℕ) : ℂ) - 1) = 2 * m + 1 := by push_cast; ring
      rw [this, div_mul_eq_mul_div, div_eq_iff h1]
      simp only [hy, Nat.cast_add_one]
      ring
    have e2 : ((((m + 1 : ℕ) : ℂ) + 1) / (2 * ((m + 1 : ℕ) : ℂ) + 3)) * y (m + 2) =
        ((m : ℂ) + 2) * (-a / 2) ^ (m + 2) * u (m + 2) := by
      have : (2 * ((m + 1 : ℕ) : ℂ) + 3) = 2 * m + 5 := by push_cast; ring
      rw [this, div_mul_eq_mul_div, div_eq_iff h2]
      simp only [hy]
      push_cast
      ring
    rw [offDiag, Nat.add_sub_cancel, mul_assoc a, e1, mul_assoc a, e2]
    simp only [diagE, hy, pow_succ, Nat.cast_add_one]
    linear_combination ((-a / 2) ^ m * (-a / 2) / 4) * hr m

/-- The vector `(2n + 1) (-a/2)^n F^{(2n)}(0)/(2n)!` of an entire function `F` is summable. -/
private theorem summable_norm_evenCoeff (a : ℂ) {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Summable fun n : ℕ ↦
      ‖(2 * (n : ℂ) + 1) * (-a / 2) ^ n * taylorCoeff0 F (2 * n)‖ := by
  set R : ℝ := 3 * ‖a‖ / 2 + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hR1 : 1 ≤ R := by
    have := norm_nonneg a
    linarith
  have hT := (summable_norm_taylorCoeff0 hF hR0).comp_injective (i := fun n ↦ 2 * n)
    (mul_right_injective₀ two_ne_zero)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hT
  have h1 : ‖(2 * (n : ℂ) + 1)‖ ≤ 3 ^ n := by
    have : (2 * (n : ℂ) + 1) = ((2 * n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_natCast]
    have h2 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 2 by norm_num) n
    rw [show (1 : ℝ) + 2 = 3 by norm_num] at h2
    push_cast
    linarith
  have h3 : 3 * (‖a‖ / 2) ≤ R ^ 2 := by
    have := le_self_pow₀ hR1 two_ne_zero
    linarith
  simp only [Function.comp_apply]
  rw [norm_mul, norm_mul, norm_pow, norm_div, norm_neg, RCLike.norm_ofNat, pow_mul,
    mul_comm ‖taylorCoeff0 F (2 * n)‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc _ ≤ 3 ^ n * (‖a‖ / 2) ^ n := by gcongr
    _ = (3 * (‖a‖ / 2)) ^ n := (mul_pow _ _ _).symm
    _ ≤ (R ^ 2) ^ n := by gcongr

/-- **The Legendre series of the Fourier transform of an eigenfunction** of `𝓛_{a,1}`: the
coefficients are an eigenvector of the tridiagonal matrix. -/
theorem IsEigenfunction.exists_legendre (ha : a ≠ 0) {f : ℂ → ℂ} (hf : IsEigenfunction a 1 ev f) :
    ∃ x : ℕ → ℂ, Memℓp x 2 ∧ x ≠ 0 ∧ (∀ m, triMul a x m = ev * x m) ∧
      ∀ z, f z = ∫ ξ in (-1 : ℝ)..1, (∑' m, I ^ m * x m * legendreP m ξ) * exp (I * ξ * z) := by
  set F : ℂ → ℂ := fun w ↦ f w * f (-w) with hF
  have hFd : Differentiable ℂ F := hf.1.mul (hf.1.comp differentiable_neg)
  set u : ℕ → ℂ := fun n ↦ taylorCoeff0 F (2 * n) with hu
  obtain ⟨hr0, hr⟩ := taylor_even hf u fun n ↦ rfl
  set y : ℕ → ℂ := fun n ↦ (2 * n + 1) * (-a / 2) ^ n * u n with hy
  have hrow : ∀ m, triMul a y m = ev * y m := triMul_eq_of_taylor_rec hy hr0 hr
  have hsum : Summable fun n ↦ ‖y n‖ := summable_norm_evenCoeff a hFd
  have hmem : Memℓp y 2 :=
    (memℓp_gen (p := 1) (by simpa using hsum)).of_exponent_ge one_le_two
  have hf0 : f 0 ≠ 0 := hf.apply_zero_ne_zero ha
  have hy0 : y 0 = f 0 ^ 2 := by simp [hy, hu, hF, taylorCoeff0, sq]
  have hyne : y 0 ≠ 0 := hy0 ▸ pow_ne_zero 2 hf0
  have hyne' : y ≠ 0 := fun h ↦ hyne (by rw [h, Pi.zero_apply])
  have hg := (isEigenfunction_of_triMul_eq ha hmem hyne' hrow).2
  have hg0 : (∫ ξ in (-1 : ℝ)..1, (∑' m, I ^ m * y m * legendreP m ξ) * exp (I * ξ * 0)) =
      2 * y 0 := by
    simp only [mul_zero, Complex.exp_zero, mul_one]
    rw [← integral_legSeries (summable_of_triMul_eq hmem hrow), legSeries_zero]
  set k : ℂ := f 0 / (2 * y 0) with hk
  have hk0 : k ≠ 0 := div_ne_zero hf0 (mul_ne_zero two_ne_zero hyne)
  refine ⟨fun m ↦ k * y m, hmem.const_mul k, fun h ↦ mul_ne_zero hk0 hyne (congrFun h 0),
    fun m ↦ ?_, fun z ↦ ?_⟩
  · have := hrow m
    rw [triMul_eq_sub] at this ⊢
    simp only [offDiag] at this ⊢
    linear_combination k * this
  · rw [hg.eq_mul ha hf z, hg0, ← hk, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    dsimp only
    rw [← mul_assoc, ← tsum_mul_left]
    congr 2
    funext m
    ring

/-- The eigenvalues of `𝓛_{a,1}` are the eigenvalues of the tridiagonal matrix in `ℓ²`. -/
theorem mem_spectrumOp_iff (ha : a ≠ 0) : ev ∈ spectrumOp a 1 ↔
    ∃ x : lp (fun _ : ℕ ↦ ℂ) 2, x ≠ 0 ∧ ∀ m, triMul a x m = ev * x m := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨x, hx, hx0, h, -⟩ := hf.exists_legendre ha
    refine ⟨⟨x, hx⟩, fun h0 ↦ hx0 ?_, h⟩
    exact congrArg Subtype.val h0
  · rintro ⟨x, hx0, h⟩
    exact ⟨_, (isEigenfunction_of_triMul_eq ha (lp.memℓp x)
      (fun h0 ↦ hx0 (lp.ext h0)) h).2⟩

/-! ### The set of eigenvalues -/

/-- The eigenvalues are the numbers for which the matrix has a nonzero bounded eigenvector. -/
private theorem mem_spectrumOp_iff_bounded (ha : a ≠ 0) :
    ev ∈ spectrumOp a 1 ↔ IsMatrixEigenvalue a ev := by
  rw [mem_spectrumOp_iff ha]
  constructor
  · rintro ⟨x, hx0, h⟩
    exact ⟨x, ⟨‖x‖, lp.norm_apply_le_norm two_ne_zero x⟩, fun h0 ↦ hx0 (lp.ext h0), h⟩
  · rintro ⟨y, ⟨C, hC⟩, hy0, h⟩
    have h1 : Summable fun m ↦ ‖y m‖ := by
      simpa using summable_of_bounded hC (M₀ := 0) (fun m _ ↦ h m) 1
    have h2 : Memℓp y 2 := (memℓp_gen (p := 1) (by simpa using h1)).of_exponent_ge one_le_two
    exact ⟨⟨y, h2⟩, fun h0 ↦ hy0 (congrArg Subtype.val h0), h⟩

/-- The set of eigenvalues of `𝓛_{a,b}` is infinite, closed, and finite in each
disc. -/
theorem spectrumOp_infinite_discrete (ha : a ≠ 0) (hb : b ≠ 0) :
    (spectrumOp a b).Infinite ∧ IsClosed (spectrumOp a b) ∧
      ∀ R : ℝ, (spectrumOp a b ∩ Metric.closedBall 0 R).Finite := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [spectrumOp_eq hb]
  have hset : spectrumOp (a * b) 1 = {ev | IsMatrixEigenvalue (a * b) ev} :=
    Set.ext fun _ ↦ mem_spectrumOp_iff_bounded hab
  have hfin : ∀ R : ℝ, (spectrumOp (a * b) 1 ∩ Metric.closedBall 0 R).Finite := by
    rw [hset]
    exact finite_isMatrixEigenvalue_inter hab
  refine ⟨?_, ?_, hfin⟩
  · obtain ⟨N, K, R, e, -, he, hinj, -⟩ := asymptotic_isMatrixEigenvalue (a * b)
    refine ((Ici_infinite N).image hinj).mono ?_
    rintro _ ⟨n, hn, rfl⟩
    exact (mem_spectrumOp_iff_bounded hab).2 (he n hn).1
  · refine isClosed_of_closure_subset fun z hz ↦ ?_
    have h1 : z ∈ closure (spectrumOp (a * b) 1 ∩ Metric.closedBall 0 (‖z‖ + 1)) := by
      rw [mem_closure_iff_nhds] at hz ⊢
      intro U hU
      have hz' : Metric.ball (0 : ℂ) (‖z‖ + 1) ∈ 𝓝 z :=
        Metric.isOpen_ball.mem_nhds (by simp)
      obtain ⟨w, ⟨hwU, hwb⟩, hw⟩ := hz _ (inter_mem hU hz')
      exact ⟨w, hwU, hw, Metric.ball_subset_closedBall hwb⟩
    rw [(hfin _).isClosed.closure_eq] at h1
    exact h1.1

/-- The large eigenvalues can be labelled `λ_n`, `n ≥ N`, with
`λ_n = n (n + 1) + O(1/n)`. -/
theorem spectrumOp_asymptotic (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ (N : ℕ) (K R : ℝ) (e : ℕ → ℂ), 0 < N ∧
      (∀ n, N ≤ n → e n ∈ spectrumOp a b ∧ ‖e n - n * (n + 1)‖ ≤ K / n) ∧ InjOn e (Ici N) ∧
      ∀ ev ∈ spectrumOp a b, R ≤ ‖ev‖ → ∃ n, N ≤ n ∧ ev = e n := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [spectrumOp_eq hb]
  simp only [mem_spectrumOp_iff_bounded hab]
  exact asymptotic_isMatrixEigenvalue (a * b)

end HBFunction
