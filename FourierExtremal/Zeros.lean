/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import FourierExtremal.General
public import HBFunction.TwistedProduct
public import PointEvaluation.Dense
public import HormanderBernhardsson.Main

/-!
# Section 4: the zeros of the extremal functions

The statements of Section 4 of J. Ortega-Cerdà, *Some Fourier extremal problems*: the orthogonality
relation, the location and separation of the zeros of `φ_p`, and the characterizations of `φ₁` by a
convolution equation and by a system of equations. They are deduced from the formalizations of the
papers on point evaluation in Paley–Wiener spaces (`PointEvaluation`) and on the
Hörmander–Bernhardsson function (`HormanderBernhardsson`, `HBFunction`).
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB HBFunction

namespace FourierExtremal

open scoped ENNReal Polynomial

variable {p q : ℝ} {φ : ℂ → ℂ}

/-- (4.1): `∫ |φ_p|^p r = 0` for a real rational function `r = r₁/r₂` with `deg r₁ ≤ deg r₂`,
`r(0) = 0`, such that `φ_p r` is entire (the function `g`) and `|φ_p|^p r` is integrable. -/
theorem orthogonality (hp : 0 < p) (hφ : IsExtremal p φ) {r₁ r₂ : ℝ[X]}
    (hdeg : r₁.natDegree ≤ r₂.natDegree) (h1 : r₁.eval 0 = 0) (h2 : r₂.eval 0 ≠ 0) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g)
    (hgr : ∀ z, g z * (r₂.map (algebraMap ℝ ℂ)).eval z = φ z * (r₁.map (algebraMap ℝ ℂ)).eval z)
    (hint : Integrable fun x : ℝ ↦ ‖φ x‖ ^ p * (r₁.eval x / r₂.eval x)) :
    ∫ x : ℝ, ‖φ x‖ ^ p * (r₁.eval x / r₂.eval x) = 0 := by
  exact hφ.integral_mul_rational_eq_zero hp hdeg h1 h2 hg hgr hint

/-- **Theorem 4.1.** The zeros of an extremal function are real; (a) for `p ≥ 1/2` they are
uniformly discrete; (b) for all `p > 0` they are a finite union of uniformly discrete sets; (c) for
`p ≥ 1` they are uniformly dense. -/
theorem theorem4_1 (hp : 0 < p) (hφ : IsExtremal p φ) : (∀ z, φ z = 0 → z.im = 0) ∧
    (1 / 2 ≤ p → UniformlyDiscrete (realZeros φ)) ∧
    (∃ (N : ℕ) (Λ : Fin N → Set ℝ), (∀ i, UniformlyDiscrete (Λ i)) ∧ realZeros φ = ⋃ i, Λ i) ∧
    (1 ≤ p → UniformlyDense (realZeros φ)) := by
  exact ⟨fun z hz ↦ hφ.im_eq_zero_of_apply_eq_zero hp hz, fun h ↦ hφ.uniformlyDiscrete h,
    hφ.exists_iUnion_uniformlyDiscrete hp, fun h ↦ hφ.uniformlyDense h⟩

/-- **Theorem 4.2.** The `ℓ²` norm of `(τ_n - n - 1/2)` is at most `0.13`. -/
theorem theorem4_2 {τ : ℕ → ℝ} (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    Summable (fun n : ℕ ↦ (τ n - ((n : ℝ) + 1) - 1 / 2) ^ 2) ∧
      √(∑' n : ℕ, (τ n - ((n : ℝ) + 1) - 1 / 2) ^ 2) ≤ 0.13 := by
  exact theorem1_forall hφ hτ

private lemma memℓp_sub_node {t : ℕ → ℝ} (ht : IsAdmissible t) :
    Memℓp (fun n ↦ t n - node n) 2 := by
  have h : (fun n ↦ t n - node n) = -fun n ↦ node n - t n := by
    funext n
    simp
  rw [h]
  exact ht.2.2.neg

/-- On the real line `Φ - Ψ` of `φ_t` is `(sgn φ_t + sgn cos(πx)) / ‖φ_t‖₁`. -/
private lemma diffFun_zeroProd (t : ℕ → ℝ) (y : ℝ) :
    diffFun (zeroProd t) y = (((SignType.sign (zeroProd t y).re +
      SignType.sign (Real.cos (Real.pi * y)) : ℝ) / normPow 1 (zeroProd t) : ℝ) : ℂ) := by
  have h : (zeroProd t y).im = 0 := by
    have e : zeroProd t y = ((∏' n, (1 - y ^ 2 / t n ^ 2) : ℝ) : ℂ) := by
      have hc := (Complex.isometry_ofReal.isClosedEmbedding).map_tprod
        (fun n ↦ 1 - y ^ 2 / t n ^ 2) (g := Complex.ofRealHom)
        (L := SummationFilter.unconditional ℕ)
      simp only [Complex.ofRealHom_eq_coe] at hc
      simp [zeroProd, hc]
    rw [e, Complex.ofReal_im]
  rw [diffFun, dualFun_one_eq_sign h, squareFun]
  push_cast
  ring

/-- **Lemma 4.3.** Let `t` be an admissible sequence and `φ_t = ∏ (1 - x²/t_n²)`. Then
`1/‖φ_t‖₁ ≤ 𝒞₁ ≤ 1/‖φ_t‖₁ + ‖sinc(πx) - ((sgn φ_t + sgn cos(πx))/‖φ_t‖₁) ∗ sinc(πx)‖_∞`. The
survey prints `sgn φ_t - sgn cos(πx)`, but `sgn φ_t` is close to `-sgn cos(πx)`. -/
theorem lemma4_3 {t : ℕ → ℝ} (ht : IsAdmissible t) :
    1 / normPow 1 (zeroProd t) ≤ pointConst 1 ∧
      ENNReal.ofReal (pointConst 1) ≤ ENNReal.ofReal (1 / normPow 1 (zeroProd t)) +
        eLpNorm (fun x : ℝ ↦ (Real.sinc (Real.pi * x) : ℂ) -
          ∫ y : ℝ, (((SignType.sign (zeroProd t y).re + SignType.sign (Real.cos (Real.pi * y)) :
            ℝ) / normPow 1 (zeroProd t) : ℝ) : ℂ) * (Real.sinc (Real.pi * (x - y)) : ℂ)) ⊤ := by
  obtain ⟨H, -, hH, h1, h2⟩ :=
    lemma1 ht.hasForm_zeroProd ht.zeroProd_mem_PW (memℓp_sub_node ht)
  refine ⟨h1, h2.trans_eq ?_⟩
  congr 2
  funext x
  rw [(hH x).2]
  simp only [diffFun_zeroProd]

/-- p. 723, the analogue of Lemma 4.3 for `p > 1`, with `1/p + 1/q = 1`. The constants are the
roots `𝒞_p^{1/p}`: the survey writes `𝒞_p`. -/
theorem lemma4_3_of_one_lt (hp : 1 < p) (hpq : p.HolderConjugate q) (hφ : φ ∈ PW p)
    (h0 : φ 0 = 1) :
    normPow p φ ^ (-(1 / p)) ≤ pointConst p ^ (1 / p) ∧
      ENNReal.ofReal (pointConst p ^ (1 / p)) ≤ ENNReal.ofReal (normPow p φ ^ (-(1 / p))) +
        eLpNorm (fun x : ℝ ↦ (Real.sinc (Real.pi * x) : ℂ) -
          ∫ y : ℝ, dualFun p φ y * (Real.sinc (Real.pi * (x - y)) : ℂ)) (ENNReal.ofReal q) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨?_, pointConst_rpow_le_eLpNorm hp hpq hφ h0⟩
  have hN : 0 < normPow p φ := normPow_pos hp0 hφ (by simp [h0])
  have h := norm_rpow_le_pointConst_mul hp0 hφ
  rw [h0, norm_one, Real.one_rpow] at h
  rw [Real.rpow_neg hN.le, ← Real.inv_rpow hN.le]
  refine Real.rpow_le_rpow (inv_nonneg.2 hN.le) ?_ (one_div_nonneg.2 hp0.le)
  rwa [inv_le_iff_one_le_mul₀ hN]

/-- (4.2): for an admissible sequence `t`, `φ_t` is the extremal function if and only if
`sinc(πx) = ((sgn φ_t + sgn cos(πx))/‖φ_t‖₁) ∗ sinc(πx)`. -/
theorem isExtremal_iff_conv_eq {t : ℕ → ℝ} (ht : IsAdmissible t) :
    IsExtremal 1 (zeroProd t) ↔ ∀ x : ℝ, (Real.sinc (Real.pi * x) : ℂ) =
      ∫ y : ℝ, (((SignType.sign (zeroProd t y).re + SignType.sign (Real.cos (Real.pi * y)) :
        ℝ) / normPow 1 (zeroProd t) : ℝ) : ℂ) * (Real.sinc (Real.pi * (x - y)) : ℂ) := by
  have hf := ht.hasForm_zeroProd
  have hm := ht.zeroProd_mem_PW
  have hl := memℓp_sub_node ht
  simp only [← diffFun_zeroProd]
  refine ⟨fun h x ↦ (hf.conv_eq_of_isExtremal h hl x).symm, fun h ↦ ?_⟩
  exact (hf.isExtremal_of_conv_eq hm hl (c := 1) fun y ↦ by rw [one_mul, ← h y]).2

/-- p. 724: the system of equations for `δ_n = n + 1/2 - t_n` (the survey writes
`δ_n = t_n - n - 1/2`), see `existsUnique_system` for its solution. The index `k` is `k + 1` in the
survey. -/
theorem isExtremal_iff_system {t : ℕ → ℝ} (ht : IsAdmissible t) :
    IsExtremal 1 (zeroProd t) ↔ ∀ k : ℕ,
      HasSum (fun n ↦ ∫ y in (0 : ℝ)..(node n - t n), Real.cos (Real.pi * y) *
          (1 / (node n - y - ((k : ℝ) + 1)) + 1 / (node n - y + ((k : ℝ) + 1))))
        (1 / Real.pi * ∫ x in (-(1 / 2) : ℝ)..(1 / 2),
          Real.cos (Real.pi * x) / (x - ((k : ℝ) + 1)) ^ 2) := by
  exact ht.hasForm_zeroProd.isExtremal_iff_isSolution ht.zeroProd_mem_PW (memℓp_sub_node ht)

/-- p. 724: the system has exactly one solution with `‖δ‖₂ ≤ 0.13`. -/
theorem existsUnique_system : ∃! δ : L2Seq, ‖δ‖ ≤ 0.13 ∧ ∀ k : ℕ,
    HasSum (fun n ↦ ∫ y in (0 : ℝ)..(δ n), Real.cos (Real.pi * y) *
        (1 / (node n - y - ((k : ℝ) + 1)) + 1 / (node n - y + ((k : ℝ) + 1))))
      (1 / Real.pi * ∫ x in (-(1 / 2) : ℝ)..(1 / 2),
        Real.cos (Real.pi * x) / (x - ((k : ℝ) + 1)) ^ 2) := by
  exact (existsUnique_congr fun δ ↦ and_comm).1 existsUnique_isSolution

end FourierExtremal
