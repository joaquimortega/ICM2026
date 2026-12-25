/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.ZeroExpansion
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# The coefficients of the power series of the zeros

The coefficients `a_m` of the series `ρ` of `zeroExpansion` are rational functions, with rational
coefficients, of `π²`, `𝒞₁` and `L_τ(1)` (p. 726 of the paper).

Module document: `blueprint/M08_ZeroExpansion.md`.

## Implementation notes

The proof does not use the function `E` of `zeroExpansion`, nor the fact that `a` is the sequence
of moments. The equation `H(τ_n) = n + 1/2` at the zeros is already an identity
`ρ(x_n) = B(x_n/(1 - x_n ρ(x_n)))` at the points `x_n = 1/(n + 1/2)`, where
`B(y) = (2/π) ∑_j (-1)^j arctan (y/(2π 𝒞₁ τ_j))`. Since `x_n → 0`, this determines the
coefficients of `ρ` one after the other.
-/

@[expose] public section

open Complex Filter Set SummationFilter Topology Asymptotics
open PointEval HB

namespace HBFunction

variable {φ : ℂ → ℂ} {τ : ℕ → ℝ}

/-- A power series which is `O(x^{m+1})` along a sequence tending to `0` has no terms of degree
`≤ m`. -/
private lemma coeff_eq_zero_of_isBigO {e x : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (he : Summable fun n ↦ |e n| * r ^ n) (hx : Tendsto x atTop (𝓝 0)) (hx0 : ∀ n, x n ≠ 0)
    {m : ℕ} (hO : (fun n ↦ ∑' j, e j * x n ^ j) =O[atTop] fun n ↦ x n ^ (m + 1)) :
    ∀ j ≤ m, e j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hxr : ∀ᶠ n in atTop, |x n| ≤ r := by
      have := hx.abs
      rw [abs_zero] at this
      exact this.eventually_le_const hr
    have hs : ∀ y : ℝ, |y| ≤ r → Summable fun i ↦ e i * y ^ i := fun y hy ↦
      he.of_norm_bounded fun i ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        gcongr
    have hlim : Tendsto (fun n ↦ ∑' i, e (i + j) * x n ^ i) atTop (𝓝 (e j)) := by
      have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
        (f := fun n i ↦ e (i + j) * x n ^ i) (g := fun i ↦ e (i + j) * 0 ^ i)
        (bound := fun i ↦ |e (i + j)| * r ^ (i + j) / r ^ j)
        (((summable_nat_add_iff j).2 he).div_const _)
        (fun i ↦ (hx.pow i).const_mul _) (by
          filter_upwards [hxr] with n hn i
          rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_add r, ← mul_assoc,
            mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')]
          gcongr)
      rwa [tsum_eq_single 0 (fun i hi ↦ by rw [zero_pow hi, mul_zero]), pow_zero, mul_one,
        zero_add] at h
    have hfac : ∀ᶠ n in atTop, ∑' i, e i * x n ^ i = x n ^ j * ∑' i, e (i + j) * x n ^ i := by
      filter_upwards [hxr] with n hn
      rw [← (hs _ hn).sum_add_tsum_nat_add j, Finset.sum_eq_zero fun i hi ↦ ?_, zero_add,
        ← tsum_mul_left]
      · exact tsum_congr fun i ↦ by ring
      · rw [ih i (Finset.mem_range.1 hi) (by have := Finset.mem_range.1 hi; lia), zero_mul]
    have hO' : (fun n ↦ x n ^ j * ∑' i, e (i + j) * x n ^ i) =O[atTop]
        fun n ↦ x n ^ j * x n ^ (m + 1 - j) := by
      refine (hO.congr' hfac (Eventually.of_forall fun n ↦ ?_))
      simp only [← pow_add]
      rw [show j + (m + 1 - j) = m + 1 by lia]
    have h0 : Tendsto (fun n ↦ ∑' i, e (i + j) * x n ^ i) atTop (𝓝 0) := by
      have h1 : (fun n ↦ ∑' i, e (i + j) * x n ^ i) =O[atTop] fun n ↦ x n ^ (m + 1 - j) := by
        obtain ⟨c, hc⟩ := hO'.bound
        refine IsBigO.of_bound c (hc.mono fun n hn ↦ ?_)
        rw [norm_mul, norm_mul, mul_left_comm] at hn
        exact le_of_mul_le_mul_left hn (norm_pos_iff.2 (pow_ne_zero _ (hx0 n)))
      refine h1.trans_tendsto ?_
      simpa [zero_pow (show m + 1 - j ≠ 0 by lia)] using hx.pow (m + 1 - j)
    exact tendsto_nhds_unique hlim h0

/-- The Cauchy product of two power series. -/
private lemma hasSum_cauchy {e f : ℕ → ℝ} {y F G : ℝ} (hF : HasSum (fun n ↦ e n * y ^ n) F)
    (hG : HasSum (fun n ↦ f n * y ^ n) G) :
    HasSum (fun n ↦ (∑ i ∈ Finset.range (n + 1), e i * f (n - i)) * y ^ n) (F * G) := by
  have h := hasSum_sum_range_mul_of_summable_norm hF.summable.norm hG.summable.norm
  rw [hF.tsum_eq, hG.tsum_eq] at h
  refine h.congr_fun fun n ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show y ^ n = y ^ i * y ^ (n - i) by rw [← pow_add, Nat.add_sub_cancel' hi']]
  ring

/-- The sums `∑ w_j^{m}`, in the order of `ℕ`. -/
private noncomputable def powSum (w : ℕ → ℝ) (m : ℕ) : ℝ := ∑'[conditional ℕ] j, w j ^ m

/-- Exchange of the two sums in `∑_j ∑_m c_m x^m w_j^{m+1}`. -/
private lemma hasSum_exchange {w c : ℕ → ℝ} {x : ℝ} (hw : ∀ j, |w j| ≤ 1)
    (hw2 : Summable fun j ↦ w j ^ 2) (hw1 : ∃ s, HasSum w s (conditional ℕ))
    (hc : ∀ m, |c m| ≤ 1) (hx : |x| < 1) :
    Summable (fun m ↦ c m * powSum w (m + 1) * x ^ m) ∧
      HasSum (fun j ↦ ∑' m, c m * x ^ m * w j ^ (m + 1))
        (∑' m, c m * powSum w (m + 1) * x ^ m) (conditional ℕ) := by
  obtain ⟨s, hs⟩ := hw1
  have h1 : powSum w 1 = s := by
    unfold powSum
    simp only [pow_one]
    exact hs.tsum_eq
  set F : ℕ → ℕ → ℝ := fun m j ↦ c (m + 1) * x ^ (m + 1) * w j ^ (m + 2) with hF
  have hbound : ∀ m j, ‖F m j‖ ≤ |x| ^ m * w j ^ 2 := by
    intro m j
    simp only [hF]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, pow_add (|w j|), sq_abs]
    have h2 : |x| ^ (m + 1) ≤ |x| ^ m := pow_le_pow_of_le_one (abs_nonneg _) hx.le (Nat.le_succ _)
    have h3 : |w j| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) (hw j)
    calc |c (m + 1)| * |x| ^ (m + 1) * (|w j| ^ m * w j ^ 2)
        ≤ 1 * |x| ^ m * (1 * w j ^ 2) := by
          gcongr
          exact hc _
      _ = |x| ^ m * w j ^ 2 := by ring
  have hFs : Summable (Function.uncurry F) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (abs_nonneg x) hx).mul_of_nonneg hw2
        (fun _ ↦ pow_nonneg (abs_nonneg _) _) fun _ ↦ sq_nonneg _) fun p ↦ hbound p.1 p.2
  have hsum2 : ∀ m, Summable fun j ↦ w j ^ (m + 2) := by
    intro m
    refine hw2.of_norm_bounded fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_pow, pow_add, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (hw j))
  have hm : ∀ m, ∑' j, F m j = c (m + 1) * powSum w (m + 2) * x ^ (m + 1) := by
    intro m
    have h' : HasSum (fun j ↦ w j ^ (m + 2)) (∑' j, w j ^ (m + 2)) (conditional ℕ) :=
      (hsum2 m).hasSum.mono_left (conditional ℕ).le_atTop
    have h : powSum w (m + 2) = ∑' j, w j ^ (m + 2) := h'.tsum_eq
    rw [h]
    simp only [hF]
    rw [tsum_mul_left]
    ring
  have htail : Summable fun m ↦ c (m + 1) * powSum w (m + 1 + 1) * x ^ (m + 1) :=
    hFs.prod.congr fun m ↦ hm m
  have hfull : Summable fun m ↦ c m * powSum w (m + 1) * x ^ m :=
    (summable_nat_add_iff 1).1 htail
  refine ⟨hfull, ?_⟩
  have hj : ∀ j, Summable fun m ↦ F m j := fun j ↦ hFs.prod_symm.prod_factor j
  have hg : Summable fun j ↦ ∑' m, F m j := hFs.prod_symm.prod
  have hsplit : ∀ j, ∑' m, c m * x ^ m * w j ^ (m + 1) = c 0 * w j + ∑' m, F m j := by
    intro j
    have hsj : Summable fun m ↦ c m * x ^ m * w j ^ (m + 1) :=
      (summable_nat_add_iff 1).1 (hj j)
    rw [hsj.tsum_eq_zero_add, pow_zero, mul_one, zero_add, pow_one]
  have hval : ∑' m, c m * powSum w (m + 1) * x ^ m = c 0 * s + ∑' j, ∑' m, F m j := by
    rw [hfull.tsum_eq_zero_add, pow_zero, mul_one, zero_add, h1, hFs.tsum_comm]
    exact congrArg _ (tsum_congr fun m ↦ (hm m).symm)
  rw [hval]
  simp only [hsplit]
  exact (hs.mul_left (c 0)).add (hg.hasSum.mono_left (conditional ℕ).le_atTop)

/-- The field `ℚ(π², 𝒞₁, L_τ(1))`. -/
private noncomputable abbrev coeffField (τ : ℕ → ℝ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ ({Real.pi ^ 2, C₁, altSum τ} : Set ℝ)

private lemma pi_sq_mem (τ : ℕ → ℝ) : Real.pi ^ 2 ∈ coeffField τ :=
  IntermediateField.subset_adjoin ℚ _ (Or.inl rfl)

private lemma C₁_mem (τ : ℕ → ℝ) : C₁ ∈ coeffField τ :=
  IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inl rfl))

private lemma altSum_mem (τ : ℕ → ℝ) : altSum τ ∈ coeffField τ :=
  IntermediateField.subset_adjoin ℚ _ (Or.inr (Or.inr rfl))

/-- The Taylor coefficients of `Φ` are in the field: they satisfy a recursion. -/
private lemma exists_taylor_mem (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (n : ℕ) :
    ∃ r ∈ coeffField τ, iteratedDeriv n (twistedProd τ) 0 / n.factorial = (r : ℂ) := by
  have hC : (0 : ℝ) < C₁ := C₁_pos
  have hC' : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 hC.ne'
  obtain ⟨h0, h1, hrec⟩ := (isEigenfunction_twistedProd hφ hτ).taylor_recursion
  rw [twistedProd_zero] at h0
  set α : ℕ → ℂ := fun n ↦ iteratedDeriv n (twistedProd τ) 0 / n.factorial with hα
  have e0 : α 0 = ((1 : ℝ) : ℂ) := by simp [hα]
  have hd : deriv (twistedProd τ) 0 = altSum τ := by
    have h' := h0
    field_simp at h'
    linear_combination h'
  have e1 : α 1 = (altSum τ : ℂ) := by simp [hα, hd]
  have e2 : α 2 = ((C₁ * (2 + altSum τ / (2 * C₁)) * altSum τ : ℝ) : ℂ) := by
    rw [hd] at h1
    simp only [hα, Nat.factorial_two, Nat.cast_ofNat]
    push_cast
    field_simp at h1 ⊢
    linear_combination h1
  suffices H : ∀ n, (∃ r ∈ coeffField τ, α n = r) ∧ (∃ r ∈ coeffField τ, α (n + 1) = r) ∧
      ∃ r ∈ coeffField τ, α (n + 2) = r from (H n).1
  intro n
  induction n with
  | zero =>
    refine ⟨⟨1, one_mem _, e0⟩, ⟨_, altSum_mem τ, e1⟩, ⟨_, ?_, e2⟩⟩
    exact mul_mem (mul_mem (C₁_mem τ) (add_mem (ofNat_mem _ _)
      (div_mem (altSum_mem τ) (mul_mem (ofNat_mem _ _) (C₁_mem τ))))) (altSum_mem τ)
  | succ n ih =>
    obtain ⟨⟨p, hp, ep⟩, h2, ⟨q, hq, eq⟩⟩ := ih
    refine ⟨h2, ⟨q, hq, eq⟩, ?_⟩
    set r : ℝ := (((n + 2) * (n + 3) + altSum τ / (2 * C₁)) * q + Real.pi ^ 2 / 4 * p) /
      (1 / (2 * C₁) * (n + 3)) with hr
    refine ⟨r, ?_, ?_⟩
    · have hn : (n : ℝ) ∈ coeffField τ := natCast_mem _ _
      exact div_mem (add_mem (mul_mem (add_mem (mul_mem (add_mem hn (ofNat_mem _ _))
        (add_mem hn (ofNat_mem _ _))) (div_mem (altSum_mem τ)
        (mul_mem (ofNat_mem _ _) (C₁_mem τ)))) hq)
        (mul_mem (div_mem (pi_sq_mem τ) (ofNat_mem _ _)) hp))
        (mul_mem (div_mem (one_mem _) (mul_mem (ofNat_mem _ _) (C₁_mem τ)))
        (add_mem hn (ofNat_mem _ _)))
    · have h := hrec n
      change _ * α (n + 3) = _ * α (n + 2) + _ * α n at h
      rw [ep, eq] at h
      change α (n + 3) = r
      have h3 : (n : ℂ) + 3 ≠ 0 := by exact_mod_cast (show n + 3 ≠ 0 by lia)
      rw [hr]
      push_cast
      rw [eq_div_iff (mul_ne_zero (div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hC')) h3)]
      linear_combination h

/-- The numbers `w_j = (-1)^j / τ_j`, the inverses of the zeros of `Φ`. -/
private noncomputable def invZero (τ : ℕ → ℝ) (j : ℕ) : ℝ := (-1) ^ j / τ j

private lemma abs_invZero (hτ : IsZeroSeq φ τ) (j : ℕ) : |invZero τ j| = 1 / τ j := by
  have hp : 0 < τ j := hτ.pos j
  rw [invZero, abs_div, abs_neg_one_pow, abs_of_pos hp]

private lemma abs_invZero_le (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (j : ℕ) :
    |invZero τ j| ≤ 1 := by
  have h : 1 ≤ τ j := (one_lt_tau_zero hφ hτ).le.trans (hτ.1.monotone j.zero_le)
  rw [abs_invZero hτ, div_le_one (by linarith)]
  exact h

private lemma summable_sq_invZero (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    Summable fun j ↦ invZero τ j ^ 2 := by
  obtain ⟨c, hc, hle⟩ := (isAdmissible_of_isExtremal hφ hτ).exists_mul_le
  have h : Summable fun n : ℕ ↦ 1 / c ^ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  refine h.of_nonneg_of_le (fun j ↦ sq_nonneg _) fun j ↦ ?_
  have hp : 0 < c * (j + 1) := by positivity
  rw [← sq_abs, abs_invZero hτ, one_div_mul_one_div, ← mul_pow, div_pow, one_pow]
  push_cast
  exact one_div_le_one_div_of_le (pow_pos hp 2) (pow_le_pow_left₀ hp.le (hle j) 2)

private lemma hasSum_invZero (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    HasSum (invZero τ) (-altSum τ) (conditional ℕ) := by
  refine (isAdmissible_of_isExtremal hφ hτ).hasSum_altSum.neg.congr_fun fun j ↦ ?_
  rw [invZero, pow_succ]
  ring

/-- The power series of the logarithmic derivative of `Φ`. -/
private lemma hasSum_logDeriv_series (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {x : ℝ}
    (hx : |x| < 1) :
    Summable (fun m ↦ powSum (invZero τ) (m + 1) * x ^ m) ∧
      deriv (twistedProd τ) x = -(twistedProd τ x *
        ((∑' m, powSum (invZero τ) (m + 1) * x ^ m : ℝ) : ℂ)) := by
  have ht := isAdmissible_of_isExtremal hφ hτ
  have hp := hτ.pos
  obtain ⟨hs, h⟩ := hasSum_exchange (w := invZero τ) (c := fun _ ↦ 1) (x := x)
    (abs_invZero_le hφ hτ) (summable_sq_invZero hφ hτ) ⟨_, hasSum_invZero hφ hτ⟩
    (fun _ ↦ by simp) hx
  simp only [one_mul] at hs h
  refine ⟨hs, ?_⟩
  have hxτ : ∀ j, |x| < τ j := fun j ↦
    hx.trans ((one_lt_tau_zero hφ hτ).trans_le (hτ.1.monotone j.zero_le))
  have hne : twistedProd τ x ≠ 0 := by
    obtain ⟨p, hp0, hpe⟩ := exists_twistedProd_pos hτ ht (hxτ 0)
    exact hpe ▸ ofReal_ne_zero.2 hp0.ne'
  have hterm : ∀ j, (1 / ((x : ℂ) - (-1) ^ j * τ j)) =
      ((-(∑' m, x ^ m * invZero τ j ^ (m + 1)) : ℝ) : ℂ) := by
    intro j
    have hq : |x * invZero τ j| < 1 := by
      rw [abs_mul, abs_invZero hτ, mul_one_div, div_lt_one (hp j)]
      exact hxτ j
    have h1 : ∑' m, x ^ m * invZero τ j ^ (m + 1) = invZero τ j * (1 - x * invZero τ j)⁻¹ := by
      rw [← tsum_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs]), ← tsum_mul_left]
      exact tsum_congr fun m ↦ by ring
    have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have h2 : (-1) ^ j * τ j ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (hp j).ne'
    have h3 : invZero τ j = 1 / ((-1) ^ j * τ j) := by
      rw [invZero, div_eq_div_iff (hp j).ne' h2]
      linear_combination (τ j) * hsq
    have h4 : 1 / (x - (-1) ^ j * τ j) = -(invZero τ j * (1 - x * invZero τ j)⁻¹) := by
      have h5 : x - (-1) ^ j * τ j ≠ 0 := by
        intro h6
        have := hxτ j
        rw [sub_eq_zero.1 h6, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos (hp j)] at this
        exact lt_irrefl _ this
      have h7 : (-1) ^ j * τ j - x ≠ 0 := fun h ↦ h5 (by linear_combination -h)
      rw [h3]
      generalize (-1) ^ j * τ j = d at h2 h5 h7 ⊢
      have e1 : 1 - x * (1 / d) = (d - x) / d := by rw [mul_one_div, one_sub_div h2]
      have e2 : 1 / d * (d / (d - x)) = 1 / (d - x) := by field_simp
      rw [e1, inv_div, e2, ← div_neg, neg_sub]
    rw [h1, ← h4]
    push_cast
    rfl
  have hlog := ht.hasSum_logDeriv_twistedProd hne
  have h' : HasSum (fun j ↦ 1 / ((x : ℂ) - (-1) ^ j * τ j))
      ((-(∑' m, powSum (invZero τ) (m + 1) * x ^ m) : ℝ) : ℂ) (conditional ℕ) := by
    simp only [hterm]
    exact h.neg.map ofRealCLM ofRealCLM.continuous
  have := hlog.unique h'
  rw [div_eq_iff hne] at this
  rw [this]
  push_cast
  ring

/-- The identity `Φ' = -Φ ∑ T_m z^m` on the Taylor coefficients `α` of `Φ`. -/
private lemma taylor_logDeriv_identity (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {α : ℕ → ℝ}
    (hα : ∀ n, iteratedDeriv n (twistedProd τ) 0 / n.factorial = (α n : ℂ)) (n : ℕ) :
    (n + 1) * α (n + 1) +
      ∑ i ∈ Finset.range (n + 1), α i * powSum (invZero τ) (n - i + 1) = 0 := by
  have ht := isAdmissible_of_isExtremal hφ hτ
  set T : ℕ → ℝ := fun m ↦ powSum (invZero τ) (m + 1)
  have hΦ : ∀ x : ℝ, HasSum (fun n ↦ α n * x ^ n) (twistedProd τ x).re ∧
      (twistedProd τ x).im = 0 := by
    intro x
    have h := Complex.hasSum_taylorSeries_of_entire ht.differentiable_twistedProd 0 x
    have h' : HasSum (fun n ↦ ((α n * x ^ n : ℝ) : ℂ)) (twistedProd τ x) := by
      refine h.congr_fun fun n ↦ ?_
      push_cast
      rw [← hα n, sub_zero, smul_eq_mul, smul_eq_mul]
      ring
    have h1 := h'.map reCLM reCLM.continuous
    have h2 := h'.map imCLM imCLM.continuous
    simp only [Function.comp_def, reCLM_apply, imCLM_apply, ofReal_re, ofReal_im] at h1 h2
    exact ⟨h1, h2.unique hasSum_zero⟩
  have hΦ' : ∀ x : ℝ,
      HasSum (fun n : ℕ ↦ (n + 1) * α (n + 1) * x ^ n) (deriv (twistedProd τ) x).re := by
    intro x
    have h := Complex.hasSum_taylorSeries_of_entire
      (ht.differentiable_twistedProd.deriv) 0 x
    have h' : HasSum (fun n : ℕ ↦ (((n + 1) * α (n + 1) * x ^ n : ℝ) : ℂ))
        (deriv (twistedProd τ) x) := by
      refine h.congr_fun fun n ↦ ?_
      push_cast
      rw [← hα (n + 1), sub_zero, smul_eq_mul, smul_eq_mul, ← iteratedDeriv_succ',
        Nat.factorial_succ]
      have : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
      have : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
      push_cast
      field_simp
    have h1 := h'.map reCLM reCLM.continuous
    simpa only [Function.comp_def, reCLM_apply, ofReal_re] using h1
  set e : ℕ → ℝ := fun n ↦ (n + 1) * α (n + 1) +
    ∑ i ∈ Finset.range (n + 1), α i * T (n - i) with he
  have hzero : ∀ x : ℝ, |x| < 1 → HasSum (fun n ↦ e n * x ^ n) 0 := by
    intro x hx
    obtain ⟨hs, hd⟩ := hasSum_logDeriv_series hφ hτ hx
    have h := (hΦ' x).add (hasSum_cauchy (hΦ x).1 (f := T) hs.hasSum)
    have h0 : (deriv (twistedProd τ) x).re +
        (twistedProd τ x).re * ∑' m, powSum (invZero τ) (m + 1) * x ^ m = 0 := by
      rw [hd, neg_re, re_mul_ofReal, neg_add_cancel]
    rw [h0] at h
    refine h.congr_fun fun n ↦ ?_
    simp only [he]
    ring
  change e n = 0
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  set x : ℕ → ℝ := fun k ↦ 1 / (k + 2) with hx
  have hx1 : ∀ k, |x k| < 1 := fun k ↦ by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [hx, abs_of_pos (by positivity), div_lt_one (by positivity)]
    linarith
  refine coeff_eq_zero_of_isBigO hr ?_ (x := x) ?_ (fun k ↦ ?_) (m := n) ?_ n le_rfl
  · have h := (hzero (1 / 2) (by rw [abs_of_pos hr]; norm_num)).summable.abs
    refine h.congr fun n ↦ ?_
    rw [abs_mul, abs_pow, abs_of_pos hr]
  · have := (tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    simpa [hx] using this
  · exact one_div_ne_zero (by positivity)
  · refine (isBigO_zero _ _).congr_left fun k ↦ ?_
    exact (hzero _ (hx1 k)).tsum_eq.symm

/-- The power sums of the inverses of the zeros are in the field. -/
private lemma powSum_mem (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (n : ℕ) :
    powSum (invZero τ) (n + 1) ∈ coeffField τ := by
  choose α hαm hα using exists_taylor_mem hφ hτ
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := taylor_logDeriv_identity hφ hτ hα n
    have hα0 : α 0 = 1 := by
      have := hα 0
      simp only [iteratedDeriv_zero, twistedProd_zero, Nat.factorial_zero, Nat.cast_one,
        div_one] at this
      exact_mod_cast this.symm
    rw [Finset.sum_range_succ', hα0, one_mul, Nat.sub_zero] at h
    have e' : powSum (invZero τ) (n + 1) = -((n + 1) * α (n + 1)) -
        ∑ i ∈ Finset.range n, α (i + 1) * powSum (invZero τ) (n - (i + 1) + 1) := by
      linear_combination h
    rw [e']
    refine sub_mem (neg_mem (mul_mem (add_mem (natCast_mem _ _) (one_mem _)) (hαm _)))
      (sum_mem fun i hi ↦ mul_mem (hαm _) (ih _ ?_))
    have := Finset.mem_range.1 hi
    lia

/-- The coefficients of `B(y) = (2/π) ∑_j (-1)^j arctan (y/(2π 𝒞₁ τ_j))`. -/
private noncomputable def bCoeff (τ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => 2 / Real.pi * (if Even m then (-1) ^ (m / 2) / ((m + 1) * invConst ^ (m + 1)) else 0) *
      powSum (invZero τ) (m + 1)

private lemma bCoeff_mem (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    ∀ m, bCoeff τ m ∈ coeffField τ
  | 0 => zero_mem _
  | m + 1 => by
    rw [bCoeff]
    refine mul_mem ?_ (powSum_mem hφ hτ m)
    split_ifs with hm
    · obtain ⟨i, rfl⟩ := hm
      have hC : (0 : ℝ) < C₁ := C₁_pos
      have e : 2 / Real.pi * ((-1) ^ ((i + i) / 2) /
            ((((i + i : ℕ) : ℝ) + 1) * invConst ^ (i + i + 1))) =
          2 * (-1) ^ i / ((((i + i : ℕ) : ℝ) + 1) * (2 * C₁) ^ (i + i + 1) *
            (Real.pi ^ 2) ^ (i + 1)) := by
        rw [show (i + i) / 2 = i by lia, invConst]
        have := Real.pi_pos
        field_simp
        ring
      rw [e]
      exact div_mem (mul_mem (ofNat_mem _ _) (pow_mem (neg_mem (one_mem _)) _))
        (mul_mem (mul_mem (add_mem (natCast_mem _ _) (one_mem _))
          (pow_mem (mul_mem (ofNat_mem _ _) (C₁_mem τ)) _)) (pow_mem (pi_sq_mem τ) _))
    · rw [mul_zero]
      exact zero_mem _

/-- `B(y)` for `|y| < 1`: its power series, which converges absolutely. -/
private lemma hasSum_arctan_series (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {y : ℝ}
    (hy : |y| < 1) :
    Summable (fun m ↦ bCoeff τ m * y ^ m) ∧
      HasSum (fun j ↦ (-1) ^ j * Real.arctan (y / (invConst * τ j)))
        (Real.pi / 2 * ∑' m, bCoeff τ m * y ^ m) (conditional ℕ) := by
  have hk1 : 1 ≤ invConst := le_trans (by linarith [Real.pi_gt_three]) pi_le_invConst
  have hk := invConst_pos
  set c : ℕ → ℝ := fun m ↦
    if Even m then (-1) ^ (m / 2) / ((m + 1) * invConst ^ (m + 1)) else 0 with hc
  have hcle : ∀ m, |c m| ≤ 1 := by
    intro m
    simp only [hc]
    split_ifs
    · have h1 : 1 ≤ (m + 1) * invConst ^ (m + 1) :=
        one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hk1)
      rw [abs_div, abs_neg_one_pow, abs_of_pos (lt_of_lt_of_le one_pos h1),
        div_le_one (lt_of_lt_of_le one_pos h1)]
      exact h1
    · simp
  obtain ⟨hs, h⟩ := hasSum_exchange (w := invZero τ) (c := c) (x := y)
    (abs_invZero_le hφ hτ) (summable_sq_invZero hφ hτ) ⟨_, hasSum_invZero hφ hτ⟩ hcle hy
  have e : ∀ m, bCoeff τ (m + 1) * y ^ (m + 1) =
      2 / Real.pi * y * (c m * powSum (invZero τ) (m + 1) * y ^ m) := by
    intro m
    simp only [bCoeff, hc]
    ring
  have hsB : Summable fun m ↦ bCoeff τ m * y ^ m := by
    refine (summable_nat_add_iff 1).1 ?_
    simp only [e]
    exact hs.mul_left _
  have hval : ∑' m, bCoeff τ m * y ^ m =
      2 / Real.pi * y * ∑' m, c m * powSum (invZero τ) (m + 1) * y ^ m := by
    rw [hsB.tsum_eq_zero_add, ← tsum_mul_left]
    simp only [e]
    rw [show bCoeff τ 0 = 0 from rfl, zero_mul, zero_add]
  refine ⟨hsB, ?_⟩
  rw [hval, show ∀ S, Real.pi / 2 * (2 / Real.pi * y * S) = y * S from fun S ↦ by
    field_simp]
  refine (h.mul_left y).congr_fun fun j ↦ ?_
  have hq : ‖y * invZero τ j / invConst‖ < 1 := by
    rw [norm_div, norm_mul, Real.norm_of_nonneg hk.le, Real.norm_eq_abs, Real.norm_eq_abs,
      div_lt_one hk]
    exact lt_of_lt_of_le
      ((mul_le_of_le_one_right (abs_nonneg _) (abs_invZero_le hφ hτ j)).trans_lt hy) hk1
  have harc : (-1) ^ j * Real.arctan (y / (invConst * τ j)) =
      Real.arctan (y * invZero τ j / invConst) := by
    have e1 : y * invZero τ j / invConst = (-1) ^ j * (y / (invConst * τ j)) := by
      rw [invZero]
      ring
    rcases Nat.even_or_odd j with hj | hj
    · rw [e1, hj.neg_one_pow, one_mul, one_mul]
    · rw [e1, hj.neg_one_pow, neg_one_mul, neg_one_mul, Real.arctan_neg]
  rw [harc, ← tsum_mul_left, ← (Real.hasSum_arctan hq).tsum_eq]
  have hinj : Function.Injective fun i : ℕ ↦ 2 * i := mul_right_injective₀ two_ne_zero
  rw [← hinj.tsum_eq (f := fun m ↦ y * (c m * y ^ m * invZero τ j ^ (m + 1)))]
  · refine tsum_congr fun i ↦ ?_
    simp only [hc, even_two_mul, ite_true, Nat.mul_div_cancel_left _ two_pos]
    push_cast
    rw [div_pow, mul_pow]
    field_simp
    ring
  · intro m hm
    rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
    · exact ⟨i, rfl⟩
    · exact absurd (show y * (c (2 * i + 1) * y ^ (2 * i + 1) * invZero τ j ^ (2 * i + 1 + 1)) = 0
        by simp [hc]) hm

/-- At `y = 1/τ_n` the function `B` gives `n + 1/2 - τ_n`. -/
private lemma node_sub_eq_tsum (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (n : ℕ) :
    node n - τ n = ∑' m, bCoeff τ m * (1 / τ n) ^ m := by
  have hp := hτ.pos
  have hτ1 : 1 < τ n := (one_lt_tau_zero hφ hτ).trans_le (hτ.1.monotone n.zero_le)
  have hy : |1 / τ n| < 1 := by
    rw [abs_of_pos (one_div_pos.2 (hp n)), div_lt_one (hp n)]
    exact hτ1
  obtain ⟨-, h⟩ := hasSum_arctan_series hφ hτ hy
  have h' : HasSum (fun j ↦ (-1) ^ j * arctan (1 / (invConst * τ n * τ j)))
      ((Real.pi / 2 * ∑' m, bCoeff τ m * (1 / τ n) ^ m : ℝ) : ℂ) (conditional ℕ) := by
    refine (h.map ofRealCLM ofRealCLM.continuous).congr_fun fun j ↦ ?_
    have e : (1 / (invConst * τ n * τ j) : ℂ) = ((1 / τ n / (invConst * τ j) : ℝ) : ℂ) := by
      push_cast
      rw [div_div]
      congr 1
      ring
    rw [e, ← ofReal_arctan, Function.comp_apply, ofRealCLM_apply]
    push_cast
    rfl
  have h1 := (hasSum_phaseSum hτ _).unique h'
  have h2 := phase_zero hφ hτ n
  rw [phase, h1] at h2
  have h3 : τ n + 2 / Real.pi * (Real.pi / 2 * ∑' m, bCoeff τ m * (1 / τ n) ^ m) = node n := by
    exact_mod_cast h2
  rw [show ∀ S, 2 / Real.pi * (Real.pi / 2 * S) = S from fun S ↦ by field_simp] at h3
  linarith

/-- A series which converges at `x = 1/(1 + 1/2)` converges absolutely at `1/2`. -/
private lemma summable_abs_coeff {a : ℕ → ℝ} (ha : Summable fun j ↦ a j * (1 / node 0) ^ j) :
    Summable fun j ↦ |a j| * (1 / 2) ^ j := by
  have h0 : 1 / node 0 = 2 / 3 := by
    rw [node]
    norm_num
  obtain ⟨M, hM⟩ := ha.tendsto_atTop_zero.abs.bddAbove_range
  have hb : ∀ j, |a j| * (1 / 2) ^ j ≤ M * (3 / 4) ^ j := by
    intro j
    have h1 : |a j * (1 / node 0) ^ j| ≤ M := hM ⟨j, rfl⟩
    rw [h0, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 / 3) ^ j)] at h1
    have h2 : (1 / 2 : ℝ) ^ j = (2 / 3) ^ j * (3 / 4) ^ j := by
      rw [← mul_pow]
      norm_num
    rw [h2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  exact Summable.of_nonneg_of_le (fun j ↦ by positivity) hb
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M)

/-- A polynomial as a power series. -/
private lemma hasSum_coeff_aeval {F : IntermediateField ℚ ℝ} (p : Polynomial F) (y : ℝ) :
    HasSum (fun j ↦ (p.coeff j : ℝ) * y ^ j) (Polynomial.aeval y p) := by
  have h : Polynomial.aeval y p = ∑ j ∈ Finset.range (p.natDegree + 1),
      (p.coeff j : ℝ) * y ^ j := by
    rw [Polynomial.aeval_eq_sum_range]
    rfl
  rw [h]
  refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hj), ZeroMemClass.coe_zero,
    zero_mul]

/-- The remainder of order `m` of a power series is `O(x^m)` along a sequence `x → 0`. -/
private lemma isBigO_tsum_sub_sum {a x : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (ha : Summable fun j ↦ |a j| * r ^ j) (hx : Tendsto x atTop (𝓝 0)) (m : ℕ) :
    (fun n ↦ (∑' j, a j * x n ^ j) - ∑ j ∈ Finset.range m, a j * x n ^ j)
      =O[atTop] fun n ↦ x n ^ m := by
  have hxr : ∀ᶠ n in atTop, |x n| ≤ r := by
    have := hx.abs
    rw [abs_zero] at this
    exact this.eventually_le_const hr
  have h2 : Summable fun j ↦ |a (j + m)| * r ^ j := by
    refine (((summable_nat_add_iff m).2 ha).div_const (r ^ m)).congr fun j ↦ ?_
    rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ hr.ne')]
  refine IsBigO.of_bound (∑' j, |a (j + m)| * r ^ j) (hxr.mono fun n hn ↦ ?_)
  have hs : Summable fun j ↦ a j * x n ^ j := ha.of_norm_bounded fun j ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    gcongr
  have h1 : (∑' j, a j * x n ^ j) - ∑ j ∈ Finset.range m, a j * x n ^ j =
      x n ^ m * ∑' j, a (j + m) * x n ^ j := by
    rw [← hs.sum_add_tsum_nat_add m, add_sub_cancel_left, ← tsum_mul_left]
    exact tsum_congr fun j ↦ by ring
  rw [h1, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (tsum_of_norm_bounded h2.hasSum fun j ↦ ?_) (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  gcongr

/-- If `ρ - σ = O(x^m)`, `ρ → 0` and `σ` converges, then `x/(1 - xρ) - x/(1 - xσ)` is
`O(x^{m+1})`. -/
private lemma isBigO_div_sub_div {x ρ σ : ℕ → ℝ} {c : ℝ} {m : ℕ} (hx : Tendsto x atTop (𝓝 0))
    (hρ : Tendsto ρ atTop (𝓝 0)) (hσ : Tendsto σ atTop (𝓝 c))
    (h : (fun n ↦ ρ n - σ n) =O[atTop] fun n ↦ x n ^ m) :
    (fun n ↦ x n / (1 - x n * ρ n) - x n / (1 - x n * σ n))
      =O[atTop] fun n ↦ x n ^ (m + 1) := by
  have hden : Tendsto (fun n ↦ 1 - x n * ρ n) atTop (𝓝 1) := by
    simpa using (hx.mul hρ).const_sub 1
  have hden' : Tendsto (fun n ↦ 1 - x n * σ n) atTop (𝓝 1) := by
    simpa using (hx.mul hσ).const_sub 1
  have h1 := ((isBigO_refl x atTop).mul h).mul
    ((hx.mul ((hden.inv₀ one_ne_zero).mul (hden'.inv₀ one_ne_zero))).isBigO_one ℝ)
  refine h1.congr' ?_ (Eventually.of_forall fun n ↦ by ring)
  filter_upwards [hden.eventually_ne one_ne_zero, hden'.eventually_ne one_ne_zero]
    with n h2 h3
  field_simp
  ring

/-- `n + 1/2 - τ_n = B(1/τ_n)`, up to an error `O(x_n^{m+1})`, if `B` is cut at the order `m`. -/
private lemma isBigO_node_sub_sum_bCoeff (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) (m : ℕ) :
    (fun n ↦ (node n - τ n) - ∑ i ∈ Finset.range (m + 1), bCoeff τ i * (1 / τ n) ^ i)
      =O[atTop] fun n ↦ (1 / node n) ^ (m + 1) := by
  have hyx : (fun n ↦ 1 / τ n) =O[atTop] fun n ↦ 1 / node n := by
    refine IsBigO.of_bound 2 (Eventually.of_forall fun n ↦ ?_)
    have h1 := add_one_lt_tau hφ hτ n
    have h2 : node n ≤ 2 * τ n := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      rw [node]
      linarith
    rw [Real.norm_of_nonneg (one_div_pos.2 (hτ.pos n)).le,
      Real.norm_of_nonneg (one_div_pos.2 (node_pos n)).le, mul_one_div,
      div_le_div_iff₀ (hτ.pos n) (node_pos n), one_mul]
    exact h2
  have hy : Tendsto (fun n ↦ 1 / τ n) atTop (𝓝 0) := by
    simp only [one_div]
    exact hτ.2.2.1.inv_tendsto_atTop
  obtain ⟨hs, -⟩ := hasSum_arctan_series hφ hτ (y := 3 / 4) (by rw [abs_of_pos] <;> norm_num)
  have hs' : Summable fun j ↦ |bCoeff τ j| * (3 / 4) ^ j := by
    refine hs.abs.congr fun j ↦ ?_
    rw [abs_mul, abs_pow, abs_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)]
  refine ((isBigO_tsum_sub_sum (by norm_num) hs' hy (m + 1)).congr_left fun n ↦ ?_).trans
    (hyx.pow _)
  rw [node_sub_eq_tsum hφ hτ n]

/-- `ρ(x_n) = B(x_n/(1 - x_n σ_n))` up to `O(x_n^{m+1})`, where `x_n = 1/(n + 1/2)`,
`ρ(x_n) = n + 1/2 - τ_n`, `B` is cut at the order `m`, and `σ_n = ρ(x_n) + O(x_n^m)`. -/
private lemma isBigO_node_sub_sum_bCoeff_div (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {m : ℕ}
    {σ : ℕ → ℝ} {c : ℝ} (hσ : Tendsto σ atTop (𝓝 c))
    (h : (fun n ↦ (node n - τ n) - σ n) =O[atTop] fun n ↦ (1 / node n) ^ m) :
    (fun n ↦ (node n - τ n) -
        ∑ i ∈ Finset.range (m + 1), bCoeff τ i * (1 / node n / (1 - 1 / node n * σ n)) ^ i)
      =O[atTop] fun n ↦ (1 / node n) ^ (m + 1) := by
  set x : ℕ → ℝ := fun n ↦ 1 / node n with hx
  have hx0 : ∀ n, 0 < x n := fun n ↦ one_div_pos.2 (node_pos n)
  have hxt : Tendsto x atTop (𝓝 0) := by
    simp only [hx, one_div]
    exact tendsto_node_atTop.inv_tendsto_atTop
  set ρ : ℕ → ℝ := fun n ↦ node n - τ n with hρ
  have hρ0 : Tendsto ρ atTop (𝓝 0) := by
    obtain ⟨hpos, -, K, hK, -⟩ := node_sub_zero hφ hτ
    exact squeeze_zero (fun n ↦ (hpos n).le) hK (tendsto_node_atTop.const_div_atTop K)
  set y : ℕ → ℝ := fun n ↦ 1 / τ n
  set y' : ℕ → ℝ := fun n ↦ x n / (1 - x n * σ n)
  have hyx : ∀ n, y n = x n / (1 - x n * ρ n) := by
    intro n
    have h1 : 1 - x n * ρ n = x n * τ n := by
      have := (node_pos n).ne'
      simp only [hx, hρ]
      field_simp
      ring
    rw [h1, div_mul_cancel_left₀ (hx0 n).ne']
    exact one_div _
  have hyt : Tendsto y atTop (𝓝 0) := by
    simp only [y, one_div]
    exact hτ.2.2.1.inv_tendsto_atTop
  have hy't : Tendsto y' atTop (𝓝 0) := by
    have := hxt.div ((hxt.mul hσ).const_sub 1) (by simp)
    rwa [zero_div] at this
  have hdiff : (fun n ↦ y n - y' n) =O[atTop] fun n ↦ x n ^ (m + 1) :=
    (isBigO_div_sub_div hxt hρ0 hσ h).congr_left fun n ↦ by rw [hyx n]
  have hB1 : (fun n ↦ ρ n - ∑ i ∈ Finset.range (m + 1), bCoeff τ i * y n ^ i)
      =O[atTop] fun n ↦ x n ^ (m + 1) := isBigO_node_sub_sum_bCoeff hφ hτ m
  have hB2 : (fun n ↦ ∑ i ∈ Finset.range (m + 1), bCoeff τ i * (y n ^ i - y' n ^ i))
      =O[atTop] fun n ↦ x n ^ (m + 1) := by
    suffices H : ∀ i, (fun n ↦ y n ^ i - y' n ^ i) =O[atTop] fun n ↦ x n ^ (m + 1) from
      IsBigO.fun_sum fun i _ ↦ (H i).const_mul_left (bCoeff τ i)
    intro i
    have hg : Tendsto (fun n ↦ ∑ k ∈ Finset.range i, y n ^ k * y' n ^ (i - 1 - k)) atTop
        (𝓝 (∑ k ∈ Finset.range i, (0 : ℝ) ^ k * 0 ^ (i - 1 - k))) :=
      tendsto_finsetSum _ fun k _ ↦ (hyt.pow k).mul (hy't.pow _)
    have h := (hg.isBigO_one ℝ).mul hdiff
    refine h.congr (fun n ↦ geom_sum₂_mul _ _ _) fun n ↦ one_mul _
  refine (hB1.add hB2).congr_left fun n ↦ ?_
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- The coefficients of `x^m` on the two sides of `ρ(x) = B(x/(1 - xρ(x)))`, after truncation of
`ρ` at the order `m` and multiplication by `(1 - xρ(x))^m`. -/
private lemma sum_coeff_mul_eq (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, HasSum (fun m ↦ a m * (1 / node n) ^ m) (node n - τ n)) (m : ℕ)
    (D N : Polynomial (coeffField τ))
    (hD : ∀ y : ℝ, Polynomial.aeval y D = (1 - y * ∑ j ∈ Finset.range m, a j * y ^ j) ^ m)
    (hN : ∀ y : ℝ, Polynomial.aeval y N = ∑ i ∈ Finset.range (m + 1),
      bCoeff τ i * y ^ i * (1 - y * ∑ j ∈ Finset.range m, a j * y ^ j) ^ (m - i)) :
    ∑ i ∈ Finset.range (m + 1), a i * (D.coeff (m - i) : ℝ) = N.coeff m := by
  set x : ℕ → ℝ := fun n ↦ 1 / node n with hx
  have hx0 : ∀ n, 0 < x n := fun n ↦ one_div_pos.2 (node_pos n)
  have hxt : Tendsto x atTop (𝓝 0) := by
    simp only [hx, one_div]
    exact tendsto_node_atTop.inv_tendsto_atTop
  -- the series of `a` converges absolutely at `1/2`
  set r : ℝ := 1 / 2 with hr
  have hr0 : 0 < r := by norm_num [hr]
  have habs : Summable fun j ↦ |a j| * r ^ j := summable_abs_coeff (ha 0).summable
  have hρ : ∀ y : ℝ, |y| ≤ r → Summable fun j ↦ a j * y ^ j := fun y hy ↦
    habs.of_norm_bounded fun j ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      gcongr
  set σ : ℝ → ℝ := fun y ↦ ∑ j ∈ Finset.range m, a j * y ^ j with hσ
  set e : ℕ → ℝ := fun j ↦
    (∑ i ∈ Finset.range (j + 1), a i * (D.coeff (j - i) : ℝ)) - (N.coeff j : ℝ) with he
  have hsum : ∀ y : ℝ, |y| ≤ r → HasSum (fun j ↦ e j * y ^ j)
      ((∑' j, a j * y ^ j) * Polynomial.aeval y D - Polynomial.aeval y N) := by
    intro y hy
    refine ((hasSum_cauchy (hρ y hy).hasSum (hasSum_coeff_aeval D y)).sub
      (hasSum_coeff_aeval N y)).congr_fun fun j ↦ ?_
    simp only [he]
    ring
  -- the asymptotic estimate
  have hxr : ∀ᶠ n in atTop, x n ≤ r := hxt.eventually_le_const hr0
  set ρ : ℕ → ℝ := fun n ↦ node n - τ n
  have hρx : ∀ n, ∑' j, a j * x n ^ j = ρ n := fun n ↦ (ha n).tsum_eq
  have htail : (fun n ↦ ρ n - σ (x n)) =O[atTop] fun n ↦ x n ^ m :=
    (isBigO_tsum_sub_sum hr0 habs hxt m).congr_left fun n ↦ by rw [hρx]
  have hσ1 : Tendsto (fun n ↦ σ (x n)) atTop (𝓝 (σ 0)) := by
    have : Continuous σ := by
      simp only [hσ]
      fun_prop
    exact (this.tendsto 0).comp hxt
  set y' : ℕ → ℝ := fun n ↦ x n / (1 - x n * σ (x n)) with hy'
  have hden' : Tendsto (fun n ↦ 1 - x n * σ (x n)) atTop (𝓝 1) := by
    simpa using (hxt.mul hσ1).const_sub 1
  have hB : (fun n ↦ ρ n - ∑ i ∈ Finset.range (m + 1), bCoeff τ i * y' n ^ i)
      =O[atTop] fun n ↦ x n ^ (m + 1) := isBigO_node_sub_sum_bCoeff_div hφ hτ hσ1 htail
  have hO : (fun n ↦ ∑' j, e j * x n ^ j) =O[atTop] fun n ↦ x n ^ (m + 1) := by
    have h1 := ((hden'.pow m).isBigO_one ℝ).mul hB
    refine h1.congr' ?_ (Eventually.of_forall fun n ↦ one_mul _)
    filter_upwards [hxr, hden'.eventually_ne one_ne_zero] with n hn h2
    have hxn : |x n| ≤ r := by rwa [abs_of_pos (hx0 n)]
    rw [(hsum _ hxn).tsum_eq, hρx, hD, hN]
    change _ = ρ n * (1 - x n * σ (x n)) ^ m -
      ∑ i ∈ Finset.range (m + 1), bCoeff τ i * x n ^ i * (1 - x n * σ (x n)) ^ (m - i)
    have h3 : ∑ i ∈ Finset.range (m + 1),
          bCoeff τ i * x n ^ i * (1 - x n * σ (x n)) ^ (m - i) =
        (1 - x n * σ (x n)) ^ m * ∑ i ∈ Finset.range (m + 1), bCoeff τ i * y' n ^ i := by
      refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans (Finset.mul_sum _ _ _).symm
      have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [pow_sub₀ _ h2 hi']
      simp only [hy', div_pow]
      ring
    rw [h3]
    ring
  have he_abs : Summable fun j ↦ |e j| * r ^ j := by
    refine (hsum r (by rw [abs_of_pos hr0])).summable.abs.congr fun j ↦ ?_
    rw [abs_mul, abs_pow, abs_of_pos hr0]
  exact sub_eq_zero.1
    (coeff_eq_zero_of_isBigO hr0 he_abs hxt (fun n ↦ (hx0 n).ne') hO m le_rfl)

/-- The coefficients of `ρ` are in the field generated by `π²`, `𝒞₁` and `L_τ(1)`. The coefficients
are determined by the zeros. -/
theorem zeroExpansion_coeff_mem (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, HasSum (fun m ↦ a m * (1 / node n) ^ m) (node n - τ n)) (m : ℕ) :
    a m ∈ IntermediateField.adjoin ℚ ({Real.pi ^ 2, C₁, altSum τ} : Set ℝ) := by
  change a m ∈ coeffField τ
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    -- the truncation of `ρ`, as a polynomial over the field
    set P : Polynomial (coeffField τ) :=
      ∑ j : Fin m, Polynomial.C ⟨a j, ih j j.isLt⟩ * Polynomial.X ^ (j : ℕ) with hP
    set b : ℕ → coeffField τ := fun i ↦ ⟨bCoeff τ i, bCoeff_mem hφ hτ i⟩
    set Q : Polynomial (coeffField τ) := 1 - Polynomial.X * P with hQ
    set D := Q ^ m with hD
    set N : Polynomial (coeffField τ) := ∑ i ∈ Finset.range (m + 1),
      Polynomial.C (b i) * Polynomial.X ^ i * Q ^ (m - i) with hN
    have hQe : ∀ y : ℝ,
        Polynomial.aeval y Q = 1 - y * ∑ j ∈ Finset.range m, a j * y ^ j := by
      intro y
      simp only [hQ, hP, map_sub, map_one, map_mul, map_sum, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X]
      exact congrArg (1 - y * ·) (Fin.sum_univ_eq_sum_range (fun j ↦ a j * y ^ j) m)
    have h := sum_coeff_mul_eq hφ hτ ha m D N (fun y ↦ by rw [hD, map_pow, hQe]) fun y ↦ by
      simp only [hN, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hQe]
      rfl
    have hD0 : (D.coeff 0 : ℝ) = 1 := by
      have h : D.coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, hD, hQ]
        simp
      rw [h, OneMemClass.coe_one]
    rw [Finset.sum_range_succ, Nat.sub_self, hD0, mul_one] at h
    have h' : a m = (N.coeff m : ℝ) - ∑ i ∈ Finset.range m, a i * (D.coeff (m - i) : ℝ) := by
      linear_combination h
    rw [h']
    exact sub_mem (SetLike.coe_mem _)
      (sum_mem fun i hi ↦ mul_mem (ih i (Finset.mem_range.1 hi)) (SetLike.coe_mem _))

end HBFunction
