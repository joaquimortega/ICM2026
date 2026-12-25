/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Legendre polynomials on `[-1, 1]`

The Legendre polynomial `P_m` in terms of the shifted Legendre polynomial of Mathlib, with the
differential equation, the recursion of Bonnet and a crude bound.
-/

@[expose] public section

open Set Polynomial

namespace HBFunction

/-- The Legendre polynomial `P_m(ξ)`: Mathlib's `Polynomial.shiftedLegendre m` at `(1 - ξ)/2`. -/
noncomputable def legendreP (m : ℕ) (ξ : ℝ) : ℝ :=
  Polynomial.aeval ((1 - ξ) / 2) (Polynomial.shiftedLegendre m)

/-- The absolute value of the coefficient of `X^k` in the shifted Legendre polynomial. -/
private def legCoeff (m k : ℕ) : ℤ := m.choose k * (m + k).choose m

private theorem coeff_shifted (m k : ℕ) :
    (shiftedLegendre m).coeff k = (-1) ^ k * legCoeff m k := by
  rw [coeff_shiftedLegendre, legCoeff]; ring

private theorem legCoeff_succ_right (m k : ℕ) :
    legCoeff m (k + 1) * (k + 1) ^ 2 = legCoeff m k * ((m - k) * (m + k + 1)) := by
  have h1 : (m.choose (k + 1) : ℤ) * (k + 1) = m.choose k * (m - k) := by
    rcases le_or_gt k m with h | h
    · have := Nat.choose_succ_right_eq m k
      rw [← Nat.cast_sub h]
      exact_mod_cast this
    · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt h)]
  have h2 : ((m + (k + 1)).choose m : ℤ) * (k + 1) = (m + k).choose m * (m + k + 1) := by
    have := Nat.choose_mul_succ_eq (m + k) m
    rw [show m + k + 1 - m = k + 1 by omega] at this
    rw [← add_assoc]
    exact_mod_cast this.symm
  unfold legCoeff
  linear_combination ((m + (k + 1)).choose m : ℤ) * (k + 1) * h1 +
    (m.choose k : ℤ) * (m - k) * h2

private theorem legCoeff_succ_left (m k : ℕ) :
    legCoeff (m + 1) k * (m + 1 - k) = legCoeff m k * (m + 1 + k) := by
  have h1 : ((m + 1).choose k : ℤ) * (m + 1 - k) = m.choose k * (m + 1) := by
    rcases le_or_gt k (m + 1) with h | h
    · have := Nat.choose_mul_succ_eq m k
      have h' : ((m + 1 - k : ℕ) : ℤ) = m + 1 - k := by rw [Nat.cast_sub h]; push_cast; ring
      rw [← h']
      exact_mod_cast this.symm
    · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_lt h)]
  have h2 : ((m + 1 + k).choose (m + 1) : ℤ) * (m + 1) = (m + k).choose m * (m + 1 + k) := by
    have := Nat.add_one_mul_choose_eq (m + k) m
    rw [show m + 1 + k = m + k + 1 by omega]
    rw [show (m : ℤ) + 1 + k = ((m + k + 1 : ℕ) : ℤ) by push_cast; ring,
      mul_comm ((Nat.choose (m + k) m : ℕ) : ℤ)]
    exact_mod_cast this.symm
  unfold legCoeff
  linear_combination ((m + 1 + k).choose (m + 1) : ℤ) * h1 + (m.choose k : ℤ) * h2

/-- The differential equation of the shifted Legendre polynomials. -/
private theorem shifted_ode (m : ℕ) :
    derivative ((X - X ^ 2) * derivative (shiftedLegendre m)) +
      C ((m : ℤ) * (m + 1)) * shiftedLegendre m = 0 := by
  ext k
  have hk : ((X - X ^ 2) * derivative (shiftedLegendre m)).coeff (k + 1) =
      (shiftedLegendre m).coeff (k + 1) * (k + 1) - (shiftedLegendre m).coeff k * k := by
    rw [sub_mul, coeff_sub, coeff_X_mul, coeff_derivative, sq, mul_assoc, coeff_X_mul]
    cases k with
    | zero => simp
    | succ j => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  rw [coeff_add, coeff_derivative, hk, coeff_C_mul, coeff_zero, coeff_shifted, coeff_shifted]
  linear_combination (-(-1 : ℤ) ^ k) * legCoeff_succ_right m k

/-- Bonnet's recursion for the shifted Legendre polynomials. -/
private theorem shifted_bonnet (m : ℕ) :
    C (2 * m + 3 : ℤ) * ((1 - C 2 * X) * shiftedLegendre (m + 1)) =
      C (m + 2 : ℤ) * shiftedLegendre (m + 2) + C (m + 1 : ℤ) * shiftedLegendre m := by
  ext k
  rw [coeff_C_mul, coeff_add, coeff_C_mul, coeff_C_mul, sub_mul, one_mul, coeff_sub,
    mul_assoc, coeff_C_mul]
  cases k with
  | zero =>
    rw [coeff_X_mul_zero]
    simp only [coeff_shifted, legCoeff]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, add_zero, Nat.choose_self,
      mul_one, mul_zero, sub_zero]
    ring
  | succ j =>
    rw [coeff_X_mul]
    simp only [coeff_shifted]
    have hA : legCoeff (m + 1) (j + 1) * (j + 1) ^ 2 =
        legCoeff (m + 1) j * ((m + 1 - j) * (m + j + 2)) := by
      rw [legCoeff_succ_right]; push_cast; ring
    have hB : legCoeff (m + 2) (j + 1) * (j + 1) ^ 2 =
        legCoeff (m + 1) j * ((m + j + 2) * (m + j + 3)) := by
      have h := legCoeff_succ_left (m + 1) j
      rw [legCoeff_succ_right]
      push_cast at h ⊢
      linear_combination ((m : ℤ) + 2 + j + 1) * h
    have hC : legCoeff m (j + 1) * (j + 1) ^ 2 =
        legCoeff (m + 1) j * ((m + 1 - j) * (m - j)) := by
      have h := legCoeff_succ_left m j
      rw [legCoeff_succ_right]
      linear_combination (-((m : ℤ) - j)) * h
    have key : (2 * m + 3) * (legCoeff (m + 1) (j + 1) + 2 * legCoeff (m + 1) j) =
        (m + 2) * legCoeff (m + 2) (j + 1) + (m + 1) * legCoeff m (j + 1) := by
      have hj : ((j : ℤ) + 1) ^ 2 ≠ 0 := by positivity
      apply mul_right_cancel₀ hj
      linear_combination (2 * (m : ℤ) + 3) * hA - ((m : ℤ) + 2) * hB - ((m : ℤ) + 1) * hC
    linear_combination (-(-1 : ℤ) ^ j) * key

private theorem legendreP_eq_sum (m : ℕ) (ξ : ℝ) :
    legendreP m ξ = ∑ k ∈ Finset.range (m + 1),
      (((-1) ^ k * legCoeff m k : ℤ) : ℝ) * ((1 - ξ) / 2) ^ k := by
  rw [legendreP, aeval_eq_sum_range, natDegree_shiftedLegendre]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_shifted, zsmul_eq_mul]

/-- `P_m` is smooth. -/
theorem contDiff_legendreP (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (legendreP m) :=
  (contDiff_aeval (shiftedLegendre m) _).comp ((contDiff_const.sub contDiff_id).div_const 2)

/-- `P_0 = 1`. -/
@[simp]
theorem legendreP_zero (ξ : ℝ) : legendreP 0 ξ = 1 := by
  simp [legendreP_eq_sum, legCoeff]

/-- `P_1(ξ) = ξ`. -/
@[simp]
theorem legendreP_one (ξ : ℝ) : legendreP 1 ξ = ξ := by
  rw [legendreP_eq_sum]
  simp only [legCoeff, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Int.cast_add,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
    Nat.choose_succ_self_right, zero_add, mul_one, pow_one, Nat.choose_self, one_mul,
    neg_mul, Nat.reduceAdd]
  ring

/-- `P_m(1) = 1`. -/
theorem legendreP_apply_one (m : ℕ) : legendreP m 1 = 1 := by
  rw [legendreP_eq_sum, Finset.sum_range_succ']
  simp [legCoeff]

/-- `P_m(-1) = (-1)^m`. -/
theorem legendreP_apply_neg_one (m : ℕ) : legendreP m (-1) = (-1) ^ m := by
  have h := legendreP_apply_one m
  unfold legendreP at h ⊢
  rw [shiftedLegendre_eval_symm]
  norm_num at h ⊢
  simp [h]

private theorem hasDerivAt_aeval_half (p : ℤ[X]) (ξ : ℝ) :
    HasDerivAt (fun η : ℝ ↦ aeval ((1 - η) / 2) p)
      (aeval ((1 - ξ) / 2) (derivative p) * (-1 / 2)) ξ := by
  have h : HasDerivAt (fun η : ℝ ↦ (1 - η) / 2) (-1 / 2) ξ :=
    ((hasDerivAt_id' ξ).const_sub 1).div_const 2
  exact (p.hasDerivAt_aeval ((1 - ξ) / 2)).comp ξ h

private theorem deriv_legendreP (m : ℕ) :
    deriv (legendreP m) =
      fun ξ ↦ aeval ((1 - ξ) / 2) (derivative (shiftedLegendre m)) * (-1 / 2) :=
  funext fun ξ ↦ (hasDerivAt_aeval_half _ ξ).deriv

/-- The differential equation `((ξ² - 1) P_m')' = m (m + 1) P_m`. -/
theorem deriv_mul_deriv_legendreP (m : ℕ) (ξ : ℝ) :
    deriv (fun η ↦ (η ^ 2 - 1) * deriv (legendreP m) η) ξ = m * (m + 1) * legendreP m ξ := by
  have h : (fun η ↦ (η ^ 2 - 1) * deriv (legendreP m) η) = fun η ↦
      aeval ((1 - η) / 2) ((X - X ^ 2) * derivative (shiftedLegendre m)) * 2 := by
    funext η
    rw [deriv_legendreP]
    simp only [map_mul, map_sub, map_pow, aeval_X]
    ring
  rw [h, ((hasDerivAt_aeval_half _ ξ).mul_const 2).deriv]
  have h' := congr(aeval ((1 - ξ) / 2) $(shifted_ode m))
  rw [map_add, map_mul (aeval _), aeval_C, map_zero] at h'
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Int.cast_one] at h'
  unfold legendreP
  linear_combination (-1 : ℝ) * h'

/-- Bonnet's recursion `(2m + 3) ξ P_{m+1} = (m + 2) P_{m+2} + (m + 1) P_m`. -/
theorem legendreP_recursion (m : ℕ) (ξ : ℝ) :
    (2 * m + 3) * ξ * legendreP (m + 1) ξ =
      (m + 2) * legendreP (m + 2) ξ + (m + 1) * legendreP m ξ := by
  have h := congr(aeval ((1 - ξ) / 2) $(shifted_bonnet m))
  simp only [map_add, map_mul, map_sub, map_one, map_natCast, map_ofNat, aeval_X] at h
  unfold legendreP
  linear_combination h

/-- `∫_{-1}^1 P_m = 2` if `m = 0`, and `0` otherwise. -/
theorem integral_legendreP (m : ℕ) :
    ∫ ξ in (-1 : ℝ)..1, legendreP m ξ = if m = 0 then 2 else 0 := by
  split_ifs with hm
  · subst hm
    norm_num
  have hc : (m : ℝ) * (m + 1) ≠ 0 := by positivity
  have hd : ContDiff ℝ (⊤ : ℕ∞) fun η ↦ (η ^ 2 - 1) * deriv (legendreP m) η :=
    ((contDiff_id.pow 2).sub contDiff_const).mul
      (contDiff_infty_iff_deriv.1 (contDiff_legendreP m)).2
  have h := intervalIntegral.integral_deriv_eq_sub (a := -1) (b := 1)
    (f := fun η ↦ (η ^ 2 - 1) * deriv (legendreP m) η)
    (fun x _ ↦ (hd.differentiable (by simp)).differentiableAt)
    ((hd.continuous_deriv (mod_cast le_top)).intervalIntegrable _ _)
  simp only [deriv_mul_deriv_legendreP, intervalIntegral.integral_const_mul] at h
  norm_num at h
  exact h.resolve_left (by simpa [not_or] using hc)

private theorem iteratedDeriv_half_pow (j k : ℕ) (ξ : ℝ) :
    iteratedDeriv k (fun η : ℝ ↦ ((1 - η) / 2) ^ j) ξ =
      (-1 / 2) ^ k * (j.descFactorial k * ((1 - ξ) / 2) ^ (j - k)) := by
  have h : (fun η : ℝ ↦ ((1 - η) / 2) ^ j) =
      fun η ↦ (fun y : ℝ ↦ (1 / 2 + y) ^ j) (-1 / 2 * η) := by
    funext η
    ring
  have hc := congr_fun (iteratedDeriv_comp_const_mul (n := k)
    (f := fun y : ℝ ↦ (1 / 2 + y) ^ j) (by fun_prop) (-1 / 2)) ξ
  rw [h, hc]
  simp only [iteratedDeriv_comp_const_add k (fun y : ℝ ↦ y ^ j), iteratedDeriv_eq_iterate,
    iter_deriv_pow']
  rw [show (1 / 2 + -1 / 2 * ξ) = (1 - ξ) / 2 by ring,
    Nat.descFactorial_eq_prod_range]
  congr 2
  rcases le_or_gt k j with hk | hk
  · rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun i hi ↦
      (Nat.cast_sub ((Finset.mem_range.1 hi).le.trans hk)).symm
  · rw [Finset.prod_eq_zero (Finset.mem_range.2 hk) (sub_self _),
      Finset.prod_eq_zero (Finset.mem_range.2 hk) (Nat.sub_self _), Nat.cast_zero]

/-- A crude bound of the derivatives of `P_m` on `[-R, R]`, `R ≥ 1`. -/
theorem exists_abs_iteratedDeriv_legendreP_le_of_one_le (k : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ K : ℝ, ∀ m : ℕ, ∀ ξ ∈ Icc (-R) R,
      |iteratedDeriv k (legendreP m) ξ| ≤ K * (16 * R) ^ m := by
  obtain ⟨M, hM⟩ := (tendsto_pow_const_div_const_pow_of_one_lt (k + 1)
    (one_lt_two (α := ℝ))).bddAbove_range
  refine ⟨2 * M, fun m ξ hξ ↦ ?_⟩
  have hM' : ((m : ℝ) + 1) ^ (k + 1) ≤ M * 2 ^ (m + 1) := by
    have := hM ⟨m + 1, rfl⟩
    rw [div_le_iff₀ (by positivity)] at this
    exact_mod_cast this
  have hx : |(1 - ξ) / 2| ≤ R := by
    rw [abs_le]
    constructor <;> linarith [hξ.1, hξ.2]
  have hs : iteratedDeriv k (legendreP m) ξ = ∑ j ∈ Finset.range (m + 1),
      (((-1) ^ j * legCoeff m j : ℤ) : ℝ) *
        iteratedDeriv k (fun η : ℝ ↦ ((1 - η) / 2) ^ j) ξ := by
    rw [show legendreP m = fun η ↦ ∑ j ∈ Finset.range (m + 1),
      (((-1) ^ j * legCoeff m j : ℤ) : ℝ) * ((1 - η) / 2) ^ j from
        _root_.funext (legendreP_eq_sum m)]
    rw [iteratedDeriv_fun_sum fun j _ ↦ by fun_prop]
    exact Finset.sum_congr rfl fun j _ ↦ iteratedDeriv_const_mul_field _ _
  have hterm : ∀ j ∈ Finset.range (m + 1), |(((-1) ^ j * legCoeff m j : ℤ) : ℝ) *
      iteratedDeriv k (fun η : ℝ ↦ ((1 - η) / 2) ^ j) ξ| ≤
        8 ^ m * (((m : ℝ) + 1) ^ k * R ^ m) := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 : |(((-1) ^ j * legCoeff m j : ℤ) : ℝ)| ≤ 8 ^ m := by
      have h2 : m.choose j * (m + j).choose m ≤ 8 ^ m := by
        calc m.choose j * (m + j).choose m ≤ 2 ^ m * 2 ^ (m + m) :=
              Nat.mul_le_mul (Nat.choose_le_two_pow _ _)
                ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos (by omega)))
          _ = 8 ^ m := by
              rw [← pow_add, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
              congr 1
              omega
      simp only [legCoeff, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      exact_mod_cast h2
    have h3 : |iteratedDeriv k (fun η : ℝ ↦ ((1 - η) / 2) ^ j) ξ| ≤
        ((m : ℝ) + 1) ^ k * R ^ m := by
      rw [iteratedDeriv_half_pow, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
      have h4 : (j.descFactorial k : ℝ) ≤ ((m : ℝ) + 1) ^ k := by
        exact_mod_cast (Nat.descFactorial_le_pow j k).trans
          (Nat.pow_le_pow_left (hjm.trans (Nat.le_succ m)) k)
      calc |(-1 / 2 : ℝ)| ^ k * (j.descFactorial k * |(1 - ξ) / 2| ^ (j - k))
          ≤ 1 * (((m : ℝ) + 1) ^ k * R ^ m) := by
            gcongr
            · exact pow_le_one₀ (abs_nonneg _) (by norm_num [abs_of_neg])
            · exact (pow_le_pow_left₀ (abs_nonneg _) hx _).trans
                (pow_le_pow_right₀ hR (by omega))
        _ = _ := by ring
    rw [abs_mul]
    exact mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
  rw [hs]
  calc _ ≤ ∑ j ∈ Finset.range (m + 1), (8 : ℝ) ^ m * (((m : ℝ) + 1) ^ k * R ^ m) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = 8 ^ m * ((m : ℝ) + 1) ^ (k + 1) * R ^ m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 8 ^ m * (M * 2 ^ (m + 1)) * R ^ m := by gcongr
    _ = 2 * M * (16 * R) ^ m := by
        rw [mul_pow, show (16 : ℝ) = 8 * 2 by norm_num, mul_pow, pow_succ]
        ring

/-- A crude bound of the derivatives of `P_m` on `[-1, 1]`. -/
theorem exists_abs_iteratedDeriv_legendreP_le (k : ℕ) :
    ∃ K : ℝ, ∀ m : ℕ, ∀ ξ ∈ Icc (-1 : ℝ) 1, |iteratedDeriv k (legendreP m) ξ| ≤ K * 16 ^ m := by
  simpa using exists_abs_iteratedDeriv_legendreP_le_of_one_le k le_rfl

end HBFunction
