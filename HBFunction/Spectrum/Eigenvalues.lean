/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Spectrum.Rows

/-!
# The eigenvalues of the tridiagonal matrix

The eigenvalues of the matrix `triMul` with a bounded eigenvector are finitely many in each disc,
and the large ones are `n (n + 1) + O(1/n)`. In each disc they are the zeros of a holomorphic
function, the row `0` of the solution of the other rows; near `n (n + 1)` the row `n` is a fixed
point equation for a contraction. The matrix is that of the operator `𝓛_{a,1}` of the paper of
Bondarenko, Ortega-Cerdà, Radchenko and Seip (arXiv 2504.05205) in the Legendre basis.

Module document: `blueprint/M11_Spectrum.md`.
-/

@[expose] public section

open Complex Filter Set Topology

namespace HBFunction

variable {a ev : ℂ}

/-- `ev` is an eigenvalue of the matrix `triMul a` with a nonzero bounded eigenvector. -/
def IsMatrixEigenvalue (a ev : ℂ) : Prop :=
  ∃ y : ℕ → ℂ, (∃ C : ℝ, ∀ m, ‖y m‖ ≤ C) ∧ y ≠ 0 ∧ ∀ m, triMul a y m = ev * y m

/-! ### All the rows but the first one -/

/-- The solution of all the rows except the row `0`, with the entry `N - 1` equal to `1`: the rows
from `N` on are solved by the contraction `rowSol`, and the entries below `N - 1` by the downward
recursion. -/
private noncomputable def tailSol (a : ℂ) (N : ℕ) (ev : ℂ) (m : ℕ) : ℂ :=
  if N - 1 ≤ m then rowSol (N ≤ ·) (N - 1) a ev m
  else ((diagE (m + 1) - ev) * tailSol a N ev (m + 1) +
      a * (((m + 1 : ℕ) : ℂ) + 1) / (2 * ((m + 1 : ℕ) : ℂ) + 3) * tailSol a N ev (m + 2)) /
    (a * (((m + 1 : ℕ) : ℂ) / (2 * ((m + 1 : ℕ) : ℂ) - 1)))
termination_by N - 1 - m

private theorem tailSol_of_le {N m : ℕ} (h : N - 1 ≤ m) :
    tailSol a N ev m = rowSol (N ≤ ·) (N - 1) a ev m := by
  rw [tailSol, ite_eq_left h]

private theorem tailSol_of_lt {N m : ℕ} (h : m < N - 1) :
    tailSol a N ev m = ((diagE (m + 1) - ev) * tailSol a N ev (m + 1) +
      a * (((m + 1 : ℕ) : ℂ) + 1) / (2 * ((m + 1 : ℕ) : ℂ) + 3) * tailSol a N ev (m + 2)) /
        (a * (((m + 1 : ℕ) : ℂ) / (2 * ((m + 1 : ℕ) : ℂ) - 1))) := by
  rw [tailSol, ite_eq_right (not_le.2 h)]

private theorem coefA_succ_ne (ha : a ≠ 0) (m : ℕ) :
    a * (((m + 1 : ℕ) : ℂ) / (2 * ((m + 1 : ℕ) : ℂ) - 1)) ≠ 0 := by
  refine mul_ne_zero ha (div_ne_zero (Nat.cast_ne_zero.2 m.succ_ne_zero) ?_)
  have : (2 * ((m + 1 : ℕ) : ℂ) - 1) = ((2 * m + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [this, Nat.cast_ne_zero]
  omega

/-- A sequence satisfies the row `m + 1` if and only if its entry `m` is given by the downward
recursion. -/
private theorem row_succ_iff (ha : a ≠ 0) {y : ℕ → ℂ} {m : ℕ} :
    triMul a y (m + 1) = ev * y (m + 1) ↔
      y m = ((diagE (m + 1) - ev) * y (m + 1) +
        a * (((m + 1 : ℕ) : ℂ) + 1) / (2 * ((m + 1 : ℕ) : ℂ) + 3) * y (m + 2)) /
          (a * (((m + 1 : ℕ) : ℂ) / (2 * ((m + 1 : ℕ) : ℂ) - 1))) := by
  rw [row_iff, offDiag, Nat.add_sub_cancel, eq_div_iff (coefA_succ_ne ha m)]
  constructor <;> intro h <;> linear_combination -h

/-- For `N` large the rows from `N` on are a contraction, uniformly for `‖ev‖ < R`. -/
private theorem isRowContraction_ge {N : ℕ} {R : ℝ} (hN : R + 8 * ‖a‖ + 1 ≤ (N : ℝ) * (N + 1))
    (hev : ‖ev‖ < R) : IsRowContraction a (N ≤ ·) (1 / 4) ev := by
  intro m hm
  have h1 : (N : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (N : ℝ) * (N + 1) ≤ (m : ℝ) * (m + 1) := by gcongr
  have h3 := norm_diagE_sub_ge m ev
  have := norm_nonneg a
  exact ⟨by linarith, by linarith⟩

section Tail

variable {N : ℕ} (hN1 : 1 ≤ N)

include hN1

private theorem tailSol_row_succ (ha : a ≠ 0) (hc : IsRowContraction a (N ≤ ·) (1 / 4) ev)
    (m : ℕ) : triMul a (tailSol a N ev) (m + 1) = ev * tailSol a N ev (m + 1) := by
  rcases lt_or_ge m (N - 1) with hm | hm
  · exact (row_succ_iff ha).2 (tailSol_of_lt hm)
  · rw [row_iff]
    have h := rowSol_row (S := (N ≤ ·)) (n₀ := N - 1) (by omega) (by norm_num) (by norm_num) hc
      (m := m + 1) (by omega)
    unfold offDiag at h ⊢
    rwa [tailSol_of_le (show N - 1 ≤ m + 1 by omega), tailSol_of_le (show N - 1 ≤ m + 2 by omega),
      tailSol_of_le (show N - 1 ≤ m + 1 - 1 by omega)]

private theorem exists_norm_tailSol_le (hc : IsRowContraction a (N ≤ ·) (1 / 4) ev) :
    ∃ C : ℝ, ∀ m, ‖tailSol a N ev m‖ ≤ C := by
  refine ⟨∑ k ∈ Finset.range N, ‖tailSol a N ev k‖ + 1, fun m ↦ ?_⟩
  have h0 : 0 ≤ ∑ k ∈ Finset.range N, ‖tailSol a N ev k‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rcases lt_or_ge m N with hm | hm
  · have := Finset.single_le_sum (f := fun k ↦ ‖tailSol a N ev k‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.2 hm)
    linarith
  · rw [tailSol_of_le (show N - 1 ≤ m by omega)]
    linarith [norm_rowSol_le (S := (N ≤ ·)) (n₀ := N - 1) (by omega) (by norm_num) (by norm_num)
      hc m]

private theorem tailSol_ne_zero (hc : IsRowContraction a (N ≤ ·) (1 / 4) ev) :
    tailSol a N ev ≠ 0 := by
  intro h
  have hn : ¬N ≤ N - 1 := by omega
  have h1 := congrFun h (N - 1)
  rw [tailSol_of_le le_rfl, rowSol_of_not (S := (N ≤ ·)) hn (by norm_num) (by norm_num) hc hn,
    Pi.single_eq_same] at h1
  exact one_ne_zero h1

private theorem differentiableOn_tailSol {U : Set ℂ} (hU : IsOpen U)
    (hc : ∀ ev ∈ U, IsRowContraction a (N ≤ ·) (1 / 4) ev) (m : ℕ) :
    DifferentiableOn ℂ (fun ev ↦ tailSol a N ev m) U := by
  induction h : N - 1 - m using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    rcases lt_or_ge m (N - 1) with hm | hm
    · simp only [tailSol_of_lt hm]
      have h1 := ih (N - 1 - (m + 1)) (by omega) (m + 1) rfl
      have h2 : DifferentiableOn ℂ (fun ev ↦ tailSol a N ev (m + 2)) U := by
        rcases lt_or_ge (N - 1 - (m + 2)) k with h3 | h3
        · exact ih _ h3 (m + 2) rfl
        · omega
      exact (((differentiableOn_id.const_sub _).mul h1).add (h2.const_mul _)).div_const _
    · simp only [tailSol_of_le hm]
      exact differentiableOn_rowSol (by omega) (by norm_num) (by norm_num) hU hc m

/-- A bounded eigenvector of the matrix is a multiple of `tailSol`. -/
private theorem eq_mul_tailSol (ha : a ≠ 0) (hc : IsRowContraction a (N ≤ ·) (1 / 4) ev)
    {w : ℕ → ℂ} {C : ℝ} (hC : ∀ m, ‖w m‖ ≤ C) (hw : ∀ m, triMul a w m = ev * w m) (m : ℕ) :
    w m = w (N - 1) * tailSol a N ev m := by
  set c := w (N - 1) with hcdef
  set w' : ℕ → ℂ := fun m ↦ if N - 1 ≤ m then w m else 0 with hw'
  have h1 : ∀ m, w' m = c * rowSol (N ≤ ·) (N - 1) a ev m := by
    refine eq_mul_rowSol (S := (N ≤ ·)) (by omega) (by norm_num) (by norm_num) hc (C := C)
      (fun m ↦ ?_) (fun m hm ↦ ?_) fun m hm ↦ ?_
    · simp only [hw']
      split_ifs
      · exact hC m
      · rw [norm_zero]
        exact (norm_nonneg _).trans (hC 0)
    · have h := row_iff.1 (hw m)
      unfold offDiag at h ⊢
      simp only [hw']
      rwa [ite_eq_left (show N - 1 ≤ m by omega), ite_eq_left (show N - 1 ≤ m - 1 by omega),
        ite_eq_left (show N - 1 ≤ m + 1 by omega)]
    · rcases eq_or_ne m (N - 1) with h | h
      · subst h
        rw [Pi.single_eq_same, mul_one]
        simp only [hw', ite_eq_left le_rfl, hcdef]
      · rw [Pi.single_eq_of_ne h, mul_zero]
        simp only [hw', ite_eq_right (show ¬N - 1 ≤ m by omega)]
  induction h : N - 1 - m using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    rcases lt_or_ge m (N - 1) with hm | hm
    · have i1 := ih (N - 1 - (m + 1)) (by omega) (m + 1) rfl
      have i2 : w (m + 2) = c * tailSol a N ev (m + 2) := by
        rcases lt_or_ge (N - 1 - (m + 2)) k with h3 | h3
        · exact ih _ h3 (m + 2) rfl
        · omega
      rw [(row_succ_iff ha).1 (hw (m + 1)), tailSol_of_lt hm, i1, i2]
      ring
    · have := h1 m
      simp only [hw', ite_eq_left hm] at this
      rw [this, tailSol_of_le hm]

/-- An eigenvalue is a zero of the row `0` of `tailSol`. -/
private theorem triMul_tailSol_zero_eq (ha : a ≠ 0) (hc : IsRowContraction a (N ≤ ·) (1 / 4) ev)
    (hev : IsMatrixEigenvalue a ev) :
    triMul a (tailSol a N ev) 0 - ev * tailSol a N ev 0 = 0 := by
  obtain ⟨w, ⟨C, hC⟩, hw0, hw⟩ := hev
  have h : w = fun m ↦ w (N - 1) * tailSol a N ev m :=
    funext fun m ↦ eq_mul_tailSol hN1 ha hc hC hw m
  have hc0 : w (N - 1) ≠ 0 := fun h0 ↦
    hw0 (h.trans (funext fun m ↦ by rw [h0, zero_mul, Pi.zero_apply]))
  have h0 := hw 0
  have hoff : offDiag a w 0 = w (N - 1) * offDiag a (tailSol a N ev) 0 := by
    rw [← offDiag_const_mul]
    exact congrArg (fun z ↦ offDiag a z 0) h
  rw [triMul_eq_sub, hoff, congrFun h 0] at h0
  refine (mul_eq_zero.1 (?_ : w (N - 1) * _ = 0)).resolve_left hc0
  rw [triMul_eq_sub]
  linear_combination h0

end Tail

/-- `-(2 ‖a‖ + 1)` is not an eigenvalue of the matrix. -/
private theorem not_isMatrixEigenvalue_neg :
    ¬IsMatrixEigenvalue a (-((2 * ‖a‖ + 1 : ℝ) : ℂ)) := by
  rintro ⟨y, ⟨C, hC⟩, hy0, hrows⟩
  set ev : ℂ := -((2 * ‖a‖ + 1 : ℝ) : ℂ) with hev
  set q : ℝ := 2 * ‖a‖ / (2 * ‖a‖ + 1) with hq
  have hq1 : q < 1 := by
    rw [hq, div_lt_one (by positivity)]
    linarith
  have hd : ∀ m : ℕ, 2 * ‖a‖ + 1 ≤ ‖diagE m - ev‖ := by
    intro m
    have : diagE m - ev = (((m : ℝ) * (m + 1) + (2 * ‖a‖ + 1) : ℝ) : ℂ) := by
      rw [diagE, hev]
      push_cast
      ring
    rw [this, norm_real, Real.norm_of_nonneg (by positivity)]
    have : (0 : ℝ) ≤ (m : ℝ) * (m + 1) := by positivity
    linarith
  refine hy0 (funext fun m ↦ ?_)
  have h := norm_le_of_improve (y := y) (c := 0) hC hq1 (fun M hM k ↦ ?_) m
  · rwa [zero_div, norm_le_zero_iff] at h
  have h2 : 2 * ‖a‖ ≤ q * ‖diagE k - ev‖ := by
    have := mul_le_mul_of_nonneg_left (hd k) (show 0 ≤ q by positivity)
    rwa [hq, div_mul_cancel₀ _ (by positivity : (2 * ‖a‖ + 1 : ℝ) ≠ 0)] at this
  have h3 : (diagE k - ev) * y k = offDiag a y k + 0 := by
    rw [add_zero]
    exact row_iff.1 (hrows k)
  simpa using norm_row_le hM h2 (lt_of_lt_of_le (by positivity) (hd k)) h3

/-- In each disc there are finitely many eigenvalues of the matrix. -/
theorem finite_isMatrixEigenvalue_inter (ha : a ≠ 0) (R : ℝ) :
    ({ev | IsMatrixEigenvalue a ev} ∩ Metric.closedBall 0 R).Finite := by
  set R' : ℝ := 2 * |R| + 2 * ‖a‖ + 2 with hR'
  have hna : 0 ≤ ‖a‖ := norm_nonneg a
  have hR0 : 0 < R' := by positivity
  obtain ⟨N, hN1, hN⟩ : ∃ N : ℕ, 1 ≤ N ∧ R' + 8 * ‖a‖ + 1 ≤ (N : ℝ) * (N + 1) := by
    obtain ⟨K, hK⟩ := exists_nat_ge (R' + 8 * ‖a‖ + 1)
    refine ⟨max K 1, le_max_right _ _, hK.trans ?_⟩
    refine (Nat.cast_le.2 (le_max_left K 1)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) ?_)
    simp
  have hc : ∀ ev ∈ Metric.ball (0 : ℂ) R', IsRowContraction a (N ≤ ·) (1 / 4) ev :=
    fun ev hev ↦ isRowContraction_ge hN (mem_ball_zero_iff.1 hev)
  -- the eigenvalues in the disc are zeros of the holomorphic function `F`
  set F : ℂ → ℂ := fun ev ↦ triMul a (tailSol a N ev) 0 - ev * tailSol a N ev 0 with hF
  have hFd : DifferentiableOn ℂ F (Metric.ball 0 R') := by
    have h0 := differentiableOn_tailSol hN1 Metric.isOpen_ball hc 0
    have h1 := differentiableOn_tailSol hN1 Metric.isOpen_ball hc 1
    have e : F = fun ev ↦ -ev * tailSol a N ev 0 + a * (1 / 3) * tailSol a N ev 1 := by
      funext ev
      simp only [hF, triMul_eq_sub, diagE, offDiag, Nat.cast_zero, zero_mul, zero_div,
        mul_zero, zero_add]
      ring
    rw [e]
    exact (differentiableOn_id.neg.mul h0).add (h1.const_mul _)
  -- `F` does not vanish identically
  set ev₀ : ℂ := -((2 * ‖a‖ + 1 : ℝ) : ℂ) with hev₀
  have hmem₀ : ev₀ ∈ Metric.ball (0 : ℂ) R' := by
    rw [mem_ball_zero_iff, hev₀, norm_neg, norm_real, Real.norm_of_nonneg (by positivity), hR']
    linarith [abs_nonneg R]
  have hF0 : F ev₀ ≠ 0 := by
    intro h0
    refine not_isMatrixEigenvalue_neg (a := a)
      ⟨tailSol a N ev₀, exists_norm_tailSol_le hN1 (hc ev₀ hmem₀),
        tailSol_ne_zero hN1 (hc ev₀ hmem₀), fun m ↦ ?_⟩
    cases m with
    | zero => exact sub_eq_zero.1 h0
    | succ m => exact tailSol_row_succ hN1 ha (hc ev₀ hmem₀) m
  -- so its zeros are isolated
  have hsub : Metric.closedBall (0 : ℂ) (R' / 2) ⊆ Metric.ball 0 R' :=
    Metric.closedBall_subset_ball (by linarith)
  have hfin : {ev ∈ Metric.closedBall (0 : ℂ) (R' / 2) | F ev = 0}.Finite := by
    by_contra hinf
    obtain ⟨z₀, hz₀, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_closedBall (0 : ℂ) (R' / 2)) (sep_subset _ _)
    have hfreq : ∃ᶠ z in 𝓝[≠] z₀, F z = 0 :=
      (accPt_iff_frequently_nhdsNE.1 hacc).mono fun z hz ↦ hz.2
    have han := hFd.analyticOnNhd Metric.isOpen_ball
    exact hF0 (han.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball (0 : ℂ) R').isPreconnected (hsub hz₀) hfreq hmem₀)
  refine hfin.subset fun ev hev ↦ ?_
  have h1 : ev ∈ Metric.closedBall (0 : ℂ) (R' / 2) := by
    refine Metric.closedBall_subset_closedBall ?_ hev.2
    linarith [le_abs_self R]
  exact ⟨h1, triMul_tailSol_zero_eq hN1 ha (hc ev (hsub h1)) hev.1⟩

private theorem norm_diagE_sub_diagE {m n : ℕ} (h : m ≠ n) : 2 * (n : ℝ) ≤ ‖diagE m - diagE n‖ := by
  have e : diagE m - diagE n = (((m : ℝ) * (m + 1) - n * (n + 1) : ℝ) : ℂ) := by
    simp only [diagE]
    push_cast
    ring
  rw [e, norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne h with h | h
  · have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    have h2 : (m : ℝ) * (m + 1) ≤ (n - 1) * n :=
      mul_le_mul (by linarith) h1 (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    refine le_trans ?_ (neg_le_abs _)
    linarith
  · have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    have h2 : ((n : ℝ) + 1) * (n + 2) ≤ m * (m + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    refine le_trans ?_ (le_abs_self _)
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Each eigenvalue of `𝓛_{a,1}` is at distance at most `2 |a|` of some `n (n + 1)`. -/
private theorem exists_norm_sub_diagE_le {y : ℕ → ℂ} {C : ℝ} (hC : ∀ m, ‖y m‖ ≤ C)
    (hy : y ≠ 0) (h : ∀ m, triMul a y m = ev * y m) : ∃ n, ‖diagE n - ev‖ ≤ 2 * ‖a‖ := by
  by_contra! hcon
  have h0 : Tendsto (fun m ↦ ‖y m‖) atTop (𝓝 0) := by
    have := summable_of_bounded hC (M₀ := 0) (fun m _ ↦ h m) 1
    simpa using this.tendsto_atTop_zero
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.1 hy
  -- the largest entry
  obtain ⟨m, hm⟩ : ∃ m, ∀ k, ‖y k‖ ≤ ‖y m‖ := by
    have hpos : 0 < ‖y m₀‖ := norm_pos_iff.2 hm₀
    obtain ⟨K, hK⟩ := eventually_atTop.1 (h0.eventually_lt_const hpos)
    have hm₀K : m₀ < K := by
      by_contra hcon'
      exact lt_irrefl _ (hK m₀ (not_lt.1 hcon'))
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image (Finset.range K) (fun k ↦ ‖y k‖)
      ⟨m₀, Finset.mem_range.2 hm₀K⟩
    refine ⟨m, fun k ↦ ?_⟩
    rcases lt_or_ge k K with hk | hk
    · exact hm k (Finset.mem_range.2 hk)
    · exact (hK k hk).le.trans (hm m₀ (Finset.mem_range.2 hm₀K))
  have hpos : 0 < ‖y m‖ := (norm_pos_iff.2 hm₀).trans_le (hm m₀)
  have h1 : ‖diagE m - ev‖ * ‖y m‖ ≤ 2 * ‖a‖ * ‖y m‖ := by
    rw [← norm_mul, row_iff.1 (h m)]
    refine (norm_offDiag_le (hm _) (hm _)).trans_eq ?_
    ring
  exact (hcon m).not_ge (le_of_mul_le_mul_right h1 hpos)

/-! ### The disc around `n (n + 1)` for large `n` -/

section Disc

variable {n : ℕ} (hn : 4 * ‖a‖ + 2 ≤ (n : ℝ))
include hn

private theorem le_norm_diagE_sub (hev : ev ∈ Metric.closedBall (diagE n) (2 * ‖a‖ + 1))
    {m : ℕ} (hm : m ≠ n) : (n : ℝ) ≤ ‖diagE m - ev‖ := by
  have h2 := norm_diagE_sub_diagE hm
  have h3 : ‖ev - diagE n‖ ≤ 2 * ‖a‖ + 1 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hev
  have h4 := norm_sub_le_norm_sub_add_norm_sub (diagE m) ev (diagE n)
  have := norm_nonneg a
  linarith

private theorem isRowContraction_ne (hev : ev ∈ Metric.closedBall (diagE n) (2 * ‖a‖ + 1)) :
    IsRowContraction a (· ≠ n) (1 / 2) ev := by
  intro m hm
  have h2 := le_norm_diagE_sub hn hev hm
  have := norm_nonneg a
  exact ⟨by linarith, by linarith⟩

private theorem rowSol_ne_self (hev : ev ∈ Metric.closedBall (diagE n) (2 * ‖a‖ + 1)) :
    rowSol (· ≠ n) n a ev n = 1 := by
  rw [rowSol_of_not (S := (· ≠ n)) (by simp) (by norm_num) (by norm_num)
    (isRowContraction_ne hn hev) (by simp), Pi.single_eq_same]

private theorem norm_rowSol_ne_le (hev : ev ∈ Metric.closedBall (diagE n) (2 * ‖a‖ + 1))
    (m : ℕ) : ‖rowSol (· ≠ n) n a ev m‖ ≤ 1 :=
  norm_rowSol_le (S := (· ≠ n)) (by simp) (by norm_num) (by norm_num)
    (isRowContraction_ne hn hev) m

private theorem rowSol_ne_row (hev : ev ∈ Metric.closedBall (diagE n) (2 * ‖a‖ + 1)) {m : ℕ}
    (hm : m ≠ n) : (diagE m - ev) * rowSol (· ≠ n) n a ev m =
      offDiag a (rowSol (· ≠ n) n a ev) m :=
  rowSol_row (S := (· ≠ n)) (by simp) (by norm_num) (by norm_num)
    (isRowContraction_ne hn hev) hm

private theorem norm_rowSol_ne_small (hev : ev ∈ Metric.closedBall (diagE n) (2 * ‖a‖ + 1))
    {m : ℕ} (hm : m ≠ n) : ‖rowSol (· ≠ n) n a ev m‖ ≤ 2 * ‖a‖ / n := by
  have hn0 : (0 : ℝ) < n := by linarith [norm_nonneg a]
  rw [le_div_iff₀' hn0]
  refine (mul_le_mul_of_nonneg_right (le_norm_diagE_sub hn hev hm) (norm_nonneg _)).trans ?_
  rw [← norm_mul, rowSol_ne_row hn hev hm]
  refine (norm_offDiag_le (norm_rowSol_ne_le hn hev _)
    (norm_rowSol_ne_le hn hev _)).trans_eq ?_
  ring

omit hn in
/-- The row `n` for the solution of the other rows reads `ev = discMap a n ev`. -/
private noncomputable def discMap (a : ℂ) (n : ℕ) (ev : ℂ) : ℂ :=
  diagE n - offDiag a (rowSol (· ≠ n) n a ev) n

private theorem triMul_rowSol_of_fixed
    (hev : ev ∈ Metric.closedBall (diagE n) (2 * ‖a‖ + 1)) (hfix : ev = discMap a n ev) (m : ℕ) :
    triMul a (rowSol (· ≠ n) n a ev) m = ev * rowSol (· ≠ n) n a ev m := by
  rw [row_iff]
  rcases eq_or_ne m n with rfl | hm
  · rw [rowSol_ne_self hn hev, mul_one]
    unfold discMap at hfix
    linear_combination -hfix
  · exact rowSol_ne_row hn hev hm

private theorem norm_discMap_sub_diagE_le
    (hev : ev ∈ Metric.closedBall (diagE n) (2 * ‖a‖ + 1)) :
    ‖discMap a n ev - diagE n‖ ≤ 4 * ‖a‖ ^ 2 / n := by
  have hn2 : 2 ≤ n := by
    exact_mod_cast (show (2 : ℝ) ≤ n by linarith [norm_nonneg a])
  simp only [discMap, sub_sub_cancel_left, norm_neg]
  refine (norm_offDiag_le (norm_rowSol_ne_small hn hev (by omega))
    (norm_rowSol_ne_small hn hev (by omega))).trans_eq ?_
  ring

private theorem mapsTo_discMap :
    MapsTo (discMap a n) (Metric.closedBall (diagE n) (2 * ‖a‖ + 1))
      (Metric.closedBall (diagE n) (2 * ‖a‖ + 1)) := by
  intro ev hev
  have hna := norm_nonneg a
  have hn0 : (0 : ℝ) < n := by linarith
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (norm_discMap_sub_diagE_le hn hev).trans ?_
  rw [div_le_iff₀ hn0]
  have h2 : 4 * ‖a‖ * ‖a‖ ≤ n * ‖a‖ := mul_le_mul_of_nonneg_right (by linarith) hna
  have h3 : 0 ≤ (n : ℝ) * ‖a‖ := by positivity
  linarith

private theorem norm_discMap_sub_le {ev' : ℂ}
    (hev : ev ∈ Metric.closedBall (diagE n) (2 * ‖a‖ + 1))
    (hev' : ev' ∈ Metric.closedBall (diagE n) (2 * ‖a‖ + 1)) :
    ‖discMap a n ev - discMap a n ev'‖ ≤ 4 * ‖a‖ / n * ‖ev - ev'‖ := by
  have hn0 : (0 : ℝ) < n := by linarith [norm_nonneg a]
  set w : ℕ → ℂ := fun m ↦ rowSol (· ≠ n) n a ev m - rowSol (· ≠ n) n a ev' m with hw
  have hwC : ∀ m, ‖w m‖ ≤ 1 + 1 := fun m ↦ (norm_sub_le _ _).trans
    (add_le_add (norm_rowSol_ne_le hn hev m) (norm_rowSol_ne_le hn hev' m))
  have h := norm_le_of_improve (y := w) (c := ‖ev - ev'‖ / n) hwC (show (1 / 2 : ℝ) < 1 by norm_num)
    (fun M hM m ↦ ?_)
  · have h2 : ∀ m, ‖w m‖ ≤ 2 * (‖ev - ev'‖ / n) := fun m ↦ (h m).trans_eq (by ring)
    have e : discMap a n ev - discMap a n ev' = -offDiag a w n := by
      simp only [discMap, hw, offDiag_sub]
      ring
    rw [e, norm_neg]
    refine (norm_offDiag_le (h2 _) (h2 _)).trans_eq ?_
    ring
  rcases eq_or_ne m n with rfl | hm
  · have : w m = 0 := by simp only [hw, rowSol_ne_self hn hev, rowSol_ne_self hn hev', sub_self]
    rw [this, norm_zero]
    have : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    positivity
  · obtain ⟨h2, h3⟩ := isRowContraction_ne hn hev m hm
    have h4 : (diagE m - ev) * w m = offDiag a w m + (ev - ev') * rowSol (· ≠ n) n a ev' m := by
      simp only [hw, offDiag_sub]
      linear_combination rowSol_ne_row hn hev hm - rowSol_ne_row hn hev' hm
    refine (norm_row_le hM h2 h3 h4).trans (add_le_add le_rfl ?_)
    refine div_le_div₀ (norm_nonneg _) ?_ hn0 (le_norm_diagE_sub hn hev hm)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_rowSol_ne_le hn hev' m)

private theorem div_lt_one_of_large : 4 * ‖a‖ / n < 1 := by
  rw [div_lt_one (by linarith [norm_nonneg a])]
  linarith

private theorem exists_eq_discMap :
    ∃ ev ∈ Metric.closedBall (diagE n) (2 * ‖a‖ + 1), ev = discMap a n ev := by
  have hcontr : ContractingWith (Real.toNNReal (4 * ‖a‖ / n))
      ((mapsTo_discMap hn).restrict (discMap a n) _ _) := by
    refine ⟨Real.toNNReal_lt_one.2 (div_lt_one_of_large hn),
      LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Real.coe_toNNReal _ (by positivity), Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm,
      dist_eq_norm]
    exact norm_discMap_sub_le hn x.property y.property
  obtain ⟨ev, hev, h, -⟩ := hcontr.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete)
    (mapsTo_discMap hn) (Metric.mem_closedBall_self (by positivity)) (edist_ne_top _ _)
  exact ⟨ev, hev, h.eq.symm⟩

/-- There is only one fixed point in the disc. -/
private theorem eq_of_eq_discMap {ev' : ℂ}
    (hev : ev ∈ Metric.closedBall (diagE n) (2 * ‖a‖ + 1))
    (hev' : ev' ∈ Metric.closedBall (diagE n) (2 * ‖a‖ + 1)) (h : ev = discMap a n ev)
    (h' : ev' = discMap a n ev') : ev = ev' := by
  by_contra hne
  have h1 := norm_discMap_sub_le hn hev hev'
  rw [← h, ← h'] at h1
  have h2 : 0 < ‖ev - ev'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  exact absurd h1 (not_le.2 (mul_lt_of_lt_one_left h2 (div_lt_one_of_large hn)))

/-- An eigenvalue in the disc is a fixed point of `discMap`. -/
private theorem eq_discMap_of_eigenvector
    (hev : ev ∈ Metric.closedBall (diagE n) (2 * ‖a‖ + 1)) {y : ℕ → ℂ} {C : ℝ}
    (hC : ∀ m, ‖y m‖ ≤ C) (hy0 : y ≠ 0) (hy : ∀ m, triMul a y m = ev * y m) :
    ev = discMap a n ev := by
  have hall : ∀ m, y m = y n * rowSol (· ≠ n) n a ev m := by
    refine eq_mul_rowSol (S := (· ≠ n)) (by simp) (by norm_num) (by norm_num)
      (isRowContraction_ne hn hev) hC (fun m _ ↦ row_iff.1 (hy m)) fun m hm ↦ ?_
    obtain rfl : m = n := not_not.1 hm
    rw [Pi.single_eq_same, mul_one]
  have hyn : y n ≠ 0 := fun h ↦ hy0 (funext fun m ↦ by rw [hall, h, zero_mul, Pi.zero_apply])
  have h1 := row_iff.1 (hy n)
  have h2 : offDiag a y n = y n * offDiag a (rowSol (· ≠ n) n a ev) n := by
    rw [← offDiag_const_mul]
    exact congrArg (fun z ↦ offDiag a z n) (funext hall)
  rw [h2, mul_comm (diagE n - ev)] at h1
  have h3 := mul_left_cancel₀ hyn h1
  unfold discMap
  linear_combination -h3

end Disc

/-- The large eigenvalues of the matrix: one in each disc of radius `2 |a| + 1` around
`n (n + 1)`. -/
theorem asymptotic_isMatrixEigenvalue (a : ℂ) :
    ∃ (N : ℕ) (K R : ℝ) (e : ℕ → ℂ), 0 < N ∧
      (∀ n, N ≤ n → IsMatrixEigenvalue a (e n) ∧ ‖e n - n * (n + 1)‖ ≤ K / n) ∧ InjOn e (Ici N) ∧
      ∀ ev, IsMatrixEigenvalue a ev → R ≤ ‖ev‖ → ∃ n, N ≤ n ∧ ev = e n := by
  have hna : 0 ≤ ‖a‖ := norm_nonneg a
  set N : ℕ := ⌈4 * ‖a‖⌉₊ + 2 with hN
  have hNr : 4 * ‖a‖ + 2 ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (4 * ‖a‖)]
  have hlarge : ∀ n, N ≤ n → 4 * ‖a‖ + 2 ≤ (n : ℝ) := fun n hn ↦
    hNr.trans (Nat.cast_le.2 hn)
  choose! e he hefix using fun n hn ↦ exists_eq_discMap (a := a) (hlarge n hn)
  have hcenter : ∀ n : ℕ, (n : ℂ) * (n + 1) = diagE n := fun n ↦ rfl
  refine ⟨N, 4 * ‖a‖ ^ 2, (N : ℝ) * (N + 1) + 2 * ‖a‖ + 1, e, by omega, fun n hn ↦ ⟨?_, ?_⟩,
    ?_, fun ev hev hR ↦ ?_⟩
  · refine ⟨rowSol (· ≠ n) n a (e n), ⟨1, norm_rowSol_ne_le (hlarge n hn) (he n hn)⟩, fun h ↦ ?_,
      triMul_rowSol_of_fixed (hlarge n hn) (he n hn) (hefix n hn)⟩
    have := congrFun h n
    rw [rowSol_ne_self (hlarge n hn) (he n hn)] at this
    exact one_ne_zero this
  · rw [hcenter]
    have h := norm_discMap_sub_diagE_le (hlarge n hn) (he n hn)
    rwa [← hefix n hn] at h
  · intro n hn m hm hnm
    by_contra hne
    have h1 := le_norm_diagE_sub (hlarge n hn) (he n hn) (Ne.symm hne)
    have h2 : ‖diagE m - e n‖ ≤ 2 * ‖a‖ + 1 := by
      have := he m hm
      rwa [← hnm, Metric.mem_closedBall', dist_eq_norm] at this
    linarith [hlarge n hn]
  · obtain ⟨y, ⟨C, hC⟩, hy0, hy⟩ := hev
    obtain ⟨n, hn⟩ := exists_norm_sub_diagE_le hC hy0 hy
    have hNn : N ≤ n := by
      by_contra hcon
      have h1 : (n : ℝ) + 1 ≤ N := by exact_mod_cast not_le.1 hcon
      have h2 : ‖diagE n‖ = (n : ℝ) * (n + 1) := by
        rw [diagE, norm_mul, Complex.norm_natCast, ← Nat.cast_add_one, Complex.norm_natCast]
        push_cast
        ring
      have h3 := norm_le_norm_add_norm_sub (diagE n) ev
      have h4 : (n : ℝ) * (n + 1) + 1 ≤ N * (N + 1) := by
        have h5 : (n : ℝ) * (n + 1) ≤ (N - 1) * N :=
          mul_le_mul (by linarith) h1 (by positivity) (by linarith)
        have : (1 : ℝ) ≤ 2 * N := by linarith
        linarith
      linarith
    have hΔ : ev ∈ Metric.closedBall (diagE n) (2 * ‖a‖ + 1) := by
      rw [Metric.mem_closedBall', dist_eq_norm]
      linarith
    exact ⟨n, hNn, eq_of_eq_discMap (hlarge n hNn) hΔ (he n hNn)
      (eq_discMap_of_eigenvector (hlarge n hNn) hΔ hC hy0 hy) (hefix n hNn)⟩

end HBFunction
