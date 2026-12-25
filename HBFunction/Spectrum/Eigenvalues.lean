/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Spectrum.Rows
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The eigenvalues of the tridiagonal matrix

The eigenvalues of the matrix `triMul` with a bounded eigenvector are finitely many in each disc,
and the large ones are `n (n + 1) + O(1/n)`.

Module document: `blueprint/M11_Spectrum.md`.
-/

@[expose] public section

open Complex Filter Set Topology

namespace HBFunction

variable {a ev : ℂ}

/-- `ev` is an eigenvalue of the matrix `triMul a` with a nonzero bounded eigenvector. -/
def IsMatrixEigenvalue (a ev : ℂ) : Prop :=
  ∃ y : ℕ → ℂ, (∃ C : ℝ, ∀ m, ‖y m‖ ≤ C) ∧ y ≠ 0 ∧ ∀ m, triMul a y m = ev * y m

/-- The solution of the rows below `N`, computed downwards from the values `s` above. -/
private noncomputable def lowerSol (a : ℂ) (N : ℕ) (s : ℂ → ℕ → ℂ) (ev : ℂ) (m : ℕ) : ℂ :=
  if N - 1 ≤ m then s ev m
  else ((diagE (m + 1) - ev) * lowerSol a N s ev (m + 1) +
      a * (((m + 1 : ℕ) : ℂ) + 1) / (2 * ((m + 1 : ℕ) : ℂ) + 3) * lowerSol a N s ev (m + 2)) /
    (a * (((m + 1 : ℕ) : ℂ) / (2 * ((m + 1 : ℕ) : ℂ) - 1)))
termination_by N - 1 - m

private theorem lowerSol_of_le {N m : ℕ} {s : ℂ → ℕ → ℂ} (h : N - 1 ≤ m) :
    lowerSol a N s ev m = s ev m := by
  rw [lowerSol, ite_eq_left h]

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
  set S : ℕ → Prop := fun m ↦ N ≤ m with hS
  have hn : ¬S (N - 1) := by simp only [hS]; omega
  have hq0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hq1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hc : ∀ ev ∈ Metric.ball (0 : ℂ) R', IsRowContraction a S (1 / 4) ev := by
    intro ev hev m hm
    rw [mem_ball_zero_iff] at hev
    have h1 : (N : ℝ) ≤ m := by exact_mod_cast (show N ≤ m from hm)
    have h2 : (N : ℝ) * (N + 1) ≤ (m : ℝ) * (m + 1) := by gcongr
    have h3 := norm_diagE_sub_ge m ev
    exact ⟨by linarith, by linarith⟩
  set y : ℂ → ℕ → ℂ := lowerSol a N (rowSol S (N - 1) a) with hy
  have hyhigh : ∀ ev m, N - 1 ≤ m → y ev m = rowSol S (N - 1) a ev m := fun ev m h ↦
    lowerSol_of_le h
  have hyrow : ∀ ev ∈ Metric.ball (0 : ℂ) R', ∀ m,
      triMul a (y ev) (m + 1) = ev * y ev (m + 1) := by
    intro ev hev m
    rcases lt_or_ge m (N - 1) with hm | hm
    · rw [row_succ_iff ha]
      simp only [hy]
      rw [lowerSol, ite_eq_right (not_le.2 hm)]
    · rw [row_iff]
      have h := rowSol_row hn hq0 hq1 (hc ev hev) (m := m + 1) (by simp only [hS]; omega)
      unfold offDiag at h ⊢
      rwa [hyhigh ev (m + 1) (by omega), hyhigh ev (m + 2) (by omega),
        hyhigh ev (m + 1 - 1) (by omega)]
  have hybdd : ∀ ev ∈ Metric.ball (0 : ℂ) R', ∃ C : ℝ, ∀ m, ‖y ev m‖ ≤ C := by
    intro ev hev
    refine ⟨∑ k ∈ Finset.range N, ‖y ev k‖ + 1, fun m ↦ ?_⟩
    have h0 : 0 ≤ ∑ k ∈ Finset.range N, ‖y ev k‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rcases lt_or_ge m N with hm | hm
    · have := Finset.single_le_sum (f := fun k ↦ ‖y ev k‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.2 hm)
      linarith
    · rw [hyhigh ev m (by omega)]
      linarith [norm_rowSol_le hn hq0 hq1 (hc ev hev) m]
  have hyne : ∀ ev ∈ Metric.ball (0 : ℂ) R', y ev ≠ 0 := by
    intro ev hev h
    have h1 := congrFun h (N - 1)
    rw [hyhigh ev _ le_rfl, rowSol_of_not hn hq0 hq1 (hc ev hev) hn, Pi.single_eq_same] at h1
    exact one_ne_zero h1
  set F : ℂ → ℂ := fun ev ↦ triMul a (y ev) 0 - ev * y ev 0 with hF
  have hFd : DifferentiableOn ℂ F (Metric.ball 0 R') := by
    have hyd : ∀ k m, N - 1 - m = k →
        DifferentiableOn ℂ (fun ev ↦ y ev m) (Metric.ball 0 R') := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro m hm
        rcases lt_or_ge m (N - 1) with h | h
        · have e : (fun ev ↦ y ev m) = fun ev ↦ ((diagE (m + 1) - ev) * y ev (m + 1) +
              a * (((m + 1 : ℕ) : ℂ) + 1) / (2 * ((m + 1 : ℕ) : ℂ) + 3) * y ev (m + 2)) /
              (a * (((m + 1 : ℕ) : ℂ) / (2 * ((m + 1 : ℕ) : ℂ) - 1))) := by
            funext ev
            simp only [hy]
            rw [lowerSol, ite_eq_right (not_le.2 h)]
          rw [e]
          have h1 := ih (N - 1 - (m + 1)) (by omega) (m + 1) rfl
          have h2 : DifferentiableOn ℂ (fun ev ↦ y ev (m + 2)) (Metric.ball 0 R') := by
            rcases lt_or_ge (N - 1 - (m + 2)) k with h3 | h3
            · exact ih _ h3 (m + 2) rfl
            · omega
          exact (((differentiableOn_id.const_sub _).mul h1).add (h2.const_mul _)).div_const _
        · rw [show (fun ev ↦ y ev m) = fun ev ↦ rowSol S (N - 1) a ev m from
            funext fun ev ↦ hyhigh ev m h]
          exact differentiableOn_rowSol hn hq0 hq1 Metric.isOpen_ball hc m
    have h0 := hyd _ 0 rfl
    have h1 := hyd _ 1 rfl
    have e : F = fun ev ↦ -ev * y ev 0 + a * (1 / 3) * y ev 1 := by
      funext ev
      simp [hF, triMul]
      ring
    rw [e]
    exact (differentiableOn_id.neg.mul h0).add (h1.const_mul _)
  -- the eigenvalues in the disc are zeros of `F`
  have hzero : ∀ ev ∈ Metric.ball (0 : ℂ) R', IsMatrixEigenvalue a ev → F ev = 0 := by
    intro ev hev hsp
    obtain ⟨w, ⟨C, hC⟩, hw0, hw⟩ := hsp
    set c := w (N - 1)
    set w' : ℕ → ℂ := fun m ↦ if N - 1 ≤ m then w m else 0 with hw'
    have h1 : ∀ m, w' m = c * rowSol S (N - 1) a ev m := by
      refine eq_mul_rowSol hn hq0 hq1 (hc ev hev) (C := C) (fun m ↦ ?_) (fun m hm ↦ ?_)
        fun m hm ↦ ?_
      · simp only [hw']
        split_ifs
        · exact hC m
        · rw [norm_zero]
          exact (norm_nonneg _).trans (hC 0)
      · have : N ≤ m := hm
        have h := row_iff.1 (hw m)
        unfold offDiag at h ⊢
        simp only [hw']
        rwa [ite_eq_left (show N - 1 ≤ m by omega), ite_eq_left (show N - 1 ≤ m - 1 by omega),
          ite_eq_left (show N - 1 ≤ m + 1 by omega)]
      · have hm' : m < N := not_le.1 hm
        rcases eq_or_ne m (N - 1) with h | h
        · subst h
          rw [Pi.single_eq_same, mul_one]
          simp only [hw']
          rw [ite_eq_left le_rfl]
        · rw [Pi.single_eq_of_ne h, mul_zero]
          simp only [hw']
          rw [ite_eq_right (show ¬N - 1 ≤ m by omega)]
    have h2 : ∀ k m, N - 1 - m = k → w m = c * y ev m := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro m hm
        rcases lt_or_ge m (N - 1) with h | h
        · have e1 := (row_succ_iff ha).1 (hw (m + 1))
          have e2 := (row_succ_iff ha).1 (hyrow ev hev m)
          have i1 := ih (N - 1 - (m + 1)) (by omega) (m + 1) rfl
          have i2 : w (m + 2) = c * y ev (m + 2) := by
            rcases lt_or_ge (N - 1 - (m + 2)) k with h3 | h3
            · exact ih _ h3 (m + 2) rfl
            · omega
          rw [e1, e2, i1, i2]
          ring
        · have := h1 m
          simp only [hw', ite_eq_left h] at this
          rw [this, hyhigh ev m h]
    have h3 : w = fun m ↦ c * y ev m := funext fun m ↦ h2 _ m rfl
    have hc0 : c ≠ 0 := by
      intro h
      exact hw0 (h3.trans (funext fun m ↦ by rw [h, zero_mul, Pi.zero_apply]))
    have h4 := hw 0
    rw [triMul_eq_sub] at h4
    have h5 : offDiag a w 0 = c * offDiag a (y ev) 0 := by rw [h3, offDiag_const_mul]
    have h6 : c * F ev = 0 := by
      simp only [hF, triMul_eq_sub]
      rw [h5, h2 _ 0 rfl] at h4
      linear_combination h4
    exact (mul_eq_zero.1 h6).resolve_left hc0
  -- `F` does not vanish identically
  set ev₀ : ℂ := -((2 * ‖a‖ + 1 : ℝ) : ℂ) with hev₀
  have hn₀ : ‖ev₀‖ = 2 * ‖a‖ + 1 := by
    rw [hev₀, norm_neg, norm_real, Real.norm_of_nonneg (by positivity)]
  have hmem₀ : ev₀ ∈ Metric.ball (0 : ℂ) R' := by
    rw [mem_ball_zero_iff, hn₀, hR']
    linarith [abs_nonneg R]
  have hF0 : F ev₀ ≠ 0 := by
    intro h0
    obtain ⟨C, hC⟩ := hybdd ev₀ hmem₀
    have hrows : ∀ m, triMul a (y ev₀) m = ev₀ * y ev₀ m := by
      intro m
      cases m with
      | zero => exact sub_eq_zero.1 h0
      | succ m => exact hyrow ev₀ hmem₀ m
    set q : ℝ := 2 * ‖a‖ / (2 * ‖a‖ + 1) with hq
    have hq1' : q < 1 := by
      rw [hq, div_lt_one (by positivity)]
      linarith
    have hd : ∀ m : ℕ, 2 * ‖a‖ + 1 ≤ ‖diagE m - ev₀‖ := by
      intro m
      have : diagE m - ev₀ = (((m : ℝ) * (m + 1) + (2 * ‖a‖ + 1) : ℝ) : ℂ) := by
        rw [diagE, hev₀]
        push_cast
        ring
      rw [this, norm_real, Real.norm_of_nonneg (by positivity)]
      have : (0 : ℝ) ≤ (m : ℝ) * (m + 1) := by positivity
      linarith
    refine hyne ev₀ hmem₀ (funext fun m ↦ ?_)
    have h := norm_le_of_improve (y := y ev₀) (c := 0) hC hq1' (fun M hM k ↦ ?_) m
    · rwa [zero_div, norm_le_zero_iff] at h
    have h2 : 2 * ‖a‖ ≤ q * ‖diagE k - ev₀‖ := by
      have := mul_le_mul_of_nonneg_left (hd k) (show 0 ≤ q by positivity)
      rwa [hq, div_mul_cancel₀ _ (by positivity : (2 * ‖a‖ + 1 : ℝ) ≠ 0)] at this
    have h3 : (diagE k - ev₀) * y ev₀ k = offDiag a (y ev₀) k + 0 := by
      rw [add_zero]
      exact row_iff.1 (hrows k)
    simpa using norm_row_le hM h2 (lt_of_lt_of_le (by positivity) (hd k)) h3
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
  exact ⟨h1, hzero ev (hsub h1) hev.1⟩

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

/-- The large eigenvalues of the matrix: one in each disc of radius `2 |a| + 1` around
`n (n + 1)`. -/
theorem asymptotic_isMatrixEigenvalue (ha : a ≠ 0) :
    ∃ (N : ℕ) (K R : ℝ) (e : ℕ → ℂ), 0 < N ∧
      (∀ n, N ≤ n → IsMatrixEigenvalue a (e n) ∧ ‖e n - n * (n + 1)‖ ≤ K / n) ∧ InjOn e (Ici N) ∧
      ∀ ev, IsMatrixEigenvalue a ev → R ≤ ‖ev‖ → ∃ n, N ≤ n ∧ ev = e n := by
  have hna : 0 ≤ ‖a‖ := norm_nonneg a
  set N : ℕ := ⌈4 * ‖a‖⌉₊ + 2 with hN
  have hNr : 4 * ‖a‖ + 2 ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (4 * ‖a‖)]
  -- the contraction in the disc around `n (n + 1)`
  set Δ : ℕ → Set ℂ := fun n ↦ Metric.closedBall (diagE n) (2 * ‖a‖ + 1) with hΔ
  have hdist : ∀ n, N ≤ n → ∀ ev ∈ Δ n, ∀ m, m ≠ n → (n : ℝ) ≤ ‖diagE m - ev‖ := by
    intro n hn ev hev m hm
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h2 := norm_diagE_sub_diagE hm
    have h3 : ‖ev - diagE n‖ ≤ 2 * ‖a‖ + 1 := by
      simpa only [hΔ, Metric.mem_closedBall, dist_eq_norm] using hev
    have h4 := norm_sub_le_norm_sub_add_norm_sub (diagE m) ev (diagE n)
    linarith
  have hc : ∀ n, N ≤ n → ∀ ev ∈ Δ n, IsRowContraction a (· ≠ n) (1 / 2) ev := by
    intro n hn ev hev m hm
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h2 := hdist n hn ev hev m hm
    exact ⟨by linarith, by linarith⟩
  have hq0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hS : ∀ n : ℕ, ¬(n ≠ n) := fun n h ↦ h rfl
  set s : ℕ → ℂ → ℕ → ℂ := fun n ↦ rowSol (· ≠ n) n a with hs
  have hsn : ∀ n, N ≤ n → ∀ ev ∈ Δ n, s n ev n = 1 := fun n hn ev hev ↦ by
    simp only [hs]
    rw [rowSol_of_not (S := (· ≠ n)) (hS n) hq0 hq1 (hc n hn ev hev) (hS n), Pi.single_eq_same]
  have hs1 : ∀ n, N ≤ n → ∀ ev ∈ Δ n, ∀ m, ‖s n ev m‖ ≤ 1 := fun n hn ev hev m ↦
    norm_rowSol_le (S := (· ≠ n)) (hS n) hq0 hq1 (hc n hn ev hev) m
  have hsrow : ∀ n, N ≤ n → ∀ ev ∈ Δ n, ∀ m, m ≠ n →
      (diagE m - ev) * s n ev m = offDiag a (s n ev) m := fun n hn ev hev m hm ↦
    rowSol_row (S := (· ≠ n)) (hS n) hq0 hq1 (hc n hn ev hev) hm
  have hssmall : ∀ n, N ≤ n → ∀ ev ∈ Δ n, ∀ m, m ≠ n → ‖s n ev m‖ ≤ 2 * ‖a‖ / n := by
    intro n hn ev hev m hm
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have h2 := hdist n hn ev hev m hm
    rw [le_div_iff₀' hn0]
    refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans ?_
    rw [← norm_mul, hsrow n hn ev hev m hm]
    refine (norm_offDiag_le (hs1 n hn ev hev _) (hs1 n hn ev hev _)).trans_eq ?_
    ring
  set Q : ℕ → ℂ → ℂ := fun n ev ↦ diagE n - offDiag a (s n ev) n with hQ
  have hQrow : ∀ n, N ≤ n → ∀ ev ∈ Δ n, ev = Q n ev →
      ∀ m, triMul a (s n ev) m = ev * s n ev m := by
    intro n hn ev hev hfix m
    rw [row_iff]
    rcases eq_or_ne m n with rfl | hm
    · rw [hsn m hn ev hev, mul_one]
      simp only [hQ] at hfix
      linear_combination -hfix
    · exact hsrow n hn ev hev m hm
  have hQbound : ∀ n, N ≤ n → ∀ ev ∈ Δ n, ‖Q n ev - diagE n‖ ≤ 4 * ‖a‖ ^ 2 / n := by
    intro n hn ev hev
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hn2 : 2 ≤ n := le_trans (by omega) hn
    simp only [hQ, sub_sub_cancel_left, norm_neg]
    refine (norm_offDiag_le (hssmall n hn ev hev _ (by omega))
      (hssmall n hn ev hev _ (by omega))).trans_eq ?_
    ring
  have hQmaps : ∀ n, N ≤ n → MapsTo (Q n) (Δ n) (Δ n) := by
    intro n hn ev hev
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    rw [hΔ, Metric.mem_closedBall, dist_eq_norm]
    refine (hQbound n hn ev hev).trans ?_
    rw [div_le_iff₀ hn0]
    have h2 : 4 * ‖a‖ * ‖a‖ ≤ n * ‖a‖ := mul_le_mul_of_nonneg_right (by linarith) hna
    have h3 : 0 ≤ (n : ℝ) * ‖a‖ := by positivity
    linarith
  have hQlip : ∀ n, N ≤ n → ∀ ev ∈ Δ n, ∀ ev' ∈ Δ n,
      ‖Q n ev - Q n ev'‖ ≤ 4 * ‖a‖ / n * ‖ev - ev'‖ := by
    intro n hn ev hev ev' hev'
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    set w : ℕ → ℂ := fun m ↦ s n ev m - s n ev' m with hw
    have hwC : ∀ m, ‖w m‖ ≤ 1 + 1 := fun m ↦
      (norm_sub_le _ _).trans (add_le_add (hs1 n hn ev hev m) (hs1 n hn ev' hev' m))
    have h := norm_le_of_improve (y := w) (c := ‖ev - ev'‖ / n) hwC hq1 (fun M hM m ↦ ?_)
    · have h2 : ∀ m, ‖w m‖ ≤ 2 * (‖ev - ev'‖ / n) := fun m ↦ (h m).trans_eq (by ring)
      have e : Q n ev - Q n ev' = -offDiag a w n := by
        simp only [hQ, hw, offDiag_sub]
        ring
      rw [e, norm_neg]
      refine (norm_offDiag_le (h2 _) (h2 _)).trans_eq ?_
      ring
    rcases eq_or_ne m n with rfl | hm
    · have : w m = 0 := by simp only [hw, hsn m hn ev hev, hsn m hn ev' hev', sub_self]
      rw [this, norm_zero]
      have : 0 ≤ M := (norm_nonneg _).trans (hM 0)
      positivity
    · obtain ⟨h2, h3⟩ := hc n hn ev hev m hm
      have h4 : (diagE m - ev) * w m = offDiag a w m + (ev - ev') * s n ev' m := by
        simp only [hw, offDiag_sub]
        linear_combination hsrow n hn ev hev m hm - hsrow n hn ev' hev' m hm
      refine (norm_row_le hM h2 h3 h4).trans (add_le_add le_rfl ?_)
      refine div_le_div₀ (norm_nonneg _) ?_ hn0 (hdist n hn ev hev m hm)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hs1 n hn ev' hev' m)
  have hK1 : ∀ n, N ≤ n → 4 * ‖a‖ / n < 1 := by
    intro n hn
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_one (by linarith)]
    linarith
  have hfix : ∀ n, N ≤ n → ∃ ev ∈ Δ n, ev = Q n ev := by
    intro n hn
    have hcontr : ContractingWith (Real.toNNReal (4 * ‖a‖ / n))
        ((hQmaps n hn).restrict (Q n) (Δ n) (Δ n)) := by
      refine ⟨Real.toNNReal_lt_one.2 (hK1 n hn), LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      rw [Real.coe_toNNReal _ (by positivity), Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm,
        dist_eq_norm]
      exact hQlip n hn x x.property y y.property
    obtain ⟨ev, hev, h, -⟩ := hcontr.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete)
      (hQmaps n hn) (Metric.mem_closedBall_self (by positivity)) (edist_ne_top _ _)
    exact ⟨ev, hev, h.eq.symm⟩
  choose! e he hefix using hfix
  have hcenter : ∀ n : ℕ, (n : ℂ) * (n + 1) = diagE n := fun n ↦ rfl
  refine ⟨N, 4 * ‖a‖ ^ 2, (N : ℝ) * (N + 1) + 2 * ‖a‖ + 1, e, by omega, fun n hn ↦ ⟨?_, ?_⟩,
    ?_, fun ev hev hR ↦ ?_⟩
  · refine ⟨s n (e n), ⟨1, hs1 n hn _ (he n hn)⟩, fun h ↦ ?_,
      hQrow n hn _ (he n hn) (hefix n hn)⟩
    have := congrFun h n
    rw [hsn n hn _ (he n hn)] at this
    exact one_ne_zero this
  · rw [hcenter]
    have h := hQbound n hn _ (he n hn)
    rwa [← hefix n hn] at h
  · intro n hn m hm hnm
    by_contra hne
    have h1 := hdist n hn _ (he n hn) m (Ne.symm hne)
    have h2 : ‖diagE m - e n‖ ≤ 2 * ‖a‖ + 1 := by
      have := he m hm
      rwa [hnm, norm_sub_rev, ← dist_eq_norm]
    have := norm_diagE_sub_diagE (Ne.symm hne)
    have : ‖e n - diagE n‖ ≤ 2 * ‖a‖ + 1 := by
      have := he n hn
      rwa [← dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub (diagE m) (e n) (diagE n)
    have h6 : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n from hn)
    linarith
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
    have hΔev : ev ∈ Δ n := by
      rw [hΔ, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      linarith
    have hall : ∀ m, y m = y n * s n ev m := by
      refine eq_mul_rowSol (S := (· ≠ n)) (hS n) hq0 hq1 (hc n hNn ev hΔev) hC
        (fun m _ ↦ row_iff.1 (hy m)) fun m hm ↦ ?_
      obtain rfl : m = n := not_not.1 hm
      rw [Pi.single_eq_same, mul_one]
    have hyn : y n ≠ 0 := fun h ↦ hy0 (funext fun m ↦ by rw [hall, h, zero_mul, Pi.zero_apply])
    have hfixev : ev = Q n ev := by
      have h1 := row_iff.1 (hy n)
      have h2 : offDiag a y n = y n * offDiag a (s n ev) n := by
        rw [← offDiag_const_mul]
        exact congrArg (fun z ↦ offDiag a z n) (funext hall)
      rw [h2, mul_comm (diagE n - ev)] at h1
      have h3 := mul_left_cancel₀ hyn h1
      simp only [hQ]
      linear_combination -h3
    refine ⟨n, hNn, ?_⟩
    by_contra hne
    have h1 := hQlip n hNn ev hΔev (e n) (he n hNn)
    rw [← hfixev, ← hefix n hNn] at h1
    have h2 : 0 < ‖ev - e n‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    exact absurd h1 (not_le.2 (mul_lt_of_lt_one_left h2 (hK1 n hNn)))

end HBFunction
