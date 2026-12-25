/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.Defs
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The rows of the tridiagonal matrix

Bounds for the rows of the matrix `triMul`, the fast decay of the bounded solutions, and the
solution of a set of rows by a contraction, holomorphic in the eigenvalue.

Module document: `blueprint/M11_Spectrum.md`.
-/

@[expose] public section

open Complex Filter Set Topology

namespace HBFunction

variable {a ev : ℂ}

/-! ### The rows of the tridiagonal matrix -/

/-- The diagonal entry `m (m + 1)`. -/
noncomputable def diagE (m : ℕ) : ℂ := m * (m + 1)

/-- The off-diagonal part of the row `m`, with the sign that makes
`triMul a y m = m (m + 1) y_m - offDiag a y m`. -/
noncomputable def offDiag (a : ℂ) (y : ℕ → ℂ) (m : ℕ) : ℂ :=
  a * (m / (2 * m - 1)) * y (m - 1) - a * ((m + 1) / (2 * m + 3)) * y (m + 1)

/-- The row `m` of the matrix is the diagonal term minus the off-diagonal part. -/
theorem triMul_eq_sub (a : ℂ) (y : ℕ → ℂ) (m : ℕ) :
    triMul a y m = diagE m * y m - offDiag a y m := by
  unfold triMul diagE offDiag
  split_ifs with h
  · subst h
    simp only [Nat.cast_zero, zero_div, mul_zero, zero_mul, zero_add]
    ring
  · ring

/-- The equation of the row `m` for the eigenvalue `ev`. -/
theorem row_iff {y : ℕ → ℂ} {m : ℕ} :
    triMul a y m = ev * y m ↔ (diagE m - ev) * y m = offDiag a y m := by
  rw [triMul_eq_sub]
  constructor <;> intro h <;> linear_combination h

/-- The coefficient below the diagonal is at most `1` in modulus. -/
theorem norm_coefA_le (m : ℕ) : ‖(m : ℂ) / (2 * m - 1)‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [show (m : ℂ) / (2 * m - 1) = (((m : ℝ) / (2 * m - 1) : ℝ) : ℂ) by push_cast; ring,
    norm_real, Real.norm_of_nonneg (div_nonneg (by positivity) (by linarith)),
    div_le_one (by linarith)]
  linarith

/-- The coefficient above the diagonal is at most `1` in modulus. -/
theorem norm_coefB_le (m : ℕ) : ‖((m : ℂ) + 1) / (2 * m + 3)‖ ≤ 1 := by
  rw [show ((m : ℂ) + 1) / (2 * m + 3) = ((((m : ℝ) + 1) / (2 * m + 3) : ℝ) : ℂ) by
      push_cast; ring,
    norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- The bound of the off-diagonal part by the two neighbouring entries. -/
theorem norm_offDiag_le {y : ℕ → ℂ} {m : ℕ} {M₁ M₂ : ℝ} (h1 : ‖y (m - 1)‖ ≤ M₁)
    (h2 : ‖y (m + 1)‖ ≤ M₂) : ‖offDiag a y m‖ ≤ ‖a‖ * (M₁ + M₂) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, mul_add]
  refine add_le_add ?_ ?_
  · calc ‖a‖ * ‖(m : ℂ) / (2 * m - 1)‖ * ‖y (m - 1)‖ ≤ ‖a‖ * 1 * M₁ := by
          gcongr
          exact norm_coefA_le m
      _ = ‖a‖ * M₁ := by rw [mul_one]
  · calc ‖a‖ * ‖((m : ℂ) + 1) / (2 * m + 3)‖ * ‖y (m + 1)‖ ≤ ‖a‖ * 1 * M₂ := by
          gcongr
          exact norm_coefB_le m
      _ = ‖a‖ * M₂ := by rw [mul_one]

/-- The distance of `ev` to the diagonal entry `m (m + 1)`. -/
theorem norm_diagE_sub_ge (m : ℕ) (ev : ℂ) : (m : ℝ) * (m + 1) - ‖ev‖ ≤ ‖diagE m - ev‖ := by
  have h : ‖diagE m‖ = (m : ℝ) * (m + 1) := by
    rw [diagE, norm_mul, Complex.norm_natCast, ← Nat.cast_add_one, Complex.norm_natCast]
    push_cast
    ring
  rw [← h]
  exact norm_sub_norm_le _ _

/-- A bounded sequence that satisfies the rows of large index decreases faster than each geometric
sequence. -/
theorem summable_of_bounded {y : ℕ → ℂ} {C : ℝ} (hC : ∀ m, ‖y m‖ ≤ C) {M₀ : ℕ}
    (h : ∀ m, M₀ ≤ m → triMul a y m = ev * y m) (r : ℝ) :
    Summable fun m ↦ ‖y m‖ * r ^ m := by
  set q : ℝ := 1 / (2 * (|r| + 1)) with hq
  have hr : (0 : ℝ) < |r| + 1 := by positivity
  have hq0 : 0 < q := by positivity
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℕ, M₀ ≤ M ∧
      ∀ m, M ≤ m → 2 * ‖a‖ ≤ q * ‖diagE m - ev‖ ∧ 0 < ‖diagE m - ev‖ := by
    obtain ⟨K, hK⟩ := exists_nat_ge (2 * ‖a‖ / q + ‖ev‖ + 1)
    refine ⟨max M₀ K, le_max_left _ _, fun m hm ↦ ?_⟩
    have h1 : (K : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
    have h2 : (K : ℝ) ≤ (m : ℝ) * (m + 1) := by
      refine h1.trans (le_mul_of_one_le_right (Nat.cast_nonneg m) ?_)
      simp
    have h3 : 2 * ‖a‖ / q + 1 ≤ ‖diagE m - ev‖ := by
      linarith [norm_diagE_sub_ge m ev]
    have h4 : 0 ≤ 2 * ‖a‖ / q := by positivity
    exact ⟨(div_le_iff₀' hq0).1 (by linarith), by linarith⟩
  have hbdd : ∀ n, BddAbove (range fun j ↦ ‖y (n + j)‖) := fun n ↦
    ⟨C, by rintro _ ⟨j, rfl⟩; exact hC _⟩
  set s : ℕ → ℝ := fun n ↦ ⨆ j, ‖y (n + j)‖
  have hys : ∀ n m, n ≤ m → ‖y m‖ ≤ s n := fun n m hnm ↦ by
    have := le_ciSup (hbdd n) (m - n)
    rwa [Nat.add_sub_cancel' hnm] at this
  have hs0 : ∀ n, 0 ≤ s n := fun n ↦ (norm_nonneg _).trans (hys n n le_rfl)
  have hstep : ∀ n, M ≤ n + 1 → s (n + 1) ≤ 2 * q * s n := by
    intro n hn
    refine ciSup_le fun j ↦ ?_
    set m := n + 1 + j
    have hMm : M ≤ m := by omega
    have hrow := row_iff.1 (h m (hM0.trans hMm))
    have hoff := norm_offDiag_le (a := a) (y := y) (m := m) (hys n (m - 1) (by omega))
      (hys n (m + 1) (by omega))
    obtain ⟨hd, hd0⟩ := hM m hMm
    have h1 : ‖diagE m - ev‖ * ‖y m‖ ≤ ‖diagE m - ev‖ * (2 * q * s n) := by
      rw [← norm_mul, hrow]
      refine hoff.trans ?_
      calc ‖a‖ * (s n + s n) = 2 * ‖a‖ * s n := by ring
        _ ≤ q * ‖diagE m - ev‖ * s n := mul_le_mul_of_nonneg_right hd (hs0 n)
        _ ≤ ‖diagE m - ev‖ * (2 * q * s n) := by
            have : 0 ≤ q * ‖diagE m - ev‖ * s n :=
              mul_nonneg (mul_nonneg hq0.le (norm_nonneg _)) (hs0 n)
            linarith
    exact le_of_mul_le_mul_left h1 hd0
  have hgeo : ∀ k, s (M + k) ≤ (2 * q) ^ k * s M := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc s (M + (k + 1)) ≤ 2 * q * s (M + k) := hstep (M + k) (by omega)
        _ ≤ 2 * q * ((2 * q) ^ k * s M) := by gcongr
        _ = (2 * q) ^ (k + 1) * s M := by ring
  rw [← summable_nat_add_iff M]
  have hratio : 2 * q * |r| < 1 := by
    rw [hq, show 2 * (1 / (2 * (|r| + 1))) * |r| = |r| / (|r| + 1) by field_simp,
      div_lt_one hr]
    linarith
  refine Summable.of_norm_bounded (g := fun k ↦ (s M * |r| ^ M) * (2 * q * |r|) ^ k)
    ((summable_geometric_of_lt_one (by positivity) hratio).mul_left _) fun k ↦ ?_
  rw [norm_mul, norm_norm, norm_pow, Real.norm_eq_abs]
  calc ‖y (k + M)‖ * |r| ^ (k + M) ≤ ((2 * q) ^ k * s M) * |r| ^ (k + M) := by
        gcongr
        rw [add_comm]
        exact (hys _ _ le_rfl).trans (hgeo k)
    _ = (s M * |r| ^ M) * (2 * q * |r|) ^ k := by
        rw [pow_add, mul_pow (2 * q)]
        ring

/-! ### The contraction -/

/-- The off-diagonal part is linear: differences. -/
theorem offDiag_sub (y z : ℕ → ℂ) (m : ℕ) :
    offDiag a (fun k ↦ y k - z k) m = offDiag a y m - offDiag a z m := by
  unfold offDiag
  ring

/-- The off-diagonal part is linear: multiples. -/
theorem offDiag_const_mul (c : ℂ) (y : ℕ → ℂ) (m : ℕ) :
    offDiag a (fun k ↦ c * y k) m = c * offDiag a y m := by
  unfold offDiag
  ring

/-- A bounded sequence whose bounds `M` improve to `q M + c`, `q < 1`, is bounded by
`c / (1 - q)`. -/
theorem norm_le_of_improve {y : ℕ → ℂ} {C q c : ℝ} (hC : ∀ m, ‖y m‖ ≤ C) (hq : q < 1)
    (h : ∀ M, (∀ m, ‖y m‖ ≤ M) → ∀ m, ‖y m‖ ≤ q * M + c) (m : ℕ) : ‖y m‖ ≤ c / (1 - q) := by
  have hb : BddAbove (range fun m ↦ ‖y m‖) := ⟨C, by rintro _ ⟨k, rfl⟩; exact hC k⟩
  have h1 : (⨆ k, ‖y k‖) ≤ q * (⨆ k, ‖y k‖) + c :=
    ciSup_le (h _ fun k ↦ le_ciSup hb k)
  refine (le_ciSup hb m).trans ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- One row divided by its diagonal entry. -/
theorem norm_row_le {y : ℕ → ℂ} {m : ℕ} {M q : ℝ} {e : ℂ} (hM : ∀ k, ‖y k‖ ≤ M)
    (hq : 2 * ‖a‖ ≤ q * ‖diagE m - ev‖) (h0 : 0 < ‖diagE m - ev‖)
    (h : (diagE m - ev) * y m = offDiag a y m + e) : ‖y m‖ ≤ q * M + ‖e‖ / ‖diagE m - ev‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have h1 : ‖diagE m - ev‖ * ‖y m‖ ≤ q * ‖diagE m - ev‖ * M + ‖e‖ := by
    rw [← norm_mul, h]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_offDiag_le (hM _) (hM _)).trans ?_
    calc ‖a‖ * (M + M) = 2 * ‖a‖ * M := by ring
      _ ≤ q * ‖diagE m - ev‖ * M := mul_le_mul_of_nonneg_right hq hM0
  have h2 : q * M + ‖e‖ / ‖diagE m - ev‖ =
      (q * ‖diagE m - ev‖ * M + ‖e‖) / ‖diagE m - ev‖ := by
    field_simp
  rw [h2, le_div_iff₀' h0]
  exact h1

variable (S : ℕ → Prop) [DecidablePred S] (n₀ : ℕ)

/-- One step of the iteration: solve the rows of `S` for the diagonal terms, keep the entry `n₀`
equal to `1` and the other entries outside `S` equal to `0`. -/
noncomputable def rowStep (a ev : ℂ) (y : ℕ → ℂ) (m : ℕ) : ℂ :=
  if S m then offDiag a y m / (diagE m - ev) else (Pi.single n₀ 1 : ℕ → ℂ) m

/-- The solution of the rows of `S` with the entry `n₀` equal to `1`, as the limit of the
iteration. -/
noncomputable def rowSol (a ev : ℂ) (m : ℕ) : ℂ :=
  limUnder atTop fun k ↦ (rowStep S n₀ a ev)^[k] (Pi.single n₀ 1) m

/-- The rows of `S` are a contraction of constant `q` for the eigenvalue `ev`. -/
def IsRowContraction (a : ℂ) (S : ℕ → Prop) (q : ℝ) (ev : ℂ) : Prop :=
  ∀ m, S m → 2 * ‖a‖ ≤ q * ‖diagE m - ev‖ ∧ 0 < ‖diagE m - ev‖

variable {S n₀} {q : ℝ}

private theorem norm_single_le (m : ℕ) : ‖(Pi.single n₀ 1 : ℕ → ℂ) m‖ ≤ 1 := by
  rcases eq_or_ne m n₀ with rfl | h
  · simp
  · simp [h]

private theorem norm_iterate_le (hq1 : q ≤ 1)
    (hc : IsRowContraction a S q ev) (k m : ℕ) :
    ‖(rowStep S n₀ a ev)^[k] (Pi.single n₀ 1) m‖ ≤ 1 := by
  induction k generalizing m with
  | zero => exact norm_single_le m
  | succ k ih =>
    rw [Function.iterate_succ_apply', rowStep]
    split_ifs with hm
    · obtain ⟨h1, h2⟩ := hc m hm
      rw [norm_div, div_le_one h2]
      refine (norm_offDiag_le (ih _) (ih _)).trans ?_
      have := mul_le_of_le_one_left (norm_nonneg (diagE m - ev)) hq1
      linarith
    · exact norm_single_le m

private theorem norm_iterate_sub_le (hn : ¬S n₀) (hq0 : 0 ≤ q)
    (hc : IsRowContraction a S q ev) (k m : ℕ) :
    ‖(rowStep S n₀ a ev)^[k + 1] (Pi.single n₀ 1) m -
      (rowStep S n₀ a ev)^[k] (Pi.single n₀ 1) m‖ ≤ q ^ (k + 1) := by
  induction k generalizing m with
  | zero =>
    rw [zero_add, pow_one, Function.iterate_one, Function.iterate_zero_apply, rowStep]
    split_ifs with hm
    · have hne : m ≠ n₀ := fun h ↦ hn (h ▸ hm)
      obtain ⟨h1, h2⟩ := hc m hm
      rw [Pi.single_eq_of_ne hne, sub_zero, norm_div, div_le_iff₀ h2]
      refine (norm_offDiag_le (norm_single_le _) (norm_single_le _)).trans ?_
      linarith
    · rw [sub_self, norm_zero]
      exact hq0
  | succ k ih =>
    rw [Function.iterate_succ_apply' (n := k + 1)]
    conv_lhs => arg 1; arg 2; rw [Function.iterate_succ_apply']
    simp only [rowStep.eq_1]
    split_ifs with hm
    · obtain ⟨h1, h2⟩ := hc m hm
      rw [← sub_div, ← offDiag_sub, norm_div, div_le_iff₀ h2]
      refine (norm_offDiag_le (ih _) (ih _)).trans ?_
      have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hq0 (k + 1))
      rw [pow_succ' q (k + 1)]
      linarith
    · rw [sub_self, norm_zero]
      exact pow_nonneg hq0 _

private theorem tendsto_rowSol (hn : ¬S n₀) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hc : IsRowContraction a S q ev) (m : ℕ) :
    Tendsto (fun k ↦ (rowStep S n₀ a ev)^[k] (Pi.single n₀ 1) m) atTop
      (𝓝 (rowSol S n₀ a ev m)) := by
  refine (cauchySeq_of_le_geometric q q hq1 fun k ↦ ?_).tendsto_limUnder
  rw [dist_comm, dist_eq_norm, ← pow_succ']
  exact norm_iterate_sub_le hn hq0 hc k m

/-- The entries of the solution are at most `1` in modulus. -/
theorem norm_rowSol_le (hn : ¬S n₀) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hc : IsRowContraction a S q ev) (m : ℕ) : ‖rowSol S n₀ a ev m‖ ≤ 1 :=
  le_of_tendsto' (tendsto_rowSol hn hq0 hq1 hc m).norm fun k ↦
    norm_iterate_le hq1.le hc k m

private theorem rowSol_eq_step (hn : ¬S n₀) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hc : IsRowContraction a S q ev) (m : ℕ) :
    rowSol S n₀ a ev m = rowStep S n₀ a ev (rowSol S n₀ a ev) m := by
  have ht := tendsto_rowSol hn hq0 hq1 hc
  refine tendsto_nhds_unique ((ht m).comp (tendsto_add_atTop_nat 1)) ?_
  simp only [Function.comp_def, Function.iterate_succ_apply', rowStep.eq_1]
  split_ifs
  · exact (((ht _).const_mul _).sub ((ht _).const_mul _)).div_const _
  · exact tendsto_const_nhds

/-- The solution satisfies the rows of `S`. -/
theorem rowSol_row (hn : ¬S n₀) (hq0 : 0 ≤ q) (hq1 : q < 1) (hc : IsRowContraction a S q ev)
    {m : ℕ} (hm : S m) :
    (diagE m - ev) * rowSol S n₀ a ev m = offDiag a (rowSol S n₀ a ev) m := by
  have h := rowSol_eq_step hn hq0 hq1 hc m
  rw [rowStep, ite_eq_left hm] at h
  rw [h, mul_div_cancel₀ _ (norm_pos_iff.1 (hc m hm).2)]

/-- Outside `S` the solution is the prescribed sequence. -/
theorem rowSol_of_not (hn : ¬S n₀) (hq0 : 0 ≤ q) (hq1 : q < 1) (hc : IsRowContraction a S q ev)
    {m : ℕ} (hm : ¬S m) : rowSol S n₀ a ev m = (Pi.single n₀ 1 : ℕ → ℂ) m := by
  have h := rowSol_eq_step hn hq0 hq1 hc m
  rwa [rowStep, ite_eq_right hm] at h

/-- Uniqueness: a bounded solution of the rows of `S` that vanishes outside `S`, except at `n₀`,
is a multiple of `rowSol`. -/
theorem eq_mul_rowSol (hn : ¬S n₀) (hq0 : 0 ≤ q) (hq1 : q < 1) (hc : IsRowContraction a S q ev)
    {y : ℕ → ℂ} {C : ℝ} {c : ℂ} (hC : ∀ m, ‖y m‖ ≤ C)
    (hrow : ∀ m, S m → (diagE m - ev) * y m = offDiag a y m)
    (hout : ∀ m, ¬S m → y m = c * (Pi.single n₀ 1 : ℕ → ℂ) m) (m : ℕ) :
    y m = c * rowSol S n₀ a ev m := by
  set w : ℕ → ℂ := fun m ↦ y m - c * rowSol S n₀ a ev m with hw
  have hwC : ∀ m, ‖w m‖ ≤ C + ‖c‖ := fun m ↦ by
    refine (norm_sub_le _ _).trans (add_le_add (hC m) ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_rowSol_le hn hq0 hq1 hc m)
  have h := norm_le_of_improve (y := w) (c := 0) hwC hq1 (fun M hM k ↦ ?_) m
  · rw [zero_div, norm_le_zero_iff] at h
    exact sub_eq_zero.1 h
  by_cases hk : S k
  · obtain ⟨h1, h2⟩ := hc k hk
    have h3 : (diagE k - ev) * w k = offDiag a w k + 0 := by
      rw [hw, offDiag_sub, offDiag_const_mul]
      linear_combination hrow k hk - c * rowSol_row hn hq0 hq1 hc hk
    simpa using norm_row_le hM h1 h2 h3
  · have : w k = 0 := by
      simp only [hw, hout k hk, rowSol_of_not hn hq0 hq1 hc hk, sub_self]
    rw [this, norm_zero, add_zero]
    exact mul_nonneg hq0 ((norm_nonneg _).trans (hM 0))

/-- The solution depends holomorphically on the eigenvalue. -/
theorem differentiableOn_rowSol (hn : ¬S n₀) (hq0 : 0 ≤ q) (hq1 : q < 1) {U : Set ℂ}
    (hU : IsOpen U) (hc : ∀ ev ∈ U, IsRowContraction a S q ev) (m : ℕ) :
    DifferentiableOn ℂ (fun ev ↦ rowSol S n₀ a ev m) U := by
  have hd : ∀ k m, DifferentiableOn ℂ
      (fun ev ↦ (rowStep S n₀ a ev)^[k] (Pi.single n₀ 1) m) U := by
    intro k
    induction k with
    | zero => exact fun m ↦ differentiableOn_const _
    | succ k ih =>
      intro m
      simp only [Function.iterate_succ_apply', rowStep.eq_1]
      split_ifs with hm
      · refine DifferentiableOn.fun_div ?_ (differentiableOn_id.const_sub _)
          fun ev hev ↦ norm_pos_iff.1 (hc ev hev m hm).2
        exact ((ih _).const_mul _).sub ((ih _).const_mul _)
      · exact differentiableOn_const _
  refine TendstoLocallyUniformlyOn.differentiableOn
    (F := fun k ev ↦ (rowStep S n₀ a ev)^[k] (Pi.single n₀ 1) m) (φ := atTop) ?_
    (Eventually.of_forall fun k ↦ hd k m) hU
  refine TendstoUniformlyOn.tendstoLocallyUniformlyOn (Metric.tendstoUniformlyOn_iff.2
    fun ε hε ↦ ?_)
  have h0 : Tendsto (fun k : ℕ ↦ q * q ^ k / (1 - q)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul q).div_const (1 - q)
  filter_upwards [h0.eventually_lt_const hε] with k hk ev hev
  refine lt_of_le_of_lt ?_ hk
  rw [dist_comm]
  refine dist_le_of_le_geometric_of_tendsto q q hq1 (fun j ↦ ?_)
    (tendsto_rowSol hn hq0 hq1 (hc ev hev) m) k
  rw [dist_comm, dist_eq_norm, ← pow_succ']
  exact norm_iterate_sub_le hn hq0 (hc ev hev) j m

end HBFunction
