/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PointEvaluation.SmallP
public import HormanderBernhardsson.Defs

/-!
# The constant of Theorem 3.2: `1.139 ≤ c₀`

The lower bound of Theorem 7.6 of the paper on point evaluation, for `γ = 93/100`, with rational
arithmetic.

## Implementation notes

The elementary lemmas on Taylor polynomials, on polynomials and on the two series are private in
`PointEvaluation.SmallPNumerics` and are copied from there.

The series of the exponents are cut as follows. The first four terms are kept, the Taylor polynomial
of the exponential is applied to them, and the following terms are grouped in blocks, each replaced
by one monomial (a lower bound, for the first integral) or by the two monomials at its ends (an
upper bound, for the second one), by convexity in the exponent.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open PointEval HB
open scoped Nat

namespace FourierExtremal

/-- A function with `f 0 = 0` and nonnegative derivative on `[0, ∞)` is nonnegative there. -/
private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : f 0 = 0) (h : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y _ ↦ (hf y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hf y).hasDerivWithinAt) fun y hy ↦ h y (interior_subset hy)
  exact h0 ▸ hm self_mem_Ici hx hx

/-- The Taylor polynomial of degree `< n` of `exp (-y)`. -/
private noncomputable def expNegT (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1) ^ k * (y ^ k / k !)

/-- The derivative of `y ^ (k + 1) / (k + 1)!`. -/
private lemma hasDerivAt_pow_div_factorial (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ (k + 1) / (k + 1) !) (x ^ k / k !) x := by
  refine ((hasDerivAt_pow (k + 1) x).div_const _).congr_deriv ?_
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp

/-- The derivative of the Taylor polynomial of `exp (-y)`. -/
private lemma hasDerivAt_expNegT (n : ℕ) (x : ℝ) :
    HasDerivAt (expNegT (n + 1)) (-expNegT n x) x := by
  have e : expNegT (n + 1) = fun y : ℝ ↦
      (∑ k ∈ Finset.range n, (-1) ^ (k + 1) * (y ^ (k + 1) / (k + 1) !)) + 1 := by
    funext y
    simp [expNegT, Finset.sum_range_succ']
  rw [e]
  refine ((HasDerivAt.fun_sum fun k _ ↦
    (hasDerivAt_pow_div_factorial k x).const_mul _).add_const 1).congr_deriv ?_
  simp [expNegT, pow_succ, Finset.sum_neg_distrib]

/-- The Taylor polynomials of `exp (-x)` lie alternately below and above it for `x ≥ 0`. -/
private lemma expNeg_taylor (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (-1) ^ n * (Real.exp (-x) - expNegT n x) := by
  induction n generalizing x with
  | zero => simpa [expNegT] using (Real.exp_pos _).le
  | succ n ih =>
    refine nonneg_of_hasDerivAt_nonneg
      (f := fun y ↦ (-1) ^ (n + 1) * (Real.exp (-y) - expNegT (n + 1) y))
      (f' := fun y ↦ (-1) ^ n * (Real.exp (-y) - expNegT n y))
      (fun y ↦ ?_) ?_ (fun y hy ↦ ih hy) hx
    · refine (((hasDerivAt_neg y).exp.sub (hasDerivAt_expNegT n y)).const_mul _).congr_deriv ?_
      rw [pow_succ]
      ring
    · simp [expNegT, Finset.sum_range_succ']

/-! ### Polynomials -/

/-- The polynomial with the coefficients `l`. -/
private noncomputable def hornerEval : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: l, u => a + u * hornerEval l u

/-- The integral of `x ^ (2 k) * hornerEval l (x ^ 2)` over `[0, b]`. -/
private noncomputable def hornerInt (b : ℝ) : ℕ → List ℝ → ℝ
  | _, [] => 0
  | k, a :: l => a * b ^ (2 * k + 1) / (2 * k + 1) + hornerInt b (k + 1) l

/-- Polynomials are continuous. -/
private lemma continuous_hornerEval (l : List ℝ) : Continuous (hornerEval l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact continuous_const.add (continuous_id.mul ih)

/-- The series of `(1 - x) log (1 - x) + (1 + x) log (1 + x)`. -/
private lemma hasSum_mul_log_add {x : ℝ} (h : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ (2 * n + 2) / ((n + 1) * (2 * n + 1)))
      ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x)) := by
  have hx := abs_lt.1 h
  have h2 : |x ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) h two_ne_zero
  have e : (1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) =
      x * (Real.log (1 + x) - Real.log (1 - x)) - -Real.log (1 - x ^ 2) := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
      Real.log_mul (by linarith [hx.2]) (by linarith [hx.1])]
    ring
  rw [e]
  refine (((Real.hasSum_log_sub_log_of_abs_lt_one h).mul_left x).sub
    (Real.hasSum_pow_div_log_of_abs_lt_one h2)).congr_fun fun n ↦ ?_
  have : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The series of `((1 - x) log (1 - x) - (1 + x) log (1 + x)) / x + 2`. -/
private lemma hasSum_mul_log_sub {x : ℝ} (h : |x| < 1) (h0 : x ≠ 0) :
    HasSum (fun n : ℕ ↦ x ^ (2 * n + 2) / ((n + 1) * (2 * n + 3)))
      (((1 - x) * Real.log (1 - x) - (1 + x) * Real.log (1 + x)) / x + 2) := by
  have hx := abs_lt.1 h
  have h2 : |x ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) h two_ne_zero
  have hA := (Real.hasSum_log_sub_log_of_abs_lt_one h).mul_left x⁻¹
  have hB := Real.hasSum_pow_div_log_of_abs_lt_one h2
  have hA' := (hasSum_nat_add_iff' 1).2 hA
  have e : ((1 - x) * Real.log (1 - x) - (1 + x) * Real.log (1 + x)) / x + 2 =
      -Real.log (1 - x ^ 2) - (x⁻¹ * (Real.log (1 + x) - Real.log (1 - x)) -
        ∑ i ∈ Finset.range 1, x⁻¹ * (2 * (1 / (2 * (i : ℝ) + 1)) * x ^ (2 * i + 1))) := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
      Real.log_mul (by linarith [hx.2]) (by linarith [hx.1])]
    simp
    field_simp
    ring
  rw [e]
  refine (hB.sub hA').congr_fun fun n ↦ ?_
  have : (n + 1 : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-! ### Integrals of a power times a polynomial -/

/-- The integral of `x ^ r * x ^ (2 k) * hornerEval l (x ^ 2)` over `(0, 1)`. -/
private noncomputable def rInt (r : ℝ) : ℕ → List ℝ → ℝ
  | _, [] => 0
  | k, a :: l => a / (2 * k + r + 1) + rInt r (k + 1) l

/-- Integrability of the monomials `x ^ r * x ^ n` for `r > -1`. -/
private lemma integrableOn_rpow_mul_pow {r : ℝ} (hr : -1 < r) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ r * x ^ n) (Ioo 0 1) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr).mul_continuousOn
    (continuous_pow n).continuousOn
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 h).mono_set
    Ioo_subset_Ioc_self

/-- The integral of the monomial `x ^ r * x ^ n`. -/
private lemma integral_rpow_mul_pow {r : ℝ} (hr : -1 < r) (n : ℕ) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ r * x ^ n = 1 / (n + r + 1) := by
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  have h : ∫ x in Ioo (0 : ℝ) 1, x ^ r * x ^ n = ∫ x in Ioo (0 : ℝ) 1, x ^ (r + n) :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ (Real.rpow_add_natCast hx.1.ne' r n).symm
  rw [h, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero,
    add_comm r]

/-- Integrability and integral of `x ^ r * x ^ (2 k) * hornerEval l (x ^ 2)`. -/
private lemma integral_rpow_mul_hornerEval {r : ℝ} (hr : -1 < r) (l : List ℝ) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ r * (x ^ (2 * k) * hornerEval l (x ^ 2))) (Ioo 0 1) ∧
      ∫ x in Ioo (0 : ℝ) 1, x ^ r * (x ^ (2 * k) * hornerEval l (x ^ 2)) = rInt r k l := by
  induction l generalizing k with
  | nil => simp [hornerEval, rInt]
  | cons a l ih =>
    have e : (fun x : ℝ ↦ x ^ r * (x ^ (2 * k) * hornerEval (a :: l) (x ^ 2))) =
        fun x ↦ a * (x ^ r * x ^ (2 * k)) +
          x ^ r * (x ^ (2 * (k + 1)) * hornerEval l (x ^ 2)) := by
      funext x
      rw [hornerEval]
      ring
    have h1 : IntegrableOn (fun x : ℝ ↦ a * (x ^ r * x ^ (2 * k))) (Ioo 0 1) :=
      (integrableOn_rpow_mul_pow hr _).const_mul a
    rw [e]
    refine ⟨h1.add (ih (k + 1)).1, ?_⟩
    rw [integral_add h1 (ih (k + 1)).1, integral_const_mul, integral_rpow_mul_pow hr,
      (ih (k + 1)).2, rInt, mul_one_div]
    push_cast
    ring

/-- A sparse polynomial, given by pairs (coefficient, exponent). -/
private noncomputable def sparseEval : List (ℝ × ℕ) → ℝ → ℝ
  | [], _ => 0
  | p :: L, u => p.1 * u ^ p.2 + sparseEval L u

/-- The integral of a sparse polynomial in `x²` times `x ^ r * hornerEval l (x ^ 2)`. -/
private noncomputable def sparseInt (r : ℝ) (l : List ℝ) : List (ℝ × ℕ) → ℝ
  | [] => 0
  | p :: L => p.1 * rInt r p.2 l + sparseInt r l L

/-- Integrability and integral of a sparse polynomial times a dense one and a power. -/
private lemma integral_sparse {r : ℝ} (hr : -1 < r) (l : List ℝ) (L : List (ℝ × ℕ)) :
    IntegrableOn (fun x : ℝ ↦ x ^ r * (sparseEval L (x ^ 2) * hornerEval l (x ^ 2)))
        (Ioo 0 1) ∧
      ∫ x in Ioo (0 : ℝ) 1, x ^ r * (sparseEval L (x ^ 2) * hornerEval l (x ^ 2)) =
        sparseInt r l L := by
  induction L with
  | nil => simp [sparseEval, sparseInt]
  | cons p L ih =>
    have e : (fun x : ℝ ↦ x ^ r * (sparseEval (p :: L) (x ^ 2) * hornerEval l (x ^ 2))) =
        fun x ↦ p.1 * (x ^ r * (x ^ (2 * p.2) * hornerEval l (x ^ 2))) +
          x ^ r * (sparseEval L (x ^ 2) * hornerEval l (x ^ 2)) := by
      funext x
      rw [sparseEval, pow_mul]
      ring
    have h := integral_rpow_mul_hornerEval hr l p.2
    have h1 : IntegrableOn (fun x : ℝ ↦ p.1 * (x ^ r * (x ^ (2 * p.2) * hornerEval l (x ^ 2))))
        (Ioo 0 1) := h.1.const_mul _
    rw [e]
    refine ⟨h1.add ih.1, ?_⟩
    rw [integral_add h1 ih.1, integral_const_mul, h.2, ih.2, sparseInt]

/-! ### Blocks of a series -/

/-- A lower bound for a block of a power series with nonnegative coefficients, by one monomial
(convexity in the exponent). -/
private lemma mul_pow_le_sum {s : Finset ℕ} {c : ℕ → ℝ} {S u : ℝ} {m : ℕ} (hu0 : 0 < u)
    (hu1 : u ≤ 1) (hc : ∀ n ∈ s, 0 ≤ c n) (hS : S ≤ ∑ n ∈ s, c n)
    (hm : ∑ n ∈ s, c n * (n + 1) ≤ m * ∑ n ∈ s, c n) :
    S * u ^ m ≤ ∑ n ∈ s, c n * u ^ (n + 1) := by
  have hL : Real.log u ≤ 0 := Real.log_nonpos hu0.le hu1
  have h : ∀ n ∈ s, u ^ m * (c n + Real.log u * (c n * (n + 1) - m * c n)) ≤
      c n * u ^ (n + 1) := fun n hn ↦ by
    have e : u ^ (n + 1) = u ^ m * Real.exp ((n + 1 - m) * Real.log u) := by
      rw [← Real.exp_log (pow_pos hu0 (n + 1)), ← Real.exp_log (pow_pos hu0 m), ← Real.exp_add,
        Real.log_pow, Real.log_pow]
      push_cast
      ring_nf
    have h1 := Real.add_one_le_exp ((n + 1 - m) * Real.log u)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hc n hn) (pow_nonneg hu0.le m))
    rw [e]
    linear_combination h2
  refine le_trans ?_ (Finset.sum_le_sum h)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, mul_comm S]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hu0.le m)
  have := mul_nonneg_of_nonpos_of_nonpos hL (sub_nonpos.2 hm)
  linarith

/-- The chord bound: `u ^ k` is convex in `k`. -/
private lemma pow_le_chord {u : ℝ} (hu : 0 < u) {a b k : ℕ} (hab : a < b) (hak : a ≤ k)
    (hkb : k ≤ b) :
    u ^ k ≤ (b - k) / (b - a) * u ^ a + (k - a) / (b - a) * u ^ b := by
  have h : (0 : ℝ) < b - a := sub_pos.2 (Nat.cast_lt.2 hab)
  have e : ∀ n : ℕ, u ^ n = Real.exp (n * Real.log u) := fun n ↦ by
    rw [Real.exp_natCast_mul, Real.exp_log hu]
  have h1 : (0 : ℝ) ≤ (b - k) / (b - a) :=
    div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hkb)) h.le
  have h2 : (0 : ℝ) ≤ (k - a) / (b - a) :=
    div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hak)) h.le
  have h3 := convexOn_exp.2 (mem_univ (a * Real.log u)) (mem_univ (b * Real.log u)) h1 h2
    (by field_simp; ring)
  simp only [smul_eq_mul] at h3
  rw [e, e a, e b]
  refine le_of_eq_of_le (congrArg _ ?_) h3
  field_simp
  ring

/-- An upper bound for a block of a power series with nonnegative coefficients by the two
monomials at the ends. -/
private lemma sum_le_chord {s : Finset ℕ} {c : ℕ → ℝ} {A B u : ℝ} {a b : ℕ} (hu : 0 < u)
    (hab : a < b) (hs : ∀ n ∈ s, a ≤ n + 1 ∧ n + 1 ≤ b) (hc : ∀ n ∈ s, 0 ≤ c n)
    (hA : ∑ n ∈ s, c n * ((b - (n + 1 : ℕ)) / (b - a)) ≤ A)
    (hB : ∑ n ∈ s, c n * (((n + 1 : ℕ) - a) / (b - a)) ≤ B) :
    ∑ n ∈ s, c n * u ^ (n + 1) ≤ A * u ^ a + B * u ^ b := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hA (pow_nonneg hu.le a))
    (mul_le_mul_of_nonneg_right hB (pow_nonneg hu.le b)))
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_chord hu hab (hs n hn).1 (hs n hn).2)
    (hc n hn)).trans_eq ?_
  ring

/-! ### The first integral -/

/-- The coefficients of the first series. -/
private noncomputable def c₁ (n : ℕ) : ℝ := 1 / ((n + 1) * (2 * n + 1))

/-- The polynomial in `x²` that bounds the exponential of the first terms of the series. -/
private noncomputable def aPoly : List ℝ :=
  [1,
    -93 / 100,
    5549 / 20000,
    -103819 / 2000000,
    3344869 / 5600000000,
    48993224383 / 2800000000000,
    -12225908577119 / 1680000000000000,
    717184792827 / 560000000000000,
    -33948537204439 / 235200000000000000,
    -276188458379 / 23520000000000000,
    172481008677289 / 940800000000000000,
    36907797640051 / 940800000000000000,
    13096609689647851 / 395136000000000000000,
    994188958983503 / 65856000000000000000,
    1251964733750471 / 219520000000000000000,
    273184586894381 / 98784000000000000000,
    436966051743881641 / 460992000000000000000000,
    36222813115949659 / 115248000000000000000000,
    671169998245387861 / 6914880000000000000000000,
    3577238155056749 / 153664000000000000000000,
    921635669742861 / 172103680000000000000000,
    17953311962949 / 17210368000000000000000,
    1030391773641 / 6884147200000000000000,
    71887798161 / 3442073600000000000000,
    71887798161 / 38551224320000000000000]

/-- The expansion that gives the coefficients of `aPoly`. -/
private lemma expNegT_eq_aPoly (u : ℝ) :
    expNegT 7 (93 / 100 * (u + u ^ 2 / 6 + u ^ 3 / 15 + u ^ 4 / 28)) = hornerEval aPoly u := by
  simp only [expNegT, aPoly, hornerEval, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.factorial]
  push_cast
  ring

/-- The sparse polynomial that bounds the exponential of the other terms. -/
private noncomputable def aTerms : List (ℝ × ℕ) :=
  [(1, 0),
    (-2248833 / 50000000, 6),
    (-2897973 / 100000000, 10),
    (-985521 / 50000000, 20),
    (5057249861889 / 5000000000000000, 12),
    (6517057315509 / 5000000000000000, 16),
    (2216272146993 / 2500000000000000, 26),
    (8398247508729 / 20000000000000000, 20),
    (2856013248933 / 5000000000000000, 30),
    (971251641441 / 5000000000000000, 40)]

/-- The expansion that gives `aTerms`. -/
private lemma expNegT_eq_aTerms (u : ℝ) :
    expNegT 3 (93 / 100 * (24181 / 500000 * u ^ 6 + 31161 / 1000000 * u ^ 10 +
      10597 / 500000 * u ^ 20)) = sparseEval aTerms u := by
  simp only [expNegT, aTerms, sparseEval, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.factorial]
  push_cast
  ring

/-- The exponent of the first integrand is at least the sum of the monomials. -/
private lemma first_exponent_ge {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (x ^ 2 + (x ^ 2) ^ 2 / 6 + (x ^ 2) ^ 3 / 15 + (x ^ 2) ^ 4 / 28) +
      (24181 / 500000 * (x ^ 2) ^ 6 + 31161 / 1000000 * (x ^ 2) ^ 10 +
        10597 / 500000 * (x ^ 2) ^ 20) ≤
      (1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) := by
  have hu0 : 0 < x ^ 2 := pow_pos hx.1 2
  have hu1 : x ^ 2 ≤ 1 := pow_le_one₀ hx.1.le hx.2.le
  have hc : ∀ n : ℕ, 0 ≤ c₁ n := fun n ↦ by
    unfold c₁
    positivity
  have h : HasSum (fun n ↦ c₁ n * (x ^ 2) ^ (n + 1))
      ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x)) := by
    refine (hasSum_mul_log_add (x := x) (abs_lt.2 ⟨by linarith [hx.1], hx.2⟩)).congr_fun
      fun n ↦ ?_
    rw [c₁, ← pow_mul, one_div_mul_eq_div, Nat.mul_add, mul_one]
  have hs := sum_le_hasSum (Finset.range 30)
    (fun n _ ↦ mul_nonneg (hc n) (pow_nonneg hu0.le _)) h
  rw [← Finset.sum_range_add_sum_Ico _ (show 13 ≤ 30 by norm_num),
    ← Finset.sum_range_add_sum_Ico _ (show 7 ≤ 13 by norm_num),
    ← Finset.sum_range_add_sum_Ico _ (show 4 ≤ 7 by norm_num)] at hs
  have h0 : ∑ n ∈ Finset.range 4, c₁ n * (x ^ 2) ^ (n + 1) =
      x ^ 2 + (x ^ 2) ^ 2 / 6 + (x ^ 2) ^ 3 / 15 + (x ^ 2) ^ 4 / 28 := by
    simp only [c₁, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  have block : ∀ (a b m : ℕ) (S : ℝ), S ≤ ∑ n ∈ Finset.Ico a b, c₁ n →
      ∑ n ∈ Finset.Ico a b, c₁ n * (n + 1) ≤ m * ∑ n ∈ Finset.Ico a b, c₁ n →
      S * (x ^ 2) ^ m ≤ ∑ n ∈ Finset.Ico a b, c₁ n * (x ^ 2) ^ (n + 1) :=
    fun a b m S h1 h2 ↦ mul_pow_le_sum hu0 hu1 (fun n _ ↦ hc n) h1 h2
  have h1 := block 4 7 6 (24181 / 500000)
    (by norm_num [c₁, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ])
    (by norm_num [c₁, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ])
  have h2 := block 7 13 10 (31161 / 1000000)
    (by norm_num [c₁, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ])
    (by norm_num [c₁, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ])
  have h3 := block 13 30 20 (10597 / 500000)
    (by norm_num [c₁, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ])
    (by norm_num [c₁, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ])
  linarith

/-- The bound of the integral of Theorem 7.6 over `(0, 1)`. -/
private lemma integral_first_le :
    ∫ x in Ioo (0 : ℝ) 1,
        ((1 - x) ^ ((93 / 100 : ℝ) * (1 - x)) * (1 + x) ^ ((93 / 100 : ℝ) * (1 + x)))⁻¹ ≤
      sparseInt 0 aPoly aTerms := by
  have hI := integral_sparse (r := 0) (by norm_num) aPoly aTerms
  rw [← hI.2]
  refine integral_mono_of_nonneg ?_ hI.1 ?_
  all_goals refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
  all_goals
    have h1 : 0 < 1 - x := by linarith [hx.2]
    have h2 : 0 < 1 + x := by linarith [hx.1]
  · exact inv_nonneg.2 (mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _))
  have hy := first_exponent_ge hx
  set P := x ^ 2 + (x ^ 2) ^ 2 / 6 + (x ^ 2) ^ 3 / 15 + (x ^ 2) ^ 4 / 28 with hP
  set R := 24181 / 500000 * (x ^ 2) ^ 6 + 31161 / 1000000 * (x ^ 2) ^ 10 +
    10597 / 500000 * (x ^ 2) ^ 20 with hR
  have hP0 : 0 ≤ 93 / 100 * P := by positivity
  have hR0 : 0 ≤ 93 / 100 * R := by positivity
  have hTP : Real.exp (-(93 / 100 * P)) ≤ expNegT 7 (93 / 100 * P) := by
    have h := expNeg_taylor 7 hP0
    norm_num at h ⊢
    linarith
  have hTR : Real.exp (-(93 / 100 * R)) ≤ expNegT 3 (93 / 100 * R) := by
    have h := expNeg_taylor 3 hR0
    norm_num at h ⊢
    linarith
  dsimp only
  rw [Real.rpow_zero, one_mul, mul_comm (sparseEval _ _), ← expNegT_eq_aPoly,
    ← expNegT_eq_aTerms, ← hP, ← hR]
  refine le_trans ?_ (mul_le_mul hTP hTR (Real.exp_pos _).le ((Real.exp_pos _).le.trans hTP))
  rw [Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2, ← Real.exp_add, ← Real.exp_neg,
    ← Real.exp_add, Real.exp_le_exp]
  linarith

/-! ### The second integral -/

/-- The coefficients of the second series. -/
private noncomputable def c₂ (n : ℕ) : ℝ := 1 / ((n + 1) * (2 * n + 3))

/-- The partial sums of the second series are at most its value `2 - 2 log 2` at `1`. -/
private lemma sum_c₂_le (N : ℕ) : ∑ n ∈ Finset.range N, c₂ n ≤ 2 - 2 * Real.log 2 := by
  set F : ℝ → ℝ := fun s ↦
    ((1 - s) * Real.log (1 - s) - (1 + s) * Real.log (1 + s)) / s + 2 with hF
  have hFc : ContinuousAt F 1 := by
    have h := Real.continuous_mul_log
    exact ((((h.comp (continuous_const.sub continuous_id)).sub
      (h.comp (continuous_const.add continuous_id))).continuousAt).div continuousAt_id
        one_ne_zero).add continuousAt_const
  have hF1 : F 1 = 2 - 2 * Real.log 2 := by
    norm_num [hF]
    ring
  have hP : Continuous fun s : ℝ ↦ ∑ n ∈ Finset.range N, c₂ n * s ^ (2 * n + 2) := by fun_prop
  have h1 : Tendsto (fun s : ℝ ↦ ∑ n ∈ Finset.range N, c₂ n * s ^ (2 * n + 2)) (𝓝[<] 1)
      (𝓝 (∑ n ∈ Finset.range N, c₂ n)) := by
    have h := (hP.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    simpa using h
  rw [← hF1]
  refine le_of_tendsto_of_tendsto h1 (hFc.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
  have hS : HasSum (fun n ↦ c₂ n * s ^ (2 * n + 2)) (F s) := by
    refine (hasSum_mul_log_sub (x := s) (abs_lt.2 ⟨by linarith [hs.1], hs.2⟩) hs.1.ne').congr_fun
      fun n ↦ ?_
    rw [c₂, one_div_mul_eq_div]
  refine sum_le_hasSum (Finset.range N) (fun n _ ↦ ?_) hS
  have := hs.1
  unfold c₂
  positivity

/-- The polynomial in `s²` that bounds the exponential of the first terms of the series. -/
private noncomputable def bPoly : List ℝ :=
  [1,
    31 / 100,
    2821 / 20000,
    3279397 / 42000000,
    272943189 / 5600000000,
    48257453953 / 3000000000000,
    1912717682741 / 294000000000000,
    12340345225919 / 4410000000000000,
    14622187810777 / 12600000000000000,
    2349108309923497 / 6174000000000000000,
    42713859054656791 / 308700000000000000000,
    103997192975717 / 2058000000000000000,
    26852571291273877 / 1555848000000000000000,
    812623428218893 / 155584800000000000000,
    55785237058387 / 34574400000000000000,
    51024063330769 / 108909360000000000000,
    11415854567309 / 93350880000000000000,
    191328616133 / 7112448000000000000,
    1231053493 / 225792000000000000,
    28629151 / 29030400000000000,
    28629151 / 248832000000000000]

/-- The expansion that gives the coefficients of `bPoly`. -/
private lemma expT_eq_bPoly (u : ℝ) :
    (∑ m ∈ Finset.range 5,
          (93 / 100 * (u / 3 + u ^ 2 / 10 + u ^ 3 / 21 + u ^ 4 / 36)) ^ m / m !) +
        (93 / 100 * (u / 3 + u ^ 2 / 10 + u ^ 3 / 21 + u ^ 4 / 36)) ^ 5 * ((5 : ℕ) + 1) /
          ((5 : ℕ) ! * (5 : ℕ)) =
      hornerEval bPoly u := by
  simp only [bPoly, hornerEval, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

/-- The sparse polynomial that bounds the exponential of the other terms. -/
private noncomputable def bTerms : List (ℝ × ℕ) :=
  [(1, 0),
    (1599507 / 50000000, 5),
    (3056073 / 100000000, 9),
    (1735287 / 100000000, 18),
    (1772487 / 100000000, 36),
    (7675267929147 / 10000000000000000, 10),
    (14664630468033 / 10000000000000000, 14),
    (8326811110527 / 10000000000000000, 23),
    (8505316091727 / 10000000000000000, 41),
    (28018746543987 / 40000000000000000, 18),
    (15909491243853 / 20000000000000000, 27),
    (16250548990653 / 20000000000000000, 45),
    (9033662917107 / 40000000000000000, 36),
    (9227320946307 / 20000000000000000, 54),
    (9425130495507 / 40000000000000000, 72)]

/-- The expansion that gives `bTerms`. -/
private lemma expT_eq_bTerms (u : ℝ) :
    (∑ m ∈ Finset.range 2, (93 / 100 * (17199 / 500000 * u ^ 5 + 32861 / 1000000 * u ^ 9 +
          18659 / 1000000 * u ^ 18 + 19059 / 1000000 * u ^ 36)) ^ m / m !) +
        (93 / 100 * (17199 / 500000 * u ^ 5 + 32861 / 1000000 * u ^ 9 +
          18659 / 1000000 * u ^ 18 + 19059 / 1000000 * u ^ 36)) ^ 2 * ((2 : ℕ) + 1) /
          ((2 : ℕ) ! * (2 : ℕ)) =
      sparseEval bTerms u := by
  simp only [bTerms, sparseEval, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring

/-- The second series is at most the sum of the monomials. -/
private lemma second_series_le {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ((1 - s) * Real.log (1 - s) - (1 + s) * Real.log (1 + s)) / s + 2 ≤
      (s ^ 2 / 3 + (s ^ 2) ^ 2 / 10 + (s ^ 2) ^ 3 / 21 + (s ^ 2) ^ 4 / 36) +
        (17199 / 500000 * (s ^ 2) ^ 5 + 32861 / 1000000 * (s ^ 2) ^ 9 +
          18659 / 1000000 * (s ^ 2) ^ 18 + 19059 / 1000000 * (s ^ 2) ^ 36) := by
  have hu0 : 0 < s ^ 2 := pow_pos hs.1 2
  have hu1 : s ^ 2 ≤ 1 := pow_le_one₀ hs.1.le hs.2.le
  have hc : ∀ n : ℕ, 0 ≤ c₂ n := fun n ↦ by
    unfold c₂
    positivity
  have h : HasSum (fun n ↦ c₂ n * (s ^ 2) ^ (n + 1))
      (((1 - s) * Real.log (1 - s) - (1 + s) * Real.log (1 + s)) / s + 2) := by
    refine (hasSum_mul_log_sub (x := s) (abs_lt.2 ⟨by linarith [hs.1], hs.2⟩) hs.1.ne').congr_fun
      fun n ↦ ?_
    rw [c₂, ← pow_mul, one_div_mul_eq_div, Nat.mul_add, mul_one]
  set u := s ^ 2
  set P := u / 3 + u ^ 2 / 10 + u ^ 3 / 21 + u ^ 4 / 36 with hP
  have h0 : ∑ n ∈ Finset.range 4, c₂ n * u ^ (n + 1) = P := by
    simp only [hP, c₂, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring
  have block : ∀ (i j a b : ℕ) (A B : ℝ), a < b → a ≤ i + 1 → j ≤ b →
      ∑ n ∈ Finset.Ico i j, c₂ n * ((b - (n + 1 : ℕ)) / (b - a)) ≤ A →
      ∑ n ∈ Finset.Ico i j, c₂ n * (((n + 1 : ℕ) - a) / (b - a)) ≤ B →
      ∑ n ∈ Finset.Ico i j, c₂ n * u ^ (n + 1) ≤ A * u ^ a + B * u ^ b :=
    fun i j a b A B hab hai hjb hA hB ↦ by
      refine sum_le_chord hu0 hab (fun n hn ↦ ?_) (fun n _ ↦ hc n) hA hB
      rw [Finset.mem_Ico] at hn
      omega
  have h1 := block 4 9 5 9 (343974 / 10000000) (193297 / 10000000) (by norm_num) le_rfl le_rfl
    (by norm_num [c₂, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ])
    (by norm_num [c₂, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ])
  have h2 := block 9 18 9 18 (135312 / 10000000) (110554 / 10000000) (by norm_num) (by norm_num)
    le_rfl
    (by norm_num [c₂, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ])
    (by norm_num [c₂, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ])
  have h3 := block 18 36 18 36 (76033 / 10000000) (54539 / 10000000) (by norm_num) (by norm_num)
    le_rfl
    (by norm_num [c₂, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ])
    (by norm_num [c₂, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ])
  have hT : 2 - 2 * Real.log 2 - ∑ n ∈ Finset.range 36, c₂ n ≤ 136049 / 10000000 := by
    have h2 := Real.log_two_gt_d9
    have h3 : 2 - 2 * 0.6931471803 - 136049 / 10000000 ≤ ∑ n ∈ Finset.range 36, c₂ n := by
      norm_num [c₂, Finset.sum_range_succ]
    linarith
  refine le_of_tendsto' h.tendsto_sum_nat fun N ↦ ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_add_right le_rfl))
    fun n _ _ ↦ mul_nonneg (hc n) (pow_nonneg hu0.le _)).trans (?_ : ∑ n ∈ Finset.range (N + 36),
      c₂ n * u ^ (n + 1) ≤ _)
  have htail : ∑ n ∈ Finset.Ico 36 (N + 36), c₂ n * u ^ (n + 1) ≤ 136049 / 10000000 * u ^ 36 := by
    have hle : ∀ n ∈ Finset.Ico 36 (N + 36), c₂ n * u ^ (n + 1) ≤ c₂ n * u ^ 36 := fun n hn ↦ by
      rw [Finset.mem_Ico] at hn
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu0.le hu1 (by omega)) (hc n)
    refine (Finset.sum_le_sum hle).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hu0.le _)
    rw [Finset.sum_Ico_eq_sub _ (by omega)]
    linarith [sum_c₂_le (N + 36)]
  rw [← Finset.sum_range_add_sum_Ico _ (show 36 ≤ N + 36 by omega),
    ← Finset.sum_range_add_sum_Ico _ (show 18 ≤ 36 by norm_num),
    ← Finset.sum_range_add_sum_Ico _ (show 9 ≤ 18 by norm_num),
    ← Finset.sum_range_add_sum_Ico _ (show 4 ≤ 9 by norm_num), h0]
  have p5 := pow_nonneg hu0.le 5
  have p9 := pow_nonneg hu0.le 9
  have p18 := pow_nonneg hu0.le 18
  have p36 := pow_nonneg hu0.le 36
  linarith

/-- The constant `exp (-93 / 50)` of the second integral, rounded up. -/
private noncomputable def bConst : ℝ :=
  (∑ m ∈ Finset.range 6, (7 / 50 : ℝ) ^ m / m ! + (7 / 50 : ℝ) ^ 6 * 7 / (720 * 6)) /
    2.7182818283 ^ 2

/-- `exp (-93 / 50) ≤ bConst`. -/
private lemma exp_le_bConst : Real.exp (-(93 / 50)) ≤ bConst := by
  have h := Real.exp_bound' (x := 7 / 50) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  have e : Real.exp (-(93 / 50)) = Real.exp (7 / 50) / Real.exp 1 ^ 2 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_sub]
    norm_num
  rw [e, bConst]
  have he := Real.exp_one_gt_d9
  refine div_le_div₀ ?_ (h.trans_eq ?_) (by norm_num) ?_
  · exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
  · norm_num [Nat.factorial]
  · exact pow_le_pow_left₀ (by norm_num) (le_of_lt (lt_of_le_of_lt (by norm_num) he)) 2

/-- The bound of the integral of Theorem 7.6 over `(1, ∞)`, by `x = 1 / s`. -/
private lemma integral_second_le :
    ∫ x in Ioi (1 : ℝ),
        ((x - 1) ^ ((93 / 100 : ℝ) * (1 - x)) * (1 + x) ^ ((93 / 100 : ℝ) * (1 + x)))⁻¹ ≤
      bConst * sparseInt (-(7 / 50)) bPoly bTerms := by
  have himage : (fun s : ℝ ↦ s⁻¹) '' Ioo 0 1 = Ioi 1 := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (one_lt_inv₀ hs.1).2 hs.2
    · intro hx
      have hx0 : (0 : ℝ) < x := zero_lt_one.trans hx
      exact ⟨x⁻¹, ⟨inv_pos.2 hx0, inv_lt_one_of_one_lt₀ hx⟩, inv_inv x⟩
  have hI := integral_sparse (r := -(7 / 50)) (by norm_num) bPoly bTerms
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (f' := fun s ↦ -(s ^ 2)⁻¹) (fun s hs ↦ (hasDerivAt_inv hs.1.ne').hasDerivWithinAt)
    inv_injective.injOn, ← hI.2, ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hI.1.const_mul _) ?_
  all_goals refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
  all_goals
    have hs0 := hs.1
    have h1 : 0 < s⁻¹ - 1 := by linarith [(one_lt_inv₀ hs.1).2 hs.2]
    have h2 : 0 < 1 + s⁻¹ := by positivity
  · exact smul_nonneg (abs_nonneg _)
      (inv_nonneg.2 (mul_nonneg (Real.rpow_nonneg h1.le _) (Real.rpow_nonneg h2.le _)))
  dsimp only
  set F := ((1 - s) * Real.log (1 - s) - (1 + s) * Real.log (1 + s)) / s with hF
  have e : |(-(s ^ 2)⁻¹)| • ((s⁻¹ - 1) ^ ((93 / 100 : ℝ) * (1 - s⁻¹)) *
        (1 + s⁻¹) ^ ((93 / 100 : ℝ) * (1 + s⁻¹)))⁻¹ =
      Real.exp (-(93 / 50)) * (s ^ (-(7 / 50) : ℝ) * Real.exp (93 / 100 * (F + 2))) := by
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hs2 : 0 < 1 + s := by linarith
    have l1 : Real.log (s⁻¹ - 1) = Real.log (1 - s) - Real.log s := by
      rw [← Real.log_div hs1.ne' hs0.ne']
      congr 1
      field_simp
    have l2 : Real.log (1 + s⁻¹) = Real.log (1 + s) - Real.log s := by
      rw [← Real.log_div hs2.ne' hs0.ne']
      congr 1
      field_simp
      ring
    have l3 : (s ^ 2)⁻¹ = Real.exp (-(2 * Real.log s)) := by
      rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hs0, sq]
    rw [abs_neg, abs_of_nonneg (by positivity), smul_eq_mul, Real.rpow_def_of_pos h1,
      Real.rpow_def_of_pos h2, Real.rpow_def_of_pos hs0, ← Real.exp_add, ← Real.exp_neg, l1, l2,
      l3, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_eq_exp, hF]
    field_simp
    ring
  rw [e]
  have hG := second_series_le hs
  rw [← hF] at hG
  set P := s ^ 2 / 3 + (s ^ 2) ^ 2 / 10 + (s ^ 2) ^ 3 / 21 + (s ^ 2) ^ 4 / 36 with hP
  set R := 17199 / 500000 * (s ^ 2) ^ 5 + 32861 / 1000000 * (s ^ 2) ^ 9 +
    18659 / 1000000 * (s ^ 2) ^ 18 + 19059 / 1000000 * (s ^ 2) ^ 36 with hR
  have hu1 : ∀ n : ℕ, (s ^ 2) ^ n ≤ 1 := fun n ↦
    pow_le_one₀ (sq_nonneg s) (pow_le_one₀ hs0.le hs.2.le)
  have hP0 : 0 ≤ 93 / 100 * P := by positivity
  have hR0 : 0 ≤ 93 / 100 * R := by positivity
  have hP1 : 93 / 100 * P ≤ 1 := by
    have h := hu1 1
    rw [pow_one] at h
    rw [hP]
    linarith [hu1 2, hu1 3, hu1 4]
  have hR1 : 93 / 100 * R ≤ 1 := by
    rw [hR]
    linarith [hu1 5, hu1 9, hu1 18, hu1 36]
  have hTP : Real.exp (93 / 100 * P) ≤ hornerEval bPoly (s ^ 2) := by
    rw [← expT_eq_bPoly, ← hP]
    exact Real.exp_bound' hP0 hP1 (by norm_num)
  have hTR : Real.exp (93 / 100 * R) ≤ sparseEval bTerms (s ^ 2) := by
    rw [← expT_eq_bTerms, ← hR]
    exact Real.exp_bound' hR0 hR1 (by norm_num)
  have hexp : Real.exp (93 / 100 * (F + 2)) ≤
      sparseEval bTerms (s ^ 2) * hornerEval bPoly (s ^ 2) := by
    rw [mul_comm (sparseEval _ _)]
    refine le_trans ?_ (mul_le_mul hTP hTR (Real.exp_pos _).le ((Real.exp_pos _).le.trans hTP))
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have hr : 0 ≤ s ^ (-(7 / 50) : ℝ) := Real.rpow_nonneg hs0.le _
  exact mul_le_mul exp_le_bConst (mul_le_mul_of_nonneg_left hexp hr)
    (mul_nonneg hr (Real.exp_pos _).le) ((Real.exp_pos _).le.trans exp_le_bConst)

/-! ### The bound -/

/-- The value of the bound of Theorem 7.6 for `γ = 93/100`. -/
theorem smallP_lower_sharp :
    (93 / 100 : ℝ) * ((∫ x in Ioo (0 : ℝ) 1,
        ((1 - x) ^ ((93 / 100 : ℝ) * (1 - x)) * (1 + x) ^ ((93 / 100 : ℝ) * (1 + x)))⁻¹) +
      ∫ x in Ioi (1 : ℝ),
        ((x - 1) ^ ((93 / 100 : ℝ) * (1 - x)) * (1 + x) ^ ((93 / 100 : ℝ) * (1 + x)))⁻¹) ≤
      (1.139 : ℝ)⁻¹ := by
  refine (mul_le_mul_of_nonneg_left (add_le_add integral_first_le integral_second_le)
    (by norm_num)).trans ?_
  norm_num [sparseInt, rInt, aPoly, aTerms, bPoly, bTerms, bConst, Finset.sum_range_succ,
    Nat.factorial]

/-- The numerical bounds of Theorem 3.2. -/
theorem smallPConst_mem_Icc_sharp : smallPConst ∈ Icc (1.139 : ℝ) 1.149 := by
  refine ⟨?_, smallPConst_mem_Icc.2⟩
  have h := (inv_smallPConst_le (γ := 93 / 100) (by norm_num)).trans smallP_lower_sharp
  exact (inv_le_inv₀ smallPConst_pos (by norm_num)).1 h

end FourierExtremal
