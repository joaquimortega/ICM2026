/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HBFunction.DiffEq

/-!
# The functional equation of `Φ`

`Φ` satisfies the functional equation `SolvesFunctionalEq` and is its only entire solution up to a
factor. With the differential equation this is Theorem 5.1 of the survey (`mainTheorem`); see
Bondarenko, Ortega-Cerdà, Radchenko and Seip, *The Hörmander–Bernhardsson extremal function*,
arXiv 2504.05205.

Module document: `blueprint/M06_FunctionalEq.md`.

## Implementation notes

The constants `κ_±` come from `IsEigenfunction.functionalEq`. The zeros `τ_{2j}` of `Φ` give their
argument, the relation `κ₊² - κ₋² = i/(2π𝒞₁)` their modulus, and the sign of `Φ` at the points
`τ_{2j+1}` their sign.
-/

@[expose] public section

open Complex Filter MeasureTheory Set SummationFilter Topology
open PointEval HB

namespace HBFunction

variable {φ : ℂ → ℂ} {τ : ℕ → ℝ}

/-- `e^{iπ/4}`. -/
private noncomputable def omg : ℂ := exp (I * Real.pi / 4)

/-- `e^{-iπ/4}`. -/
private noncomputable def omg' : ℂ := exp (-(I * Real.pi / 4))

private theorem omg_mul : omg * omg' = 1 := by
  rw [omg, omg', ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private theorem omg_sq : omg ^ 2 = I := by
  rw [omg, ← Complex.exp_natCast_mul]
  have e : ((2 : ℕ) : ℂ) * (I * Real.pi / 4) = Real.pi / 2 * I := by
    push_cast
    ring
  rw [e, exp_pi_div_two_mul_I]

private theorem omg'_sq : omg' ^ 2 = -I := by
  have h : omg' ^ 2 * omg ^ 2 = 1 := by rw [← mul_pow, mul_comm omg', omg_mul, one_pow]
  rw [omg_sq] at h
  linear_combination (-I) * h + omg' ^ 2 * I_sq

private theorem conj_omg : starRingEnd ℂ omg = omg' := by
  rw [omg, omg', ← exp_conj]
  congr 1
  rw [map_div₀, map_mul, conj_I, conj_ofReal, map_ofNat]
  ring

/-- `κ = 1/(2 √(π 𝒞₁))`. -/
private noncomputable def kap : ℝ := 1 / (2 * √(Real.pi * C₁))

/-- `SolvesFunctionalEq` in the form of the functional equation of the eigenfunctions. -/
private theorem solves_iff (F : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    (F z * exp (1 / (4 * C₁ * z)) =
      (exp (-(I * Real.pi / 4) + I * Real.pi / 2 * z) * F (1 / (2 * Real.pi * I * C₁ * z)) +
        exp (I * Real.pi / 4 - I * Real.pi / 2 * z) * F (-(1 / (2 * Real.pi * I * C₁ * z)))) /
        (2 * √(Real.pi * C₁) * z)) ↔
    z * exp (1 / (2 * C₁) / (2 * z)) * F z =
      kap * omg * exp (-(I * (Real.pi / 2) * z)) *
          F (I * (1 / (2 * C₁)) / (2 * (Real.pi / 2) * z)) +
        kap * omg' * exp (I * (Real.pi / 2) * z) *
          F (-(I * (1 / (2 * C₁)) / (2 * (Real.pi / 2) * z))) := by
  have hC : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 C₁_pos.ne'
  have hs : (√(Real.pi * C₁) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos Real.pi_pos C₁_pos)).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e1 : 1 / (2 * C₁) / (2 * z) = 1 / (4 * C₁ * z) := by
    field_simp
    ring
  have e2 : I * (1 / (2 * C₁)) / (2 * (Real.pi / 2) * z) =
      -(1 / (2 * Real.pi * I * C₁ * z)) := by
    field_simp
    rw [I_sq]
  have e3 : exp (-(I * Real.pi / 4) + I * Real.pi / 2 * z) =
      omg' * exp (I * (Real.pi / 2) * z) := by
    rw [omg', ← Complex.exp_add]
    congr 1
    ring
  have e4 : exp (I * Real.pi / 4 - I * Real.pi / 2 * z) =
      omg * exp (-(I * (Real.pi / 2) * z)) := by
    rw [omg, ← Complex.exp_add]
    congr 1
    ring
  rw [e1, e2, e3, e4, neg_neg, eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hs) hz), kap]
  push_cast
  generalize exp (1 / (4 * C₁ * z)) = E
  generalize exp (I * (Real.pi / 2) * z) = P
  generalize exp (-(I * (Real.pi / 2) * z)) = Q
  generalize F (1 / (2 * Real.pi * I * C₁ * z)) = A
  generalize F (-(1 / (2 * Real.pi * I * C₁ * z))) = B
  constructor
  · intro h
    field_simp
    linear_combination h
  · intro h
    field_simp at h
    linear_combination h

/-- The sign of `Φ` at the zeros `-τ_{2j+1}` of `Φ(-z)`. -/
private theorem sign_twistedProd (ht : IsAdmissible τ) (j : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ twistedProd τ (τ (2 * j + 1)) = (-1) ^ (j + 1) * r := by
  set x := τ (2 * j + 1)
  set g : ℕ → ℝ := fun n ↦ 1 + (-1) ^ (n + 1) * x / τ n with hg
  set ε : ℕ → ℝ := fun n ↦ if Even n ∧ n < 2 * j + 1 then -1 else 1 with hε
  have hpos : ∀ n, 0 ≤ ε n * g n := by
    intro n
    have hn := ht.pos n
    have hx0 : 0 < x := ht.pos _
    rcases Nat.even_or_odd n with he | ho
    · have e : g n = 1 - x / τ n := by
        simp only [hg, he.add_one.neg_one_pow]
        ring
      rw [e]
      by_cases hlt : n < 2 * j + 1
      · simp only [hε, ite_eq_left (And.intro he hlt)]
        have : 1 ≤ x / τ n := (one_le_div hn).2 (ht.1.monotone hlt.le)
        linarith
      · simp only [hε, ite_eq_right (fun h : Even n ∧ n < 2 * j + 1 ↦ hlt h.2), one_mul]
        have : x / τ n ≤ 1 := (div_le_one hn).2 (ht.1.monotone (not_lt.1 hlt))
        linarith
    · have e : g n = 1 + x / τ n := by
        simp only [hg, ho.add_one.neg_one_pow, one_mul]
      have h : ¬(Even n ∧ n < 2 * j + 1) := fun h ↦ Nat.not_even_iff_odd.2 ho h.1
      simp only [hε, ite_eq_right h, one_mul, e]
      positivity
  have hsign : ∀ i : ℕ, ∏ n ∈ Finset.range (2 * i + 1),
      (if Even n then (-1 : ℝ) else 1) = (-1) ^ (i + 1) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 : ¬Even (2 * i + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one i)
      have h2 : Even (2 * i + 1 + 1) := (odd_two_mul_add_one i).add_one
      rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by ring, Finset.prod_range_succ,
        Finset.prod_range_succ, ih, ite_eq_right h1, ite_eq_left h2, pow_succ _ (i + 1), mul_one]
  have hprod : ∀ N, 2 * j + 1 ≤ N → ∏ n ∈ Finset.range N, ε n = (-1) ^ (j + 1) := by
    intro N hN
    rw [← Finset.prod_subset (Finset.range_mono hN), ← hsign j]
    · refine Finset.prod_congr rfl fun n hn ↦ ?_
      simp only [hε, Finset.mem_range.1 hn, and_true]
    · intro n _ hn
      rw [Finset.mem_range] at hn
      simp only [hε, hn, and_false, ite_false]
  have hlim : Tendsto (fun N ↦ ∏ n ∈ Finset.range N, (g n : ℂ)) atTop
      (𝓝 (twistedProd τ x)) := by
    have h := TauCeti.hasProd_conditional_nat_iff.1 (ht.hasProd_twistedProd x)
    refine h.congr fun N ↦ Finset.prod_congr rfl fun n _ ↦ ?_
    simp only [hg]
    push_cast
    ring
  have hlim' : Tendsto (fun N ↦ (-1) ^ (j + 1) * ∏ n ∈ Finset.range N, g n) atTop
      (𝓝 ((-1) ^ (j + 1) * (twistedProd τ x).re)) := by
    refine Tendsto.const_mul _ ?_
    refine ((continuous_re.tendsto _).comp hlim).congr fun N ↦ ?_
    simp only [Function.comp_apply, ← ofReal_prod, ofReal_re]
  have hr : 0 ≤ (-1) ^ (j + 1) * (twistedProd τ x).re := by
    refine ge_of_tendsto hlim' (eventually_atTop.2 ⟨2 * j + 1, fun N hN ↦ ?_⟩)
    rw [← hprod N hN, ← Finset.prod_mul_distrib]
    exact Finset.prod_nonneg fun n _ ↦ hpos n
  have hreal : ((twistedProd τ x).re : ℂ) = twistedProd τ x := by
    have h := ht.conj_twistedProd x
    rw [conj_ofReal] at h
    exact conj_eq_iff_re.1 h.symm
  refine ⟨_, hr, ?_⟩
  have h1 : ((-1 : ℂ)) ^ (j + 1) * (-1) ^ (j + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  push_cast
  rw [hreal, ← mul_assoc, h1, one_mul]

/-- The functional equation at the points `τ_{2j+k}`, multiplied by `(-1)^j`, has a limit. -/
private theorem tendsto_functionalEq_at_zeros (ht : IsAdmissible τ) {κp κm c : ℂ}
    (heq : ∀ z : ℂ, z ≠ 0 → z * exp (1 / (2 * C₁) / (2 * z)) * twistedProd τ z =
      κp * exp (-(I * (Real.pi / 2) * z)) * twistedProd τ (c / z) +
        κm * exp (I * (Real.pi / 2) * z) * twistedProd τ (-(c / z))) (k : ℕ) :
    Tendsto (fun j : ℕ ↦ (-1) ^ j * ((τ (2 * j + k) : ℂ) *
        exp (1 / (2 * C₁) / (2 * τ (2 * j + k))) * twistedProd τ (τ (2 * j + k)))) atTop
      (𝓝 (κp * exp (-(I * (Real.pi / 2) * (k + 3 / 2))) +
        κm * exp (I * (Real.pi / 2) * (k + 3 / 2)))) := by
  have hsub : Tendsto (fun j : ℕ ↦ 2 * j + k) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ show j ≤ 2 * j + k by lia) tendsto_id
  -- `Φ(d/τ_{2j+k}) → 1`
  have hlimΦ : ∀ d : ℂ, Tendsto (fun j ↦ twistedProd τ (d / τ (2 * j + k))) atTop (𝓝 1) := by
    intro d
    have h1 : Tendsto (fun j ↦ d / (τ (2 * j + k) : ℂ)) atTop (𝓝 0) := by
      have h2 := (tendsto_inv_atTop_zero.comp (ht.tendsto_atTop.comp hsub)).ofReal.const_mul d
      rw [ofReal_zero, mul_zero] at h2
      refine h2.congr fun j ↦ ?_
      simp [div_eq_mul_inv]
    have h3 := (ht.differentiable_twistedProd.continuous.tendsto 0).comp h1
    rwa [twistedProd_zero] at h3
  -- the exponentials, up to the sign `(-1)^j`
  set δ : ℕ → ℝ := fun j ↦ node (2 * j + k) - τ (2 * j + k)
  have hlimE : ∀ s : ℂ, Tendsto (fun j ↦ exp (s * (I * (Real.pi / 2) * (k + 3 / 2 - δ j)))) atTop
      (𝓝 (exp (s * (I * (Real.pi / 2) * (k + 3 / 2))))) := by
    intro s
    have h := (ht.tendsto_node_sub.comp hsub).ofReal
    have h2 := (((h.const_sub ((k : ℂ) + 3 / 2)).const_mul (I * (Real.pi / 2))).const_mul s).cexp
    rw [ofReal_zero, sub_zero] at h2
    exact h2
  have hexp : ∀ (j : ℕ) (s : ℂ), s ^ 2 = 1 → exp (s * (I * (Real.pi / 2) * τ (2 * j + k))) =
      (-1) ^ j * exp (s * (I * (Real.pi / 2) * (k + 3 / 2 - δ j))) := by
    intro j s hs
    have e : s * (I * (Real.pi / 2) * τ (2 * j + k)) = (j : ℂ) * (s * (Real.pi * I)) +
        s * (I * (Real.pi / 2) * (k + 3 / 2 - δ j)) := by
      simp only [δ, node]
      push_cast
      ring
    have e1 : exp (s * (Real.pi * I)) = -1 := by
      rcases sq_eq_one_iff.1 hs with rfl | rfl
      · rw [one_mul, exp_pi_mul_I]
      · rw [neg_one_mul, Complex.exp_neg, exp_pi_mul_I, inv_neg, inv_one]
    rw [e, Complex.exp_add, Complex.exp_natCast_mul, e1]
  have hlim := (((hlimE (-1)).const_mul κp).mul (hlimΦ c)).add
    (((hlimE 1).const_mul κm).mul (hlimΦ (-c)))
  simp only [neg_one_mul, one_mul, mul_one, neg_div] at hlim
  refine hlim.congr fun j ↦ ?_
  have hsq : ((-1 : ℂ)) ^ j * (-1) ^ j = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have E := heq (τ (2 * j + k)) (ofReal_ne_zero.2 (ht.pos _).ne')
  have e1 := hexp j (-1) (by ring)
  have e2 := hexp j 1 (by ring)
  simp only [neg_one_mul, one_mul] at e1 e2
  rw [e1, e2] at E
  linear_combination (-(-1 : ℂ) ^ j) * E -
    (κp * exp (-(I * (Real.pi / 2) * (k + 3 / 2 - δ j))) *
        twistedProd τ (c / τ (2 * j + k)) +
      κm * exp (I * (Real.pi / 2) * (k + 3 / 2 - δ j)) *
        twistedProd τ (-(c / τ (2 * j + k)))) * hsq

/-- The exponentials in the limit of the functional equation at the zeros. -/
private theorem exp_three_fourths :
    exp (-(I * (Real.pi / 2) * ((0 : ℕ) + 3 / 2))) = -omg ∧
      exp (I * (Real.pi / 2) * ((0 : ℕ) + 3 / 2)) = -omg' ∧
      exp (-(I * (Real.pi / 2) * ((1 : ℕ) + 3 / 2))) = -omg' ∧
      exp (I * (Real.pi / 2) * ((1 : ℕ) + 3 / 2)) = -omg := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : -(I * (Real.pi / 2) * ((0 : ℕ) + 3 / 2)) = I * Real.pi / 4 + -(Real.pi * I) := by
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_neg (Real.pi * I), exp_pi_mul_I, omg]
    ring
  · have e : I * (Real.pi / 2) * ((0 : ℕ) + 3 / 2) = -(I * Real.pi / 4) + Real.pi * I := by
      push_cast
      ring
    rw [e, Complex.exp_add, exp_pi_mul_I, omg']
    ring
  · have e : -(I * (Real.pi / 2) * ((1 : ℕ) + 3 / 2)) =
        -(I * Real.pi / 4) + -(Real.pi * I) := by
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_neg (Real.pi * I), exp_pi_mul_I, omg']
    ring
  · have e : I * (Real.pi / 2) * ((1 : ℕ) + 3 / 2) = I * Real.pi / 4 + Real.pi * I := by
      push_cast
      ring
    rw [e, Complex.exp_add, exp_pi_mul_I, omg]
    ring

/-- The modulus of the constants: `2iκ² = i a / (2b)` gives `κ² = 1 / (4π𝒞₁)`. -/
private theorem sq_eq_kap_sq {κ : ℂ}
    (h : κ ^ 2 * (2 * I) = I * (1 / (2 * C₁)) / (2 * (Real.pi / 2))) : κ ^ 2 = (kap : ℂ) ^ 2 := by
  have hC : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 C₁_pos.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h2 : (kap : ℂ) ^ 2 = 1 / (4 * (Real.pi * C₁)) := by
    have : kap ^ 2 = 1 / (4 * (Real.pi * C₁)) := by
      rw [kap, div_pow, mul_pow, Real.sq_sqrt (mul_pos Real.pi_pos C₁_pos).le]
      ring
    exact_mod_cast this
  have h3 : I * (1 / (2 * C₁)) / (2 * (Real.pi / 2)) = 1 / (4 * (Real.pi * C₁)) * (2 * I) := by
    field_simp
    ring
  rw [h2]
  exact mul_right_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero) (h.trans h3)

/-- The values of the two constants of the functional equation, from the zeros of `Φ`. -/
private theorem constants_eq (ht : IsAdmissible τ) {κp κm c : ℂ}
    (heq : ∀ z : ℂ, z ≠ 0 → z * exp (1 / (2 * C₁) / (2 * z)) * twistedProd τ z =
      κp * exp (-(I * (Real.pi / 2) * z)) * twistedProd τ (c / z) +
        κm * exp (I * (Real.pi / 2) * z) * twistedProd τ (-(c / z)))
    (hrel : κp ^ 2 - κm ^ 2 = I * (1 / (2 * C₁)) / (2 * (Real.pi / 2)))
    (hconj : κp = starRingEnd ℂ κm) : κp = kap * omg ∧ κm = kap * omg' := by
  obtain ⟨h34, h34', h54, h54'⟩ := exp_three_fourths
  -- at the zeros `τ_{2j}` the equation gives the argument of `κ₊`
  have h0 : κp * omg + κm * omg' = 0 := by
    have hlim := tendsto_functionalEq_at_zeros ht heq 0
    rw [h34, h34'] at hlim
    have hz : ∀ j : ℕ, twistedProd τ (τ (2 * j + 0)) = 0 := fun j ↦
      (ht.twistedProd_eq_zero_iff _).2 ⟨2 * j + 0, by simp [pow_mul]⟩
    simp only [hz, mul_zero] at hlim
    linear_combination -(tendsto_nhds_unique hlim tendsto_const_nhds)
  set κ : ℂ := κp * omg'
  have hp : κp = κ * omg := by linear_combination (-κp) * omg_mul
  have hm : κm = κ * omg' := by
    have h1 : κm = -I * κp := by
      linear_combination omg * h0 - κm * omg_mul - κp * omg_sq
    have h2 : omg = I * omg' := by
      linear_combination (-omg) * omg_mul + omg' * omg_sq
    rw [h1, hp]
    linear_combination (-I * κ) * h2 - κ * omg' * I_sq
  have hκreal : starRingEnd ℂ κ = κ := by
    have h1 : starRingEnd ℂ κm = κ * omg := hconj.symm.trans hp
    rw [hm, map_mul, ← conj_omg, Complex.conj_conj] at h1
    have h2 : omg ≠ 0 := exp_ne_zero _
    exact mul_right_cancel₀ h2 h1
  -- the relation gives the modulus
  have hκ2 : κ ^ 2 = (kap : ℂ) ^ 2 := by
    refine sq_eq_kap_sq ?_
    rw [← hrel, hp, hm]
    linear_combination (-κ ^ 2) * omg_sq + κ ^ 2 * omg'_sq
  -- the sign of `Φ` at the points `τ_{2j+1}` gives the sign
  have hκpos : 0 ≤ κ.re := by
    have hlim := (tendsto_functionalEq_at_zeros ht heq 1).neg
    have hv : -(κp * exp (-(I * (Real.pi / 2) * ((1 : ℕ) + 3 / 2))) +
        κm * exp (I * (Real.pi / 2) * ((1 : ℕ) + 3 / 2))) = 2 * κ := by
      rw [h54, h54', hp, hm]
      linear_combination (2 * κ) * omg_mul
    rw [hv] at hlim
    have hre := (continuous_re.tendsto _).comp hlim
    have h2 : 0 ≤ (2 * κ).re := by
      refine ge_of_tendsto' hre fun j ↦ ?_
      obtain ⟨r, hr0, hr⟩ := sign_twistedProd ht j
      have hsq : ((-1 : ℂ)) ^ j * (-1) ^ j = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      set t := τ (2 * j + 1) with htj
      obtain ⟨X, hX, ex⟩ : ∃ X : ℝ, 0 < X ∧ exp (1 / (2 * C₁) / (2 * (t : ℂ))) = X :=
        ⟨Real.exp (1 / (2 * C₁) / (2 * t)), Real.exp_pos _, by push_cast; rfl⟩
      have key : -((-1) ^ j * ((t : ℂ) * exp (1 / (2 * C₁) / (2 * t)) * twistedProd τ t)) =
          ((t * X * r : ℝ) : ℂ) := by
        rw [hr, ex]
        push_cast
        linear_combination (t : ℂ) * X * r * hsq
      simp only [Function.comp_apply, ← htj, key, ofReal_re]
      exact mul_nonneg (mul_nonneg (ht.pos _).le hX.le) hr0
    simpa using h2
  have hκk : κ = kap := by
    have h1 : (κ.re : ℂ) = κ := conj_eq_iff_re.1 hκreal
    have h2 : κ.re ^ 2 = kap ^ 2 := by
      rw [← h1] at hκ2
      exact_mod_cast hκ2
    have h3 : 0 ≤ kap := by
      unfold kap
      positivity
    rw [← h1, (sq_eq_sq₀ hκpos h3).1 h2]
  rw [← hκk]
  exact ⟨hp, hm⟩

/-- The two constants of the functional equation of `Φ` are conjugate of each other, because `Φ` is
real on the real line. -/
private theorem kappa_eq_conj (ht : IsAdmissible τ) {ev κp κm : ℂ}
    (hf : IsEigenfunction (1 / (2 * C₁)) (Real.pi / 2) ev (twistedProd τ))
    (heq : ∀ z : ℂ, z ≠ 0 → z * exp (1 / (2 * C₁) / (2 * z)) * twistedProd τ z =
      κp * exp (-(I * (Real.pi / 2) * z)) * twistedProd τ (I / (2 * Real.pi * C₁) / z) +
        κm * exp (I * (Real.pi / 2) * z) * twistedProd τ (-(I / (2 * Real.pi * C₁) / z))) :
    κp = starRingEnd ℂ κm := by
  have hC : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 C₁_pos.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have ha : (1 / (2 * C₁) : ℂ) ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero hC)
  have hb : (Real.pi / 2 : ℂ) ≠ 0 := div_ne_zero hpi two_ne_zero
  set Φ := twistedProd τ
  set c : ℂ := I / (2 * Real.pi * C₁) with hc
  have earg : ∀ z : ℂ, I * (1 / (2 * C₁)) / (2 * (Real.pi / 2) * z) = c / z := by
    intro z
    rw [hc]
    field_simp
  have hΦd : Differentiable ℂ Φ := hf.1
  have hΦc : ∀ z, Φ (starRingEnd ℂ z) = starRingEnd ℂ (Φ z) := ht.conj_twistedProd
  set G : ℂ → ℂ := fun z ↦ z * exp (1 / (2 * C₁) / (2 * z)) * Φ z with hG
  set H : ℂ → ℂ := fun z ↦
    starRingEnd ℂ κm * exp (-(I * (Real.pi / 2) * z)) * Φ (c / z) +
      starRingEnd ℂ κp * exp (I * (Real.pi / 2) * z) * Φ (-(c / z)) with hH
  have hreal : ∀ x : ℝ, x ≠ 0 → G x = H x := by
    intro x hx
    have h := congrArg (starRingEnd ℂ) (heq x (ofReal_ne_zero.2 hx))
    have cc : starRingEnd ℂ c = -c := by
      rw [hc, map_div₀, map_mul, map_mul, conj_I, conj_ofReal, conj_ofReal, map_ofNat,
        neg_div]
    have c1 : starRingEnd ℂ (c / x) = -(c / x) := by rw [map_div₀, cc, conj_ofReal, neg_div]
    have c2 : starRingEnd ℂ (1 / (2 * C₁) / (2 * x)) = 1 / (2 * C₁) / (2 * x) := by
      simp only [map_div₀, map_mul, map_one, map_ofNat, conj_ofReal]
    have c3 : starRingEnd ℂ (I * (Real.pi / 2) * x) = -(I * (Real.pi / 2) * x) := by
      rw [map_mul, map_mul, map_div₀, conj_I, conj_ofReal, conj_ofReal, map_ofNat, neg_mul,
        neg_mul]
    simp only [map_add, map_mul, ← exp_conj, map_neg, ← hΦc, c1, c2, c3, conj_ofReal,
      neg_neg] at h
    simp only [hG, hH]
    rw [h]
    ring
  have hdiff : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ G z ∧ DifferentiableAt ℂ H z := by
    intro z hz
    have h2 : (2 : ℂ) * z ≠ 0 := mul_ne_zero two_ne_zero hz
    constructor
    · simp only [hG]
      fun_prop (disch := assumption)
    · simp only [hH]
      fun_prop (disch := assumption)
  have hGH : ∀ z : ℂ, z ≠ 0 → G z = H z := by
    have hGa : AnalyticOnNhd ℂ G {0}ᶜ := DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (hdiff z hz).1.differentiableWithinAt) isOpen_compl_singleton
    have hHa : AnalyticOnNhd ℂ H {0}ᶜ := DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (hdiff z hz).2.differentiableWithinAt) isOpen_compl_singleton
    have h1 : (1 : ℂ) ∈ ({0}ᶜ : Set ℂ) := one_ne_zero
    refine hGa.eqOn_of_preconnected_of_frequently_eq hHa
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected h1 ?_
    have hm : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] 1) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (continuous_ofReal.tendsto' 1 1 ofReal_one).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using hx
    refine hm.frequently (Eventually.frequently ?_)
    filter_upwards [(eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)).filter_mono
      nhdsWithin_le_nhds] with x hx
    exact hreal x hx
  refine (hf.kappa_unique ha hb (κp := κp) (κm := κm) (κp' := starRingEnd ℂ κm)
    (κm' := starRingEnd ℂ κp) fun z hz ↦ ?_).1
  rw [earg, ← heq z hz]
  exact hGH z hz

/-- `Φ` is a solution of the functional equation `SolvesFunctionalEq`. -/
theorem solvesFunctionalEq_twistedProd (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    SolvesFunctionalEq (twistedProd τ) := by
  intro z hz
  rw [solves_iff _ hz]
  revert z
  have ht := isAdmissible_of_isExtremal hφ hτ
  have hf := isEigenfunction_twistedProd hφ hτ
  have hC : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 C₁_pos.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have ha : (1 / (2 * C₁) : ℂ) ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero hC)
  have hb : (Real.pi / 2 : ℂ) ≠ 0 := div_ne_zero hpi two_ne_zero
  obtain ⟨κp, κm, -, -, hrel, heq⟩ := hf.functionalEq ha hb
  set Φ := twistedProd τ
  set c : ℂ := I / (2 * Real.pi * C₁) with hc
  have earg : ∀ z : ℂ, I * (1 / (2 * C₁)) / (2 * (Real.pi / 2) * z) = c / z := by
    intro z
    rw [hc]
    field_simp
  have hconj : κp = starRingEnd ℂ κm := kappa_eq_conj ht hf fun z hz ↦ by
    rw [← hc, ← earg]
    exact heq z hz
  obtain ⟨e1, e2⟩ := constants_eq ht (κp := κp) (κm := κm) (c := c)
    (fun z hz ↦ by rw [← earg]; exact heq z hz) hrel hconj
  intro z hz
  rw [← e1, ← e2]
  exact heq z hz

/-- An entire solution of `SolvesFunctionalEq` is a multiple of `Φ`. -/
theorem SolvesFunctionalEq.eq_mul (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (h : SolvesFunctionalEq F) :
    ∃ k : ℂ, ∀ z, F z = k * twistedProd τ z := by
  have hf := isEigenfunction_twistedProd hφ hτ
  have hC : (C₁ : ℂ) ≠ 0 := ofReal_ne_zero.2 C₁_pos.ne'
  have ha : (1 / (2 * C₁) : ℂ) ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero hC)
  have hb : (Real.pi / 2 : ℂ) ≠ 0 :=
    div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) two_ne_zero
  refine (hf.eq_mul_of_functionalEq ha hb (κp := kap * omg) (κm := kap * omg') (σ := 1)
    (fun z hz ↦ ?_) hF fun z hz ↦ ?_).1
  · exact (solves_iff _ hz).1 (solvesFunctionalEq_twistedProd hφ hτ z hz)
  · rw [one_mul]
    exact (solves_iff _ hz).1 (h z hz)

/-- Let `τ` be the positive zeros of `φ₁` and `Φ(z) = ∏ (1 + (-1)^n z/τ_n)`. Then `Φ` satisfies the
differential equation `SolvesDiffEq` and the functional equation `SolvesFunctionalEq`, and each
entire solution of one of the two equations is a multiple of `Φ`. -/
theorem mainTheorem (hφ : IsExtremal 1 φ) (hτ : IsZeroSeq φ τ) :
    Differentiable ℂ (twistedProd τ) ∧ SolvesDiffEq τ (twistedProd τ) ∧
      SolvesFunctionalEq (twistedProd τ) ∧
      ∀ f : ℂ → ℂ, Differentiable ℂ f → SolvesDiffEq τ f ∨ SolvesFunctionalEq f →
        ∃ k : ℂ, ∀ z, f z = k * twistedProd τ z := by
  refine ⟨(isEigenfunction_twistedProd hφ hτ).1, solvesDiffEq_twistedProd hφ hτ,
    solvesFunctionalEq_twistedProd hφ hτ, fun f hf h ↦ ?_⟩
  rcases h with h | h
  · exact h.eq_mul hφ hτ hf
  · exact h.eq_mul hφ hτ hf

end HBFunction
