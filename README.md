# Formalization of Ortega-Cerdà, *Some Fourier extremal problems* (ICM 2026)

A Lean 4 / Mathlib formalization of

> J. Ortega-Cerdà, *Some Fourier extremal problems*, Proc. Int. Cong. Math. 2026, vol. 4, 719–729. DOI 10.1137/25M1804261.

It is a survey. Sections 2–4 are deduced from two earlier formalizations, which are copied here. The main results of Sections 5 and 6 come from A. Bondarenko, J. Ortega-Cerdà, D. Radchenko, K. Seip, *The Hörmander–Bernhardsson extremal function*
(arXiv 2504.05205, "the source" below), and are formalized here for the first time. The formalization was directed by the author of the survey.

## What is proved

`PW^p` is the space of the entire functions of exponential type at most `π` that are in `L^p(ℝ)`; `𝒞_p` is the smallest constant with `|f(0)|^p ≤ 𝒞_p ‖f‖_p^p` on it; `φ_p` is the extremal function, with `φ_p(0) = 1`. For `p = 1` the zeros of `φ₁` are `±τ_n`, `n ≥ 1`, and
`Φ(z) = ∏ (1 + (-1)^n z/τ_n)`, so that `φ₁(z) = Φ(z)Φ(-z)`. The main result is that `Φ` is the only entire solution, up to a factor, of a differential equation and also of a functional equation.

| Survey | Lean (namespace `FourierExtremal`, unless another one is given) |
|---|---|
| (1.1), (1.2); translations; `𝒞₂ = 1` | `isLeast_pointConst`, `isLeast_one_div_pointConst`, `comp_sub_mem_PW`, `case_two` |
| p. 720: existence, uniqueness, symmetry for `p ≥ 1` | `extremal_basic` |
| **Theorem 2.1**, and the formula for `p = 1` | `theorem2_1`, `apply_zero_div_pointConst` |
| **Proposition 2.2** | `proposition2_2` |
| **Theorem 3.1** (`p → ∞`), **Theorem 3.2** (`p → 0`, `1.139 ≤ c₀ ≤ 1.149`) | `theorem3_1`, `theorem3_2` |
| The power trick, **Lemma 3.3** | `power_trick`, `lemma3_3` |
| (4.1), **Theorem 4.1** (the zeros are uniformly discrete for `p ≥ 1/2`, a finite union of such sets for `p > 0`, uniformly dense for `p ≥ 1`) | `orthogonality`, `theorem4_1` |
| **Theorem 4.2** (`‖(τ_n - n - 1/2)‖₂ ≤ 0.13`) | `theorem4_2` |
| **Lemma 4.3**, its analogue for `p > 1`, (4.2), the system of p. 724 | `lemma4_3`, `lemma4_3_of_one_lt`, `isExtremal_iff_conv_eq`, `isExtremal_iff_system`, `existsUnique_system` |
| p. 724: `1/𝒞₁ = 2 + 4 ∑ (-1)^n (n + 1/2 - τ_n)` | `HBFunction.one_div_C₁_eq` |
| **Theorem 5.1**: the differential and the functional equation of `Φ`, and the converse | `theorem5_1` |
| **Lemma 5.2**, the characterization by `ψ_t Θ_t`, **Corollary 5.3** | `lemma5_2`, `HBFunction.eq_iff_zeroProd_mul_theta`, `corollary5_3` |
| p. 726: `U_±` commute with `𝓛_{a,b}`; the functional equation of all the eigenfunctions | `HBFunction.diffOp_opUPlus`, `HBFunction.diffOp_opUMinus`, `HBFunction.IsEigenfunction.functionalEq` |
| not in the survey: for all `κ_±` with `κ₊² - κ₋² = ia/(2b)` the entire solutions of the functional equation have dimension at most one and are eigenfunctions (question at the end of Section 5 of the source) | `HBFunction.isEigenfunction_of_functionalEq` |
| **Theorem 5.4**: `n + 1/2 - τ_n = ρ(1/(n + 1/2))`, `ρ` an odd power series with coefficients `≥ 0` that converges exactly for `abs z ≤ 2` | `theorem5_4` |
| p. 726: the coefficients of `ρ` are rational functions of `π²`, `𝒞₁`, `L_τ(1)` | `HBFunction.zeroExpansion_coeff_mem` |
| **Corollary 5.5** (third order equation of `φ₁`), Taylor coefficients | `corollary5_5`, `HBFunction.taylor_twistedProd`, `HBFunction.taylor_extremal`, `HBFunction.exists_polynomial_taylor` |
| **Section 5.2**: the tridiagonal matrix; the set of the eigenvalues is infinite, closed and finite in each disc; `λ_n = n(n+1) + O(1/n)` | `HBFunction.mem_spectrumOp_iff`, `HBFunction.spectrumOp_infinite_discrete`, `HBFunction.spectrumOp_asymptotic` |
| **Section 5.3**: the condition that determines `𝒞₁`; the Legendre series of the Fourier transform; (5.3) | `HBFunction.kappa_condition`, `HBFunction.IsEigenfunction.exists_legendre`, `HBFunction.kappa_condition_iff_density`, `HBFunction.kappa_condition_iff_series` |
| **Section 6.1**: `φ̂₁(πξ) = h(ξ)` on `[-1, 1]`, `h` entire of order `1/2` with the printed power series | `section6` |

Definitions: [`PointEvaluation/Defs.lean`](PointEvaluation/Defs.lean), [`HormanderBernhardsson/Defs.lean`](HormanderBernhardsson/Defs.lean), [`HBFunction/Defs.lean`](HBFunction/Defs.lean). The index `n : ℕ` stands for the index `n + 1` of the survey.
The complete table, with the smaller claims of the text, is in [`blueprint/README.md`](blueprint/README.md).

**Hypotheses from the literature: none.** Hypotheses that the survey does not write: in Lemma 5.2, Corollary 5.3, Lemma 4.3, (4.2) and the system of p. 724 the sequence `t` is positive and strictly increasing; in Lemma 3.3 the zeros are simple; an eigenfunction is not `0`. Details in
[`blueprint/README.md`](blueprint/README.md).

**Not open any more.** Conjecture 3.4 (`p ↦ 𝒞_p/p` is strictly decreasing) is a definition here, `StrictAntiConjecture`, but it is a theorem: J. Ortega-Cerdà, D. Radchenko, K. Seip, *Paley–Wiener extremals via conformal maps* (2026), formalized in
[PaleyWienerExtremals](https://github.com/joaquimortega/PaleyWienerExtremals) (`theorem12`). The uniqueness of the extremal function for `0 < p < 1` and `t_{n+1}(p) - t_n(p) → 1` for all `p > 0`, which the survey lists as open questions, are proved there too (`theorem11`, `theorem14`). That project
(about 50 000 lines, another version of Lean) is not copied.

**Not formalized**
- The numerical values of `𝒞₁` and `L_τ(1)` (10 digits on p. 720, 100 digits on p. 727) and the exponential convergence of the truncated matrices. For `c₀`, `1.139` and `1.149` are proved, not the digits `1.1393830` and `1.1481785`.
- P. 727: that `Φ` belongs to the smallest eigenvalue of its operator, and that the sum in (5.3) changes sign when `a` goes from `1.44` to `1.46` (both are true numerically).
- The unbounded operator `𝓛_{a,b}` on `PW²_b`: "spectrum" is here the set of the eigenvalues with an entire eigenfunction (`HBFunction.spectrumOp`), as in the definition of p. 725.
- The other open questions and conjectures of the survey (pp. 723, 727, 728).

## What the formalization found

[`NOTEBOOK.md`](NOTEBOOK.md) has the full list. The main points:

- **Lemma 5.2, the characterization by `ψ_t Θ_t` and Corollary 5.3 are false as printed**: the sequence `t` must be strictly increasing. Interchanging `τ₁` and `τ₃` is a counterexample (`HBFunction.exists_sineFormula_not_strictMono`). The source has the hypothesis.
- **Section 5.3 (and Lemma 9.1 of the source): the condition on `κ_±` is not equivalent to `ab = π/(4𝒞₁)`.** It implies it, which is what the computation of `𝒞₁` uses. The converse fails, numerically, for the second eigenvalue.
- Lemma 4.3 and (4.2) need `sgn φ_t + sgn cos(πx)`, not the difference; the formula for `p > 1` needs `𝒞_p^{1/p}`; the sign of `δ_n` in the system of p. 724.
- Some proofs are different from those of the source, and shorter: the converse for the functional equation is an application of Liouville's theorem and holds for all the operators `𝓛_{a,b}`; the coefficients of `ρ` are moments of a positive density.

A corrected version of the survey is [`fixed/fourier_extremal_problems_fixed.pdf`](fixed/fourier_extremal_problems_fixed.pdf).

## Status

**No `sorry`.** All the constants of the project (3429, private ones and the copied libraries included) depend only on `propext`, `Classical.choice` and `Quot.sound`, and the theorems have no hypothesis from the literature. The 59 theorems of
[`comparator/challenge.json`](comparator/challenge.json) are accepted by [comparator](https://github.com/leanprover/comparator) against the self-contained file [`FourierExtremalChallenge.lean`](FourierExtremalChallenge.lean) (see [`comparator/README.md`](comparator/README.md)).
`FourierExtremal/` and `HBFunction/` have 37 files and 16988 lines; the copied libraries have 36 files and 23845 lines. Everything builds without warnings with the Mathlib standard linter set, and `#lint` reports no error; see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, and the library [AnalysisToolkit](https://github.com/joaquimortega/AnalysisToolkit) `v0.5.0` (private repository), which fixes the versions of the other two.

```sh
lake exe cache get
lake build FourierExtremal   # the Tau Ceti modules used are compiled on the first build
```

## Repository

| Path | Content |
|---|---|
| `FourierExtremal/` | the survey: Sections 1–4 (`General`, `SmallPSharp`, `Zeros`) and Sections 5, 6 in its numbering (`Sections56`) |
| `HBFunction/` | the Hörmander–Bernhardsson function: Sections 5 and 6, one file per module (`blueprint/README.md`). It does not import `FourierExtremal` |
| `PointEvaluation/`, `HormanderBernhardsson/` | copied from the formalizations of MR4802989 and MR5028029 ([`VENDORED.md`](VENDORED.md)) |
| `FourierExtremalChallenge.lean`, `FourierExtremalSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | detailed proof of each module, guides for the agents |
| `reviews/` | reports of the independent referees |
| `NOTEBOOK.md` | corrections, clarifications and changes of the argument |
| `fixed/fourier_extremal_problems_fixed.pdf` | corrected version of the survey |
| `formalization.yaml` | metadata |
