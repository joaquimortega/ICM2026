# Blueprint: *Some Fourier extremal problems* (ICM 2026)

Source: J. Ortega-Cerdà, Proc. ICM 2026, vol. 4, 719–729 (the PDF is authoritative; its text layer is bad, read the pages as images). It is a **survey**. Sections 2–4 come from two finished formalizations;
Sections 5–6 from A. Bondarenko, J. Ortega-Cerdà, D. Radchenko, K. Seip, *The Hörmander–Bernhardsson extremal function* (arXiv 2504.05205, "the Acta paper"), which had not been formalized.

## Every statement of the survey

| Survey | Where it is proved | Lean here |
|---|---|---|
| (1.1), (1.2), translations, p. 719 | MR4802989 | `isLeast_pointConst`, `isLeast_one_div_pointConst`, `comp_sub_mem_PW` |
| `𝒞₂ = 1`, `φ₂ = sinc πz`, p. 719 | MR4802989 | `case_two` |
| Existence, uniqueness, even, real, p. 720 | MR4802989 | `extremal_basic` |
| Theorem 2.1, and the formula for `p = 1` | MR4802989 | `theorem2_1`, `apply_zero_div_pointConst` |
| Proposition 2.2 | MR4802989 | `proposition2_2` |
| Theorem 3.1 | MR4802989 | `theorem3_1` |
| Theorem 3.2, `c₀ ∈ [1.139, 1.149]` | MR4802989 with 1.13; **1.139 new** (M12) | `theorem3_2` |
| Power trick; Lemma 3.3 | MR4802989 (Lemma 3.3 in another form) | `power_trick`, `lemma3_3` |
| Conjecture 3.4 | proved in the owner's project PaleyWienerExtremals (`theorem12`): `p·M_p` strictly increasing, `M_p = 1/𝒞_p` | `StrictAntiConjecture` (definition) |
| (4.1), Theorem 4.1 | MR4802989 | `orthogonality`, `theorem4_1` |
| p. 723, open questions: uniqueness for `0 < p < 1`; `t_{n+1} - t_n → 1` | proved in PaleyWienerExtremals (`theorem11`, `theorem14`) | not repeated |
| Theorem 4.2, Lemma 4.3, its analogue for `p > 1`, (4.2), the system of p. 724 | MR5028029, MR4802989 | `theorem4_2`, `lemma4_3`, `lemma4_3_of_one_lt`, `isExtremal_iff_conv_eq`, `isExtremal_iff_system` |
| `1/𝒞₁ = 2 + 4 ∑ (-1)^n (n+1/2-τ_n)`, p. 724 | **new** (M09) | `one_div_C₁_eq` |
| Convergence of `L_τ(1)`, `Φ`; `φ₁ = Φ(z)Φ(-z)`, `Φ'(0) = L_τ(1)` | **new** (M02) | `IsAdmissible.*` |
| **Theorem 5.1** | **new** (M04, M06) | `theorem5_1` |
| **Lemma 5.2**, `ψ_t Θ_t = -1/(4𝒞₁z)`, **Corollary 5.3** | **new** (M03) | `lemma5_2`, `eq_iff_zeroProd_mul_theta`, `corollary5_3` |
| Commutation, functional equation of the eigenfunctions, p. 726 | **new** (M05) | `diffOp_opUPlus`, `diffOp_opUMinus`, `IsEigenfunction.functionalEq`; for general `κ_±`, not in the survey: `isEigenfunction_of_functionalEq` (proof in `NOTEBOOK.md`, C.2) |
| **Theorem 5.4** | **new** (M07, M08) | `theorem5_4` |
| **Corollary 5.5**, Taylor coefficients | **new** (M04) | `corollary5_5`, `taylor_twistedProd`, `taylor_extremal`, `exists_polynomial_taylor`; the recursion is `IsEigenfunction.taylor_recursion` |
| Section 5.2, the spectrum: the set of the eigenvalues with an entire eigenfunction (the unbounded operator on `PW²_b` is not formalized) | **new** (M11) | `mem_spectrumOp_iff`, `spectrumOp_infinite_discrete`, `spectrumOp_asymptotic` |
| Section 5.3, the condition on `κ_±` | **new** (M13), only one implication: the other is false | `kappa_condition`, `kappa_condition_iff_density` |
| (5.3) and `f̂ = ∑ i^n ξ_n P_n` | **new** (M11, M13) | `IsEigenfunction.exists_legendre`, `kappa_condition_iff_series` |
| Section 5.3, "(which is equivalent to the zeros being close to `n+1/2`)" | not stated (vague); the asymptotics is in the proof of `kappa_condition` | – |
| Section 5.3, 100 digits of `𝒞₁`, `L_τ(1)`; exponential convergence of the truncations | not planned (numerical); see "Other claims" | – |
| Section 6: signs and monotonicity of `φ̂_p` | conjectures in the survey | – |
| **Section 6.1**: `φ̂₁(πξ) = h(ξ)`, `h` entire of order 1/2 | **new** (M10) | `fourier_extremal`, `order_fourierSeries` |

## Modules
Library `HBFunction` (Sections 5, 6; no imports from the survey part; the project HBExtremal, the Acta paper, will copy it): `Defs` to `Kappa`. Library `FourierExtremal` (the survey): `General`, `SmallPSharp`, `Zeros`, `Sections56`. In the table above the statements of Sections 5, 6 with the
numbers of the survey are in `FourierExtremal/Sections56.lean`, one line each from `HBFunction`.

| File | Document | Uses |
|---|---|---|
| `Defs` | – | vendored `Defs` |
| `TwistedProduct` | M02 | Defs, HB.Product |
| `LogDeriv` | M04.3 | M02 |
| `Characterization` | M03 | M02, HB.Main |
| `Commutation` | M05 | Defs |
| `DiffEq` | M04 | M03, M05, `LogDeriv` |
| `FunctionalEq` | M06 | M04 |
| `ZeroPhase` | M07 | M06 |
| `ZeroExpansion`, `ZeroCoefficients` | M08 | M07, M04 |
| `ConstantFormula` | M09 | M08 |
| `FourierTransform` | M10 | M06 |
| `Legendre` | M11.3a | Mathlib |
| `Spectrum` | M11 | M05, `Legendre` |
| `SmallPSharp` | M12 | vendored `SmallP` |
| `Kappa` | M13 | M06, M11 |
| `General`, `Zeros`, `Sections56` | M12 | vendored, M02 |

## Hypotheses added to the survey
- Lemma 5.2, `ψ_tΘ_t = -1/(4𝒞₁z)` and Corollary 5.3 are printed for positive `t_n` with `(n+1/2-t_n) ∈ ℓ²`. The three are false without "`t` strictly increasing" (`exists_sineFormula_not_strictMono`); the Acta paper has the hypothesis. It is part of `IsAdmissible`.

- Lemma 4.3, (4.2) and the system of p. 724: `IsAdmissible t` (the survey: `δ ∈ ℓ²`). Not needed for the truth; it comes from the vendored `HB.HasForm`. Lemma 3.3: the zeros are simple (the version with multiplicities is the vendored `PointEval.norm_rpow_eq_integral_zerosBetween`).
- Corrected in the statements: `sgn φ_t + sgn cos(πx)` in Lemma 4.3 and (4.2) (printed with `-`); `𝒞_p^{1/p}` for `p > 1`, p. 723 (printed `𝒞_p`); `δ_n = n+1/2-t_n` in the system of p. 724 (printed `t_n-n-1/2`).

## Other claims of the text
| Survey | Status |
|---|---|
| p. 726, the coefficients of `ρ` are rational functions of `L_τ(1)`, `𝒞₁`, `π²` | `zeroExpansion_coeff_mem` (M08.8) |
| p. 722, `c₀ = sup 2k𝒞_{1/k}`, `𝒞_p/p` bounded, the limit with even functions | vendored: `PointEval.smallPConst` (definition), `pointConst_le_mul`, `tendsto_two_div_mul_evenPointConst` |
| pp. 725–726: `Φ` is an eigenfunction; conjugation to `𝓛_{ab,1}`; `L_a f̂ = (𝓛_{a,1}f)^`; `L_0P_n = n(n+1)P_n`; the formula in the proof of Lemma 5.2 | `isEigenfunction_twistedProd`; `IsEigenfunction.comp_mul`, `spectrumOp_eq`; `diffOp_integral_exp`; `deriv_mul_deriv_legendreP`; `signFormula_of_isExtremal`, `SignFormula.isExtremal` |
| p. 720, `0.5409288219 ≤ 𝒞₁ ≤ 0.5409288220`; p. 722, the digits 1.1393830 and 1.1481785 | not formalized (1.139 and 1.149 are); numerical |
| p. 727, 100 digits of `𝒞₁`, `L_τ(1)`, exponential convergence of the truncations; the sum in (5.3) changes sign when `a` goes from 1.44 to 1.46; `Φ` belongs to the smallest eigenvalue | not formalized; they belong to the project of the Acta paper |
| p. 723, uniform discreteness for `p < 1/2`, monotonicity of `t_n(p)`; p. 727, signs and monotonicity of `φ̂_p`; p. 728, an explanation of the commutation relation | open questions and conjectures of the survey |

## Conventions
- Index `n : ℕ` is the index `n + 1` of the paper: `τ n` is `τ_{n+1}`, `node n = n + 1 + 1/2`, and the sign `(-1)^n` of the paper is `(-1)^(n+1)`.
- `𝒞₁ = C₁ = pointConst 1`. `ψ_t = zeroProd t`, `Φ = twistedProd τ`, `A_t = expProd t`, `L_τ(1) = altSum τ`.
- `∑'[conditional ℕ]` is the limit of the partial sums. `HasSum f s (conditional ℕ)` is `Tendsto (fun N ↦ ∑ n ∈ range N, f n) atTop (𝓝 s)`.
- Where a definition divides by zero (`Θ_t` at `±t_n`), the statement excludes the point.
- The theorems are stated for `φ` with `IsExtremal 1 φ` and `τ` with `IsZeroSeq φ τ`; both exist and are unique (`extremal_basic`, `proposition2_2`).

## Where the proof is not the one of the Acta paper (reasons in the notebook)
1. (5.1): the bound of `𝓛Φ/(zΦ)` comes from the logarithmic derivative of `Φ`, not from a sampling series and the two-sided estimate of `Φ`.
2. Converse of (5.2), for every eigenfunction: four lines with a Wronskian-type combination and Liouville, instead of the fixed point argument with uniform Rouché.
3. `t = τ` ⟹ `ψΘ = -1/(4𝒞₁z)`: one test function in the reproducing formula, without the interpolation formula for all of `PW¹`; the converse uses residues.
4. Theorem 5.4: the same curve `Re H = 1` as in the Acta paper, but the coefficients are moments of a positive density, so positivity and the radius are immediate; no contour deformation and no estimate of `Ξ'`.
5. Spectrum: a perturbation argument in `ℓ²` valid for every `a`; the Acta paper treats `|a| < 1` and does not prove that there are no other eigenvalues.
