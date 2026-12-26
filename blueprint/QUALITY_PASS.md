# Quality pass (Tau Ceti filters)

Final pass (26 December 2026) on the finished formalization, with the criteria of `GUIDE_quality.md`, by four agents (one for each group of modules) and by the coordinator. The vendored libraries `PointEvaluation/` and `HormanderBernhardsson/` had this pass in their own projects and are not changed.

## Mechanical checks on the final code
* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in the four libraries (`grep`).
* The axioms of all the 3429 constants (68 modules, copied libraries included) are `propext`, `Classical.choice` and `Quot.sound` (`scripts/AllAxioms.lean`).
* `scripts/lbuild` of the four libraries: no errors, no warnings, with the Mathlib standard linter set.
* `#lint in HBFunction` and `#lint in FourierExtremal` (14 linters): 0 errors in 778 declarations and 994 automatically generated ones.
* 37 files, 16988 lines, at most 100 characters in a line. No proof has more than 80 lines.
* The public statements are those of the reviewed scaffold (comparison with a copy), except the hypotheses dropped in Q3.
* `NatBinders.lean`: in the 59 main statements and the 102 statements and definitions examined, only indices, exponents and numbers of steps are natural numbers. `check_binders.py`: nothing to review.
* `check_constants.sh`: 105 constants, 0 different.

## Q1. Library duplicates
Now taken from the libraries: `TauCeti.hasProd_conditional_nat_iff`, `TauCeti.hasSum_conditional_nat_iff`; `ContDiff.parametric_intervalIntegral` (65 lines less in `TestFunctions`); `Differentiable.deriv`, `ContDiff.differentiable_iteratedDeriv` (Commutation);
`Real.mul_abs_le_abs_sin` (TestFunctions); `Real.arctan_le_self`, `Antitone.alternating_series_le_tendsto` (Arctan); `iUnion_Ioc_map_succ_eq_Ioi` (General); `PointEval`'s `IsZeroSeq.pos`; `HB.integrable_of_mem_PW_one`.

Kept after a search, nothing found: the complex arctangent off its cuts (`ZeroPhase/Arctan.lean`), `hasProd_conditional_of_pairs`, `coeff_eq_zero_of_isBigO`, `exists_entire_eq_mul`, `im_eq_zero_of_tendsto_frontier`, `eq_const_of_growth`, the lemmas of `FourierTransform/`.
`exact?` ended with a timeout for 3 + 3 + 4 + 10 = 20 statements in the four groups, so for these the search is not a proof of absence.

## Q2. Project duplicates
- `EntireQuotient.lean` (`exists_entire_eq_mul`) replaces three copies of the same argument (DiffEq, Commutation, Kappa).
- One limit of `Φ'/Φ` for all admissible sequences, `IsAdmissible.tendsto_logDeriv_twistedProd_strip` (it was proved twice). `det_eq_zero` is used for both uniqueness theorems of the functional equation.
- `tendsto_phase_cobounded`, `IsAdmissible.tendsto_node_sub`, `summable_one_div_nat_add_one_sq`, `hasSum_alternating_of_pairs`, `deriv_zeroProd_neg` replace repeated arguments.
- Left: `isZeroSeq_unique` (Characterization) and some numerical lemmas of `SmallPSharp` repeat private lemmas of the vendored libraries, which are copied unchanged.

## Q3. Hypotheses and imports
- Dropped during the implementation: `σ = ±1` in `IsEigenfunction.eq_mul_of_functionalEq` (now for all `σ`); admissibility in `signFormula_of_isExtremal`; extremality in `hasSum_phaseSum`, `differentiableOn_phase`, `phaseSum_re_mem`, `phase_re_pos`, `tendsto_phase_sub`.
- Dropped in this pass: `a ≠ 0` in `asymptotic_isMatrixEigenvalue`, and hypotheses of private lemmas. About 20 imports.
- Kept: `deriv f z ≠ 0` in `kappa_condition` follows from the other hypotheses (the survey assumes it; the docstring says it).

## Q4. Proofs
38 proofs had more than 80 lines (the longest one 201). All are divided into lemmas that state a mathematical step. `TwistedProduct` is divided into two files. `node_sub_zero` has a simpler proof, from the integral formula.

## Q5. Names and docstrings
Every public declaration has a docstring, and every module says what it proves and how. Renamed: `Conjecture3_4` is `StrictAntiConjecture`; helper lemmas of `Characterization/` and `ZeroPhase/`. No statement of a main theorem changed after the reviews, except the two hypotheses dropped in Q3.

## Q6, Q7. Blueprint and unused declarations
"Implementation notes" in all the documents `M02`–`M13`. Seven unused declarations removed. Kept without a user: results that a reader expects (`IsAdmissible.hasSum_theta`, `IsBoundaryDensity.tendsto_im`, `summable_fourierSeries`, values of the Legendre polynomials).
