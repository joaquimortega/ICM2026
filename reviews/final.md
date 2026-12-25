# Final review (independent referee), 26 Dec 2026

Verdict: **no blocking finding**. All 58 statements of `FourierExtremalChallenge.lean` say what the survey says, or the corrected form of it, and I found no vacuous hypothesis and no junk value. All ten corrections A.1–A.10 of the notebook are right, with the right pages.
Seven should-fix findings, all in the documentation; S1 and S2 are in texts that the author of the papers will read.

I did not check the Lean proofs, did not build, and did not run the comparator.

## Blocking
None.

## Should fix

**S1. "Acta, Lemma 8.1" is a wrong reference; it is Lemma 9.1.**
Place: `NOTEBOOK.md` A.2 ("The same in Acta, Lemma 8.1") and E ("Lemma 8.1: A.2 above"); `README.md`, "Section 5.3 (and Lemma 8.1 of the source)".
Evidence: in `literature/2504.05205v2.pdf`, Section 8 is "Summation formulas" and 8.1 is a *theorem* (the summation formula of the eigenfunctions, which is not affected). The statement on `κ_±` (`lem:computeC`) is **Lemma 9.1**, in Section 9, "Numerics".
Repair: 8.1 -> 9.1 in the three places. The other Acta numbers are right (Lemma 3.1; the end of Section 5); "Corollary `fourier`" is Corollary 7.2.

**S2. `NOTEBOOK.md` C.2 claims more than the Lean theorem: "which answers the question at the end of Section 5 of Acta".**
Problem: the question of Acta is for *general* `a`, `b` and *all* `κ_±` with `κ₊²-κ₋² = ia/(2b)`. `IsEigenfunction.eq_mul_of_functionalEq` has the hypothesis that `κ_±` are the constants of an eigenfunction `f`. For other `κ_±` it says nothing.
Repair, either (a) write "answers it when `κ_±` are the constants of an eigenfunction", or (b) prove the general case, which has a short proof (mine, by hand, not in Lean):
let `V` be the space of the entire solutions for `κ_±`, `c = ia/(2b)`.
1. For `f, F ∈ V`, `Δ(z) = f(z)F(-z)-f(-z)F(z)` satisfies `-z²Δ(z) = (κ₊²-κ₋²)Δ(c/z) = cΔ(c/z)` and `Δ(0) = 0`, so `Δ = 0` (the present argument; it does not use that `f` is an eigenfunction).
2. `𝓛_{a,b}` maps `V` to `V` (it commutes with `U_±`). Take `F = 𝓛f`. With `g(z) = e^{a/2z}f(z)` and `g̃(z) = g(-z)`, `Δ = 0` says `(z²(g g̃' - g̃ g'))' = 0`; the constant is `a f(0)²` (limit at 0).
3. If `f(0) = 0`, then `g̃ = kg`, so `f(-z) = k e^{a/z}f(z)`, which is impossible for `f ≠ 0` (essential singularity). So `f(0) ≠ 0` for every `f ≠ 0` in `V`.
4. For `f ≠ 0` and `F` in `V`, `F-(F(0)/f(0))f ∈ V` vanishes at 0, so it is 0. Thus `dim V ≤ 1`, and a nonzero `f ∈ V` is an eigenfunction.

**S3. Wrong page for the conjectures on `φ̂_p`.**
Place: `README.md`, "The other open questions and conjectures of the survey (pp. 723, 728)"; `blueprint/README.md`, "p. 728, signs and monotonicity of `φ̂_p`".
Evidence: they are on **p. 727** (Section 6, before 6.1). P. 728 has only the question of a conceptual explanation of the commutation relation.
Repair: README "(pp. 723, 727, 728)"; blueprint "p. 727, signs and monotonicity of `φ̂_p`; p. 728, an explanation of the commutation".

**S4. "The spectrum" is the set of eigenvalues, and the README does not say it.**
Place: `README.md`, row of Section 5.2; `blueprint/README.md`, row of Section 5.2 and "Conventions".
Problem: the survey introduces `𝓛_{a,b}` as an unbounded operator on `PW²_b` and then speaks of its spectrum. `spectrumOp` is the set of the `λ` with an entire eigenfunction. Nothing is stated about the resolvent, a domain or `PW²_b`. It is the natural reading (the survey defines only "eigenvalue"), but the reader must know it.
Repair: "the set of eigenvalues (`spectrumOp`; the unbounded operator on `PW²_b` is not formalized) is infinite, closed and finite in each disc".

**S5. `formalization.yaml`: the size is not true any more, and placeholders are left.**
Place: `status.scope`, "26 files, 9475 lines"; `wall_time: "@WALL@"`; `README.md`, `@STATUS@`.
Evidence: `HBFunction/` and `FourierExtremal/` now have 35 files and 16418 lines (26 Dec, 00:20). The vendored count (36 files, 23845 lines) is right.
Repair: generate the file again after the quality pass, and fill the two placeholders.

**S6. Added hypotheses and one text claim are missing from the README.**
(a) `lemma3_3` assumes that the zeros are simple, and `lemma4_3`, `isExtremal_iff_conv_eq`, `isExtremal_iff_system` assume `t` positive and strictly increasing (survey: only `δ ∈ ℓ²`). This is in `blueprint/README.md` ("Hypotheses added"), but the README speaks only of Lemma 5.2 and Corollary 5.3.
Repair: one line in the README: "Hypotheses added: Lemma 3.3, simple zeros; Lemma 4.3, (4.2) and the system, `t` increasing; see the blueprint."
(b) P. 727: "`∑(-1)^⌊(n-1)/2⌋ξ_n` changes sign when `a` goes from 1.44 to 1.46", and that `Φ` belongs to the *smallest* eigenvalue. Neither is formalized, and neither is in a list of what is not formalized.
Repair: add them to "Not formalized" in the README and to "Other claims of the text". (Both are true numerically: the sum is -0.0067 and +0.0046 for `f(0) = 1`, and `λ = 0.41776` is the smallest eigenvalue.)

**S7. `NOTEBOOK.md` A.2: "the sum in (5.3) is `3.28`" needs the normalization.**
Evidence: the sum is 3.2821 for `ξ_0 = 1` and 1.6411 for `f(0) = 1`. The survey does not normalize `ξ`; Acta takes `ξ_0 = 1`.
Repair: "the sum in (5.3) is `3.28` for `ξ_0 = 1`".

## Optional

- **O1. A.4 can be made stronger.** The notebook says that with `-` the convolution does not converge absolutely. In fact (4.2) with `-` is *false* also for the improper integral: `∫ sgn cos(πy) sinc(π(x-y)) dy = (2/π)cos(πx)`, not 0 (the frequencies `±π` are on the edge of the band). For `φ₁` at `x = 0` the right side is `1-4𝒞₁/π = 0.3113` with `-`, and `1.0000` with `+`; at `x = 0.3`, `0.4536` and `0.8584 = sinc(0.3π)`.
  The local file `fixed/print_errors.txt`, item 4, says "the statements are true because `sgn cos(πx) ∗ sinc(πx) = 0`"; that is wrong. The file is not committed, but should not be reused.
- **O2. Docstring of `lemma3_3`.** It calls `s_0` the first positive zero and sets `r_{-1} = s_{-1} = 0`; the statement has `s 0 = r 0 = 0` and the zeros `s (n+1)`, `-r (n+1)`. The statement is right. The two series of the survey are added term by term, so the convergence of each one is not stated (the docstring says "written as one").
- **O3. P. 723, last open question.** "The zeros are highly regular, i.e., lim = 1 for all p > 0" is written as a fact in a list of open questions. It is item 10 of `print_errors.txt`, but not in the notebook (B.1 is near it) nor in the corrected PDF. Suggestion: "It is conjectured that the zeros are highly regular".
- **O4. The corrected text of p. 727.** "the moduli of the zeros being close to `n+1/2`" is right for `a > 0` (then `Im κ₊² > 0` excludes zeros near `2n+1/2`), but "the zeros being close to `2n-1/2`, `n ∈ ℤ`", as in Acta, is more precise.
- **O5. The last digit of `L_τ(1)` on p. 727.** My value continues `…3397452618 49159…`; the print ends `…2618492…`. The last digit is rounded, although dots follow it; `𝒞₁` is truncated. No effect.
- **O6. `README.md`, row of Theorem 4.1** gives no range: discrete for `p ≥ 1/2`, dense for `p ≥ 1`.
- **O7. `blueprint/README.md`**, first table: `existsUnique_system`, `IsEigenfunction.eq_mul_of_functionalEq`, `square_functionalEq`, `kappa_condition_twistedProd`, `IsAdmissible.theta_eq` are main statements of the challenge file and are not named there.

## What was checked, and how

**1. Challenge file.** All definitions and all 58 statements, read against the page images of the print (pp. 719–729).
- Index shift: `node n = n+1+1/2`, signs `(-1)^(n+1)`, `k+1` in the system. Right everywhere.
- Junk values: the integrals converge (in Lemma 4.3, `sgn φ_t + sgn cos ∈ L²`; for `p > 1`, `Φ ∈ L^q` against `sinc ∈ L^p`); `theta` is used only where `ψ_t ≠ 0`; the kernels of the system have removable singularities; the sums that converge conditionally use `conditional ℕ`, and the unconditional ones converge absolutely; `pointConst` is an infimum of a nonempty set bounded below (`isLeast_pointConst`).
- `theorem2_1` without "real on ℝ" is stronger than the survey, and true (equality for `f = φ` forces `φ` real).
- `lemma3_3`: the hypothesis that there are infinitely many zeros on each side is no restriction. The formula was tested on `φ₁`: `q = 1` gives 0.99999986 and `q = 1.7` gives 1.00000001 (55 intervals); `q = 0.5` gives 0.9956, with slow convergence.
- `triMul`, the exponent `(n+1)/2+1`, `legendreP`, the signs of `κ_±` and of the density: by hand and numerically.
- The 58 names agree with `formalization.yaml` and `comparator/config.json`. No `sorry`, `axiom` or `native_decide` in the four libraries (text search only).

**2. Numerics** (`scratch/rvf/`, independent code: the tridiagonal matrix, spherical Bessel functions, the Taylor recursion).
- `𝒞₁`, `L_τ(1)` recomputed from (5.3): the printed digits are right (see O5).
- (5.2), the square of the functional equation, Corollary 5.3, Corollary 5.5, the Taylor coefficients, the series of `h` and its inverse Fourier transform: residuals below `1e-39`.
- `1/𝒞₁ = 2+4∑…` and `L_τ(1)` from 59 zeros: agreement to about `1e-4` (truncation). `‖δ‖₂ = 0.083`. `δ_n(n+1/2) → 0.08465`, which is `a_1 = -L/(π²𝒞₁)`.

**3. Notebook.**
- A.1: by hand (same parity, so no function changes).
- A.2: eigenvalues 0.417756, 1.721637, 5.950895. For the second one, 11 zeros in `|z| < 19` by the argument principle, and 11 real sign changes. The sum is not 0 (S7). For `a = 10.2682939`, `λ = 7.3165934`: the sum is `-3e-9`, 11 zeros in `|z| < 19`, only 9 of them real.
- A.3: `k = 1`, sum to 4000: right side 0.237611, left side 0.237568 for `n+1/2-t_n` and -0.222678 for the printed sign. Also `k = 2, 5`. The values of the notebook for `n ≤ 400` are consistent with this.
- A.4: see O1. A.5, A.7, A.8, A.9, A.10: by hand, and in the page images.
- A.6: `γ = 0.935` gives 1.13937449, `γ = 0.9325` gives 1.13938303, the optimum is `γ = 0.932504`, and `γ = 0.93` gives 1.13937432 (so 1.139 is safe). The upper bound for `q = 1.784` gives 1.14817848, as printed.
- The pages of A and B are right. B.3, B.4, B.6 checked.
- C.1: the gap is real. Acta, Lemma 2.5, gives `|Φ(2k-1/2)| ≍ |d_n|/k`, and only `d ∈ ℓ²` is known there. C.4, C.5: agree with the text of Acta.
- E: the three misprints are right. `κ_± = ±(i/2π)f̂(∓b)` checked numerically for `f(0) = 1`.

**4. Corrected paper.** Full diff of `base.tex` with the corrected TeX: exactly the 28 changes of `CHANGES.md`, nothing else, each one right, with the right page. The marked version has the same changes. The words of `base.pdf` and of the print agree (automatic comparison of the text layers, only words of three or more letters; formulas compared by eye on the page images). A.1–A.10 are all in the corrected paper.

**5. `formalization.yaml`.** The descriptions are true, except S5.

**Not checked.** The Lean proofs, the build, the axioms and the comparator run; the names `theorem11`, `theorem12`, `theorem14` and the size of the repository PaleyWienerExtremals (no local copy found); the vendored commits; the proof sketches of Section 3 against MR4802989.
