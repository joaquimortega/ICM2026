# Notebook: *Some Fourier extremal problems* (Proc. ICM 2026, vol. 4, 719–729)

Mistakes, clarifications and changes of argument found while the survey was formalized. Pages are those of the print. "Acta" is the source of Sections 5 and 6: A. Bondarenko, J. Ortega-Cerdà, D. Radchenko, K. Seip, *The Hörmander–Bernhardsson extremal function*, arXiv 2504.05205v2.

## A. Corrections
1. **P. 725, Lemma 5.2, the characterization by `ψ_t Θ_t`, and Corollary 5.3: the sequence `t` must be strictly increasing.** The print asks only for positive `t_n` with `(n+1/2-t_n) ∈ ℓ²`. If `τ_1` and `τ_3` are interchanged, the condition holds, the two terms have the same sign, so the series of sines, `ψ_t`, `Θ_t` and `A_t` do not change, but `t ≠ τ`
   (`HBFunction.exists_sineFormula_not_strictMono`). The Acta paper has the hypothesis ("admissible sequence").
2. **P. 727, the condition `κ₊e^{iπ/4}+κ₋e^{-iπ/4} = 0` is not equivalent to `ab = π/(4𝒞₁)`.** The condition implies `ab = π/(4𝒞₁)` and `λ = -L_τ(1)/(2𝒞₁)` (`HBFunction.kappa_condition`). The converse is false for the other eigenvalues of the same operator: for `a = π/(4𝒞₁) = 1.45194…`, `b = 1` and the second eigenvalue `λ = 1.72163715…`
   the 11 zeros in `|z| < 19` are real and simple, and the sum in (5.3) is `3.28` for `ξ_0 = 1` (`1.64` for `f(0) = 1`), not `0` (numerical, three independent computations; not formalized). The condition is equivalent to `ab = π/(4𝒞₁)` together with `λ = -L_τ(1)/(2𝒞₁)`. The same in Acta, Lemma 9.1. The computation of `𝒞₁` uses only the true direction.
   The hypothesis of real zeros is needed: for `a = 10.2682939`, `b = 1`, `λ = 7.3165934` the condition holds and there are two zeros that are not real.
3. **P. 724, the system for `δ`: the sign of `δ_n`.** It holds for `δ_n = n+1/2-t_n`, not for `δ_n = t_n-n-1/2`. (For `k = 1` the right side is `0.23761`; the left side is `0.2372` with the first sign and `-0.2223` with the second, sum up to `n = 400`.)
4. **P. 723–724, Lemma 4.3 and (4.2): `sgn φ_t - sgn cos(πx)` must be `sgn φ_t + sgn cos(πx)`.** Near infinity `φ_t` has the sign of `cos(πx)/(1-4x²)`, so the two signs are opposite, the printed difference is `±2` on most of the line, and its convolution with `sinc` does not converge absolutely. As an improper integral it exists, but (4.2) is then false: `∫ sgn cos(πy) sinc(π(x-y)) dy = (2/π)cos(πx)`, not `0`, because the frequencies `±π` are at the edge of the band; for `φ₁` and `x = 0` the right side of (4.2) is `1-4𝒞₁/π = 0.311…` with `-` and `1` with `+`. With `+` the function is in `L²` and gives the system of p. 724
   (`FourierExtremal.lemma4_3`, `isExtremal_iff_conv_eq`).
5. **P. 723, the formula for `p > 1`.** The norm of the point evaluation is `𝒞_p^{1/p}`, by (1.1); this is the middle term, not `𝒞_p` (`lemma4_3_of_one_lt`).
6. **P. 722, `γ = 0.935`.** This value gives only `c₀ ≥ 1.1393745`. The printed bound `1.1393830` is obtained for `γ = 0.9325`.
7. **P. 720, the first argument for "`φ_p` is even"** (and real) needs strict convexity, so it does not cover `p = 1`. There it follows from the uniqueness, which is explained in the next paragraph.
8. **P. 720, proof of Theorem 2.1.** `∂H/∂ε(0) = p‖φ_p‖_p^p ∫Φh`: the factor is missing (without consequence, the value is 0).
9. **P. 724, "if `‖δ‖₂ ≤ 0.13`, the system has a solution".** The system has a solution `δ`, and it satisfies `‖δ‖₂ ≤ 0.13`; it is the only one in this ball (`existsUnique_system`).
10. **P. 723, (4.2).** "if (4.2), and then `φ_t` is the extremal function": the word "and" was added in the print.

## B. Clarifications
1. **What was open and is not open now.** Conjecture 3.4 (`𝒞_p/p` strictly decreasing), the uniqueness and the symmetry of the extremal function for `0 < p < 1`, and `t_{n+1}(p)-t_n(p) → 1` for all `p > 0` (p. 723) are proved in J. Ortega-Cerdà, D. Radchenko, K. Seip, *Paley–Wiener extremals via conformal maps* (2026), with a formalization in
   <https://github.com/joaquimortega/PaleyWienerExtremals> (`theorem11`, `theorem12`, `theorem14`; there `extremalValue p = 1/𝒞_p`, and `p ↦ p·extremalValue p` is strictly increasing). The third one is printed on p. 723 as a fact in a list of open questions. It is about 50 000 lines for another version of Lean, and it is not copied here.
2. **P. 725–726, "eigenfunction".** An eigenfunction is an entire function `f ≠ 0`. `U_±f` are not entire: they are solutions of the same equation in `ℂ∖{0}`. "The eigenspace is two-dimensional" is about these solutions; the space of the entire ones has dimension 1 (`IsEigenfunction.eq_mul`).
3. **P. 724, the series for `1/𝒞₁`, `L_τ(1)` and the product `Φ` converge only conditionally**, in the order of the natural numbers. In Lean they are limits of partial sums and products (`SummationFilter.conditional ℕ`).
4. **P. 727, "(which is equivalent to the zeros being close to `n+1/2`)".** The zeros of `f` are close to `2n-1/2`, `n ∈ ℤ`; their moduli are close to `n+1/2`.
5. **P. 726, the coefficients of `ρ`.** They are in the field generated by `π²`, `𝒞₁`, `L_τ(1)` (`zeroExpansion_coeff_mem`), which is what "rational functions" means here, because the three numbers are fixed.
6. **P. 728.** The functional equation is the one of `Φ`; for `φ₁` one uses its square, `-4π𝒞₁z²φ₁(z) = e^{iπz}Φ²(1/(2πi𝒞₁z))+e^{-iπz}Φ²(-1/(2πi𝒞₁z))` (`square_functionalEq`).

## C. Changes of the argument (with respect to the Acta paper)
1. **(5.1).** Acta writes the quotient `𝓛Φ/(zΦ)` with a sampling series and needs a two-sided estimate of `Φ` and `Φ(2k-1/2) = O(1/k²)`. This last bound does not follow from `(n+1/2-τ_n) ∈ ℓ²`, which is all that is known at that point (only `o(1/k)`); it is a gap of the proof. Here the quotient is bounded with the logarithmic derivative of `Φ`, compared with a cotangent.
2. **The converse for (5.2).** Acta: a fixed point argument with a uniform version of Rouché's theorem, only for `Φ`. Here: `Δ(z) = f(z)F(-z)-f(-z)F(z)` satisfies `-z²Δ(z) = cΔ(c/z)`, `Δ(0) = 0`, so `Δ = 0` by Liouville, `F = fG` with `G(z) = G(c/z)` even, and `G` is constant, again by Liouville. It holds for the eigenfunctions of all the operators
   `𝓛_{a,b}`, `a, b ≠ 0` (`IsEigenfunction.eq_mul_of_functionalEq`).
   **The question at the end of Section 5 of Acta has a positive answer** (`isEigenfunction_of_functionalEq`): for all `a, b ≠ 0` and all `κ_±` with `κ₊²-κ₋² = ia/(2b)` the entire solutions are a space of dimension at most one, and a nonzero one is an eigenfunction of `𝓛_{a,b}`.
   Proof: for two solutions `Δ = 0`, as above. The space is invariant under `𝓛_{a,b}`; with `F = 𝓛_{a,b}f`, `Δ = 0` is the derivative of `z²(f'(z)f(-z)+f'(-z)f(z)) = a(f(z)f(-z)-f(0)²)`. If `f(0) = 0` and `f ≠ 0`, with a zero of order `m` at `0`, the left side has order at least `2m+2` and the right side `2m`.
   So a solution is determined by `f(0)`. (Found in the final review, `reviews/final.md`, S2.)
3. **The characterizations.** `t = τ ⟹ ψ_tΘ_t = -1/(4𝒞₁z)`: the sign formula for the derivative of `x(ψ(x)-ψ(z))/(x²-z²)`, instead of an interpolation formula for all of `PW¹`. The converse: residues on the circles `|z| = N`. The primitive of the sign is bounded by `A(1+√|x|)`, by the Cauchy–Schwarz inequality.
4. **Theorem 5.4.** The curve `Re H = 1` is the one of Acta. There it is found by an intermediate value argument, and then it is differentiated without proof that it is differentiable or unique; the coefficients come from a deformation of a contour. Here the curve is a fixed point of a contraction, continuity is enough, and the coefficients are the moments of a positive density on
   `(-1/2,1/2)`: `n+1/2-τ_n = (1/π)∫ m(x)/(n+1/2-x) dx`. So `a_m ≥ 0` and the domain `|z| ≤ 2` can be read off.
5. **Section 5.2.** Acta treats `|a| < 1` and does not show that there are no other eigenvalues. Here, for all `a`, a contraction for the bounded solutions of the three-term recursion; a bounded solution decays faster than any geometric sequence, so nothing is lost with respect to `ℓ²`.
6. **Theorem 3.2.** The numerical lower bound is proved with exact rational arithmetic for `γ = 0.93`: `c₀ ≥ 1.139`.

## D. Not formalized
Listed in `blueprint/README.md`, "Other claims of the text": the digits of `𝒞₁`, `L_τ(1)`, `c₀`; the convergence of the truncated matrices; the results of B.1; the open questions and conjectures. The sketches of proof of Section 3 are those of MR4802989.

## E. Misprints in the Acta paper (arXiv v2) seen on the way
Lemma 3.1 (`lem:Bernstein`): `δ_k = Φ(2k+1/2)` must be `Φ(2k-1/2)`. Corollary `fourier`: `κ_± = ±2πi f̂(∓b)` must be `±(i/2π) f̂(∓b)` for `f(0) = 1`. After (`L1ort`): "`c ≠ 0` if and only if `a = 1/(2𝒞₁)` and `g = Φ`" must be `c = 0`. Lemma 9.1: A.2 above. (Numbers of arXiv v2; Corollary `fourier` is Corollary 7.2.)
