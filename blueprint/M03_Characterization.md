# M03 `Characterization`: Lemma 5.2, `ψΘ = -1/(4𝒞₁z)`, Corollary 5.3

`σ(x) = sgn ψ_t(x)`: `ψ_t` is real on `ℝ`, `σ = 1` on `(-t_0,t_0)` and `σ = (-1)^(n+1)` on `t_n < |x| < t_{n+1}`. The constant `c` is a real number, `c = 1/𝒞₁` for `t = τ`.

**0. `τ` is admissible**: `theorem1_forall` (HB.Main) gives `∑(τ_n-n-3/2)² < ∞`, so `Memℓp` (`memℓp_gen_iff` with exponent 2); `IsZeroSeq` has the rest. `zeroProd τ = φ`: `IsExtremal.exists_zeros` gives `t` with `IsZeroSeq φ t` and the product; two strictly increasing enumerations of the
same set of positive zeros coincide (`StrictMono.range_inj_of_wellFoundedLT`; the private `IsZeroSeq.unique` of HB.Main has the proof, copy it).

**1. Integration by parts** (`hasSum_integral_deriv_mul_sign`). `∫_{-t_N}^{t_N} F'σ = [F(t_0)-F(-t_0)] + ∑_{n<N} (-1)^(n+1)[(F(t_{n+1})-F(t_n)) + (F(-t_n)-F(-t_{n+1}))]
= 2∑_{n<N}(-1)^n(F(t_n)-F(-t_n)) + (-1)^N (F(t_N)-F(-t_N))`. The last term tends to 0, the left side to `∫F'σ`.

**2. `signFormula_of_isExtremal`**: `isExtremal_iff_forall_integral_mul_dualFun` for `p = 1`: `dualFun 1 ψ x = |ψ|^{-1}ψ/‖ψ‖₁ = σ(x)/‖ψ‖₁` (also 0 at the zeros) and `‖ψ‖₁ = 1/𝒞₁` (`IsExtremal.pointConst_eq`).

**3. `SignFormula.isExtremal`** (this one is stated for every admissible `t` and every `c`). `ψ = ψ_t ∈ PW¹` (M02) and `ψ(0) = 1`. With `f = ψ`: `c = ∫|ψ| = ‖ψ‖₁ > 0`. For `f ∈ PW¹`, `f(0) = 1`: `‖ψ‖₁ = c = |∫fσ| ≤ ‖f‖₁`. So `ψ` is extremal and `c = ‖ψ‖₁ = 1/𝒞₁`.

**4. `SignFormula.sineFormula`.** `g ∈ C_c^∞(-π,π)`, `F(z) = ∫g(ξ)e^{-izξ}dξ`: entire, type `< π`, rapidly decreasing on `ℝ` with its derivatives (it is a Schwartz function: the Fourier transform of one). `F' ∈ PW¹`. By 1 and `SignFormula`: `c F'(0) = 2∑(-1)^n(F(t_n)-F(-t_n))`
(conditional; it is also absolute because `F(±t_n) = O(1/n²)`). Now `F(t)-F(-t) = -2i∫sin(tξ)g`, `F'(0) = -i∫ξg`. So `∑(-1)^(n+1)∫sin(t_nξ)g = -(c/4)∫ξg`.

**5. `SineFormula.signFormula`.** By 4 read backwards, `c F'(0) = ∫F'σ` for every `F` as in 4 (call this class `𝒮`: `F(x) = ∫g e^{-ixξ}`, `g ∈ C_c^∞(-π,π)`).
 a. *From `F'` to all `f ∈ 𝒮`.* Let `f ∈ 𝒮` with density `g`, `0 < ε ≤ 1`, `f_ε(x) = εf(εx)`; its density is `g(ξ/ε)`, in the class, with the same value at `0`. So the density of `f - f_ε` vanishes at `0`, hence is `-iξ k(ξ)` with `k ∈ C_c^∞(-π,π)` (Hadamard's lemma: `k(ξ) = i∫_0^1 G'(sξ)ds` for the difference `G`;
    its support: for `ξ` outside the support of `G`, `ξ≠0`, `k = 0`). Then `f - f_ε = K'` with `K ∈ 𝒮`, so `c(1-ε)f(0) = ∫fσ - ∫f_εσ`.
    `∫f_εσ → 0` as `ε → 0`: with `S(x) = ∫_0^xσ`, `|S(x)| ≤ η|x| + K_η` for each `η > 0` (because `t_{n+1}-t_n → 1`: the alternating sums of the gaps are `o(n)`), and `∫f_εσ = -∫ε²f'(εx)S(x)dx`, so `|∫f_εσ| ≤ η∫|y f'(y)|dy + εK_η∫|f'|`. So `cf(0) = ∫fσ` on `𝒮`.
 b. *From `𝒮` to `PW¹`.* `PointEval.exists_schwartz_approx` (`p = 1`): `f_n → f` in `L¹`, `f_n(0) = f(0)`, `f_n` Schwartz with `tsupport 𝓕f_n ⊆ (-1/2,1/2)`; `f_n ∈ 𝒮` by Fourier inversion with `g(ξ) = 𝓕f_n(-ξ/2π)/(2π)` (check the normalization). `|σ| ≤ 1`.

**6. `SignFormula.quadraticEq`.** Let `z ∉ ℝ`, `ψ = ψ_t`, and `F(x) = x(ψ(x)-ψ(z))/(x²-z²)`, an entire function of `x` (`ψ` is even: `G = dslope ψ z`, `G(-z) = 0`, `F(x) = x·dslope G (-z) x`), of type `≤ π` (`IsExpTypeLE.dslope`, `.deriv`). On `ℝ`: `F(x) → 0`, and
`F'(x) = -(ψ(x)-ψ(z))(x²+z²)/(x²-z²)² + xψ'(x)/(x²-z²)` is integrable: the first term is `O(1/(1+x²))`, in the second `ψ' ∈ L¹` (`deriv_mem_paleyWienerLp`) and `x/(x²-z²)` is bounded. So `F' ∈ PW¹`, and by 1: `cF'(0) = 2∑(-1)^n(F(t_n)-F(-t_n))`.
`F` is odd, `F(t_n) = -ψ(z)t_n/(t_n²-z²)`, `F'(0) = (1-ψ(z))/(-z²)` (`ψ(0)=1`). Hence `c(ψ(z)-1)/z² = -4ψ(z)∑(-1)^n t_n/(t_n²-z²) = 2ψ(z)∑ε_n(1/(t_n-z)+1/(t_n+z)) = 2ψ(z)(Φ'(z)/Φ(z)+Φ'(-z)/Φ(-z))` by M02.6
`= 2(Φ'(z)Φ(-z)+Φ'(-z)Φ(z))`. This is the quadratic equation for `z ∉ ℝ`; both sides are continuous in `z` and `ℂ∖ℝ` is dense. (Check of the sign: `2t_n/(t_n²-z²) = 1/(t_n-z)+1/(t_n+z)`.)

**7. `QuadraticEq.sineFormula`.** Let `z_n = (-1)^nt_n`, `Φ(z_n) = 0`. At `z = z_n` the equation gives `z_n²Φ'(z_n)Φ(-z_n) = -c/2`. Since `ψ'(z) = Φ'(z)Φ(-z)-Φ(z)Φ'(-z)`, `ψ'(z_n) = -c/(2t_n²)`, and `ψ'(-z_n) = c/(2t_n²)`. So `ψ'(t_n) = -(-1)^n c/(2t_n²)`, `ψ'(-t_n) = (-1)^nc/(2t_n²)`; in particular `c ≠ 0`
(the zeros are simple). Let `F ∈ 𝒮`. Then `|F(z)| ≤ K e^{π|Im z|}/|z|²` for `|z| ≥ 1` (two integrations by parts; the support of `g` is in `[-π,π]`). On `|z| = N`, `N ≥ N₀`, by M02.10 `|F(z)/(z²ψ(z))| ≤ K/N²`, so `∮_{|z|=N} F/(z²ψ) → 0`. The residues: at `0`, `(F/ψ)'(0) = F'(0)`
(`ψ` even, `ψ(0)=1`); at `t_n`: `F(t_n)/(t_n²ψ'(t_n)) = -(-1)^n(2/c)F(t_n)`; at `-t_n`: `(-1)^n(2/c)F(-t_n)`. So `F'(0) = (2/c)∑(-1)^n(F(t_n)-F(-t_n))` (absolutely convergent), which is 4 backwards.
*Residues in Lean*: `TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg` (`TauCeti.Analysis.Contour.Residue.Theorem`, compiled, independent of the forbidden `isLocallyConstant_windingNumber`); the residues at `±t_n` by `residue_eq_of_tendsto_sub_mul` (`…Residue.SimplePole`), at the double pole `0` by
`residue_eq_of_eventuallyEq_zpow_smul` with `n = -2` (`…Residue.Basic`). `…Residue.Quotient` is not compiled: do not use it.

**8. The equation in terms of `A_t` and `Θ_t`** for `c = 1/𝒞₁`. `A' = e^{1/(4𝒞₁z)}(Φ' - Φ/(4𝒞₁z²))`, so `A'(z)A(-z)+A'(-z)A(z) = Φ'(z)Φ(-z)+Φ'(-z)Φ(z) - ψ/(2𝒞₁z²)`; equal to `-1/(2𝒞₁z²)` iff the quadratic equation holds at `z` (`z ≠ 0`; at `z = 0` it says `0 = 0`).
`Θ`: multiply `theta_eq` by `ψ(z) = A(z)A(-z)`: `ψΘ = (z/2)(A'(z)A(-z)+A'(-z)A(z))`. This gives the equation where `ψ(z) ≠ 0`, `z ≠ 0`; the other points by continuity (the zeros of `ψ` are isolated).

**9. Main theorems.** `t = τ` ⟹ all: 0, 2, 4, 6, 8. Conversely 7 (if needed), 5, 3 give `IsExtremal 1 (zeroProd t)`; the extremal function is unique, so `zeroProd t = φ`, and `t`, `τ` enumerate the same zeros increasingly: `t = τ`.

**10. `exists_sineFormula_not_strictMono`** (the printed Lemma 5.2 is false): `t = τ ∘ (0 2)` (transposition of the indices 0 and 2, both even). The `t_n` are positive, `u_n - t_n` differs from `u_n - τ_n` in two places, `t ≠ τ`, and `SineFormula` holds: the terms of the series are permuted, with the same signs
(`HasSum` is unconditional: `Equiv.hasSum_iff`).

## Implementation notes

Differences between the document and the Lean proof (`HBFunction/Characterization.lean` and `HBFunction/Characterization/`).

* 5a. The primitive `S` of `sgn ψ_t` is bounded by `A (1 + √|x|)` (`exists_abs_integral_sgn_le`, Cauchy–Schwarz for `(n + 1/2 - t_n)`), not by `η|x| + K_η`; so `∫ f_ε sgn ψ_t = O(ε + √ε)`.
* 4 and 7. The class `𝒮` is `IsTest g`, `fourierLaplace g`. The decay of `F` is proved by two integrations by parts, not through Schwartz spaces.
* 5a. The smoothness in Hadamard's lemma is `ContDiff.parametric_intervalIntegral`.
* Conditional sums are rewritten with `TauCeti.hasSum_conditional_nat_iff` and `TauCeti.hasProd_conditional_nat_iff`.
* 7. The residue theorem is in two private lemmas of `Residues.lean`: `circleIntegral_eq_sum_residue` and `circleIntegral_div_sq_mul_zeroProd`.
