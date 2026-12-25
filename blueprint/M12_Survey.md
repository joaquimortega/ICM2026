# M12 The survey part: `SmallPSharp`, `General`, `Zeros`, `Sections56`

**`SmallPSharp`.** `PointEval.inv_smallPConst_le` with `γ = 93/100`. Numerically: the first integral is 0.7371680, the second 0.2065682, `1/(γ·sum) = 1.139374`, so the margin for 1.139 is `3.3e-4` (relative). Model: `PointEvaluation/SmallPNumerics.lean` does `γ = 1`, 1.13 (value 1.134033).
 First integrand: `exp(-γ∑_{k≥1}x^{2k}/(k(2k-1)))`: a partial sum of the series gives an upper bound. Second, `s = 1/x`: `∫_0^1s^{2γ-2}exp(-2γ+γ∑_{k≥1}s^{2k}/(k(2k+1)))ds`: here the tail needs an upper bound (`∑_{k≥1}1/(k(2k+1)) = 2-2log 2`, so the tail is at most its value at `s = 1` times `s^{2K+2}`). `∫_0^1s^{2γ-2+2j}ds = 1/(2γ-1+2j)`, rational.
 The error budget is `2.9e-4` in the sum of the integrals. If one Taylor polynomial is not enough, split `[0,1]` in 2 or 3 intervals, or use an upper bound by convexity/quadrature near 1. Kernel cost matters: keep the rational arithmetic small (`norm_num` on lists as in the model), no `native_decide`.
**`General`.** Vendored theorems (namespace `PointEval`):
 - `isLeast_*`: `norm_rpow_le_pointConst_mul`, `exists_isExtremal`, `IsExtremal.pointConst_eq`, `pointConst_pos`. `case_two`: `pointConst_two`, `isExtremal_two_iff`, `integral_mul_sinc`. `extremal_basic`: `existsUnique_isExtremal`, `IsExtremal.even`, `IsExtremal.im_ofReal_eq_zero`.
 - `theorem2_1`: `isExtremal_iff_forall_integral_mul_dualFun`, `integrable_mul_dualFun`. `proposition2_2`: `IsExtremal.exists_zeros`, `IsExtremal.im_eq_zero_of_apply_eq_zero`, `IsExtremal.deriv_ne_zero`. `theorem3_1`: `exists_pointConst_sub_sqrt_bounds`. `theorem3_2`: `tendsto_two_div_mul_pointConst`, `smallPConst_mem_Icc_sharp`. `power_trick`: `pointConst_nat_mul_le`.
 - `lemma3_3`: `norm_rpow_eq_integral_zerosBetween`, integrability `integrable_norm_rpow_mul_sin_div`. `zerosBetween f x = n` for `x ∈ (s_n,s_{n+1})` and for `x ∈ (-r_{n+1},-r_n)` (simple zeros). `s_n, r_n → ∞`, because the zeros are isolated (`finite_realZeros_inter_Icc`), so the intervals cover `ℝ` up to a null set; `hasSum_integral_iUnion`. For `x < 0` the kernel is `sin(πq(|x|-n))/(π|x|) = sin(πq(x+n))/(πx)`.
**`Zeros`.** `orthogonality`: `IsExtremal.integral_mul_rational_eq_zero`. `theorem4_1`: `IsExtremal.uniformlyDiscrete`, `IsExtremal.exists_iUnion_uniformlyDiscrete`, `IsExtremal.uniformlyDense`. `theorem4_2`: `HB.theorem1_forall`. `lemma4_3`: `HB.lemma1` and `IsAdmissible.zeroProd_mem_PW`. `lemma4_3_of_one_lt`: upper bound `pointConst_rpow_le_eLpNorm`, lower bound `norm_rpow_le_pointConst_mul` with `f = φ` and the root `1/p`.
 `isExtremal_iff_conv_eq`: `HasForm.isExtremal_of_conv_eq`, `conv_eq_of_isExtremal`. `isExtremal_iff_system`: `HasForm.isExtremal_iff_isSolution`. `existsUnique_system`: `HB.existsUnique_isSolution`.
**`Sections56`.** Already one line each.

## Implementation notes

* `SmallPSharp`: in both series the first four terms are kept and the Taylor polynomial of the exponential is applied to them; the following terms are grouped in blocks, replaced by one monomial (lower bound, first integral) or by two monomials (upper bound, second integral), by convexity in the exponent. The interval is not split.
* `lemma3_3`: the two counts of zeros are `zerosBetween_eq_of_mem_Ioo_pos/neg`; the sum over the intervals is `hasSum_integral_union_Ioc`.
