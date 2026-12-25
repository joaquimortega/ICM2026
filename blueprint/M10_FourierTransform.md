# M10 `FourierTransform`

`G = Φ²`, `g_n = G^{(n)}(0)/n!`, `c₀ = i/(2π𝒞₁) = -1/(2πi𝒞₁)`.
**1. `square_functionalEq`.** Multiply (5.2) at `z` and at `-z`. With `X = e^{-iπz/2}Φ(c₀/z)`, `Y = e^{iπz/2}Φ(-c₀/z)`: the right sides are `e^{iπ/4}X+e^{-iπ/4}Y` and `e^{iπ/4}Y+e^{-iπ/4}X`, the product is `X²+Y²+(i-i)XY`. The left sides: `-4π𝒞₁z²Φ(z)Φ(-z)`. `Y² = e^{iπz}G(1/(2πi𝒞₁z))`.
**2. `integral_exp_div_pow`.** `Im z = Y`. `l ≤ 0`: move the line up (`|e^{-ilz}| = e^{lY} ≤ 1` there, `|z|^{-(n+2)}` integrable): the integral does not depend on `Y > 0` and tends to 0 as `Y → ∞`. `l > 0`: it is `-2πi` times the residue at 0, `(-il)^{n+1}/(n+1)!`. Alternatives: Fourier inversion applied to `s^{n+1}e^{-Ys}1_{s>0}`
 (its transform is `(n+1)!/(Y+iξ)^{n+2}`, the Gamma integral, integrable; the function is continuous since `n+1 ≥ 1`); that is `Continuous.fourierInv_fourier_eq`/`MeasureTheory.Integrable.fourierInv_fourier_eq`. It gives `l ≤ 0` at the same time.
**3. `fourier_extremal`**, `-1 < ξ < 1` first. `F(ξ) = ∫φ(x)e^{-iπξx}dx`. The line can be moved to `Im z = Y`: `φ(z)e^{-iπξz}` is entire and `O(1/(1+x²))` uniformly in the strip `0 ≤ Im z ≤ Y` (by 1, or from the type and the bound on `ℝ`). There `φ = -(1/(4π𝒞₁z²))(e^{iπz}G(1/(2πi𝒞₁z))+e^{-iπz}G(-1/(2πi𝒞₁z)))`.
 - *First part*: `∫_{Im z=Y}e^{iπ(1-ξ)z}G(1/(2πi𝒞₁z))z^{-2}dz`: expand `G`, `∑|g_n|(2π𝒞₁)^{-n}∫|z|^{-n-2} < ∞` for `Y` fixed, and each term is 0 by 2 with `l = -π(1-ξ) ≤ 0`.
 - *Second part*: `l = π(1+ξ)`: `∑_ng_n(i/(2π𝒞₁))^n·(-(1/(4π𝒞₁)))·(-(2πi))(-il)^{n+1}/(n+1)! = (i/(2𝒞₁))∑g_n(i/(2π𝒞₁))^n(-iπ(1+ξ))^{n+1}/(n+1)! = π∑_n(g_n/(n+1)!)((1+ξ)/(2𝒞₁))^{n+1} = h(-ξ)` (`-1/(2πi) = i/(2π)`; the powers of `i`: `i·i^n(-i)^{n+1} = 1`).
 `φ` is even, so `F(ξ) = F(-ξ) = h(ξ)`. With this argument `ξ = ±1` are included for the first and second part; if not, both sides are continuous in `ξ`. (`iteratedDeriv n G 0/(n!(n+1)!) = g_n/(n+1)!`.)
**4. `summable`, `differentiable`.** `|g_n| ≤ M_R R^{-n}` (Cauchy). Fine.
**5. Order.** *At most 1/2.* (5.1): `(n+1)α_{n+1} = 2𝒞₁(…)`; more simply: `Φ` has exponential type (`≤ π/2+…`: from `|Φ(z)| ≤ ∏(1+|z|/τ_n)`-pairs, or from (5.2): `|zΦ(z)| ≤ Ke^{π|Im z|/2}` for `|z| ≥ 1`). So `|G(z)| ≤ Ke^{4|z|}`, `|g_n| ≤ K·inf_R e^{4R}R^{-n} ≤ K(4e/n)^n ≤ K8^n/n!` (`(e/n)^n ≤ e√n/n!`). So the coefficients of `h` in powers of `1-z` are `≤ KA^n/(n!)² ≤ K(4A)^n/(2n)!`,
  and `|h(z)| ≤ K cosh(A'√(1+|z|)) ≤ K_re^{|z|^r}` for `r > 1/2`.
 *At least 1/2.* Suppose `|h(z)| ≤ Ke^{|z|^r}`, `r < 1/2`. (If `r ≤ 0` the bound says that `h` is bounded; the bound for `r` implies the one for a bigger exponent, up to the constant, so assume `0 < r < 1/2`.) Cauchy: the `n`-th coefficient in powers of `1-z`, `h_n = πg_{n-1}/(n!(2𝒞₁)^n)`, is `≤ K inf_R e^{(R+1)^r}R^{-n} ≤ KB^nn^{-n/r}`. So `|g_n| ≤ KB^nn!·n^{-n/r}`, and since `1/r > 2`:
  `|g_n|n!·ε^{-n} → 0` for each `ε > 0`, i.e. `G` has exponential type 0. `φ(z) = Φ(z)Φ(-z)` and `Φ² = G` of type 0 ⟹ `|Φ| = |G|^{1/2}` has type 0 ⟹ `φ` has type 0; `φ ∈ PW¹` is bounded on `ℝ`, so constant (`IsExpTypeLE.apply_eq_apply_of_type_zero`), not integrable. Contradiction with `φ(0) = 1`.

## Implementation notes

* Step 2 is proved by Fourier inversion (`powExp`, `fourier_powExp`), not by residues.
* Step 3: the line is `Im z = 1`. Both parts are instances of the termwise formula `hasSum_integral_exp_comp_div`, valid for every real `l`; each is integrable because `G` is bounded on a disc (`integrable_exp_comp_div`). The endpoints `ξ = ±1` are included, so no continuity argument is used.
* Step 5, order at most `1/2`: the bounds are `‖Φ(z)‖ ≤ K e^{2|z|}`, `‖g_n‖ ≤ K² (4e)^n / n!` (Cauchy on `|z| = n/4`), and `‖h(z)‖ ≤ K' |w| e^{2√(4e|w|)}`, `w = (1-z)/(2𝒞₁)`, from `∑ x^n/(n!)² ≤ e^{2√x}` (in place of the `cosh`).
