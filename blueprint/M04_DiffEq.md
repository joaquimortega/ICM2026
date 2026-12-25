# M04 `DiffEq`: (5.1), Corollary 5.5, Taylor coefficients

`t = τ`, `c = 1/𝒞₁`, `L = altSum τ = Φ'(0)`, `𝓛f = z²f'' + (2z - c/2)f' + (π²z²/4 + cL/2)f`. The quadratic equation (Q): `z²(Φ'(z)Φ(-z)+Φ'(-z)Φ(z)) = (c/2)(ψ(z)-1)`.

**1. `𝓛Φ` vanishes at `0` and at the zeros of `Φ`.** At 0: `-cL/2 + cL/2 = 0`. Differentiate (Q): `2z(…)+z²(Φ''(z)Φ(-z) - Φ''(-z)Φ(z)) = (c/2)(Φ'(z)Φ(-z)-Φ(z)Φ'(-z))`. At a zero `ζ` of `Φ`: `Φ(-ζ)[2ζΦ'(ζ)+ζ²Φ''(ζ)-(c/2)Φ'(ζ)] = 0`, and `Φ(-ζ) ≠ 0`. So `𝓛Φ(ζ) = 0`.

**2. The quotient.** The zeros of `Φ` are simple and `Φ(0) = 1`, so `𝓛Φ(z) = zΦ(z)M(z)` with `M` entire. In Lean: define `M` as the quotient off the zeros and use removable singularities; or a general lemma: `f`, `g` entire, the zeros of `g` simple, `f = 0` at them ⟹ `∃ M` entire, `f = gM` (`g = zΦ`).

**3. The logarithmic derivative** (module `LogDeriv`: the series of the nodes, by `cot_series_rep'` with `x = w/2`, and the limit on the imaginary axis for every admissible `t`, where `|z-z_n||z-v_n| ≥ (y²+t_n²)^{1/2}(y²+u_n²)^{1/2}`; the bound on the circles is for `τ`, private in `DiffEq`). `S = Φ'/Φ = ∑_n 1/(z-z_n)` (M02.4), `z_n = (-1)^nτ_n`, `v_n = (-1)^nu_n`. With `w = z + 1/2`: `z - v_{2j} = w - 2(j+1)`, `z - v_{2j+1} = w + 2(j+1)`, so by the Mittag-Leffler series of the cotangent (Mathlib `cot_series_rep`, `tendsto_logDeriv_euler_cot_sub`)
`∑_n 1/(z-v_n) = (π/2)cot(πw/2) - 1/w`. So `S(z) = (π/2)cot(πw/2) - 1/w + D(z)`, `D(z) = ∑_n (z_n-v_n)/((z-z_n)(z-v_n))`, absolutely convergent, `|z_n - v_n| = |u_n-τ_n| ≤ 0.13`.
 - *On the circles* `|w| = 2N+1`, `N ≥ 1`: `|z - v_n| = |w ∓ 2(j+1)| ≥ |2N+1-2(j+1)| ≥ 1`, `|z-z_n| ≥ |z-v_n| - 0.13 ≥ 0.87|z-v_n|`, so `|D| ≤ 2·0.15∑_j 1/(2N-1-2j)² ≤ K`. `|cot(πw/2)| ≤ K` there: `|cot(x+iy)|² ≤ 1 + 1/(sin²x+sinh²y)`; as in M02.10, if `|Im w| ≤ 1/2` then `|Re w|` is within `1/8` of `2N+1`,
   and `|sin(π Re w/2)| ≥ 1/2`. So `|S| ≤ K` on the circles.
 - *On `z = iy`, `y → +∞`*: `cot(πw/2) → -i`, `1/w → 0`, `|D| ≤ K∑_n 1/(y²+(n+1)²)·… → 0`. So `S(iy) → -iπ/2`; the same bound is uniform for `|z - iy| ≤ 1`, so by Cauchy's estimate `S'(iy) → 0`.
 - `S'` on the circles: `S' = -∑1/(z-z_n)²`, or Cauchy's estimate on discs of radius `1/4` (the bounds of `S` hold at distance `≤ 1/4` from the circle: `|z - v_n| ≥ 3/4`); `|S'| ≤ K`.

**4. `M` is a constant times …** `M = 𝓛Φ/(zΦ) = z(S'+S²) + (2 - c/(2z))S + π²z/4 + cL/(2z)`. So `|M(z)| ≤ K|z|` on the circles `|w| = 2N+1`. `E(z) = (M(z)-M(0))/z` (`dslope M 0`) is entire and bounded on these circles by one constant, so bounded (maximum principle), so constant (Liouville). On `z = iy`:
`E(iy) → lim(S'+S²) + π²/4 = 0`. So `E = 0`, `M = M(0)`. (This replaces the sampling series and the estimate `Φ ≍ …` of the Acta paper.)

**5. `M(0) = 0`.** `(𝓛Φ)'(0) = M(0)Φ(0) = M(0)`. `(𝓛Φ)'(0) = 2Φ'(0) - (c/2)Φ''(0) + (c/2)LΦ'(0)`. The coefficient of `z²` in (Q): `2Φ'(0) = (c/2)·ψ''(0)/2`, `ψ''(0) = 2Φ''(0)-2Φ'(0)²`. So `2Φ'(0) = (c/2)(Φ''(0)-L²)` and `(𝓛Φ)'(0) = 0`. Hence `𝓛Φ = 0`: (5.1), with `c = 1/𝒞₁`.
 `isEigenfunction_twistedProd` is the same equation with `a = 1/(2𝒞₁)`, `b = π/2`, `ev = -L/(2𝒞₁)`.

**6. Uniqueness**: `SolvesDiffEq τ f` ⟺ `𝓛_{a,b}f = ev f`; `f = 0` or `IsEigenfunction`, then `IsEigenfunction.eq_mul` (M05).

**7. `thirdOrder`** (Corollary 5.5): `IsEigenfunction.thirdOrder` (M05.8) for `f = Φ`, `φ(z) = Φ(z)Φ(-z)`, `a = 1/(2𝒞₁)`, `b = π/2`, `ev = -L/(2𝒞₁)`.

**8. Taylor coefficients.** Let `α_n = Φ^{(n)}(0)/n!`. (5.1) gives `a(n+1)α_{n+1} = (n(n+1)-ev)α_n + b²α_{n-2}` (`α_{-1}=α_{-2}=0`; prove it by taking `n` derivatives at 0, or from `HasSum` of the power series and uniqueness). `1/a = 2𝒞₁`. `α_0=1`, `α_1 = -ev/a = L`,
`α_2 = (2+aL)L/(2a) = L²/2+2L𝒞₁`, `α_3 = ((6+aL)α_2+b²)/(3a)` = the printed value (check: `(6+aL)α_2/(3a) = (4𝒞₁+L/3)(L²/2+2L𝒞₁) = L³/6+8/3L²𝒞₁+8L𝒞₁²`, `b²/(3a) = π²𝒞₁/6`). For `φ`: Cauchy product of `Φ(z)` and `Φ(-z)`: `β_2 = 2α_2-α_1²`, `β_4 = 2α_4-2α_1α_3+α_2²`; or the recursion of 7.
The recursion is `IsEigenfunction.taylor_recursion` (M05). Existence of the polynomials: strong recursion with `α_{n+1} = (2𝒞₁n(n+1)α_n+Lα_n+(π²/2)𝒞₁α_{n-2})/(n+1)`. `Q_n = ∑_{k≤n}(-1)^kP_{n-k}P_k`.

## Implementation notes
* Item 3: the limit of `Φ'/Φ` is proved once, for every admissible `t`, in the upper part of the strip `|Re z| ≤ 1` (`IsAdmissible.tendsto_logDeriv_twistedProd_strip`, module `LogDeriv`); the limit on the imaginary axis (`IsAdmissible.tendsto_logDeriv_twistedProd`) is a corollary.
  There `|z - x| ≥ |x|/2` for real `x`, and the series of the differences is dominated by `const/(n+1)²`.
* Item 3: the bounds on the circles are on the annuli `||z + 1/2| - (2N+1)| ≤ 1/4`, with `|cot| ≤ 2`.
* `S' → 0` on the imaginary axis is Cauchy's estimate on discs of radius `1` with the strip limit.
