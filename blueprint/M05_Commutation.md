# M05 `Commutation`: `𝓛_{a,b}`, `U_±`, the functional equation of the eigenfunctions

`c₀ = ia/(2b)`, `ι(z) = c₀/z`, an involution of `ℂ∖{0}`. For `f` holomorphic on `ℂ∖{0}` put `g(z) = e^{a/(2z)}f(z)`. Direct computation: `e^{a/(2z)}(𝓛_{a,b}f)(z) = z²g''+2zg'+(b²z²-a²/(4z²))g =: (𝓜g)(z)`.

**1. Commutation.** `U_±f = e^{-a/(2z)}z^{-1}e^{∓ibz}f(±ι(z))`, and `e^{∓ibz} = e^{a/(2w)}` at `w = ±ι(z)` (`a/(2w) = ±az/(2c₀) = ±bz/i = ∓ibz`). So in terms of `g`: `U_±` is `V_±g(z) = z^{-1}g(±c₀/z)`. `𝓜V_± = V_±𝓜`: with `h(z) = z^{-1}g(k/z)`, `k² = c₀² = -a²/(4b²)`, `w = k/z`: `z²h''+2zh' = z^{-1}(w²g''(w)+2wg'(w))`, and
`b²z² - a²/(4z²) = b²w² - a²/(4w²)` because `b²z² = b²k²/w² = -a²/(4w²)` and `-a²/(4z²) = -a²w²/(4k²) = b²w²`. In Lean compute `deriv` and `deriv (deriv …)` of `opUPlus a b f` near `z ≠ 0` with `HasDerivAt` (on the open set `{0}ᶜ`, using `Filter.EventuallyEq.deriv_eq`), then `field_simp; ring`.

**2. `taylor_recursion`; `f(0) ≠ 0`; dimension one.** Compare the coefficients of the power series in the equation (`a = 0` is allowed in the recursion). The Taylor coefficients satisfy `a(n+1)α_{n+1} = (n(n+1)-ev)α_n+b²α_{n-2}`. If `α_0 = 0` all are zero, so `f = 0`. For two eigenfunctions `f`, `g`, the function `f(0)g-g(0)f` satisfies the equation and vanishes at 0, so it is 0.

**3. `quadratic`.** `W(z) = z²(f'(z)f(-z)+f'(-z)f(z)) - a f(z)f(-z)` is entire and its derivative is zero: `W' = 2z(…)+z²(f''(z)f(-z)-f''(-z)f(z)) - a(f'(z)f(-z)-f(z)f'(-z))`, and by the equation `z²f''(z) = (a-2z)f'(z)+(ev-b²z²)f(z)`, at `-z`: `z²f''(-z) = (a+2z)f'(-z)+(ev-b²z²)f(-z)`. So `W' = 0` and `W = W(0) = -af(0)²`.

**4. The functional equation.** Put `g = e^{a/(2z)}f`, `g̃(z) = g(-z)`, `g₊(z) = z^{-1}g(c₀/z)`, `g₋(z) = z^{-1}g(-c₀/z)`. All satisfy `z²y''+2zy'+(b²z²-a²/(4z²)-ev)y = 0` on `ℂ∖{0}` (1 and `z ↦ -z`). For two solutions `z²(y₁'y₂-y₁y₂')` has derivative zero, so it is constant on the connected set `ℂ∖{0}`; call it `⟨y₁,y₂⟩`.
 By 3, `⟨g,g̃⟩ = -af(0)²` (`g̃'(z) = -g'(-z)`; the exponentials cancel). By the substitution `w = c₀/z`, `⟨g₊,g₋⟩ = af(0)²/c₀ ≠ 0`: `z²(g₊'g₋-g₊g₋') = z²·z^{-2}·(-c₀/z²)(g'(w)g(-w)+g'(-w)g(w)) = -(c₀/z²)(-af(0)²/w²) = af(0)²/c₀`.
 The determinant with rows `(y_1,y_2,y_3)`, `(y_1,y_2,y_3)`, `(y_1',y_2',y_3')` is zero: `y₁⟨y₂,y₃⟩+y₂⟨y₃,y₁⟩+y₃⟨y₁,y₂⟩ = 0`. With `(g,g₊,g₋)`: `g = κ₊g₊+κ₋g₋`, `κ₊ = -⟨g₋,g⟩/⟨g₊,g₋⟩`, `κ₋ = -⟨g,g₊⟩/⟨g₊,g₋⟩`. Multiply by `z`: this is the functional equation `zg(z) = κ₊g(c₀/z)+κ₋g(-c₀/z)` (write `g` in terms of `f`; the exponentials as in 1).
 *Relation.* Apply it at `c₀/z` and `-c₀/z`: `(c₀/z)g(c₀/z) = κ₊g(z)+κ₋g(-z)`, `-(c₀/z)g(-c₀/z) = κ₊g(-z)+κ₋g(z)`. So `c₀g(z) = (c₀/z)(κ₊g(c₀/z)+κ₋g(-c₀/z)) = κ₊(κ₊g(z)+κ₋g(-z)) - κ₋(κ₊g(-z)+κ₋g(z)) = (κ₊²-κ₋²)g(z)`, and `g ≠ 0` somewhere.
 *`κ₋ ≠ 0`*: otherwise `e^{ibz}f(z) = κ₊z^{-1}e^{-a/(2z)}f(c₀/z) → 0` when `z → ∞`; it is entire, so `0` by Liouville, against `f ≠ 0`. The same for `κ₊`.

**5. `kappa_unique`.** `g₊`, `g₋` are linearly independent because `⟨g₊,g₋⟩ ≠ 0`.

**6. Scaling.** `f_k(z) = f(kz)`: `(𝓛_{a/k,bk}f_k)(z) = (𝓛_{a,b}f)(kz)`. `spectrumOp_eq`: `k = 1/b` for one inclusion, `k = b` for the other. (`a = 0` is allowed here.)

**7. `eq_mul_of_functionalEq`** (uniqueness for the functional equation; the Acta paper asks this for general `a`, `b` and proves it for `Φ` by a fixed point argument). `g = e^{a/(2z)}f`, `h = e^{a/(2z)}F`, `ι = c₀/z`: `zg(z) = κ₊g(ι)+κ₋g(-ι)`, `-zg(-z) = κ₊g(-ι)+κ₋g(ι)`, the same for `h` with the factor `σ`. `Δ(z) = f(z)F(-z)-f(-z)F(z) = g(z)h(-z)-g(-z)h(z)`, entire. Then
 `-z²Δ(z) = σ[(κ₊g(ι)+κ₋g(-ι))(κ₊h(-ι)+κ₋h(ι)) - (κ₊g(-ι)+κ₋g(ι))(κ₊h(ι)+κ₋h(-ι))] = σ(κ₊²-κ₋²)Δ(ι) = σc₀Δ(c₀/z)`. `Δ(0) = 0`, so `Δ(z) → 0` at infinity; Liouville: `Δ = 0`.
 By 3, at a zero `ζ` of `f`: `ζ²f'(ζ)f(-ζ) = -af(0)² ≠ 0`: the zeros of `f` are simple and not zeros of `f(-z)`, so `F` vanishes at them, `F = fG`, `G` entire, `G(-z) = G(z)`. The equation of `h = gG`: `zg(z)G(z) = σG(ι)zg(z)`, so `G(z) = σG(c₀/z)` for `z ≠ 0` (off the zeros of `f`, then by continuity).
 So `G` is bounded, constant `= k`, and `k = σk`.
**8. `thirdOrder`.** With `f(z)`, `g(z) = f(-z)`: `z²f'' = -(2z-a)f'-(b²z²-ev)f`, `z²g'' = -(2z+a)g'-(b²z²-ev)g`; differentiate once more, substitute in the derivatives of `fg` (identity linear in `fg, f'g, fg', f'g'`). Equivalent form: `(z²F)‴+(4b²z²-4ev-a²/z²)F'+(8b²z-4ev/z)F = 0`.

## Implementation notes
* `U₋` for `b` is `U₊` for `-b`, and `𝓛_{a,b}` depends on `b²` only.
* The bracket is `wr a u v = z² e^{a/z}(u'v - uv')` of the functions themselves (the Wronskian of `e^{a/(2z)}u`, `e^{a/(2z)}v` of the text).
* The relation `κ₊² - κ₋² = c₀` is a separate lemma for any constants with the functional equation; item 7 uses it directly (not `kappa_unique`).
