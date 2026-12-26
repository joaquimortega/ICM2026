# M13 `Kappa`: the condition `κ₊e^{iπ/4}+κ₋e^{-iπ/4} = 0`

**`kappa_condition`.** Scaling (`comp_mul` with `k = π/(2b)`) and division by `f(0)`: we may take `b = π/2`, `f(0) = 1`, `a > 0`; the new `a` is `2ab/π`, and the claim is `a = 1/(2𝒞₁)`, `f = Φ`.
1. *The constants.* `κ₊²-κ₋² = ia/π` (`functionalEq`, `kappa_unique`), and the condition gives `κ₋ = -iκ₊`. Put `κ₊ = κe^{iπ/4}`; then `κ₋ = κe^{-iπ/4}` and `2iκ² = ia/π`, `κ² = a/(2π) > 0`: `κ` is real, `κ ≠ 0`.
2. *`f` is real on `ℝ`.* (`ev` is not assumed real.) `f*(z) = conj f(conj z)` satisfies the functional equation with `(conj κ₋, conj κ₊) = (κ₊, κ₋)`. By `eq_mul_of_functionalEq` (`σ = 1`) `f* = kf`, `k = 1` at 0.
3. *The zeros alternate.* `ψ(z) = f(z)f(-z)`, real on `ℝ`. By `quadratic`, at a zero `ζ` of `f`: `ζ²f'(ζ)f(-ζ) = -a ≠ 0`. So `f(-ζ) ≠ 0` and the zeros of `ψ` are simple. For a positive zero `s` of `ψ`: if `f(s) = 0`, `ψ'(s) = -a/s² < 0`; if `f(-s) = 0`, `ψ'(s) = a/s² > 0`. The signs of `ψ'` at consecutive zeros alternate and at the first positive zero `ψ' < 0` (`ψ(0) = 1`).
   So the zeros of `f` are `(-1)^ns_n`, with `s_0 < s_1 < …` the positive zeros of `ψ` (infinitely many, by 4), and `ψ'(s_n) = -(-1)^na/s_n²`.
4. *Asymptotics.* `|ψ(z)| ≤ Ke^{π|Im z|}/|z|²` for `|z| ≥ 1`; `q(x) = xe^{a/(2x)}f(x) = 2κcos(πx/2-π/4)+O(1/|x|)`, and `q'(x) = -πκsin(πx/2-π/4)+O(1/|x|)` (Cauchy's estimate). So for `|j|` large `f` has exactly one zero near `3/2+2j` (intermediate value theorem; `q' ≠ 0` there), within `K/|j|`, and no other real zeros of large modulus. So `s_n = n+m+1/2+O(1/n)` with an integer `m`.
5. *`m = 1`.* Let `q = m-1`. If `q ≥ 0`: `t` = `q` points `e_i` in `(0,s_0)` followed by `s`, `P = ∏(1-z²/e_i²)`, `Q = ψP/zeroProd t`. If `q < 0`: `t_n = s_{n+|q|}`, `P = ∏_{i<|q|}(1-z²/s_i²)`, `Q = ψ/(P·zeroProd t)`. `t` is admissible. `Q` is entire without zeros (same simple zeros above and below). By 4 and `exists_le_norm_zeroProd`, `|Q| ≤ KN^{2q}` on `|z| = N`:
   for `q < 0` `Q → 0`, a contradiction with `Q(0) = 1`; for `q ≥ 0` `Q` is a polynomial without zeros, so `Q = 1`. If `q > 0`: `N²|ψ(N)| → 2κ² ≠ 0` (`|cos(πN/2-π/4)| = 1/√2`) and `|zeroProd t(N)| ≤ C/(1+N²)`, so `P(N)` is bounded, a contradiction. So `q = 0`, `s` is admissible and `ψ = zeroProd s`.
6. *End.* By 3 and `IsAdmissible.sineFormula_of_deriv` with `c = 2a`: `SineFormula s (2a)`; `SineFormula.signFormula`, `SignFormula.isExtremal`: `2a = 1/𝒞₁`. So `κ = ±1/(2√(π𝒞₁))`, and `f` satisfies the functional equation of `Φ` with `σ = ±1`. `eq_mul_of_functionalEq` (with `Φ` for `f` and `f` for `F`): `σ = -1` would give `f = 0`; so `f = Φ` (value at 0). `ev = -af'(0) = -aL`.
   (`deriv f z ≠ 0` in the hypothesis `hz` is redundant, by `quadratic`; it is in the survey, keep it. If the linter complains, use it.)

**`kappa_condition_twistedProd`**: `kappa_unique` and M06.1.
**`kappa_condition_iff_density`.** `x → +∞`: integrating by parts, `xf(x) = -i(g(1)e^{ix}-g(-1)e^{-ix})+O(1/x)`. The functional equation: `xf(x) = f(0)(κ₊e^{-ix}+κ₋e^{ix})+O(1/x)`. So `κ₋f(0) = -ig(1)`, `κ₊f(0) = ig(-1)`; the condition is `g(-1)e^{iπ/4} = g(1)e^{-iπ/4}`, i.e. `g(1) = ig(-1)`.

*Why there is no converse* (numerical, for the notebook): `a = π/(4𝒞₁)`, `b = 1`, second eigenvalue `1.72163715`: all zeros real and simple in `|z| < 20`, the condition fails.
**`kappa_condition_iff_series`.** `g = ∑i^mx_mP_m` in `kappa_condition_iff_density`: `g(1) = ∑i^mx_m`, `g(-1) = ∑(-i)^mx_m`. `i^m-i(-i)^m` is `(1-i)`, `-(1-i)`, `-(1-i)`, `(1-i)` for `m ≡ 0,1,2,3 mod 4`, that is `-(1-i)·(-1)^{⌊(m-1)/2⌋}`.

## Implementation notes

Differences between the document and the Lean proof (`HBFunction/Kappa.lean` and `HBFunction/Kappa/`).

* 4. `q'` is estimated with a bound of `f'` on the disc `|w| ≤ a/π` (compactness), not by Cauchy's estimate.
* 4. The zeros are located on the intervals `[N, N + 1)`, `N ≥ N₀`: exactly one of `q(x)`, `q(-x)` vanishes there, once (`exists_zeros_of_cosLike`).
* 5. In the case `q ≥ 0` the added points are `e_i = s_0 (i + 1)/(q + 1)`. The limit `N² |ψ(N)| → 2κ²` is taken along the multiples `N = 4j`.
