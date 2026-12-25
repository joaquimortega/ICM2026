# M09 `ConstantFormula`: `1/𝒞₁ = 2+4∑(-1)^n(n+1/2-τ_n)`

`d_n = u_n-τ_n`, `ε_n = (-1)^(n+1)`, `y > 0`, `h_y(x) = y²x/(x²+y²)`.
1. The quadratic equation at `z = iy`, divided by `ψ(iy)`, and M02.6: `z²∑ε_n2τ_n/(τ_n²-z²) = (1/(2𝒞₁))(1-1/ψ(z))`. `ψ(iy) = ∏(1+y²/τ_n²) ≥ 1+y²/τ_0² → ∞`. So `∑_n(-1)^nh_y(τ_n) → 1/(4𝒞₁)` as `y → ∞` (conditional sums).
2. The same sum for `u_n`: `∑_nε_n2u_n/(u_n²-z²) = S_0(z)+S_0(-z)`, `S_0(z) = ∑1/(z-v_n) = (π/2)cot(π(z+1/2)/2)-1/(z+1/2)` (`hasSum_inv_sub_node`). `cot A+cot B = sin(A+B)/(sin A sin B)` with `A+B = π/2`, so the cotangents add up to `O(e^{-πy})` at `z = iy`; the rest is `-1/(1/2+z)-1/(1/2-z) = -1/(1/4+y²)`.
   So `z²·(…) → 1`, i.e. `-2∑ε_nh_y(u_n) → 1`, `∑(-1)^nh_y(u_n) → 1/2`.
3. So `∑_n(-1)^n(h_y(u_n)-h_y(τ_n)) → 1/2-1/(4𝒞₁)`. Termwise `h_y(u_n)-h_y(τ_n) → d_n` as `y → ∞`. Dominated convergence on the pairs: `b_n = h_y(u_n)-h_y(τ_n) = ∫_0^{d_n}h_y'(u_n-s)ds`; `|h_y'| ≤ 1`, `|h_y''(x)| ≤ 6/x`
   (`h_y' = y²(y²-x²)/(x²+y²)²`, `h_y'' = 2y²x(x²-3y²)/(x²+y²)³`). So `|b_n-b_{n+1}| ≤ |d_n-d_{n+1}|+d_n·6/(u_n-1) ≤ K/(n+1)²` by `node_sub_zero`, uniformly in `y`. Hence `∑(-1)^nd_n = 1/2-1/(4𝒞₁)` (conditional: `d_n → 0` monotone), i.e. `1/𝒞₁ = 2-4∑(-1)^nd_n = 2+4∑ε_nd_n`.

## Implementation notes

Differences of the final proof with this document.
* 3: `b_n-b_{n+1}` is bounded with mean value inequalities, not with the integral
  (`abs_kern_second_diff_le`); the constant is `7K/(n+1)²` (`abs_kern_pair_le`), with `τ_n > n+1`.
