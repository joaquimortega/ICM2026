# M02 `TwistedProduct`: the products `Φ_t`, `ψ_t` of an admissible sequence

Notation: `u_n = node n = n + 3/2`, `d_n = u_n - t_n` (in `ℓ²`), `ε_n = (-1)^(n+1)`, `z_n = (-1)^n t_n`, so `1 + ε_n z/t_n = 1 - z/z_n`. `t` is strictly increasing and `t_0 > 0`.

1. **Growth.** `d ∈ ℓ²` ⟹ `d_n → 0` ⟹ `t_n = u_n - d_n → ∞`; `t_n ≥ u_n - ‖d‖_∞`, and `t_n ≥ t_0 > 0`, so `t_n ≥ c(n+1)` for some `c > 0` (large `n`: `t_n ≥ u_n/2`; finitely many others).
2. **Pairs.** For `j : ℕ` put `P_j(z) = (1 - z/t_{2j})(1 + z/t_{2j+1}) = 1 - z (t_{2j+1}-t_{2j})/(t_{2j}t_{2j+1}) - z²/(t_{2j}t_{2j+1})`. Since `t_{2j+1}-t_{2j}` is bounded (it is `1 + d_{2j} - d_{2j+1}`), `|P_j(z) - 1| ≤ K_R/(j+1)²` for `|z| ≤ R`.
   So `∏ P_j` converges locally uniformly (Mathlib `HasProdLocallyUniformlyOn`, `Summable.hasProdLocallyUniformlyOn…_nat_one_add` or similar) to an entire function. The partial product of order `2N` of the `1 + ε_n z/t_n` is `∏_{j<N} P_j`; the one of order `2N+1` has one more
   factor, which tends to 1. Hence `HasProd … (conditional ℕ)`, and `twistedProd t z = ∏' j, P_j z`. Entire.
   The same with sums: `∑ ε_n/t_n`: pairs `-1/t_{2j}+1/t_{2j+1} = -(t_{2j+1}-t_{2j})/(t_{2j}t_{2j+1})`.
   Prove once a general lemma: if `∑_j (f(2j)+f(2j+1))` is summable with sum `s` and `f n → 0`, then `HasSum f s (conditional ℕ)`; the same for products (`∏` of pairs, `f n → 1`).
3. **Zeros.** For `|z| ≤ R` split `Φ = (∏_{j<J} P_j)·Q_J`, `Q_J = ∏_{j≥J} P_j ≠ 0` on `|z| ≤ R` for `J` large (`∑_{j≥J}|P_j-1| < 1/2`; or Mathlib's `tprod_one_add_ne_zero_of_summable`). So `Φ(z)=0` iff some factor is zero, i.e. `z = z_n`; the `z_n` are different (the
   signs and `t` strictly increasing, positive), so the zeros are simple: the derivative at `z_n` is `-1/z_n` times the product of the others.
4. (`P_j → 1`, `P_j' = O(1/j²)`: the quotients `P_j'/P_j` are summable.) **`Φ'(0) = L_t(1)`** and the **logarithmic derivative**: `logDeriv_tprod_eq_tsum` for the `P_j` gives `Φ'/Φ = ∑_j P_j'/P_j`, `P_j'/P_j = 1/(z-z_{2j})+1/(z-z_{2j+1})`, and by item 2 for sums `= ∑_n 1/(z-z_n)` in the order of `ℕ` (the terms tend to 0). At `z = 0`: `1/(0 - z_n) = ε_n/t_n`.
5. **`ψ_t(z) = Φ(z)Φ(-z)`**: the partial products satisfy `∏(1+ε_nz/t_n)(1-ε_nz/t_n) = ∏(1-z²/t_n²)`; the last product converges absolutely since `∑1/t_n² < ∞`. `HasForm`, `IsZeroSeq` follow. The exponentials of `A_t(z)A_t(-z)` cancel (also at `z = 0`, where Lean has `1/0 = 0`).
6. **`Θ_t`**: from item 4, `Φ'(z)/Φ(z) + Φ'(-z)/Φ(-z) = ∑_n (1/(z-z_n) + 1/(-z-z_n))`, and `1/(z-z_n)+1/(-z-z_n) = ε_n (1/(t_n-z)+1/(t_n+z))` (check: `n` even, `z_n = t_n`: `-(1/(t_n-z)+1/(t_n+z))`). With `A' /A = Φ'/Φ - 1/(4𝒞₁z²)` (`z ≠ 0`; `𝒞₁ ≠ 0` is
   `pointConst_pos`), the two exponential terms add up to `-1/(2𝒞₁z²)`; times `z/2` it is `-1/(4𝒞₁z)`. This is `theta_eq`.
7. **Comparison with the cosine.** `cos πz/(1-4z²) = ∏_n (1 - z²/u_n²)` (Euler's product for the cosine without its first factor `1 - 4z²`; Tau Ceti `EulerCosineProd`: `Complex.hasProd_euler_cos_prod`, with factors `1-4z²/(2j+1)²`, `j = n+1`). For `z` not a node,
   `(1-z²/t_n²)/(1-z²/u_n²) = (u_n²/t_n²)(1+e_n(z))`, `e_n(z) = (t_n²-u_n²)/(u_n²-z²)`, `|t_n²-u_n²| ≤ K|d_n|u_n`. `∏ u_n²/t_n²` converges absolutely to a positive number (`∑|d_n|/u_n < ∞` by Cauchy–Schwarz).
   Since `|u_n²-z²| = |u_n-z||u_n+z|`:
   - if `|z| = N` integer: `|u_n - z| ≥ |u_n - N| ≥ 1/2`, `|u_n+z| ≥` … use `|u_n²-z²| ≥ |u_n²-N²| = |u_n-N|(u_n+N)`. So `|e_n| ≤ K|d_n|/|u_n-N|`.
   - if `Im z = 1`, `z = x + i`: `|u_n-|x|\,|` : `|u_n²-z²| ≥ max(1,|u_n-|x||)·u_n` (one of the factors `|u_n∓z|` has modulus `≥ u_n`, the other `≥ max(1, |u_n-|x||)`). So `|e_n| ≤ K|d_n|/max(1,|u_n-|x||)`.
   In both cases `∑_n|e_n| ≤ K‖d‖₂ (∑ 1/…²)^{1/2} ≤ K'`, uniformly.
8. **Upper bound, type, `PW¹`.** The public theorems of `HormanderBernhardsson/Product.lean` (`hasForm_zeroProd`, `exists_norm_zeroProd_le`, `zeroProd_mem_PW`) are for `t' = node - δ` with `δ ∈ ℓ²`, `|δ_n| ≤ 1/4`; the other lemmas there are private. Take `n₀` with `|d_n| ≤ 1/4` for `n ≥ n₀`; `δ_n = d_n` for `n ≥ n₀`, `δ_n = 0` before. Then for all `z`
   `ψ_t(z)·∏_{n<n₀}(1-z²/u_n²) = ψ_{t'}(z)·∏_{n<n₀}(1-z²/t_n²)`. For `|z| ≥ R₀` the quotient of the two finite products is bounded, so `|ψ_t| ≤ K|ψ_{t'}|` there; on `|z| ≤ R₀` `ψ_t` is continuous. This gives `|ψ_t(x)| ≤ K/(1+x²)`, type `≤ π` and `ψ_t ∈ PW 1`. (No Phragmén–Lindelöf; item 7 is needed only for 10, on `|z| = N`.)
9. (Removed.)
10. **Lower bound on `|z| = N`.** `|e_n| ≤ 1/2` for all `n` if `N ≥ N₀`: where `|u_n-N| ≥ √N` the bound is `K‖d‖_∞/√N`; elsewhere `n ≥ N - √N - 2` is large and `|e_n| ≤ 2K|d_n|` is small. `|1+e| ≥ 1-|e| ≥ e^{-2|e|}` for `|e| ≤ 1/2`, so the product of the `1+e_n` is `≥ e^{-2K'}`.
    And `|cos πz| ≥ c e^{π|Im z|}` on `|z| = N`, `N ≥ 1`: `|cos π(x+iy)|² = cos²πx + sinh²πy`. If `|y| ≥ 1/4`: `sinh π|y| ≥ c e^{π|y|}`. If `|y| ≤ 1/4`: `N - |x| = y²/(N+|x|) ≤ 1/16`, so `|cos πx| ≥ cos(π/16) ≥ 1/2`. Finally `|1-4z²| ≤ 5N²`.

## Implementation notes
* The module is in two files: `TwistedProduct/Basic.lean` (items 1–6) and `TwistedProduct.lean` (items 8 and 10).
* Item 3: `tprod_one_add_ne_zero_of_summable` is applied to the product of the pairs, without splitting off a tail.
* Item 7: `∏ u_n²/t_n²` is not used; each factor is bounded below by `exp(-2(d_n² + 1/u_n²))`, and `∑|e_n|` is bounded with `ab ≤ (a²+b²)/2` instead of Cauchy–Schwarz. The line `Im z = 1` is not needed (item 9 was removed).
* Item 10: `|e_n| ≤ 1/2` is obtained by separating the finitely many `n` where `|d_n|` is not small (not by the size of `|u_n - N|` against `√N`).
