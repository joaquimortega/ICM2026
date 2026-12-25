# M06 `FunctionalEq`: (5.2) and Theorem 5.1

`a = 1/(2𝒞₁)`, `b = π/2`, `c₀ = ia/(2b) = i/(2π𝒞₁) = -1/(2πi𝒞₁)`. So `I a/(2bz) = -(1/(2πi𝒞₁z))`: **`κ₊` goes with `F(-1/(2πi𝒞₁z))`** and `κ₋` with `F(1/(2πi𝒞₁z))`. (5.2) is the functional equation of M05 with `κ₊ = κe^{iπ/4}`, `κ₋ = κe^{-iπ/4}`, `κ = 1/(2√(π𝒞₁))`.

**1. `Φ` satisfies (5.2).** M05 gives `κ_±` for `f = Φ`, with `κ₊²-κ₋² = c₀`.
 a. `Φ` is real on `ℝ`: take conjugates of the equation for real `z`: `Φ(±c₀/z)` are conjugate of each other. So `(conj κ₋, conj κ₊)` also satisfies the equation for real `z ≠ 0`, hence for all `z ≠ 0` (identity theorem), and `κ₋ = conj κ₊` by `kappa_unique`.
 b. At `z = τ_{2j}` (`Φ(τ_{2j}) = 0`): `0 = κ₊e^{-iπτ/2}Φ(c₀/τ)+κ₋e^{iπτ/2}Φ(-c₀/τ)`; `τ_{2j} = 2j+3/2-δ`, `δ → 0`, `Φ(±c₀/τ) → 1`. Multiply by `(-1)^j`, `j → ∞`: `κ₊e^{-3iπ/4}+κ₋e^{3iπ/4} = 0`, that is `κ₊e^{iπ/4}+κ₋e^{-iπ/4} = 0`. With a: `Re(κ₊e^{iπ/4}) = 0`, so `κ₊ = κe^{iπ/4}` with `κ` real, `κ₋ = κe^{-iπ/4}`.
 c. `κ₊²-κ₋² = 2iκ² = c₀ = i/(2π𝒞₁)`, so `κ² = 1/(4π𝒞₁)`.
 d. Sign: at `z = τ_{2j+1} = 2j+5/2-δ`: `τe^{a/(2τ)}Φ(τ) = κ₊e^{-iπτ/2}Φ(c₀/τ)+conj`, and `e^{-iπτ/2} ≈ (-1)^{j+1}e^{-iπ/4}`, so the right side times `(-1)^{j+1}` tends to `2κ`. The sign of `Φ(τ_{2j+1})` is `(-1)^{j+1}`: the positive zeros of `Φ` are `τ_0,τ_2,…`, simple; `τ_0,…,τ_{2j}` (`j+1` of them) are below
    `τ_{2j+1}` (from the product: the factors `1-τ_{2j+1}/τ_{2i}` are negative for `i ≤ j`, the others positive). So `2κ ≥ 0`, and `κ ≠ 0`.

**2. The converse**: `IsEigenfunction.eq_mul_of_functionalEq` (M05.7), `σ = 1`, `κ_± = κe^{±iπ/4}`.

**3. Theorem 5.1**: put together M02, M04.5, M04.6, and 1, 2.

## Implementation notes
* Items 1b and 1d use one limit (`tendsto_functionalEq_at_zeros`, at the points `τ_{2j+k}`, `k = 0, 1`).
* Item 1d: the sign of `Φ(τ_{2j+1})` is obtained from the partial products (`sign_twistedProd`).
