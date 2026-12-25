# M06 `FunctionalEq`: (5.2) and Theorem 5.1

`a = 1/(2𝒞₁)`, `b = π/2`, `c₀ = ia/(2b) = i/(2π𝒞₁) = -1/(2πi𝒞₁)`. So `I a/(2bz) = -(1/(2πi𝒞₁z))`: **`κ₊` goes with `F(-1/(2πi𝒞₁z))`** and `κ₋` with `F(1/(2πi𝒞₁z))`. (5.2) is the functional equation of M05 with `κ₊ = κe^{iπ/4}`, `κ₋ = κe^{-iπ/4}`, `κ = 1/(2√(π𝒞₁))`.

**1. `Φ` satisfies (5.2).** M05 gives `κ_±` for `f = Φ`, with `κ₊²-κ₋² = c₀`.
 a. `Φ` is real on `ℝ`: take conjugates of the equation for real `z`: `Φ(±c₀/z)` are conjugate of each other. So `(conj κ₋, conj κ₊)` also satisfies the equation for real `z ≠ 0`, hence for all `z ≠ 0` (identity theorem), and `κ₋ = conj κ₊` by `kappa_unique`.
 b. At `z = τ_{2j}` (`Φ(τ_{2j}) = 0`): `0 = κ₊e^{-iπτ/2}Φ(c₀/τ)+κ₋e^{iπτ/2}Φ(-c₀/τ)`; `τ_{2j} = 2j+3/2-δ`, `δ → 0`, `Φ(±c₀/τ) → 1`. Multiply by `(-1)^j`, `j → ∞`: `κ₊e^{-3iπ/4}+κ₋e^{3iπ/4} = 0`, that is `κ₊e^{iπ/4}+κ₋e^{-iπ/4} = 0`. With a: `Re(κ₊e^{iπ/4}) = 0`, so `κ₊ = κe^{iπ/4}` with `κ` real, `κ₋ = κe^{-iπ/4}`.
 c. `κ₊²-κ₋² = 2iκ² = c₀ = i/(2π𝒞₁)`, so `κ² = 1/(4π𝒞₁)`.
 d. Sign: at `z = τ_{2j+1} = 2j+5/2-δ`: `τe^{a/(2τ)}Φ(τ) = κ₊e^{-iπτ/2}Φ(c₀/τ)+conj`, and `e^{-iπτ/2} ≈ (-1)^{j+1}e^{-iπ/4}`, so the right side times `(-1)^{j+1}` tends to `2κ`. The sign of `Φ(τ_{2j+1})` is `(-1)^{j+1}`: the positive zeros of `Φ` are `τ_0,τ_2,…`, simple; `τ_0,…,τ_{2j}` (`j+1` of them) are below
    `τ_{2j+1}` (from the product: the factors `1-τ_{2j+1}/τ_{2i}` are negative for `i ≤ j`, the others positive). So `2κ ≥ 0`, and `κ ≠ 0`.

**2. The converse** (not the proof of the Acta paper). Let `F` be entire with (5.2), `g(z) = e^{a/(2z)}Φ(z)`, `h(z) = e^{a/(2z)}F(z)`, `ι = c₀/z`. Both satisfy `zy(z) = κ₊y(ι)+κ₋y(-ι)`, and at `-z`: `-zy(-z) = κ₊y(-ι)+κ₋y(ι)`. Let `Δ(z) = Φ(z)F(-z)-Φ(-z)F(z) = g(z)h(-z)-g(-z)h(z)`, entire. Then
 `-z²Δ(z) = (κ₊g(ι)+κ₋g(-ι))(κ₊h(-ι)+κ₋h(ι)) - (κ₊g(-ι)+κ₋g(ι))(κ₊h(ι)+κ₋h(-ι)) = (κ₊²-κ₋²)Δ(ι) = c₀Δ(c₀/z)`.
 `Δ(0) = 0`, so `Δ(z) = -c₀Δ(c₀/z)/z² → 0` when `z → ∞`; by Liouville `Δ = 0`: `Φ(z)F(-z) = Φ(-z)F(z)`.
 `Φ(z)` and `Φ(-z)` have no common zero, and the zeros of `Φ` are simple, so `F = ΦG` with `G` entire, and `G(-z) = G(z)` (where `ψ(z) ≠ 0`, then everywhere). In the equation for `h = gG`: `zg(z)G(z) = G(ι)(κ₊g(ι)+κ₋g(-ι)) = G(ι)zg(z)`, so `G(z) = G(c₀/z)` where `g(z) ≠ 0`, `z ≠ 0`, then for all `z ≠ 0`.
 So `G` is bounded outside the unit disc (`G(c₀/z)`, with `c₀/z` in a compact set), hence constant.

**3. Theorem 5.1**: put together M02, M04.5, M04.6, and 1, 2.
