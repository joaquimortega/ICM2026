# M07 `ZeroPhase`: the phase `H`

`k = invConst = 2π𝒞₁`, `K = kτ_0`, `β = phaseSum τ`, `H(z) = z + (2/π)β(z)`, `β(z) = ∑_n(-1)^n arctan(1/(kzτ_n))` (0-based). `arctan` is `Complex.arctan w = -(i/2) log((1+iw)/(1-iw))`, holomorphic off `{Re w = 0, |Im w| ≥ 1}`. `phaseDomain`: exactly the `z` for which all the `1/(kzτ_n)` avoid that set.
Numbers: `𝒞₁ ≥ 1/2` (power trick: `𝒞₂/2 ≤ 𝒞₁/1`, `𝒞₂ = 1`; or `pointConst_nat_mul_le` with `k = 2`, `p = 1`), `|τ_n-u_n| ≤ 0.13`, so `τ_0 ≥ 1.37`, `τ_1 > 2`, `k ≥ π`, `K ≥ 4.3`.

**1. Convergence, holomorphy.** Pairs `(2j,2j+1)`: for `z` in a compact subset of the domain and `j` large, `|arctan(1/(kzτ_{2j}))-arctan(1/(kzτ_{2j+1}))| ≤ 2|1/(kz)|(1/τ_{2j}-1/τ_{2j+1}) ≤ K'/(j+1)²`. Locally uniform convergence of holomorphic functions (`differentiableOn_tsum_of_summable_norm` for the pairs). Use the lemma on pairs of M02.2.
`phase_neg`, `phase_conj`: termwise, for `z ∈ phaseDomain` (`arctan(-w) = -arctan w` only off the cut: for real `|y| > 1`, `arctan(iy)+arctan(-iy) = π`; Mathlib has no `Complex.arctan_neg`; conjugation: `log conj` off the cut).

**2. `exp_phase`.** `e^{2i arctan w} = (1+iw)/(1-iw)`. With `ζ = i/(kz)`: `i/(kzτ_n) = ζ/τ_n`. So `e^{2iβ(z)} = lim ∏_n((1+ζ/τ_n)/(1-ζ/τ_n))^{(-1)^n} = ∏_n(1+(-1)^nζ/τ_n)/(1-(-1)^nζ/τ_n) = Φ(-ζ)/Φ(ζ)`. `Φ(±ζ) ≠ 0` for `z ∈ phaseDomain`: `ζ` real means `z = iy`, `ζ = 1/(ky)`, `|ζ| < τ_0`.

**3. `twistedProd_mul_exp_eq`.** (5.2) at `w`, `c₀ = i/k = -1/(2πi𝒞₁)`: `2√(π𝒞₁)we^{1/(4𝒞₁w)}Φ(w) = e^{iπ/4-iπw/2}Φ(c₀/w)+e^{-iπ/4+iπw/2}Φ(-c₀/w) = e^{iπ/4-iπw/2}Φ(c₀/w)[1-iu]`, `u = e^{iπw}Φ(-c₀/w)/Φ(c₀/w) = e^{iπH(w)}`. At `-w`: `… = e^{-iπ/4-iπw/2}Φ(c₀/w)[1+iu]`.

**4. `exp_phase_mul`.** `w = i/(kz)`, so `z = i/(kw)`. By 2, `V := e^{iπH(z)} = e^{iπz}Φ(-w)/Φ(w)`, and by 3 `Φ(-w)/Φ(w) = -e^{1/(2𝒞₁w)}e^{-iπ/2}(1+iu)/(1-iu) = ie^{1/(2𝒞₁w)}(1+iu)/(1-iu)`; `e^{iπz} = e^{-π/(kw)} = e^{-1/(2𝒞₁w)}`. So `V(1-iu) = i(1+iu)`. (`Φ(w) ≠ 0` because `z ∈ phaseDomain`.)
 Inverse: `u(1-iV) = i(1+iV)`.

**5. `phaseSum_re_mem`.** `Re z > 0`. `h(s) = Re arctan(1/(sz))`, `s > 0`: `h'(s) = -Re(z/(1+s²z²)) = -Re(1/(1/z+s²z)) < 0`, `h → 0`. So the series of the real parts is alternating with decreasing terms: `0 < Re β(z) < h(kτ_0)` (strict, from the first two pairs). And `h(kτ_0) ≤ arctan(1/(K Re z))`:
 with `Z = Kz = X+iY`, `X > 0`: `Re arctan(1/Z) = π/2 - Re arctan Z`, `Re arctan Z = ½(arg(1-Y+iX)+arg(1+Y+iX))`, an even function of `Y` with derivative `½(X/((1-Y)²+X²)-X/((1+Y)²+X²)) ≥ 0` for `Y ≥ 0`; so it is at least its value `arctan X` at `Y = 0`.
 (Alternative without `arg`: `Re arctan(1/Z)` as a function of `Y` has derivative `Im(1/(1+Z²))·…`; choose what is easiest.)
 `phase_re_pos`: immediate.

**6. `phase_re_lt_one`.** `0 < x = Re z ≤ 1/2`. Need `x+(2/π)arctan(1/(Kx)) < 1`, that is `arctan(Kx) > πx/2`. `arctan` is concave on `[0,∞)`: `arctan(Kx) = arctan(2x·K/2) ≥ 2x·arctan(K/2) > 2x·π/4` since `K > 2`.
**7. `phase_re_lt_add`.** `x ≥ 1/2`: `(2/π)arctan(1/(Kx)) ≤ (2/π)arctan(2/K) < (2/π)(π/4)`.

**8. `phase_zero`.** `w = τ_n`. `n` even: `Φ(w) = 0`, so `iu = 1`, `u = -i`, `πH(w) ≡ -π/2 mod 2π`, `H(w) ≡ 3/2 mod 2`; `u_n = n+3/2 ≡ 3/2`. `n` odd: `Φ(-w) = 0`, `u = i`, `H(w) ≡ 1/2 ≡ u_n mod 2`. `H(w)` is real and `|H(w)-u_n| ≤ 0.13+1 < 2` (5). So equal.

**9. `phase_ofReal`, `tendsto_phase_zero`.** For `w ≥ 1/2`: `H(w) > w ≥ 1/2`. For `0 < w < 1/2 < τ_0`: `z = i/(kw) ∈ phaseDomain`, and `0 < H(w) < 1` (6). `V = e^{-1/(2𝒞₁w)}Φ(-w)/Φ(w) > 0` (all the factors `1±w/τ_n` are positive). With `iu = e^{iθ}`, `θ = π(H(w)+1/2) ∈ (π/2,3π/2)`: `V = i(1+e^{iθ})/(1-e^{iθ}) = -cot(θ/2)`.
 `V > 0` gives `θ/2 > π/2`, `H(w) > 1/2`. When `w → 0⁺`, `V → 0`, so `cot(θ/2) → 0`, `θ → π`, `H(w) → 1/2`.

**10. `tendsto_phase_sub`.** For `|z| ≥ 2/(kτ_0)·…` large, `|arctan a - arctan b| ≤ 2|a-b|` for `|a|,|b| ≤ 1/2`, so `|β(z)| ≤ (2/(k|z|))∑_j(1/τ_{2j}-1/τ_{2j+1}) → 0`.

**11. `norm_phase_sub_le`.** On the convex set `Re z ≥ 1/2` it is enough that `(2/π)|β'(z)| ≤ 9/10`. `β'(z) = ∑_n(-1)^n g(kτ_n)`, `g(s) = d/dz arctan(1/(sz)) = -s/(1+s²z²)`. Pairs: `|β'(z)| ≤ ∑_j|g(kτ_{2j})-g(kτ_{2j+1})| ≤ ∫_K^∞|g'(s)|ds`, `g'(s) = -(1-s²z²)/(1+s²z²)²`, `|g'| ≤ (1+s²|z|²)/|1+s²z²|²`.
 With `σ = sx`, `e = s²y²`: `|1+s²z²|² = (1+σ²)²+e²+2e(σ²-1)` and `s²|z|² = σ²+e`. If `σ² ≥ 3`: `(1+σ²+e)(1+σ²) ≤ (1+σ²)²+e²+2e(σ²-1)` (it says `3-σ² ≤ e` after dividing by `e`). So `|g'| ≤ 1/(1+σ²) ≤ 1/(1+s²/4)`; here `σ ≥ K/2 ≥ 2.15`, `σ² ≥ 4.6`.
 `∫_K^∞ds/(1+s²/4) = 2 arctan(2/K) ≤ 4/K ≤ 0.94`, times `2/π`: `≤ 0.6`.

**12. `exists_curve`.** For real `y`, `T_y(z) = 1+iy-(H(z)-z)` maps `{Re z ≥ 1/2}` into `{1/2 < Re z < 1}` (5, 7) and is a contraction (11): one fixed point `ν(y)`. Continuity: `|ν(y)-ν(y')| ≤ 10|y-y'|`. Uniqueness in `Re z > 0`: `Re H(z) = 1` excludes `Re z ≤ 1/2` (6). Conjugation: `phase_conj` and uniqueness.

## Implementation notes

Differences of the final proof with this document.
* 2: that `Φ` is positive at real points of `(-τ_0, τ_0)` is `exists_twistedProd_pos`.
* 5: `Re arctan(1/Z) = (π/2 - arctan((|Z|²-1)/(2 Re Z)))/2` (`re_arctan_one_div`); it gives both the
  monotonicity in `s` and the bound `arctan(1/(K Re z))`. The strict bounds of the alternating series come from
  Mathlib's partial sum bounds (`alternating_mem_Ioo`).
* 11: no integral. The bound is for the partial sums of even order, with `|g'| ≤ 1/(1+s²/4)` compared with the
  derivative of `2 arctan(s/2)` (`norm_kernel_sub_le`, `norm_partialSum_sub_le`).
* Added: `tendsto_phase_cobounded` (`H(z) → ∞`), `le_tau_zero` (`τ_0 ≥ 1.37`) and
  `hasSum_alternating_of_pairs` (also used in M09).
* Names changed: `offCut` is `cayley_mem_slitPlane`,
  `tendsto_term` is `tendsto_arctan_div`, `summable_pairs` is `summable_arctan_pairs`.
