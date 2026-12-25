# M08 `ZeroExpansion`: the power series of the zeros

**1. The density.** For `|x| < 1/2` let `y(x) = (1/π)artanh(sin πx)` (increasing, odd, onto `ℝ`) and `m(x) = Im(i/(kν(y(x)))) = Re ν/(k|ν|²)`, `m = 0` for `|x| ≥ 1/2`. Positive (`Re ν > 1/2`); even (`ν(-y) = conj ν(y)`); continuous at `±1/2` because `Im ν(y) = y - Im((2/π)β(ν)) → ±∞` (`H-id` is bounded on `Re z ≥ 1/2` by 11 and one value, or by 10), so `0 < m ≤ 1/(k|ν|) → 0`.

**2. The values of `H` on the curve.** `Γ = {w = i/(kν(y))}` in the upper half-plane. For `z = ν(y)`: `V = e^{iπ(1+iy)} = -r`, `r = e^{-πy}`, so `u = i(1+iV)/(1-iV) = i(1-ir)/(1+ir) = e^{i(π/2-2arctan r)}`. So `|u| = 1`, `H(w)` is real and `H(w) ≡ x mod 2` with `x = 1/2-(2/π)arctan r ∈ (-1/2,1/2)`, `sin πx = cos(2arctan r) = tanh πy`, so `y = y(x)`.
 *Exactly* `H(w) = x`: let `Re w > 0` (the case `Re w < 0` by `phase_neg`, `phase_conj`; `Re w = 0` means `y = 0`, `x = 0`, `ν(0)` real `< 1 < τ_0`, `w ∈ phaseDomain` imaginary, `H(w)` is imaginary and real, so 0). `|w| = 1/(k|ν|) ≤ 2/k ≤ 2/π`. `0 < Re H(w)`; if `Re w ≤ 1/2`, `Re H(w) < 1`; if not, `Re H(w) < Re w+1/2 < 3/2`. Since `H(w) ≡ x`, `|x| < 1/2`, mod 2: `H(w) = x`.
 So `Im w = m(H(w))` for `w ∈ Γ`.

**3. The domain.** `Ω = {w : Im w > 0, Re H(i/(kw)) < 1}` (`z = i/(kw)` has `Re z = Im w/(k|w|²) > 0`). Open; `Ω ⊆ phaseDomain`: if `Re w = 0`, `z` is real, `z < H(z) < 1 < τ_0`, so `|w| > 1/(kτ_0)`.
 On `Ω`: `0 < Re H(z) < 1`, `V = e^{iπH(z)}` has `Im V > 0`; `u = (i-V)/(1-iV)` (same as 4 of M07), `|u| < 1 ⟺ |V-i| < |V+i| ⟺ Im V > 0`. So `Im H(w) > 0` on `Ω`.
 Frontier of `Ω` ⊆ `ℝ ∪ Γ`: a frontier point with `Im w > 0` has `Re H(i/(kw)) = 1` by continuity, so `i/(kw) = ν(y)` (`exists_curve`).

**3b. `tendsto_im`.** For `Im s > 0`, `x = Re s+t Im s` gives `P(s) := (1/π)∫m(x)Im s/|s-x|²dx = (1/π)∫_ℝm(Re s+t Im s)/(1+t²)dt`. `m` is bounded and continuous, `∫dt/(1+t²) = π`: dominated convergence gives `P(s) → m(x₀)`, and `0 ≤ P ≤ max m`. At infinity: `P(s) ≤ (1/π)(max m)Im s/dist(s,[-1/2,1/2])² → 0`. The integral in the statement has imaginary part `-P`.

**4. The maximum principle.** `q(w) = E(H(w))-w`, `E = herglotz m`, holomorphic on `Ω` (`E` is holomorphic off `[-1/2,1/2]`, and `Im H(w) > 0`). `Im E(s) = Im s+P(s)`, `P(s) = (1/π)∫m(x)Im s/|s-x|²dx`; `tendsto_im`: `P(s) → m(x₀)` as `s → x₀`, `Im s > 0`. `P(s) ≤ max m`, `P(s) → 0` as `s → ∞`. So `P` extended by `m` to `ℝ` is continuous on the closed half-plane and tends to 0 at infinity: uniformly continuous.
 Limits of `Im q` at the frontier of `Ω`:
 - `w₀ ∈ ℝ∖{0}`: `H(w) → H(w₀)` real with `|H(w₀)| > 1/2` (`phase_ofReal`, `phase_neg`): `Im q → 0+m(H(w₀))-0 = 0`.
 - `w₀ ∈ Γ`: `H(w) → H(w₀) = x`, `Im q → m(x)-Im w₀ = 0`.
 - `w₀ = 0`: `z = i/(kw) → ∞`, `H(z)-z → 0`, `0 < Re H(z) < 1`, so `|Im H(z)| → ∞`, `V → 0` or `V → ∞`, `u → i` or `u → -i`: `Im H(w) → 0` and the distance of `H(w)` to `1/2+ℤ` tends to 0. `m = 0` on `1/2+ℤ` and `P` is uniformly continuous, so `P(H(w)) → 0`. `Im q → 0`.
 - `w → ∞`: `H(w)-w → 0`, `P(H(w)) → 0`.
 So `Im q = 0` on `Ω` (`im_eq_zero_of_tendsto_frontier`: for `ε > 0` the set `{z ∈ Ω : |Im q| ≥ ε}` is compact; if it is not empty, `|Im q|` has a maximum on `Ω`, so `Im q` is constant on the component by the maximum principle, or use `exp(±iq)` with `Complex.norm_eqOn…isPreconnected…`; the component has a frontier point or is unbounded, contradiction.
 In Lean the simplest is: `f = exp(-iq)`, `|f| = e^{Im q}`; Mathlib has `Complex.norm_le_of_forall_mem_frontier_norm_le` for bounded sets: apply it on `Ω ∩ ball 0 R` to the function on a slightly smaller open set `{Im q > ε}`: on its frontier `Im q = ε`, so `Im q ≤ ε` inside, a contradiction; this set is bounded and its closure is in `Ω`.)
 A holomorphic function with zero imaginary part has derivative 0.

**5. The identity on the positive half-line.** Let `w₀ > 0`, `0 < ε ≤ kw₀²/2`. The ray `w₀+iε+t`, `t ≥ 0`, is in `Ω`: `Re z = ε/(k|w|²) ≤ 1/2`, so `Re H(z) < 1` (M07.6). `q` is constant on it and tends to 0 at infinity (`E(s)-s → 0`, `H(w)-w → 0`), so `q(w₀+iε) = 0`. `ε → 0`: `H(w₀) > 1/2`, `E` is continuous there. So `E(H(w₀)) = w₀`.

**6. Theorem 5.4.** `a_{j+1} = (1/π)∫_{-1/2}^{1/2}x^jm(x)dx`, `a_0 = 0`. `a_{j+1} = 0` for `j` odd, `> 0` for `j` even.
 `τ_n = E(H(τ_n)) = E(u_n)`: `u_n-τ_n = (1/π)∫m(x)/(u_n-x)dx = ∑_ja_{j+1}u_n^{-(j+1)}` (`u_n > 1/2`, geometric series, uniformly convergent).
 *Convergence for `|z| ≤ 2`.* `H` maps `(0,∞)` continuously onto `(1/2,∞)` (`tendsto_phase_zero`, `H(w) > w`), so `E(s) > 0` for all `s > 1/2`: `∑_{j≤J}a_{j+1}s^{-(j+1)} ≤ (1/π)∫m/(s-x) = s-E(s) < s`; let `s → 1/2`: `∑_{j≤J}a_{j+1}2^{j+1} ≤ 1/2`.
 *Divergence for `|z| > 2`.* Take `1/|z| < r < 1/2`: `a_{2i+1} ≥ (1/π)r^{2i}∫_r^{1/2}m`, so `a_{2i+1}|z|^{2i+1}` does not tend to 0.

**7. `node_sub_zero`.** `ρ(x) = ∑a_mx^m`, `x_n = 1/u_n ∈ (0,2/3]`: `ρ > 0`, strictly increasing (`a_1 > 0`), `ρ(x) ≤ x·∑a_m`, and `ρ(x)-ρ(x') ≤ (x-x')∑ma_m(2/3)^{m-1}`, `x_n-x_{n+1} = 1/(u_nu_{n+1}) ≤ 1/u_n²`.

**8. `zeroExpansion_coeff_mem` (module `ZeroCoefficients`).** `K = ℚ(π²,𝒞₁,L)`. (i) `a` is determined by its hypothesis (identity theorem for the power series at the points `1/u_n → 0`; it converges at `2/3`), so it is the `a` of Theorem 5.4, and `H(E(s)) = s` for `s > 1/2` (`E(H(w)) = w` and `H` is onto `(1/2,∞)`), `E(s) = s-ρ(1/s)`.
 (ii) For `w` large `(2/π)β(w) = B(1/w)`, `B(ω) = ∑_jb_jω^{2j+1}`, `b_j = (2/π)(-1)^jS_{2j+1}/((2j+1)k^{2j+1})`, `S_m = ∑_n(-1)^nτ_n^{-m}` (0-based, conditional for `m = 1`; exchange the sums on pairs). `(2/π)k^{-(2j+1)} = 2/((2𝒞₁)^{2j+1}(π²)^{j+1}) ∈ K`.
 `S_m ∈ K` for `m` odd: `T_m = ∑_nz_n^{-m}` (`z_n = (-1)^nτ_n`; `T_m = S_m` for `m` odd) satisfy `Φ' = -Φ∑_{m≥1}T_mz^{m-1}` (M02.4), and the Taylor coefficients of `Φ` are in `ℚ[𝒞₁,L,π²]` (the recursion M04.8 has only `π²`), so `T_m ∈ K` by induction.
 (iii) `H(E(s)) = s` with `x = 1/s`, `ω(x) = 1/E(s) = x/(1-xρ(x))`: `ρ(x) = B(ω(x))` near 0, an identity of analytic functions, so of their power series: `R = B∘(X·U)`, `U = (1-XR)^{-1}`. The coefficient of `X^m` on the right is a polynomial over `ℚ` in `b_j` (`2j+1 ≤ m`) and the coefficients of `R` of order `≤ m-2`. Strong induction on `m`.

## Implementation notes

Differences of the final proof with this document.
* 3b: `P` is defined in the whole plane as `(1/π)∫m(Re s + t Im s)/(1+t²)dt` (`poisson`), so no extension and no
  uniform continuity are needed: at `0` one uses that the level sets `{P ≥ ε, Im s ≥ 0}` are compact and that
  `e^{2πis}+1` does not vanish on them.
* 4: the maximum principle is proved with the maximum of `Im q` on the compact set `{Im q ≥ ε}` and a clopen
  argument (`im_eq_zero_of_tendsto_frontier`).
* 7: `node_sub_zero` comes from the integral formula `u_n-τ_n = (1/π)∫m(x)/(u_n-x)dx`, not from the power series;
  `K = (9/4)(1/π)∫m`. The bound `τ_n > n+1` is `add_one_lt_tau`.
* 8: the identity theorem is applied to `ρ(x_n) = B(x_n/(1-x_nρ(x_n)))` at `x_n = 1/u_n`; `E`, the moments and
  the composition of formal power series are not used. The coefficient of order `m` is obtained after truncating
  `ρ` at the order `m` and multiplying by `(1-xρ(x))^m`; it is enough that `a` satisfies the expansion at the `u_n`.
* Name changed: `one_lt_zero` is `one_lt_tau_zero`.
