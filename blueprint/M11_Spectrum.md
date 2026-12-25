# M11 `Spectrum`: the eigenvalues of `𝓛_{a,b}`

By `spectrumOp_eq` take `b = 1` (`a ↦ ab`). `T = D+aB` on sequences: `(Tx)_m = -a m/(2m-1)x_{m-1}+m(m+1)x_m+a(m+1)/(2m+3)x_{m+1}` (`triMul`). `‖B‖ ≤ 2` (`m/(2m-1) ≤ 1`, `(m+1)/(2m+3) ≤ 1/2`).

**1. `diffOp_integral_exp`.** `z²(1-ξ²)e^{iξz} = -(1-ξ²)∂_ξ²e^{iξz}`; integrate by parts twice; the boundary terms of the second integration cancel with those of `2zf' = 2∫g ξ∂_ξe^{iξz}`. Result `((ξ²-1)g)''-2(ξg)' = ((ξ²-1)g')'`.

**2. `summable_of_triMul_eq`.** For `m` large `|m(m+1)-ev| ≥ m²/2`, and the row `m` gives `|x_m| ≤ (2|a|/m²)(|x_{m-1}|+|x_{m+1}|)`. With `s_m = sup_{j≥m}|x_j|`: `s_m ≤ (4|a|/m²)s_{m-1}`, faster than geometric. (`x ≠ 0` ⟹ `x_0 ≠ 0`: if `x_0 = 0`, the row 0 gives `x_1 = 0`, the row `m` gives `x_{m+1} = 0`, because `a(m+1)/(2m+3) ≠ 0`.)

**3a. `Legendre.lean`.** `P_m(ξ) = ∑_k(-1)^kC(m,k)C(m+k,m)((1-ξ)/2)^k` (`Polynomial.shiftedLegendre`). The differential equation and Bonnet's recursion are identities of the coefficients (or from Tau Ceti's compiled `RingTheory.Polynomial.Jacobi.{Basic,Derivative,Recurrence}`; the modules `…Legendre.*` and `…ShiftedLegendre.*` of Tau Ceti are **not compiled**, do not import them).
 `integral_legendreP`: for `m ≥ 1` integrate the differential equation. The bound: `C(m,k)C(m+k,m) ≤ 8^m`, `m^{k}2^m ≤ K_k2^m2^m…`; any constant is good.

**3b. `isEigenfunction_of_triMul_eq` (⇐).** `g = ∑i^mx_mP_m`: the series and its derivatives of orders 1, 2 converge uniformly on `[-1,1]` (2 and the bound). `((ξ²-1)g')'-iaξg = ev·g`: with `c_m = i^mx_m` the coefficient of `P_m` is `m(m+1)c_m-ia(m/(2m-1)c_{m-1}+(m+1)/(2m+3)c_{m+1}) = i^m(Tx)_m`
 (`-ia·i^{m-1} = -a i^m`, `-ia·i^{m+1} = a i^m`). `f̃(z) = ∫g e^{iξz}`: entire, `𝓛_{a,1}f̃ = ev f̃` by 1 (extend `g` to a `C²` function on `ℝ`, or prove 1 in the version `ContDiffOn … (Icc (-1) 1)`), and `f̃(0) = ∑c_m∫P_m = 2x_0 ≠ 0`. No orthogonality is needed.

**3c. ⇒ (`exists_legendre`, `mem_spectrumOp_iff`).** `F(z) = f(z)f(-z) = ∑u_nz^{2n}`. The third order equation (M05.8, `b = 1`) in the coefficients: `2n(2n+1)(2n+2)u_n+8nu_{n-1}-a²(2n+2)u_{n+1} = 4ev(2n+1)u_n`. So `x_n = (2n+1)(-a/2)^nu_n` satisfies `Tx = ev·x`; `x_0 = f(0)² ≠ 0`; `x ∈ ℓ²` because `F` is entire (`|u_n| ≤ KR^{-2n}`).
 (Remark at the end of Section 4.2 of the Acta paper.) By 3b `f̃` is an eigenfunction with the same eigenvalue, so `f = kf̃`, `k ≠ 0` (`IsEigenfunction.eq_mul`); replace `x` by `kx`.

**4. A holomorphic function whose zeros are the eigenvalues.** Fix `R`. Choose `N ≥ 1` with `N(N+1) ≥ R+8|a|+1`. For `|ev| < R` the equations of the rows `m ≥ N` with `x_{N-1} = 1` given have exactly one solution in `ℓ²(m ≥ N)`: `x_m = (a m/(2m-1)x_{m-1}-a(m+1)/(2m+3)x_{m+1})/(m(m+1)-ev)` is a contraction (constant `≤ 3|a|/(8|a|+1)`); it depends holomorphically on `ev`
 (locally uniform limit of the iterates). The rows `N-1,…,1` give `x_{N-2},…,x_0` (the coefficient `-a m/(2m-1)` is not zero), polynomial in `ev` and in `x_N`. The row 0 says `𝔽(ev) := -ev x_0+(a/3)x_1 = 0`. So for `|ev| < R`: `ev` is an eigenvalue iff `𝔽(ev) = 0` (an `ℓ²` eigenvector has `x_{N-1} ≠ 0`: else the tail is 0, then all rows give 0).
 `𝔽` is not identically 0: `T-ev` is injective for `ev = -(2|a|+1)`, `R > 2|a|+1` (`|m(m+1)-ev| ≥ |ev| > ‖aB‖`). So its zeros are finite in number in `|ev| ≤ R/2`. This gives the discreteness, and closedness (a set that is finite in each disc is closed).
**5. Asymptotics.** `β = 2|a|`. Each eigenvalue has distance `≤ β` to some `n(n+1)` (`‖(D-ev)x‖ = ‖aBx‖ ≤ β‖x‖`). Take `N ≥ 2β+2` with `K/N ≤ β+1`, `K/N² < 1`. For `n ≥ N`, in the disc `Δ_n: |ev-n(n+1)| ≤ β+1`, there is exactly one eigenvalue `λ_n`, and `|λ_n-n(n+1)| ≤ K/n`:
 let `x_n = 1` be given. The rows `m ≠ n` are `(m(m+1)-ev)x_m = -(aBx)_m`, `|m(m+1)-ev| ≥ 2n-β-1 ≥ n` for `m ≠ n`: a contraction in `ℓ²`, one solution `x(ev)`, with `|x_{n±1}| ≤ K/n`, holomorphic in `ev`, Lipschitz with constant `K/n²` (difference of two solutions). The row `n`: `ev = n(n+1)+(aBx(ev))_n =: Q_n(ev)`,
 `|Q_n(ev)-n(n+1)| ≤ K/n`, `Q_n` is a contraction of `Δ_n`: one fixed point. An eigenvector for `ev ∈ Δ_n` has `x_n ≠ 0` (else the other rows give 0). The discs are disjoint for `n ≥ N`, and contain all the eigenvalues with `|ev| ≥ R`. So `λ` is injective and the spectrum is infinite.

## Implementation notes

* Steps 1 and 3b: `g` is extended to a `C²` function on `ℝ` (the Legendre series converges on every `[-R, R]`, `‖P_m^{(k)}‖ ≤ K (16R)^m`).
* Step 3a uses only Mathlib's `Polynomial.shiftedLegendre`.
* Step 3c: `x ∈ ℓ²` follows from the absolute convergence of the Taylor series of `F` (`summable_norm_taylorCoeff0` of M10), in `summable_norm_evenCoeff`.
* Step 4: the contraction constant is `1/4`; the disc has radius `2|R|+2|a|+2`; `𝔽` is the row `0` of `tailSol`, and it does not vanish at `-(2|a|+1)` (`not_isMatrixEigenvalue_neg`).
* Step 5: `N = ⌈4|a|⌉ + 2`, the discs have radius `2|a|+1`, the row `n` is the fixed point equation of `discMap`, with `‖discMap ev - n(n+1)‖ ≤ 4|a|²/n` and Lipschitz constant `4|a|/n` (the document says `K/n²`, which is not needed).
* `asymptotic_isMatrixEigenvalue` holds for every `a` (the hypothesis `a ≠ 0` was removed).
