# Uniform `2`-Indivisibility in the Tame Kernel `K₂ᵀ(E_u)` Across `u ≡ 4 (mod 8)`

On the split `2`-torsion elliptic curve family

$$E_u : y^2 = x(x + 1)(x + u^2) = x^3 + (u^2 + 1)x^2 + u^2 x \quad \text{over } \mathbb{Q},$$

Dummigan, Golyshev, de Jeu, and Kerr, *The `2`-part of the Bloch–Kato conjecture, and
indivisibility results, for `K₂` of some elliptic curves*
([arXiv:2605.11100v1](https://arxiv.org/abs/2605.11100), Theorem 1, Proposition 10.7,
Theorem 10.8, Corollary 10.9, and Remark 10.10, May 2026) constructed the `4`-torsion-supported
tame-kernel symbol

$$\alpha_u = \{v_u, w_u\} + \{-1, h_u\} \in K_2^T(E_u) \subset K_2^M(\mathbb{Q}(E_u))$$

and bounded its `2`-divisibility modulo torsion for positive integers `u ≡ 4 (mod 8)` by `2^{m_u}`
where `m_u = min_{q ∣ (u + 1) prime} v_2(q - 1) ∈ {1, 2}`. Whenever every prime divisor
`q ∣ (u + 1)` satisfies `q ≡ 1 (mod 4)` (`u = 4, 12, 28, 36, 52, 60, 84, 100, 108, 228, …`),
specialization along `ψ_1 = (i_Q^* - i_P^*) mod 2` lands in `{-1, u + 1} ∈ 2 K_2(ℚ)`, leaving
`m_u = 2` in Theorem 1(2) and Corollary 10.9.

This package specifies the `K₂ᵀ`-level sharpening eliminating `m_u = 2` across all `u ≡ 4 (mod 8)`:

- `Statement.lean` defines genuine Milnor `K₂` (`MilnorK2 F`) of any field `F`, lifts
  `TruthMines.Core.Geometry.EtaleMotives.DiscreteTame.symbol` to `tameSymbolHom` via
  `DiscreteTame.symbol_mul_left`, `DiscreteTame.symbol_mul_right`, and
  `DiscreteTame.symbol_steinberg`, defines `E_u` (`curveEu`), `α_u` (`alphaSymbol`), and the
  closed-point DVR tame kernel `K₂ᵀ(E_u)` (`TameKernelK2`), and states
  `Claim.elliptic_k2_tameKernel_two_indivisibility_mod8`: for every `u ∈ ℤ` with
  `u ≡ 4 (mod 8)`, `E_u` is elliptic, `α_u ∈ K₂ᵀ(E_u)`, and `α_u ∉ 2 K₂ᵀ(E_u) + K₂ᵀ(E_u)_tor`
  (note that this `K₂ᵀ`-level statement follows from `2`-adic regulator indivisibility in
  `H¹(ℚ, H¹_ét(E_{u,ℚ̄}, ℤ_2(2)))_tf`, which is the stronger invariant controlling `ι_{u, 2} = 1`).

## Merkurjev–Suslin-Free Cohomological Proof Blueprint

1. **Negative-`u` Reduction & Regulator Target (`Proposition 10.7`)**: Using `w_{-u} = w_u⁻¹` and
   `h_u · h_{-u} = x + 1`, we have `α_u + α_{-u} = {-1, x + 1}` (`Remark 10.3`), whose image in
   `H¹(ℚ, T_2(2))` is `2`-torsion (`t_2`), reducing `u < 0` to `u > 0` and annihilating all
   constant `K_2(ℚ)` torsion in `H¹(ℚ, T_2(2))_tf`.
2. **Torsion Elimination for `u > 0`**: For `u > 0, u ≡ 4 (mod 8)`, `u² - 1 > 0` satisfies
   `u² - 1 ≡ 3 (mod 4)` and hence admits an odd prime divisor `p_0 ≡ 3 (mod 4)` of odd valuation,
   making `ψ_1(t_1) = {-1, -1}` and `ψ_1(t_2) = {-1, 1 - u²}` linearly independent mod `2`;
   normalizing at `P = (0, 0)` (`i_P^*(α_u) = 0`) lifts `2`-divisibility in `H¹(ℚ, T_2(2))_tf` to
   `c_u = 2 w ∈ 2 H²_cont(E_u, ℤ_2(2))`.
3. **Steinberg Dichotomy & Bockstein Half-Invariance (`No Merkurjev–Suslin Required`)**:
   From `α_u = {d, x} + 2 γ_u^0` (`d = u + 1`), generic pullback forces `(d, x) = 0 ∈ Br(ℚ(E_u))[2]`
   (ruling out `(d, x) ≠ 0` with zero torsion ambiguity). When `x = A² - d B²`, `α_u = 2 γ_u` gives
   `τ_F := h_{2, F}(γ_u) - j_η^*(w) ∈ H²_cont(F, ℤ_2(2))[2]`. By Jannsen's Bockstein sequence for
   `0 → ℤ_2(2) → ℤ_2(2) → μ_2^⊗2 → 0` and Hilbert's Theorem 90, `τ_F = h_{2, F}({-1, f})` for
   some `f ∈ Fˣ`. Injectivity of `μ_2 → H¹_cont(κ(P), ℤ_2(1))[2]` over every number field `κ(P)`
   forces `D(γ_u) ≡ div(f) (mod 2 Div(E_u))`, contradicting `[D(γ_u) - (deg D(γ_u))[O]] = [S_u] ≠ 0`
   in `Pic⁰(E_u)/2 ≃ E_u(ℚ)/2 E_u(ℚ)` (`TwoDescent.IsSplitModel`, `ChowKummerClass`).
