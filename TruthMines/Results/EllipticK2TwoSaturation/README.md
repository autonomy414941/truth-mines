# Uniform `2`-Indivisibility in the Tame Kernel `K₂ᵀ(E_u)` Across `u ≡ 4 (mod 8)`

On the split `2`-torsion elliptic curve family

$$E_u : y^2 = x(x + 1)(x + u^2) = x^3 + (u^2 + 1)x^2 + u^2 x \quad \text{over } \mathbb{Q},$$

Dummigan, Golyshev, de Jeu, and Kerr ([arXiv:2605.11100v1](https://arxiv.org/abs/2605.11100),
Theorem 1(2), Theorem 10.7(1), Corollary 10.8, Proposition 12.3, and Tables 13.1/13.6/13.7,
May 2026) constructed the `4`-torsion-supported tame-kernel symbol

$$\alpha_u = \{v_u, w_u\} + \{-1, h_u\} \in K_2^T(E_u) \subset K_2^M(\mathbb{Q}(E_u))$$

and bounded its `2`-divisibility modulo torsion by `2^{m_u}` with `m_u ∈ {1, 2}`, leaving
`m_u = 2` (`ι_{u, 2} ∈ {1, 2}`, marked `1+` in Tables 13.1, 13.6, and 13.7) whenever `u > 0` and
`u + 1 = a² + b²` is a sum of two integer squares (because specialization along `i_Q^* - i_P^*`
lands in `{-1, u + 1} ∈ 2 K_2(\mathbb{Q})`).

This package specifies (and blueprints for `Solution.lean`) the unconditional elimination of the
`m_u = 2` exception across the entire infinite congruence class `u ≡ 4 (mod 8)`:

- `Statement.lean` defines genuine Milnor `K₂` (`MilnorK2 F`) of any field `F`, lifts
  `TruthMines.Core.Geometry.EtaleMotives.DiscreteTame.symbol` to `tameSymbolHom` via
  `DiscreteTame.symbol_mul_left`, `DiscreteTame.symbol_mul_right`, and
  `DiscreteTame.symbol_steinberg`, defines `E_u` (`curveEu`), `α_u` (`alphaSymbol`), and the
  closed-point DVR tame kernel `K₂ᵀ(E_u)` (`TameKernelK2`), and states
  `Claim.elliptic_k2_tameKernel_two_indivisibility_mod8`: for every `u ∈ ℤ` with
  `u ≡ 4 (mod 8)`, `E_u` is elliptic, `α_u ∈ K₂ᵀ(E_u)` has infinite order, and
  `α_u ∉ 2 K₂ᵀ(E_u) + K₂ᵀ(E_u)_tor` (equivalently `ι_{u, 2} = 1` under the `1`-dimensional
  motivic lattice assumption of `arXiv:2605.11100v1`, §12).

## Proof Architecture Blueprint for `Solution.lean` (`dots` Handoff)

The complete unconditional paper proof and computational verification suites are synchronized in
`tm-notes` under `problems/bloch-kato-tamagawa-conjecture/infinite-family-u-mod8-iota2-resolution.md`
and `verify_eu_mod8_p2.py`:

1. **Closed-Point DVR Tame Membership (`α_u ∈ K₂ᵀ(E_u)`)**: Direct uniformizer evaluation of
   `tameSymbolHom` at the `8` rational/quadratic `4`-torsion DVRs of `E_u` (`O`, `P_0 = (0, 0)`,
   `P_1 = (-1, 0)`, `P_2 = (-u^2, 0)`, `Q_u^± = (u, ±u(u+1))`, `R_u^± = (-u, ±u(u-1))`) where the
   signs of `{v_u, w_u}` and `{-1, h_u}` cancel pairwise `(-1) · (-1) = +1`, and order-zero unit
   triviality (`DiscreteTame.symbol_of_orders_zero`) outside `E_u[4]`.
2. **`2`-Adic Galois/Étale Regulator & Torsion Elimination (`Step 2.1–2.2`)**: Using Tate's
   Milnor-`K₂` continuous Galois symbol (`ContinuousCup*` + `ContinuousCorestriction` in `Core`)
   and curve open-closed étale localization (`EtaleOpenClosedLocalization`), eliminate the
   `2`-torsion subgroup `⟨t_1, t_2⟩ = ⟨{-1, x}, {-1, x + 1}⟩` via `ψ_1 = (i_Q^* - i_P^*) mod 2`
   and `u + 1 ∉ ⟨-1, 1 - u^2⟩(ℚˣ)^2` for `u ≡ 4 (mod 8)`.
3. **Universal `5`-Term Steinberg Identity (`Step 2.3`)**: Symbolic factorization on `E_u` yields
   `α_u = {d, x} + 2 γ_u^0` in `MilnorK2 (ℚ(E_u))` (`d = u + 1`) via the five Steinberg pairs
   `1/v_u`, `-1/v_u`, `-u^2/x`, `d x / y`, `-d x / y`.
4. **Brauer–Gysin Cohomological Dichotomy (`Step 2.4–2.5`)**:
   - *Branch A* (`(d, x) ≠ 0 ∈ Br(ℚ(E_u))[2]`): Immediate non-divisibility via `h_2(α_u) = (d, x) ≠ 0`.
   - *Branch B* (`(d, x) = 0 ∈ Br(ℚ(E_u))[2]`): By `CyclicNorm` (`x = A^2 - d B^2` in `ℚ(E_u)`),
     one more Steinberg pair `s_6 = d(B/A)^2` gives `α_u = 2 γ_u` in `MilnorK2 (ℚ(E_u))`, whose
     mod-`2` Gysin tame residue divisor `D(γ_u)` sums in `Pic⁰(E_u)/2 ≃ E_u(ℚ)/2 E_u(ℚ)` to
     `S_u = 2 W ∈ E_u(ℚ)` (`W ∈ E_u(ℚ(√d))`, `σ(W) - W = P_0`), which has non-trivial `(x, x+1)`
     `2`-descent image `(1, d) ∉ (ℚˣ)^2 × (ℚˣ)^2` (`TwoDescent.IsSplitModel`) and hence injects
     non-trivially into `H²_ét(E_u, μ_2)` (`ProEtalePicardKummer.picardFiniteKummerMod_injective`).
