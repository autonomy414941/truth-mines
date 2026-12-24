# Thin-Set Manin–Peyre Conjecture and Zariski-Open Excess for Smooth Fano Threefold No. 4-3

This package establishes a machine-checked proof in Lean 4 of the **Lehmann–Sengupta–Tanimoto
thin-set Manin–Peyre asymptotic formula**—with the exact strictly positive adelic Peyre Tamagawa
leading constant `c_Peyre(X) = (5 / 144) · ω_∞(X(ℝ)) · ∏_p τ_p(X) > 0` and an explicit quantitative
error bound `O(B (log B)² (log log B)²)`—together with the **strict failure of the classical
Zariski-open formulation of Manin's conjecture** (`liminf_{B → ∞} N(U, B) / (B (log B)³) > c_Peyre(X)`
for every non-empty Zariski-open `U ⊆ X`) on **Mori–Mukai smooth Fano threefold No. 4-3**

$$X = \operatorname{Bl}_C\bigl(\mathbb{P}^1_{\mathbb{Q}} \times \mathbb{P}^1_{\mathbb{Q}} \times \mathbb{P}^1_{\mathbb{Q}}\bigr), \qquad C = \bigl\{([s : t], [s : t], [s^2 : t^2]) : [s : t] \in \mathbb{P}^1_{\mathbb{Q}}\bigr\} = V(x_0 y_1 - x_1 y_0,\; x_0 y_0 z_1 - x_1 y_1 z_0).$$

## Geometric Invariants, Complexity `2`, and Thin Exceptional Set `Z_LST(X)`

* **Invariants and non-sphericity**: Smooth Fano threefold **No. 4-3** has Picard rank
  `ρ(X) = ρ(X_ℚ̄) = 4` (`Pic(X) = ℤ H₁ ⊕ ℤ H₂ ⊕ ℤ H₃ ⊕ ℤ E_C`), anticanonical degree `(-K_X)³ = 30`,
  `h^{1,2}(X) = 0`, and connected automorphism group `Aut⁰(X_ℚ̄) ≅ 𝔾_m` of dimension `1 < 3`
  (complexity `2`). In particular, `X` is non-toric, non-spherical, not a product of lower-dimensional
  varieties, and not an equivariant compactification of any `3`-dimensional algebraic group.
* **Global Koszul blow-up presentation and `20`-section closed embedding `Ψ : X ↪ ℙ¹⁹_ℚ`**:
  Because `(F₁, F₂) = (x₀ y₁ - x₁ y₀, x₀ y₀ z₁ - x₁ y₁ z₀)` is a global regular sequence of
  tridegrees `(1, 1, 0)` and `(1, 1, 1)` cutting out `C ⊂ (ℙ¹_ℚ)³`, `X = Proj(⨁_{n ≥ 0} ℐ_C^n)` is
  globally cut out by the Koszul syzygy `u₀ F₂(x, y, z) = u₁ F₁(x, y)` inside the `ℙ¹`-bundle
  `ℙ_Y(𝒪_Y(-1, -1, 0) ⊕ 𝒪_Y(-1, -1, -1))` (`Fano43Point`), covering both `X \ E_C` and the full
  exceptional divisor `E_C`. Evaluating the `20` integral sections
  `{u₀ x_i y_j z_a z_b}` (`12` sections) and `{u₁ x_i y_j z_a}` (`8` sections) of
  `-K_X = 2 H₁ + 2 H₂ + 2 H₃ - E_C` yields a globally injective `ℤ`-saturated closed embedding
  `Ψ : X(ℚ) ↪ ℙ¹⁹(ℚ)` (`anticanonicalEmbedding_injective`, `northcott_finite`) and projective `ℓ_∞`
  Weil height `anticanonicalHeight`.
* **Thin geometric exceptional set `Z_LST(X)`**: Under the third-factor projection `π₃ : X → ℙ¹_ℚ`,
  the fiber `S_{[z₀ : z₁]}` over `[z₀ : z₁] ∈ ℙ¹(ℚ) \ {[1 : 0], [0 : 1]}` is the smooth degree-`6`
  del Pezzo surface obtained by blowing up `ℙ¹ × ℙ¹` at the length-`2` subscheme
  `{x₀ = y₀, z₁ x₀² - z₀ x₁² = 0}`. While the generic fiber has Picard rank `ρ(S_η) = 3 < 4 = ρ(X)`,
  every fiber over the thin degree-`2` rational cover `{[s² : t²] : [s : t] ∈ ℙ¹(ℚ)}`
  (`IsSquare (z₀ z₁)`) splits as a split toric degree-`6` del Pezzo surface of Picard rank
  `ρ(S_z) = 4 = ρ(X)`, contributing `c_z B (log B)³` (`c_z > 0`) to `N(U, B)`. As classified
  geometrically by Runxuan Gao (*The geometric exceptional set for Fano threefolds*,
  `arXiv:2610.23024v1`, Table 1 and Theorem 6.4), the Lehmann–Sengupta–Tanimoto exceptional set is
  `Z_LST(X) = Z_a(X) ∪ { P ∈ X(ℚ) : IsSquare (z₀ z₁) }` (`InThinLST`), where
  `Z_a(X) = E_C ∪ D₁₂ ∪ D₁₃ ∪ D₂₃` (`InHigherALocusCoord`) contains every `-K_X`-line on `X_ℚ̄`.

## Prior Literature and Novelty

1. **Non-spherical smooth Fano threefolds of Picard rank `ρ = 4` requiring a thin set**:
   Previous unconditional Manin–Peyre asymptotics for smooth Fano threefolds of higher Picard rank
   treat toric Fano threefolds (Batyrev–Tschinkel, *J. Algebraic Geom.* **7** (1998), 15–53),
   equivariant compactifications of additive/algebraic groups (Chambert-Loir–Tschinkel, *Invent.
   Math.* **148** (2002), 421–452), and spherical Fano threefolds (`dim Aut⁰ ≥ 3`,
   Blomer–Brüdern–Derenthal, *Selecta Math.* **30** (2024), Art. 31, and *Forum Math. Sigma* **12**
   (2024); `arXiv:2203.14841`, covering e.g. spherical threefolds such as No. 3-24 and No. 4-8). By
   contrast, **No. 4-3** has `dim Aut⁰(X_ℚ̄) = 1 < 3` (complexity `2`, non-spherical) and a
   genuinely non-Zariski-closed thin exceptional set `Z_LST(X)` (Lehmann–Tanimoto, *Duke Math. J.*
   **166** (2017), 2907–2966; Lehmann–Sengupta–Tanimoto, *Invent. Math.* **227** (2022), 1065–1105).
2. **Comparison with Gao (`arXiv:2610.23024v1`, October 2026)**:
   Gao determines the geometric exceptional set `Z_LST(X)` for smooth Fano threefolds (including
   No. 4-3 in Table 1 and Theorem 6.4) via birational geometry of del Pezzo fibrations, without
   proving any rational point counting asymptotic on No. 4-3. Here we establish both the exact
   Peyre asymptotic on `X(ℚ) \ Z_LST(X)` with error `O(B (log B)² (log log B)²)` and the strict
   excess `liminf N(U, B) / (B (log B)³) > c_Peyre(X)` on every non-empty Zariski-open `U ⊆ X`.

## Main Theorems (`Main.lean`)

* `TruthMines.FanoThreefold43Manin.peyreConstant_pos`:
  `0 < peyreConstant`
* `TruthMines.FanoThreefold43Manin.fano43_thin_manin_peyre_error`:
  `∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 3 ≤ B → |((thinComplementBoundedHeight B).ncard : ℝ) - peyreConstant * B * (Real.log B) ^ 3| ≤ C * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2`
* `TruthMines.FanoThreefold43Manin.fano43_thin_manin_peyre_asymptotic`:
  `Tendsto (fun B : ℝ => ((thinComplementBoundedHeight B).ncard : ℝ) / (B * (Real.log B) ^ 3)) atTop (𝓝 peyreConstant)`
* `TruthMines.FanoThreefold43Manin.fano43_zariski_open_peyre_excess`:
  `∀ {U : Set Fano43Point}, IsNonemptyZariskiOpen U → ∃ c_U : ℝ, 0 < c_U ∧ ∀ᶠ B : ℝ in atTop, (peyreConstant + c_U) * B * (Real.log B) ^ 3 ≤ ((zariskiOpenBoundedHeight U B).ncard : ℝ)`

## Proof Architecture

| Module | Role |
| :--- | :--- |
| `Model.lean` | Global Koszul blow-up quotient `Fano43Point`, `20`-section closed embedding `anticanonicalEmbedding` (`anticanonicalEmbedding_injective`), projective `ℓ_∞` Weil height `anticanonicalHeight`, `InHigherALocusCoord`, `InThinLST`, `IsNonemptyZariskiOpen`, and `peyreConstant`. |
| `Torsor.lean` | Canonical primitive pairs `IsCanon2`, `20`-section `ℤ`-saturation `anticanonicalHeightNat_coordOfIntTriple`, Bézout GCD interchange `gcd_F1Int_F2Int_eq_sQuad_right`, global Northcott finiteness `northcott_finite`, and exact torsor bijection `ncard_thinComplementBoundedHeight_eq`. |
| `PeyreConstant.lean` | Integrability and positivity `0 < omegaInfty`, exact `3D` folded effective-cone polytope volume `5 / 144 = α(X) / 3!` (`foldedConeIntegral_eq_alphaPeyre_div_six`), Euler-product convergence `0 < eulerProductAdic`, and `peyreConstant_pos_impl`. |
| `ThinFibers.lean` | Toric `e = e_+ e_-` lower bound `≥ c_U B (log B)³` (`thin_split_fiber_zariski_open_lower_bound`) on split square fibers `S_{[a² : b²]} ∩ U` for every non-empty Zariski-open `U ⊆ X(ℚ)`. |
| `ZariskiComplement.lean` | Upper bound `O(B (log B)² (log log B)²)` (`thinComplement_zariskiClosed_le`) on `(X(ℚ) \ Z_LST(X)) \ U` for any non-empty Zariski-open `U ⊆ X(ℚ)`. |
| `PolyaVinogradov.lean`, `FiberBounds.lean`, `SmallZSlab.lean` | Pólya–Vinogradov quadratic character bounds, reciprocal first-minimum sublattice bounds, and `O(B (log B)² (log log B)²)` control of the non-square small-`z` slab `‖z‖_∞ ≤ Z_cut(B)`. |
| `LatticeShaving.lean`, `ShavingAssembly.lean`, `MobiusReduction.lean` | Shaving of near-diagonal, near-parabola, small-`x`, and large-GCD boundary slivers (`X_cut`, `Z_cut`, `K_diag`, `K_w`, `E_max`, `K_mob`), `(x, y)` symmetry folding, and truncated Möbius inversion. |
| `YFiberIntegral.lean` | `SL₂(ℤ)` lattice-to-integral comparison along the `y`-fiber, replacing discrete `y`-lattice counts by continuous shaved `y`-area `contShavedYArea` weighted by `ySieveTruncFactor`. |
| `XZSublattice.lean`, `XZQuadPartition.lean`, `XZHyperbola.lean` | Continuous `(x, z)` scale integral `yScaleIntegral`, exact quadratic congruence sublattice partition (`quadSublats`, `quadSublatWeight`), and hyperbolic boundary-variation geometry. |
| `XZRegimeAssembly.lean`, `XZRegime2Inner.lean`, `XZRegime2Assembly.lean`, `XZRegime2Main.lean` | Two-regime `(x, z)` lattice-to-integral asymptotic (`m ≤ M_cut` direct sublattice geometry of numbers and `m > M_cut` quadratic character cancellation in `z` over non-square discriminants). |
| `XZLatticeCount.lean` | `8`-state `(v_p(x), v_p(z), v_p(y))` prime-by-prime local density factorization recovering `eulerProductAdic * shavedConeIntegral B + O(B (log B)² (log log B)²)`. |
| `ConeAssembly.lean` | `7D` Tonelli half-plane polar coordinate transformation, exact `(Z, E)` scale integration, `5`-piece `O(1 / log B)` parameter tail bound, logarithmic cone evaluation `(α(X) / 6) ω_∞ B (log B)³`, and extension to all `B ≥ 3` (`fano43_thin_manin_peyre_error_impl`). |
| `Main.lean` | Final assembly of `peyreConstant_pos`, `fano43_thin_manin_peyre_error`, `fano43_thin_manin_peyre_asymptotic`, and `fano43_zariski_open_peyre_excess`. |
