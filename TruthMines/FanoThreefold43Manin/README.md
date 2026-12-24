# Thin-Set Manin–Peyre Conjecture and Zariski-Open Peyre Excess for Smooth Fano Threefold No. 4-3

This package establishes a machine-checked proof in Lean 4 of the **Lehmann–Sengupta–Tanimoto
thin-set Manin–Peyre asymptotic formula**—with the strictly positive adelic Peyre Tamagawa leading
constant `c_Peyre(X) = (5 / 144) · ω_∞(X(ℝ)) · ∏_p τ_p(X) > 0` and a quantitative error term
`O(B (log B)² (log log B)²)`—together with a **strict leading-constant excess over Peyre's constant
on every non-empty Zariski-open subset** (`N(U, B) ≥ (c_Peyre(X) + c_U) B (log B)³` eventually,
refuting the Zariski-open Manin–Peyre prediction with Peyre's constant `c_Peyre(X)` while remaining
at the same `B (log B)³` order of growth once `-K_X`-lines are removed) on **Mori–Mukai smooth Fano
threefold No. 4-3**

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
* **Explicit thin exceptional set `InThinLST` and specialization from Gao's fibration analysis**:
  Under the third-factor projection `π₃ : X → ℙ¹_ℚ`:
  - Over the two branch points `[z₀ : z₁] ∈ {[1 : 0], [0 : 1]}` (`z₀ z₁ = 0`, which already satisfies
    `IsSquare (z₀ z₁)`), the fibers are **singular** weak del Pezzo surfaces (Runxuan Gao, *The
    geometric exceptional set for Fano threefolds*, `arXiv:2610.23024`, Lemma 6.1).
  - Over `[z₀ : z₁] ∈ ℙ¹(ℚ) \ {[1 : 0], [0 : 1]}`, the fiber `S_z` is the **smooth** degree-`6`
    del Pezzo surface obtained by blowing up `ℙ¹ × ℙ¹` at the étale length-`2` subscheme
    `{x₀ y₁ = x₁ y₀, z₁ x₀² - z₀ x₁² = 0}`. While the generic fiber has Picard rank
    `ρ(S_η) = 3 < 4 = ρ(X)`, every smooth fiber with `IsSquare (z₀ z₁)` (`[z₀ : z₁] = [a² : b²]`,
    `a b ≠ 0`) splits as a smooth toric degree-`6` del Pezzo surface of Picard rank
    `ρ(S_z) = 4 = ρ(X)`. Note that an unpunctured fiber `S_{[a² : b²]}` itself contains `-K_X`-lines
    (such as the exceptional fiber `E_C|_{x = y = [a : b]}`, which has linear anticanonical height and
    contributes `≍ B²`); once accumulating `-K_X`-lines in `Z_a(X)` are removed, a smooth split fiber
    `S_{[a² : 1]}` (`a ≥ 1`) contributes `≥ 2 c_U B (log B)³` points to any `U` meeting `S_{[a² : 1]} \ E_C`
    (`thin_split_fiber_zariski_open_lower_bound`).
  - Under `π₁, π₂ : X → ℙ¹_ℚ`, every fiber is the blow-up of `ℙ¹ × ℙ¹` at a single rational point
    (constant Picard rank `3 < 4`), and by Gao's Proposition 5.2 (with Lemma 5.5 and Theorem 5.7; cf.
    Table 1 and Theorem 6.4 for family classification and potential density), any breaking dominant
    base change of `π₃` factors through the genus-`0` degree-`2` splitting cover `[s : t] ↦ [s² : t²]`.
  Accordingly, `Model.lean` defines the explicit thin set
  `Z_LST(X) = Z_a(X) ∪ { P ∈ X(ℚ) : IsSquare (z₀ z₁) }` (`InThinLST`), where
  `Z_a(X) = E_C ∪ D₁₂ ∪ D₁₃ ∪ D₂₃` (`InHigherALocusCoord`) contains every `-K_X`-line on `X_ℚ̄`,
  and all counting theorems below are proved directly for `X(ℚ) \ InThinLST`.

## Prior Literature and Exact Mathematical Delta

1. **Closest known thin-set and higher-Picard-rank asymptotics for smooth Fano threefolds**:
   - **Blomer, Brüdern, Derenthal, and Gagliardi** (*The Manin–Peyre conjecture for smooth spherical
     Fano threefolds*, *Selecta Math. (N.S.)* **30** (2024), Art. 31, `arXiv:2203.14841`; see also
     *The Manin–Peyre conjecture for smooth spherical Fano varieties of semisimple rank one*, *Forum
     Math. Sigma* **12** (2024), Paper No. e11, `arXiv:2004.09357`) establish Manin–Peyre for smooth
     **spherical** Fano threefolds (`dim Aut⁰ ≥ 3`), **including a thin-set version for `X₁`
     (Mori–Mukai No. 2-29 / II.29)** where a quadric-square thin set must be removed and split fibers
     produce an extra factor of `log B`.
   - **Bonolis, Browning, and Huang** (*Density of rational points on some quadric bundle threefolds*,
     *Math. Ann.* **390** (2024), 4123–4207, `arXiv:2204.09322`) prove the thin-set Manin–Peyre
     conjecture for a family of bidegree-`(1, 2)` smooth Fano threefolds in `ℙ¹ × ℙ³` (**Mori–Mukai
     No. 2-25 / II.25**, Picard rank `2`, quadric surface bundle over `ℙ¹`).
   - Earlier higher-Picard-rank cases include toric Fano threefolds (Batyrev–Tschinkel, *J. Algebraic
     Geom.* **7** (1998), 15–53) and equivariant compactifications of algebraic groups
     (Chambert-Loir–Tschinkel, *Invent. Math.* **148** (2002), 421–452), within the general thin-set
     framework of Lehmann–Tanimoto (*Duke Math. J.* **166** (2017), 2907–2966) and
     Lehmann–Sengupta–Tanimoto (*Compos. Math.* **158** (2022), 1375–1427, `arXiv:1805.10580`).
2. **Comparison with Gao (`arXiv:2610.23024`, Oct–Nov 2026) and exact delta**:
   - Gao classifies the geometric exceptional set for smooth Fano threefolds (including No. 4-3 in
     Table 1 and Theorem 6.4, via Proposition 5.2, Lemma 5.5, and Theorem 5.7) without proving a
     point-counting asymptotic for No. 4-3.
   - **Mathematical delta**: This package establishes the first thin-set Manin–Peyre asymptotic—with a
     quantitative error term `O(B (log B)² (log log B)²)` and positivity of Peyre's constant—for
     **Mori–Mukai No. 4-3**, a **non-spherical** (`dim Aut⁰ = 1`, complexity `2`) smooth Fano
     threefold of **Picard rank `ρ(X) = 4`** fibered in **degree-`6` del Pezzo surfaces**.
   - **Constant excess vs. growth-order failure**: Unlike II.29 (`arXiv:2203.14841`) or No. 3-10
     (Gao, Corollary 7.17)—where split fibers have Picard rank strictly larger than `ρ(X)` and force
     `N(U, B) / (B (log B)^{ρ(X) - 1}) → ∞`—the smooth split fibers on No. 4-3 have
     `ρ(S_z) = 4 = ρ(X)`. Thus `fano43_zariski_open_peyre_excess` refutes the **Zariski-open
     Manin–Peyre prediction with Peyre's constant `c_Peyre(X)`** (`N(U, B) ≥ (c_Peyre(X) + c_U) B (log B)³`
     eventually whenever `ContainsNonemptyZariskiOpen U`), without contradicting the `B (log B)³`
     growth rate on line-free open subsets `U ⊆ X \ Z_a(X)`.

## Main Theorems (`Main.lean`)

* `TruthMines.FanoThreefold43Manin.peyreConstant_pos`:
  `0 < peyreConstant`
* `TruthMines.FanoThreefold43Manin.fano43_thin_manin_peyre_error`:
  `∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 3 ≤ B → |((thinComplementBoundedHeight B).ncard : ℝ) - peyreConstant * B * (Real.log B) ^ 3| ≤ C * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2`
* `TruthMines.FanoThreefold43Manin.fano43_thin_manin_peyre_asymptotic`:
  `Tendsto (fun B : ℝ => ((thinComplementBoundedHeight B).ncard : ℝ) / (B * (Real.log B) ^ 3)) atTop (𝓝 peyreConstant)`
* `TruthMines.FanoThreefold43Manin.fano43_zariski_open_peyre_excess`:
  `∀ {U : Set Fano43Point}, ContainsNonemptyZariskiOpen U → ∃ c_U : ℝ, 0 < c_U ∧ ∀ᶠ B : ℝ in atTop, (peyreConstant + c_U) * B * (Real.log B) ^ 3 ≤ ((zariskiOpenBoundedHeight U B).ncard : ℝ)`

## Proof Architecture

| Module | Role |
| :--- | :--- |
| `Model.lean` | Global Koszul blow-up quotient `Fano43Point`, `20`-section closed embedding `anticanonicalEmbedding` (`anticanonicalEmbedding_injective`), projective `ℓ_∞` Weil height `anticanonicalHeight`, `InHigherALocusCoord`, `InThinLST`, `ContainsNonemptyZariskiOpen`, and `peyreConstant`. |
| `Torsor.lean` | Canonical primitive pairs `IsCanon2`, `20`-section `ℤ`-saturation `anticanonicalHeightNat_coordOfIntTriple`, Bézout GCD interchange `gcd_F1Int_F2Int_eq_sQuad_right`, global Northcott finiteness `northcott_finite`, and exact torsor bijection `ncard_thinComplementBoundedHeight_eq` (excluding `InThinLST`, including all square `z`-parameters). |
| `PeyreConstant.lean` | Integrability and positivity `0 < omegaInfty`, exact `3D` folded effective-cone polytope volume `5 / 144 = α(X) / 3!` (`foldedConeIntegral_eq_alphaPeyre_div_six`), Euler-product convergence `0 < eulerProductAdic`, and `peyreConstant_pos_impl`. |
| `ThinFibers.lean` | Selection of a single smooth split square fiber `S_{[a² : 1]}` (`a ≥ 1`) meeting `U \ E_C` and injective `6`-parameter toric lower bound `≥ 2 c_U B (log B)³` (`thin_split_fiber_zariski_open_lower_bound`) inside `U ∩ InThinLST`. |
| `ZariskiComplement.lean` | Upper bound `O_U(B (log B)² (log log B)²)` (`thinComplement_zariskiClosed_le`) on `(X(ℚ) \ InThinLST) \ U` when `ContainsNonemptyZariskiOpen U`. |
| `PolyaVinogradov.lean`, `FiberBounds.lean`, `SmallZSlab.lean` | Pólya–Vinogradov quadratic character bounds, reciprocal first-minimum sublattice bounds, and `O(B (log B)² (log log B)²)` control of the non-square fourth-power small-`z` slab `MaxNorm2 z ≤ (log B)⁴` (`card_small_z_openTriples_le`). |
| `LatticeShaving.lean`, `ShavingAssembly.lean`, `MobiusReduction.lean` | Folded extended non-square small-`z` cutoff `MaxNorm2 z ≤ Z_cut B` (`card_small_z_cut_folded_le`), shaving of near-diagonal, near-parabola, small-`x`, and large-GCD boundary slivers, `(x, y)` symmetry folding, and truncated Möbius inversion. |
| `YFiberIntegral.lean` | `SL₂(ℤ)` lattice-to-integral comparison along the `y`-fiber, replacing discrete `y`-lattice counts by continuous shaved `y`-area `contShavedYArea` weighted by `ySieveTruncFactor`. |
| `XZSublattice.lean`, `XZQuadPartition.lean`, `XZHyperbola.lean` | Continuous `(x, z)` scale integral `yScaleIntegral`, exact quadratic congruence sublattice partition (`quadSublats`, `quadSublatWeight`), and hyperbolic boundary-variation geometry. |
| `XZRegimeAssembly.lean`, `XZRegime2Inner.lean`, `XZRegime2Assembly.lean`, `XZRegime2Main.lean` | Two-regime `(x, z)` lattice-to-integral asymptotic (`m ≤ M_cut` direct sublattice geometry of numbers and `m > M_cut` quadratic character cancellation in `z` over non-square discriminants). |
| `XZLatticeCount.lean` | `8`-state `(v_p(x), v_p(z), v_p(y))` prime-by-prime local density factorization recovering `eulerProductAdic * shavedConeIntegral B + O(B (log B)² (log log B)²)`. |
| `ConeAssembly.lean` | `7D` Tonelli half-plane polar coordinate transformation, exact `(Z, E)` scale integration, `5`-piece `O(1 / log B)` parameter tail bound, logarithmic cone evaluation `(α(X) / 6) ω_∞ B (log B)³`, and extension to all `B ≥ 3` (`fano43_thin_manin_peyre_error_impl`). |
| `Main.lean` | Final assembly of `peyreConstant_pos`, `fano43_thin_manin_peyre_error`, `fano43_thin_manin_peyre_asymptotic`, and `fano43_zariski_open_peyre_excess`. |
