# Thin-Set Manin–Peyre Conjecture and Zariski-Open Peyre Excess for Smooth Fano Threefold No. 4-3

This package establishes a machine-checked proof in Lean 4 of the **thin-set Manin–Peyre asymptotic
formula**—with the strictly positive adelic Peyre Tamagawa leading constant
`c_Peyre(X) = (5 / 144) · ω_∞(X(ℝ)) · ∏_p τ_p(X) > 0` and a quantitative error term
`O(B (log B)² (log log B)²)`—together with an **eventual leading-constant excess over Peyre's constant
on every subset containing a non-empty Zariski-open set** (`N(U, B) ≥ (c_Peyre(X) + c_U) B (log B)³`
eventually, refuting the Zariski-open Manin–Peyre prediction with Peyre's constant `c_Peyre(X)`) on
**Mori–Mukai smooth Fano threefold No. 4-3**

$$X = \operatorname{Bl}_C\bigl(\mathbb{P}^1_{\mathbb{Q}} \times \mathbb{P}^1_{\mathbb{Q}} \times \mathbb{P}^1_{\mathbb{Q}}\bigr), \qquad C = \bigl\{([s : t], [s : t], [s^2 : t^2]) : [s : t] \in \mathbb{P}^1_{\mathbb{Q}}\bigr\} = V(x_0 y_1 - x_1 y_0,\; x_0 y_0 z_1 - x_1 y_1 z_0).$$

## Geometric Invariants, Complexity `2`, and Explicit Thin Set `InThinLST`

* **Invariants and non-sphericity**: Smooth Fano threefold **No. 4-3** has Picard rank
  `ρ(X) = ρ(X_ℚ̄) = 4` (`Pic(X) = ℤ H₁ ⊕ ℤ H₂ ⊕ ℤ H₃ ⊕ ℤ E_C`), anticanonical degree `(-K_X)³ = 30`,
  `h^{1,2}(X) = 0`, and connected automorphism group `Aut⁰(X_ℚ̄) ≅ 𝔾_m` of dimension `1 < 3`
  (complexity `2`). In particular, `X` is non-toric, non-spherical, not a product of lower-dimensional
  varieties, and not an equivariant compactification of any `3`-dimensional algebraic group.
  *(Convention note: `Statement.lean` sets `alphaPeyre = 5 / 24` for the `4D` dual-cone Laplace integral
  `∫_{Eff(X)^∨} e^{-⟨-K_X, y⟩} dy` on `Eff(X) = ⟨H₁, H₂, H₃, E_C, D₁₂, D₁₃, D₂₃⟩`, and divides by
  `(ρ(X) - 1)! = 3! = 6` to obtain the `3D` cross-section volume `alphaPeyre / 6 = 5 / 144` in
  `peyreConstant`.)*
* **Global Koszul blow-up presentation and `20`-section closed immersion `Ψ : X ↪ ℙ¹⁹_ℚ`**:
  Because `(F₁, F₂) = (x₀ y₁ - x₁ y₀, x₀ y₀ z₁ - x₁ y₁ z₀)` is a global regular sequence of
  tridegrees `(1, 1, 0)` and `(1, 1, 1)` cutting out `C ⊂ (ℙ¹_ℚ)³`, `X = Proj(⨁_{n ≥ 0} ℐ_C^n)` is
  globally cut out by the Koszul syzygy `u₀ F₂(x, y, z) = u₁ F₁(x, y)` inside the `ℙ¹`-bundle
  `ℙ_Y(𝒪_Y(-1, -1, 0) ⊕ 𝒪_Y(-1, -1, -1))` (`Fano43Point`), covering both `X \ E_C` and the full
  exceptional divisor `E_C`. Evaluating the `20` integral monomial generators
  `{u₀ x_i y_j z_a z_b}` (`12` sections) and `{u₁ x_i y_j z_a}` (`8` sections) of
  `-K_X = 2 H₁ + 2 H₂ + 2 H₃ - E_C` (which span the `18`-dimensional space `H⁰(X, -K_X)` subject to
  two linear Koszul relations, so the geometric image spans a `ℙ¹⁷ ⊂ ℙ¹⁹`) yields a `ℤ`-saturated map
  `Ψ : X(ℚ) → ℙ¹⁹(ℚ)` proved globally injective on `ℚ`-points (`anticanonicalEmbedding_injective`,
  `northcott_finite`) and inducing the projective `ℓ_∞` Weil height `anticanonicalHeight`.
* **Explicit thin set `InThinLST` and prose comparison with Gao's fibration analysis**:
  Under the third-factor projection `π₃ : X → ℙ¹_ℚ`:
  - Over the two branch points `[z₀ : z₁] ∈ {[1 : 0], [0 : 1]}` (`z₀ z₁ = 0`, already covered by
    `IsSquare (z₀ z₁)`), the fibers are **singular** weak del Pezzo surfaces whose minimal resolution
    (`ℙ¹ × ℙ¹` blown up at a point and an infinitely near point) has Picard rank `4 = ρ(X)`, so they
    belong to the geometric exceptional set by Runxuan Gao (*The geometric exceptional set for Fano
    threefolds*, `arXiv:2610.23024`, Proposition 5.2(2) and Lemma 6.1).
  - Over `[z₀ : z₁] ∈ ℙ¹(ℚ) \ {[1 : 0], [0 : 1]}`, the fiber `S_z` is the **smooth** degree-`6`
    del Pezzo surface obtained by blowing up `ℙ¹ × ℙ¹` at the étale length-`2` subscheme
    `{x₀ y₁ = x₁ y₀, z₁ x₀² - z₀ x₁² = 0}`. While the generic fiber has Picard rank
    `ρ(S_η) = 3 < 4 = ρ(X)`, every smooth fiber with `IsSquare (z₀ z₁)` (`[z₀ : z₁] = [a² : b²]`,
    `a b ≠ 0`) splits as a smooth toric degree-`6` del Pezzo surface of Picard rank
    `ρ(S_z) = 4 = ρ(X)`. An unpunctured fiber `S_{[a² : b²]}` contains `-K_X`-lines (such as the
    exceptional fiber `E_C|_{x = y = [a : b]}`, contributing `≍ B²`); even off the accumulating
    `-K_X`-lines, for any `U` satisfying `ContainsNonemptyZariskiOpen U` with witnessing homogeneous
    polynomial `F` not vanishing identically on `X`, selecting a smooth split fiber `S_{[a² : 1]}`
    (`a ≥ 1`) **on which `F` does not vanish identically** (adapting the single-split-toric-fiber
    argument of Gao, Corollary 7.17) yields `≥ 2 c_U B (log B)³` points in `U ∩ InThinLST`
    (`thin_split_fiber_zariski_open_lower_bound`).
  - Under `π₁, π₂ : X → ℙ¹_ℚ`, every fiber is the blow-up of `ℙ¹ × ℙ¹` at a single rational point
    (constant Picard rank `3 < 4`), and by Gao's Proposition 5.2 (with Lemma 5.5 and Theorem 5.7; cf.
    Table 1 and Theorem 6.4 over `ℂ`), any breaking dominant base change of `π₃` factors through the
    splitting double cover `[s : t] ↦ [s² : t²]`.
  Accordingly, `Statement.lean` defines the explicit thin predicate
  `Z_LST(X) = Z_a(X) ∪ { P ∈ X(ℚ) : IsSquare (z₀ z₁) }` (`InThinLST`), where
  `Z_a(X) = E_C ∪ D₁₂ ∪ D₁₃ ∪ D₂₃` (`InHigherALocusCoord`) contains every `-K_X`-line on `X_ℚ̄`
  (note that `D₁₃` and `D₂₃` already force `IsSquare (z₀ z₁)` and are thus subsumed by the square-fiber clause).
  All Lean theorems below count directly outside `InThinLST`; the identification of `InThinLST` with
  the abstract Lehmann–Sengupta–Tanimoto exceptional set of this split `ℚ`-model is argued in prose
  above and is not separately formalized in Lean.

## Prior Literature and Exact Mathematical Delta

1. **Closest known thin-set and higher-Picard-rank asymptotics for smooth Fano threefolds**:
   - **Blomer, Brüdern, Derenthal, and Gagliardi** (*The Manin–Peyre conjecture for smooth spherical
     Fano threefolds*, *Selecta Math. (N.S.)* **30** (2024), Art. 31, `arXiv:2203.14841`; see also
     *The Manin–Peyre conjecture for smooth spherical Fano varieties of semisimple rank one*, *Forum
     Math. Sigma* **12** (2024), Paper No. e11, `arXiv:2004.09357`) establish Manin–Peyre for smooth
     **spherical** Fano threefolds (`dim Aut⁰ ≥ 3`), **including a thin-set asymptotic for `X₁`
     (Mori–Mukai No. 2-29 / II.29, ambient Picard rank `ρ(X₁) = 2`, Theorem 1.1)** after excising the thin
     exceptional set `T₁` defined in Cox coordinates by `x₃₁ x₃₂ = -□` **or** `x₁₁ x₁₂ x₂₁ x₃₁ x₃₂ x₃₃ = 0`
     (removing both the Cox-coordinate boundary—which contains accumulating lines contributing `≍ B²`—and
     the split quadric-surface fibers, which also have Picard rank `2 = ρ(X₁)` while BBDG note that the
     split quadratic form carries an additional logarithm; cf. Gao Table 1 row 2-29, Corollary 7.1, and
     Example 7.3).
   - **Bonolis, Browning, and Huang** (*Density of rational points on some quadric bundle threefolds*,
     *Math. Ann.* **390** (2024), 4123–4207, `arXiv:2204.09322`) prove the thin-set Manin–Peyre
     conjecture for a family of bidegree-`(1, 2)` smooth Fano threefolds in `ℙ¹ × ℙ³` (**Mori–Mukai
     No. 2-25 / II.25**, Picard rank `2`, quadric surface bundle over `ℙ¹`).
   - Earlier higher-Picard-rank cases include toric Fano threefolds (Batyrev–Tschinkel, *J. Algebraic
     Geom.* **7** (1998), 15–53) and equivariant compactifications of algebraic groups
     (Chambert-Loir–Tschinkel, *Invent. Math.* **148** (2002), 421–452), within the general thin-set
     framework of Lehmann–Tanimoto (*Duke Math. J.* **166** (2017), 2815–2869) and
     Lehmann–Sengupta–Tanimoto (*Compos. Math.* **158** (2022), 1375–1427, `arXiv:1805.10580`).
2. **Comparison with Gao (`arXiv:2610.23024`, Oct–Nov 2026) and exact delta**:
   - Gao classifies the geometric exceptional set for smooth Fano threefolds (including No. 4-3 in
     Table 1 and Theorem 6.4, via Proposition 5.2, Lemma 5.5, and Theorem 5.7) without proving a
     point-counting asymptotic for No. 4-3, and in Corollary 7.17 proves on **No. 3-10** (`ρ(X) = 3`)
     that a single smooth split fiber of strictly larger Picard rank `4 > 3 = ρ(X)` forces
     `N(U, B) ≫ B (log B)³ ≫ B (log B)^{ρ(X) - 1}` on every non-empty Zariski-open subset `U`.
   - **Mathematical delta**:
     1. *Thin-set Manin–Peyre asymptotic*: We establish the first thin-set Manin–Peyre asymptotic—with
        quantitative error `O(B (log B)² (log log B)²)` and `c_Peyre(X) > 0`—for **Mori–Mukai No. 4-3**,
        a **non-spherical** (`dim Aut⁰ = 1`, complexity `2`) smooth Fano threefold of **Picard rank
        `ρ(X) = 4`** fibered in **degree-`6` del Pezzo surfaces**.
     2. *Leading-constant Zariski-open excess over `c_Peyre(X)`*: Unlike No. 3-10 (Gao, Corollary 7.17),
        where split fibers have Picard rank `4 > 3 = ρ(X)` and already exceed `B (log B)^{ρ(X) - 1}` in
        logarithmic order from a single fiber, the smooth split fibers on No. 4-3 have Picard rank
        `4 = ρ(X)` and a single split fiber off the `-K_X`-lines contributes at the ambient order
        `B (log B)³`. Combining our main thin-complement asymptotic (`fano43_thin_manin_peyre_error`)
        with the Zariski-closed thin-complement upper bound (`thinComplement_zariskiClosed_le`) and a
        Gao-Corollary-7.17-style toric lower bound on one selected split fiber where the witnessing
        polynomial is nonzero (`thin_split_fiber_zariski_open_lower_bound`), `fano43_zariski_open_peyre_excess`
        proves `N(U, B) ≥ (c_Peyre(X) + c_U) B (log B)³` (`c_U > 0`) eventually whenever
        `ContainsNonemptyZariskiOpen U`, refuting Peyre's constant `c_Peyre(X)` on every Zariski-open
        subset. *(Scope note: `fano43_zariski_open_peyre_excess` is a lower bound only; an aggregate
        upper bound summing over infinitely many split square fibers on line-free open subsets
        `U ⊆ X \ Z_a(X)`—where equal fiber Picard rank `ρ(S_z) = ρ(X)` does not by itself preclude an
        extra logarithmic factor, cf. II.29 in `arXiv:2203.14841`—is not proved in this package.)*

## Main Claims (`Statement.lean`) and Theorems (`Solution.lean`)

* `TruthMines.Results.FanoThreefold43Manin.peyreConstant_pos : Claim.peyreConstant_pos`:
  `0 < peyreConstant`
* `TruthMines.Results.FanoThreefold43Manin.fano43_thin_manin_peyre_error : Claim.fano43_thin_manin_peyre_error`:
  `∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 3 ≤ B → |((thinComplementBoundedHeight B).ncard : ℝ) - peyreConstant * B * (Real.log B) ^ 3| ≤ C * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2`
* `TruthMines.Results.FanoThreefold43Manin.fano43_thin_manin_peyre_asymptotic : Claim.fano43_thin_manin_peyre_asymptotic`:
  `Tendsto (fun B : ℝ => ((thinComplementBoundedHeight B).ncard : ℝ) / (B * (Real.log B) ^ 3)) atTop (𝓝 peyreConstant)`
* `TruthMines.Results.FanoThreefold43Manin.fano43_zariski_open_peyre_excess : Claim.fano43_zariski_open_peyre_excess`:
  `∀ {U : Set Fano43Point}, ContainsNonemptyZariskiOpen U → ∃ c_U : ℝ, 0 < c_U ∧ ∀ᶠ B : ℝ in atTop, (peyreConstant + c_U) * B * (Real.log B) ^ 3 ≤ ((zariskiOpenBoundedHeight U B).ncard : ℝ)`

## Proof Architecture

| Module | Role |
| :--- | :--- |
| `Statement.lean` | Formal model and closed `Claim.*` propositions: global Koszul blow-up quotient `Fano43Point`, `20`-section anticanonical map `anticanonicalEmbedding`, projective `ℓ_∞` Weil height `anticanonicalHeight`, `InHigherALocusCoord`, `InThinLST`, `ContainsNonemptyZariskiOpen`, `peyreConstant` (`alphaPeyre = 5 / 24`, `alphaPeyre / 6 = 5 / 144`), and `Claim.{peyreConstant_pos, fano43_thin_manin_peyre_error, fano43_thin_manin_peyre_asymptotic, fano43_zariski_open_peyre_excess}`. |
| `Model.lean` | Proof-side model lemmas: global injectivity `anticanonicalEmbedding_injective` of `Ψ : X(ℚ) → ℙ¹⁹(ℚ)` across `X \ E_C` and `E_C`, and integral height evaluation `projHeight20_intCast`. |
| `Torsor.lean` | Canonical primitive pairs `IsCanon2`, `20`-section `ℤ`-saturation `anticanonicalHeightNat_coordOfIntTriple`, Bézout GCD interchange `gcd_F1Int_F2Int_eq_sQuad_right`, global Northcott finiteness `northcott_finite`, and exact torsor bijection `ncard_thinComplementBoundedHeight_eq` (excluding `InThinLST`, including all square `z`-parameters). |
| `PeyreConstant.lean` | Integrability and positivity `0 < omegaInfty`, exact `3D` folded effective-cone cross-section volume `5 / 144 = alphaPeyre / 6` (`foldedConeIntegral_eq_alphaPeyre_div_six`), Euler-product convergence `0 < eulerProductAdic`, and `peyreConstant_pos_impl`. |
| `ThinFibers.lean` | Selection of a smooth split square fiber `S_{[a² : 1]}` (`a ≥ 1`) on which the witnessing polynomial of `ContainsNonemptyZariskiOpen U` does not vanish identically, and injective `6`-parameter toric lower bound `≥ 2 c_U B (log B)³` (`thin_split_fiber_zariski_open_lower_bound`) inside `U ∩ InThinLST`. |
| `ZariskiComplement.lean` | Upper bound `O_U(B (log B)² (log log B)²)` (`thinComplement_zariskiClosed_le`) on `(X(ℚ) \ InThinLST) \ U` when `ContainsNonemptyZariskiOpen U`. |
| `PolyaVinogradov.lean`, `FiberBounds.lean`, `SmallZSlab.lean` | Pólya–Vinogradov quadratic character bounds, reciprocal first-minimum sublattice bounds, and `O(B (log B)² (log log B)²)` control of the non-square fourth-power small-`z` slab `MaxNorm2 z ≤ (log B)⁴` (`card_small_z_openTriples_le`). |
| `LatticeShaving.lean`, `ShavingAssembly.lean`, `MobiusReduction.lean` | Folded extended non-square small-`z` cutoff `MaxNorm2 z ≤ Z_cut B` (`card_small_z_cut_folded_le`), shaving of near-diagonal, near-parabola, small-`x`, and large-GCD boundary slivers, `(x, y)` symmetry folding, and truncated Möbius inversion. |
| `YFiberIntegral.lean` | `SL₂(ℤ)` lattice-to-integral comparison along the `y`-fiber, replacing discrete `y`-lattice counts by continuous shaved `y`-area `contShavedYArea` weighted by `ySieveTruncFactor`. |
| `XZSublattice.lean`, `XZQuadPartition.lean`, `XZHyperbola.lean` | Continuous `(x, z)` scale integral `yScaleIntegral`, exact quadratic congruence sublattice partition (`quadSublats`, `quadSublatWeight`), and hyperbolic boundary-variation geometry. |
| `XZRegimeAssembly.lean`, `XZRegime2Inner.lean`, `XZRegime2Assembly.lean`, `XZRegime2Main.lean` | Dyadic `(x, z)` lattice-to-integral asymptotic dispatching directly on `X_lo ≤ Z_lo` versus `Z_lo < X_lo`, combining sublattice geometry of numbers with quadratic character cancellation in `z` over non-square discriminants. |
| `XZLatticeCount.lean` | Eight local sieve states indexed by squarefree `(k, g, d)` divisibility choices and prime-by-prime local density factorization recovering `eulerProductAdic * shavedConeIntegral B + O(B (log B)² (log log B)²)`. |
| `ConeAssembly.lean` | `7D` Tonelli half-plane polar coordinate transformation, exact `(Z, E)` scale integration, `5`-piece `O(1 / log B)` parameter tail bound, logarithmic cone evaluation `(alphaPeyre / 6) ω_∞ B (log B)³`, and extension to all `B ≥ 3` (`fano43_thin_manin_peyre_error_impl`). |
| `Solution.lean` | Public theorem assembly of `peyreConstant_pos`, `fano43_thin_manin_peyre_error`, `fano43_thin_manin_peyre_asymptotic`, and `fano43_zariski_open_peyre_excess`. |
