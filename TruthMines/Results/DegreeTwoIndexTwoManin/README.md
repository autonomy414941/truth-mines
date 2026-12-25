# Batyrev–Manin–Tschinkel Conjecture for the Non-Split `K₂ + A₃ + 2 A₁` Log Del Pezzo Family in `ℙ(1, 1, 1, 2)`

This package gives a machine-checked proof in Lean 4 (`0 sorry`, `0 native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) of the Batyrev–Manin–Tschinkel asymptotic
formula—including the exact strictly positive Tamagawa leading constant
`c(S_d) = (1 / 3) · ω_∞(S_d) · lim_{N → ∞} ∏_{p ≤ N} (1 - p⁻¹) ω_p(S_d) > 0` and an explicit
`ε`-free power-saving error term `O_d(B^{3/2 - 1/800})`—for the **non-split one-parameter family**
of degree-two (`K_{S_d}² = 2`), `ℚ`-Gorenstein Cartier-index-two log del Pezzo surfaces of
singularity type `K₂ + A₃ + 2 A₁`

$$S_d : \quad x_0 x_1 x_3 = (x_0^2 - d x_2^2)^2 \qquad \subset \mathbb{P}_{\mathbb{Q}}(1, 1, 1, 2)$$

parameterized by every non-square integer `d : ℤ` (`¬ IsSquare d`), counting rational points in the
open complement `U_d = S_d \ ⋃_{i=1}^5 L_i` of all five geometric `(-1)`-curves with respect to the
anticanonical Weil height `H_{-K_{S_d}}(P) = H_{ℙ⁶}(Ψ(P))^{1/2}`.

*(Scope note: Within the Alexeev–Nikulin / Kapustka–Kapustka classification of degree-two
Cartier-index-two log del Pezzo surfaces—see G. Kapustka and M. Kapustka, *Math. Z.* **261**
(2009), 169–188; `arXiv:math/0512527`, Theorem 1.1(b), Theorem 3.1, Corollary 4.1, Remark 4.3,
and Example 6.2—quartics through the weighted vertex of `ℙ(1, 1, 1, 2)` have their unique
index-two singularity at that vertex, giving other single-index-two configurations in
`ℙ(1, 1, 1, 2)` outside this `K₂ + A₃ + 2 A₁` family, whereas degree-two surfaces with two
index-two singularities are realized as degree-`8` hypersurfaces in `ℙ(1, 1, 4, 4)`.)*

## Geometric Model, Invariants, and Leading Constant

Directly from local affine/orbifold charts of `ℙ(1, 1, 1, 2)` for any non-square integer `d`
(`¬ IsSquare d`, hence `d ≠ 0`; over `ℚ̄` the geometric singularity type `K₂ + A₃ + 2 A₁` holds for
every `d ≠ 0`, whereas when `d ≠ 0` is a rational square the two `A₁` points `[±√d : 0 : 1 : 0]` are
`ℚ`-rational and fixed individually by `Gal(ℚ̄/ℚ)` rather than Galois-conjugate):

* **`K₂ = (1/8)(1, 3)` index-two singularity at `[0 : 0 : 0 : 1]`**: On the orbifold chart
  `x₃ = 1` (`𝔸³_{(x₀, x₁, x₂)} / μ₂(-1, -1, -1)`), the `μ₂`-equivariant polynomial automorphism
  `(u₀, u₁, u₂) = (x₀, x₁ - x₀³ + 2 d x₀ x₂², x₂)` transforms `x₀ x₁ - (x₀² - d x₂²)² = 0` into
  `{u₀ u₁ = d² u₂⁴} / μ₂(-1, -1, -1)`. Over `ℚ̄`, `(u₀, u₁, u₂) = (s⁴, d² t⁴, s t)` identifies this
  quotient with `𝔸²_{(s, t)} / μ₈(1, 3)` (`(s, t) ↦ (ζ₈ s, ζ₈³ t)`, `ζ₈⁴ = -1`), an isolated
  non-du-Val klt cyclic quotient singularity of Cartier index `2` (`8 / 3 = 3 - 1 / 3`, resolved by
  two transverse `(-3)`-curves `C̃₀, C̃₁` of discrepancy `-1/2`).
* **Crepant `A₃ + 2 A₁` du Val singularities**: On the smooth ambient locus `(x₀, x₁, x₂) ≠ 0`,
  vanishing of the gradient of `x₀ x₁ x₃ - (x₀² - d x₂²)²` yields only `[0 : 1 : 0 : 0]` (`x₁ = 1`:
  `x₀ (x₃ - x₀³ + 2 d x₀ x₂²) = d² x₂⁴`, type `A₃`) and `[±√d : 0 : 1 : 0]` (`x₂ = 1`,
  `u = x₀ ∓ √d`: `(±√d + u) x₁ x₃ = u² (u ± 2 √d)²`, which for `¬ IsSquare d` form a
  `Gal(ℚ(√d)/ℚ)`-conjugate pair of type `2 A₁`).
* **Anticanonical degree and non-toricity**: By weighted adjunction on the normal weighted-degree-`4`
  hypersurface `S_d ⊂ ℙ(1, 1, 1, 2)`, `-K_{S_d} = 𝒪_{S_d}(1)` (`ℚ`-Cartier of index `2`),
  `-2 K_{S_d} = 𝒪_{S_d}(2)` is Cartier and very ample, and `K_{S_d}² = 4 / (1 · 1 · 1 · 2) = 2`.
  Every automorphism in `Aut⁰(S_{d,ℂ})` fixes the unique `K₂` vertex, the unique `A₃` point, and
  each `A₁` point, restricting to `[x₀ : x₁ : x₂ : x₃] ↦ [x₀ : λ x₁ : x₂ : λ⁻¹ x₃]` (`λ ∈ 𝔾_m¹`),
  so `dim Aut⁰(S_{d,ℂ}) = 1 < 2` and neither `S_d` nor `S̃_d` is toric or an equivariant
  compactification of a two-dimensional algebraic group.

For `¬ IsSquare d`, rational projection `[x₀ : x₁ : x₂ : x₃] ↦ [y₀ : y₁ : y₂] = [x₀ : x₁ : x₂]`
identifies `|-2 K_{S_d}|` on `ℙ²_ℚ` with the quartic system of base ideal `⟨y₀ y₁, (y₀² - d y₂²)²⟩`.
Its minimal desingularization `π : S̃_d → S_d` is the `8`-fold blow-up `ρ : S̃_d → ℙ²_ℚ` along:
* the curvilinear length-`4` subscheme `⟨y₀, y₂⁴⟩` at `P₀ = [0 : 1 : 0]` (total transform divisors
  `E₁, E₂, E₃, E₄` of multiplicity `1` each in `π*(-2 K_{S_d})`, yielding three `(-2)`-curves
  `E₁ - E₂, E₂ - E₃, E₃ - E₄` above `A₃` and the strict transform `C̃₁ = H - E₁ - E₂ - E₃ - E₄` of
  `{y₀ = 0}`, with `C̃₁² = 1 - 4 = -3`), and
* the `Gal(ℚ(√d)/ℚ)`-conjugate curvilinear length-`2` subschemes `⟨y₁, (y₀ ∓ √d y₂)²⟩` at
  `P_± = [±√d : 0 : 1]` (`ℚ`-rational orbit total transforms `F₁, F₂` with `F₁² = F₂² = -2`,
  yielding the conjugate `(-2)`-pair `F₁ - F₂` above `2 A₁` and the strict transform
  `C̃₀ = H - F₁ - F₂` of `{y₁ = 0}`, with `C̃₀² = 1 - 2 - 2 = -3` and `C̃₀ · C̃₁ = 1`).

Hence `K_{S̃_d} = -3 H + E₁ + E₂ + E₃ + E₄ + F₁ + F₂` (`K_{S̃_d}² = 1`, `ρ(S̃_{d,ℚ̄}) = 9`,
`ρ(S̃_d) = 7`) and `π*(-2 K_{S_d}) = 4 H - E₁ - E₂ - E₃ - E₄ - F₁ - F₂` (`(-2 K_{S_d})² = 8`).

* **Weighted orbit quotient and `-2K` height (`P1112`, `anticanonicalHeight`)**: `P1112` is defined
  from first principles as the `𝔾_m(ℚ)`-orbit quotient `(ℚ⁴ \ {0}) / ℚˣ` under
  `(x₀, x₁, x₂, x₃) ~ (c x₀, c x₁, c x₂, c² x₃)` (`c ∈ ℚˣ`). At `[0 : 0 : 0 : 1] ∈ L₁`, non-square
  scalings `(0, 0, 0, a)` represent distinct `ℚˣ`-orbits over the single coarse point, whereas on
  `{x₀ ≠ 0} ∪ {x₁ ≠ 0} ∪ {x₂ ≠ 0}`—and in particular on the counted open complement
  `U_d(ℚ) ⊂ {x₀ ≠ 0}` away from `L₁`—`P1112` coincides `1`-to-`1` with coarse scheme-theoretic
  `ℚ`-rational points of `ℙ_ℚ(1, 1, 1, 2)`. The Cartier bundle `-2 K_{S_d} = 𝒪_{S_d}(2)` induces
  `Ψ : ℙ_ℚ(1, 1, 1, 2) ↪ ℙ⁶_ℚ`,
  `[x₀ : x₁ : x₂ : x₃] ↦ [x₀² : x₁² : x₂² : x₀ x₁ : x₀ x₂ : x₁ x₂ : x₃]`, and
  `H_{-K_{S_d}}(P) = H_{ℙ⁶}(Ψ(P))^{1/2}`. For `c ∈ ℚˣ` with `c² d ∈ ℤ`,
  `[x₀ : x₁ : x₂ : x₃] ↦ [x₀ : x₁ : c x₂ : x₃]` gives `S_{c² d} ≅_ℚ S_d`; squarefree integers
  `d ∉ {0, 1}` select one canonical representative per quadratic field `ℚ(√d)`.
* **Accumulating `(-1)`-curves (`OffExceptionalLines`)**: Under `Ψ`, `L₁ = {x₀ = x₂ = 0}` maps to a
  line in `ℙ⁶_ℚ` of `(-2 K_{S_d})`-degree `1` (`deg(-K_{S_d}|_{L₁}) = 1 / 2`, Fujita invariant
  `𝔞(L₁, -K_{S_d}) = 4`, containing `≍ B⁴` `ℚ`-rational points of height `≤ B`); `L₂, L₃ = {x₁ = 0, x₀ = ±√d x₂}`
  likewise have `(-2 K_{S_d})`-degree `1` (`𝔞 = 4`), while `L₄, L₅ = {x₃ = 0, x₀ = ±√d x₂}` map to
  conics of `(-2 K_{S_d})`-degree `2` (`𝔞 = 2`), so all five have `𝔞(L_i, -K_{S_d}) ∈ {2, 4} > 3 / 2`.
  For `¬ IsSquare d`, `Torsor.lean` proves `P ∈ U_d(ℚ) ↔ x₀ ≠ 0`, giving an exact `1`-to-`1`
  bijection with `chartPoints d B`.
* **Rigid non-crepant Batyrev–Tschinkel invariants and Tamagawa constant (`batyrevTschinkelConstant`)**:
  Because `K_{S̃_d} - π* K_{S_d} = -H + (1/2)(E₁ + E₂ + E₃ + E₄ + F₁ + F₂) = -(1/2)(C̃₀ + C̃₁)` is
  non-crepant, Batyrev–Manin (*Math. Ann.* **286** (1990), Conjecture C') and Batyrev–Tschinkel
  (*Astérisque* **251** (1998), 299–340, `arXiv:alg-geom/9712002`, §§3.3–3.4; cf.
  Lehmann–Sengupta–Tanimoto, *Compos. Math.* **158** (2022), 1375–1427) predict growth
  `c(S_d) B^𝔞 (log B)^{𝔟 - 1}` with `𝔞(S_d, -K_{S_d}) = 3 / 2` and `𝔟(ℚ, S_d, -K_{S_d}) = 1`.
  Here the rigid adjoint divisor
  `L = (3/2) π*(-K_{S_d}) + K_{S̃_d} = (1/4)(E₁ + E₂ + E₃ + E₄ + F₁ + F₂) = (1/4)(E₁ - E₂) + (2/4)(E₂ - E₃) + (3/4)(E₃ - E₄) + E₄ + (1/4)(F₁ - F₂) + (2/4) F₂`
  (`L² = -1/2 < 0`, Iitaka dimension `κ(L) = 0`) lies strictly inside the `6`-dimensional
  simplicial face `H^⊥ ∩ Eff(S̃_d) ⊂ Pic(S̃_d)_ℝ ≅ ℝ⁷` generated by
  `{E₁ - E₂, E₂ - E₃, E₃ - E₄, E₄, F₁ - F₂, F₂}` (codimension `𝔟 = 1`), contracting `supp(L)` to
  `ℙ²_ℚ` with projected polarization `D := ρ_* π*(-K_{S_d}) = 2 H` (equivalently
  `ρ_* π*(-2 K_{S_d}) = 4 H`, `𝔞 D = 3 H = -K_{ℙ²}`) and local `Pic(ℙ²_ℚ)` convergence factors
  `λ_p = 1 - p⁻¹`. Deriving the cone constant directly from height rescaling on `Y = ℙ²_ℚ`
  (`H_D = H_H² = H_{-K_{ℙ²}}^{2/3}`, so `N_{Y, D}(B) = N_{Y, -K_Y}(B^{3/2})`) and degree-`-1`
  homogeneity `𝒳(c L) = c⁻¹ 𝒳(L)` of the effective-cone function on `Λ_eff(ℙ²) = ℝ_{≥0} H` gives
  `α = 𝒳(D) / 𝔞(S_d, -K_{S_d}) = (1 / 2) / (3 / 2) = 𝒳(𝔞 D) = 𝒳(-K_{ℙ²}) = 1 / 3` (`alphaBT`;
  equivalently `𝒳(4 H) / 𝔞(S_d, -2 K_{S_d}) = (1 / 4) / (3 / 4) = 1 / 3`, matching the radial cone
  factor `∫₀^1 r² dr = 1 / 3` proved in `volume_realConePos_eq` and Schanuel's
  `(1 / 3) · (12 / ζ(3)) B^{3/2} = (4 / ζ(3)) B^{3/2}` for `(ℙ²_ℚ, 2 H)` itself). Note that
  Batyrev–Tschinkel (`arXiv:alg-geom/9712002`, Definition 2.3.16 and §3.4 Step 4) define
  `γ(Y) = 𝒳(-K_Y) = 1 / 3`—which already incorporates `𝔞⁻¹` via `-K_Y = 𝔞 D`—and divide by
  `𝔞 = 3 / 2` a second time to write `(1 / 3) / (3 / 2) = 2 / 9`; `alphaBT = 1 / 3` and the name
  `batyrevTschinkelConstant` incorporate this explicit height-rescaling correction.
* **Formal scope vs. geometric exposition**: The Lean 4 formalization defines `P1112`, `OnSurface`,
  `OffExceptionalLines`, `anticanonicalHeight`, `omegaInfty`, `omegaAdic`, `eulerProductAdic`, and
  `batyrevTschinkelConstant` from first principles and proves `batyrevTschinkelConstant_pos`,
  `manin_batyrev_tschinkel_error`, and `manin_batyrev_tschinkel_asymptotic` unconditionally; the
  scheme-theoretic blow-up resolution `π : S̃_d → S_d` and the height-rescaling reconciliation
  `α = 𝒳(2 H) / 𝔞(S_d, -K_{S_d}) = 1 / 3` reflected in the name `batyrevTschinkelConstant` are
  mathematical exposition matching `QuinticDelPezzoManin`.

## Prior Literature and Novelty

1. **Toric vs. non-toric degree-two log del Pezzo surfaces (`K_S² = 2`)**: For **toric** log-terminal
   degree-two surfaces—including toric Cartier-index-two surfaces such as the diagonal `μ₄`-quotient
   `(ℙ¹ × ℙ¹) / μ₄` (which has `K² = 8 / 4 = 2`, two `(1/4)(1, 1) = K₁` index-two points, and two
   `A₃` points)—anticanonical bounded-height asymptotics follow by pulling back `-2 K` to a smooth
   toric resolution and applying Batyrev and Tschinkel's theorem for toric varieties polarized by
   big line bundles (*J. Math. Sci.* **82** (1996), 3220–3239, `arXiv:alg-geom/9606003`, Theorem 1.4
   and Corollary 1.5; cf. *J. Algebraic Geom.* **7** (1998), 15–53). Among **non-toric** degree-two
   del Pezzo surfaces (smooth, `ADE`, or klt), Manin's conjecture over `ℚ` was previously proved
   only for a **single split Gorenstein `ADE` surface** of type `E₇` (S. Baier and T. D. Browning,
   *J. Reine Angew. Math.* **680** (2013), 69–151, `arXiv:1011.3434`). To the best of our knowledge,
   `S_d` is the first **non-toric** Cartier-index-two degree-two log del Pezzo family and the first
   **non-split** non-toric degree-two family for which the Batyrev–Manin–Tschinkel asymptotic is
   established.
2. **Comparison with the Colpo–Derenthal–Hwang index-two programme**: D. Colpo, U. Derenthal, and
   D. Hwang (`arXiv:2612.22699`, December 2026) resolved **one split degree-one index-two surface**
   of type `K₅ + A₄` (`x₀² + x₀ x₁ x₃ + x₂⁵ x₃ = 0 ⊂ ℙ(3, 2, 1, 1)`) and proposed treating further
   Alexeev–Nikulin index-two surfaces. Their `K₅ + A₄` surface is **split** over `ℚ` and lies in the
   **moving Iitaka-fibration regime** (`κ(L) = 1`, `φ : S̃ → ℙ¹_ℚ`), where points accumulate along
   `ℚ`-rational `ℙ¹`-fibers and the leading constant is an infinite fiber sum `∑_{y ∈ V(ℚ)} c_y`. By
   contrast, `S_d` is an **infinite non-split family** across all quadratic fields `ℚ(√d)` (covering
   both imaginary quadratic `d < 0` and real quadratic `d > 1` with unbounded Pell units and real
   cusps `1 - d u₂² = 0`) in the **rigid Iitaka regime** (`κ(L) = 0`), where counting takes place in
   a single `3D` non-split binary-quadratic cone governed by one global adelic Tamagawa product `c(S_d)`.

## Main Theorems (`Statement.lean`, `Solution.lean`)

* `TruthMines.Results.DegreeTwoIndexTwoManin.batyrevTschinkelConstant_pos`:
  `∀ {d : ℤ}, ¬ IsSquare d → 0 < batyrevTschinkelConstant d`
* `TruthMines.Results.DegreeTwoIndexTwoManin.manin_batyrev_tschinkel_error`:
  `∀ {d : ℤ}, ¬ IsSquare d → ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B → |((rationalPointsBoundedHeight d B).ncard : ℝ) - batyrevTschinkelConstant d * B ^ ((3 : ℝ) / 2)| ≤ C * B ^ ((3 : ℝ) / 2 - 1 / 800)`
* `TruthMines.Results.DegreeTwoIndexTwoManin.manin_batyrev_tschinkel_asymptotic`:
  `∀ {d : ℤ}, ¬ IsSquare d → Tendsto (fun B : ℝ => ((rationalPointsBoundedHeight d B).ncard : ℝ) / B ^ ((3 : ℝ) / 2)) atTop (𝓝 (batyrevTschinkelConstant d))`

## Proof Architecture

| Module | Role |
| :--- | :--- |
| `Statement.lean` | First-principles weighted `𝔾_m(ℚ)`-orbit quotient `P1112`, surface `OnSurface`, open complement `OffExceptionalLines`, Cartier `-2K` Veronese height `anticanonicalHeight`, `rationalPointsBoundedHeight`, and Batyrev–Tschinkel constant `batyrevTschinkelConstant`. |
| `Torsor.lean` | Arithmetic characterization of `U_d(ℚ)` for `¬ IsSquare d`, exact `1`-to-`1` bijection between `rationalPointsBoundedHeight d B` and primitive chart triples `chartPoints d B`, and `ncard_rationalPointsBoundedHeight_eq`. |
| `LocalDensities.lean` | Integrability and positivity `0 < omegaInfty d`, `3D`-cone volume identity `volume = (1/3) (G B²)^{3/4} ω_∞(S_d)`, explicit `k → ∞` convergence `tendsto_eulerFactor_seq` to `(1 - p⁻¹) ω_p(S_d) = ∑_e p^{3e/4} ρ_p(e; d)` with uniform positivity `(1 - p⁻¹) ω_p(S_d) ≥ 1 - p⁻³ ≥ 7/8` for all primes `p` (`seven_eighths_le_eulerFactor`), large-prime tail bound `|(1 - p⁻¹) ω_p(S_d) - 1| ≤ 16 p^{-5/4}` for all primes `p > 2 |d| + 2` (`abs_eulerFactor_sub_one_le`), Euler-product convergence `tendsto_eulerProductAdic_and_pos`, and `batyrevTschinkelConstant_pos_of_not_isSquare`. |
| `TailTruncation.lean` | Stratification by `G = gcd(X₀ |X₁|, (X₀² - d X₂²)²)`, double Möbius inversion (`h`, `k`) to `truncSieveSum d B` (`cutoffTG B = ⌊B^{1/32}⌋₊`, `cutoffTh B = ⌊B^{1/224}⌋₊`, `cutoffTk B = ⌊B^{1/28}⌋₊`), explicit `O_ε(n^ε)` divisor bound, and geometric-mean cone tail bounds (`coneExpAlpha = 10801/14400`, `coneExpBeta = 6001/4800 > 1`) proving `O_d(B^{3/2 - 1/800})` on all three tails. |
| `LatticeSieve.lean` | Shaved compact cone `realConeCutoff`, `3`-axis Fubini `DecompOrdConnected` lattice-to-cone volume approximation, `O_d(Λ^{5/8})` cusp removal (both `d < 0` and real quadratic `d > 1`), CRT multiplicativity `localPairDensity_mul_of_coprime`, `σ̃_p(e; d) - σ̃_p(e + 1; d) = ρ_p(e; d)` telescoping to the full all-prime fixed-`G` product `∏_p ρ_p(v_p(G); d)`, `M^{29/32}` summability, and `(k, h, G)` completion to `c(S_d) B^{3/2}`. |
| `Solution.lean` | Assembly of `batyrevTschinkelConstant_pos`, `manin_batyrev_tschinkel_error` across all `B ≥ 1`, and `manin_batyrev_tschinkel_asymptotic`. |


## Verification

From the repository root:

```bash
lake build TruthMines.Results.DegreeTwoIndexTwoManin.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/DegreeTwoIndexTwoManin/*.lean
```
