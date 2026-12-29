# Truncated Mixed Hodge–Riemann Blowup Enlargement and Volume Polynomial Identities

## Mathematical Scope and External References

This package formalizes the resolution of Open Problem Remark 5.7(1) and the volume-polynomial comparison identities of Proposition 5.6 and Remark 5.7(1)–(2) in:

* X. Zeng, *Inequalities for intersection numbers from Hodge–Riemann relations*, `arXiv:2611.17841v1` (Nov. 13, 2026), Sections 1, 4, and 5.3 (Definitions 5.1 and 5.4, Proposition 5.6, and Remark 5.7(1)–(2)).
* P. Macias Marques, C. McDaniel, and A. Seceleanu, *Higher Lorentzian polynomials, higher Hessians, and the Hodge–Riemann relations for graded oriented Artinian Gorenstein algebras in codimension two*, *Int. Math. Res. Not.* 2025(13), `rnaf183`, Definitions 2.1 and 2.7 and Lemma 2.10 (with Corrigendum `arXiv:2602.09976v1`, Feb. 10, 2026).
* K. Adiprasito, J. Huh, and E. Katz, *Hodge theory for combinatorial geometries*, *Ann. of Math.* (2) 188(2) (2018), 381–452, Proposition 7.7.
* E. Cattani, *Mixed Lefschetz theorems and Hodge–Riemann bilinear relations*, *Int. Math. Res. Not.* 2008, `rnn025`, Theorems 3.2 and 4.4.

### Central Obstruction Resolved

For a graded Poincaré duality `ℝ`-algebra `(A, deg)` of formal socle degree `d ≥ 2` with an open convex positive cone `KA ⊆ A¹`, single-polarization Cattani hyperplane descent (`TruthMines.Core.Geometry.Hodge.GradedPoincareDuality.CattaniCut`) from formal degree `d + 1` to `d` at degree `r ≤ k` requires single-polarization Hodge–Riemann positivity in degree `r + 1` on the ambient algebra. When `k < ⌊d / 2⌋` and `A` satisfies only truncated `mixed (HR^{≤ k})` while failing `(HR^{k + 1})`, `(B, KB)` (`B = A ⊗_ℝ ℝ[x]/(x²)`, `KB = KA + ℝ_{>0} x`) genuinely fails `(HR^{k + 1})`.

The proof bypasses degree escalation above `k` by establishing `SatisfiesMixedHardLefschetzUpTo B KB k` and `SatisfiesMixedHodgeRiemannUpTo B KB k` directly on `(B, KB)` using only `mixed (HR^{≤ k})` on `(A, KA)`, and then descending `mixed (HR^{≤ k})` tautologically at the same truncation bound `k` to the colon blowup quotient `C = cutGPDA B (h + x) hpos` by prepending `h + x` to the `d - 2r` polarizations.

## Module-by-Module Proof Blueprint for `Solution.lean`

All files begin with `module` and `set_option autoImplicit false`.

### 1. `DualNumbersGPDA.lean` — Concrete Model of `A ⊗_ℝ ℝ[x]/(x²)` and Transport

Construct the canonical dual-numbers graded Poincaré duality `ℝ`-algebra `dualNumbersGPDA A : GradedPoincareDualityAlgebra (d + 1)` on a dedicated type wrapper `DualNumbersCarrier A` (`A.Carrier × A.Carrier`):

* **Ring and `ℝ`-algebra structure**:
  * `(u₁, v₁) + (u₂, v₂) = (u₁ + u₂, v₁ + v₂)`, `0 = (0, 0)`, `1 = (1, 0)`.
  * `(u₁, v₁) * (u₂, v₂) = (u₁ * u₂, u₁ * v₂ + v₁ * u₂)`.
  * `c • (u, v) = (c • u, c • v)` and `algebraMap ℝ _ c = (algebraMap ℝ A.Carrier c, 0)`.
  * `FiniteDimensional ℝ (DualNumbersCarrier A)` from `FiniteDimensional ℝ (A.Carrier × A.Carrier)`.
* **Internal grading (`dualPiece A m : Submodule ℝ (DualNumbersCarrier A)`)**:
  * `m = 0`: `{(u, 0) | u ∈ A.piece 0}`.
  * `m = j + 1`: `{(u, v) | u ∈ A.piece (j + 1) ∧ v ∈ A.piece j}`.
  * Direct-sum decomposition `DirectSum.Decomposition (dualPiece A)`: decompose `u` and `v` via `DirectSum.decompose A.piece`, sending `(u, v)` to `(u₀, 0)` in degree `0` and `(u_{j + 1}, v_j)` in degree `j + 1`.
* **Connectedness, vanishing, orientation, and Poincaré duality**:
  * `connected`: `(1, 0)` spans `dualPiece A 0`, and `(1, 0) ≠ (0, 0)` from `A.connected.2`.
  * `vanish_gt`: for `m > d + 1`, write `m = j + 1` with `j > d`; both `A.piece (j + 1) = ⊥` and `A.piece j = ⊥`.
  * `deg (u, v) := A.deg v` (`deg_vanish` follows from `v = 0` at `m = 0` and `A.deg_vanish j` at `m = j + 1 ≠ d + 1`).
  * `poincare_duality`: for `0 ≤ m ≤ d + 1` and `(u, v) ∈ dualPiece A m` orthogonal to `dualPiece A (d + 1 - m)`:
    * If `m = d + 1`, then `u ∈ A.piece (d + 1) = ⊥` gives `u = 0`, and testing against `(u', 0) ∈ dualPiece A 0` (`u' ∈ A.piece 0 = A.piece (d - d)`) gives `v = 0` by `A.poincare_duality`.
    * If `m ≤ d`, then `d + 1 - m = (d - m) + 1`, so testing against `(0, v') ∈ dualPiece A (d + 1 - m)` for all `v' ∈ A.piece (d - m)` gives `A.deg (u * v') = 0`, hence `u = 0` by `A.poincare_duality.1 m`. Then for `m = 0`, `v = 0` by definition of `dualPiece A 0`; for `m = j + 1` (`j < d`), testing `(0, v)` against `(u', 0) ∈ dualPiece A (d - j)` for all `u' ∈ A.piece (d - j)` gives `A.deg (v * u') = 0`, hence `v = 0` by `A.poincare_duality.1 j`. Right duality follows by `mul_comm`.
* **Canonical witness and uniqueness transport**:
  * Set `dualInclusion A : A.Carrier →ₐ[ℝ] (dualNumbersGPDA A).Carrier` by `u ↦ (u, 0)` and `dualGen A : (dualNumbersGPDA A).piece 1 := ⟨(0, 1), zero_mem _, one_mem_piece_zero A⟩`, with `dualCone A KA := {z | ∃ u ∈ KA, ∃ c > 0, z.1 = (u.1, c • 1)}`. Verify `IsDualNumbersExtensionWith A KA (dualNumbersGPDA A) (dualCone A KA) (dualInclusion A) (dualGen A)`.
  * For any `(B, KB, ι, x)` satisfying `IsDualNumbersExtensionWith A KA B KB ι x`, the map `(u, v) ↦ ι u + ι v * x` is a degree-preserving `ℝ`-algebra equivalence `(dualNumbersGPDA A).Carrier ≃ₐ[ℝ] B.Carrier` intertwining orientation degrees and `dualCone A KA ↔ KB` (and hence a linear homeomorphism `(dualNumbersGPDA A).piece 1 ≃ₗ[ℝ] B.piece 1` in `moduleTopology ℝ`). All cone and truncated Lefschetz / Hodge–Riemann properties transport across this equivalence.
  * Prove `isOpenConvexCone_dualCone`: `(dualNumbersGPDA A).piece 1 ≃ₗ[ℝ] A.piece 1 × ℝ` via `(u, c • 1) ↔ (u, c)` identifies `dualCone A KA` with `KA ×ˢ Set.Ioi (0 : ℝ)`, which is nonempty, open in `moduleTopology ℝ`, convex, and closed under positive scalar multiplication.

### 2. `TruncatedTensorHR.lean` — Truncated Mixed Hard Lefschetz and Hodge–Riemann on `A ⊗_ℝ ℝ[x]/(x²)`

Import `TruthMines.Core.Geometry.Hodge.GradedPoincareDuality.CattaniCut` to reuse `finBasisPiece` and `invMulPieceMap`.

1. **Truncated mixed Hard Lefschetz from truncated mixed Hodge–Riemann (`[MMS25, Lemma 2.10]`)**:
   * `mixedHardLefschetzUpTo_of_mixedHodgeRiemannUpTo`: for any `(X, U)` with `U.Nonempty` and `SatisfiesMixedHodgeRiemannUpTo X U k`, prove `SatisfiesMixedHardLefschetzUpTo X U k` via `isLefschetzMultiplier_iff_inj`: if `(∏ i, L i) * z = 0` for `z ∈ X.piece r` (`r ≤ k`, `2r ≤ n`, `z ≠ 0`), pick `L₀ ∈ U`; then `L₀ * (∏ i, L i) * z = 0` yields `0 < (-1)^r * X.deg ((∏ i, L i) * z * z) = 0`, contradiction.
2. **Product expansion in `dualNumbersGPDA A`**:
   * By induction on `m : ℕ`, for `u : Fin m → A.Carrier` and `c : Fin m → ℝ`,
     `∏ j : Fin m, ((u j, c j • (1 : A.Carrier)) : (dualNumbersGPDA A).Carrier) = (∏ j, u j, ∑ i : Fin m, c i • ∏ j ∈ Finset.univ.erase i, u j)`.
3. **Degree `r = 0` positivity on `(B₀, KB₀)`**:
   * At `r = 0` (`m = d + 1`), for `L̃ : Fin (d + 1) → KB₀` (`L̃ j = (u j, c j • 1)`, `u j ∈ KA`, `c j > 0`), `B₀.deg (∏ j, L̃ j) = ∑ i : Fin (d + 1), c i * A.deg (∏ j ∈ Finset.univ.erase i, u j)`. Reindexing `Finset.univ.erase i` via `i.succAbove : Fin d → Fin (d + 1)` and applying `SatisfiesMixedHodgeRiemannUpTo A KA k` at `r = 0` (`z = 1 ∈ A.piece 0`) shows every summand is strictly positive, so `0 < B₀.deg (∏ j, L̃ j)`. Deduce `r = 0` cases of both `SatisfiesMixedHardLefschetzUpTo B₀ KB₀ k` and `SatisfiesMixedHodgeRiemannUpTo B₀ KB₀ k`.
4. **Truncated mixed Hard Lefschetz on `(B₀, KB₀)` for `1 ≤ r ≤ k` (`m = d + 1 - 2r ≥ 1`)**:
   * Given `L̃ : Fin m → KB₀` (`L̃ j = c j • (β j, 1)` with `β j = (c j)⁻¹ • u j ∈ KA`, `c j > 0`), rescale out `∏ j, c j > 0` and set `(P, S) = ∏ j : Fin m, (β j, 1)`.
   * If `(u, v) ∈ B₀.piece r` (`u ∈ A.piece r`, `v ∈ A.piece (r - 1)`) satisfies `(P, S) * (u, v) = (0, 0)`, then `P * u = 0` and `P * v + S * u = 0`. Multiplying `P * v + S * u = 0` by `u` and using `(P * v) * u = v * (P * u) = 0` gives `0 = (-1)^r * A.deg (S * u * u) = ∑ i : Fin m, (-1)^r * A.deg ((∏ j : Fin (d - 2r), β (i.succAbove j)) * u * u)`. For each `i`, `β i * (∏ j, β (i.succAbove j)) * u = P * u = 0`, so if `u ≠ 0` every summand in the nonempty sum (`m ≥ 1`) is `> 0` by `SatisfiesMixedHodgeRiemannUpTo A KA k` at degree `r ≤ k`, forcing `u = 0`. Then `P * v = 0` gives `(β ⟨0, _⟩ * P) * v = 0`, forcing `v = 0` by `SatisfiesMixedHardLefschetzUpTo A KA k` at degree `r - 1 ≤ k`.
5. **Unmixed diagonal Hodge–Riemann positivity on `(B₀, KB₀)` for `1 ≤ r ≤ k`**:
   * For `β ∈ KA` and nonzero `(u, v) ∈ B₀.piece r` (`u ∈ A.piece r`, `v ∈ A.piece (r - 1)`) satisfying `(β, 1)^{m + 1} * (u, v) = 0` (`m = d + 1 - 2r ≥ 1`), surjectivity of `β^{m + 1} : A.piece (r - 1) → A.piece (d + 1 - r)` gives `y ∈ A.piece (r - 1)` with `β^{m + 1} * y = β^m * u`. Setting `u₀ := u - β * y ∈ A.piece r` gives `β^{d - 2r + 1} * u₀ = β^m * u₀ = 0`.
   * From `(β, 1)^{m + 1} * (u, v) = (β^{m + 1} * u, β^{m + 1} * v + (m + 1) • (β^m * u)) = (0, 0)`, obtain `β^{m + 2} * y = 0` (`y` is `β`-primitive in degree `r - 1 ≤ k`) and `β^{m + 1} * (v + (m + 1) • y) = 0`, hence `v = -((m + 1 : ℝ) • y)` by injectivity of `β^{m + 1}` on `A.piece (r - 1)`.
   * Direct ring expansion using `β^m * u₀ = 0` cancels the `u₀ * y` cross terms and yields
     `(-1)^r * B₀.deg ((β, 1)^m * (u, v) * (u, v)) = (m : ℝ) * ((-1)^r * A.deg (β^{d - 2r} * u₀ * u₀)) + ((m + 2 : ℝ) * ((-1)^{r - 1} * A.deg (β^{d - 2(r - 1)} * y * y))) > 0`
     because `(u, v) ≠ 0` forces `u₀ ≠ 0` or `y ≠ 0`.
6. **Homotopy propagation to arbitrary mixed tuples `(L̃₀, L̃)` in `KB₀` for `1 ≤ r ≤ k`**:
   * Along `L̃_j(t) = (1 - t) • L̃₀ + t • L̃_j ∈ KB₀` (`t ∈ Set.Icc (0 : ℝ) 1`, using `Convex ℝ KB₀`), set `P̃(t) = ∏ j : Fin m, L̃_j(t)` and `M̃(t) = L̃₀^2 * P̃(t)`. By Step 4 in degrees `r` and `r - 1`, `IsLefschetzMultiplier B₀ r (P̃ t)` and `IsLefschetzMultiplier B₀ (r - 1) (M̃ t)` hold for every `t ∈ [0, 1]`.
   * Using `w_t(z) = invMulPieceMap B₀ _ (M̃ t) _ _ (L̃₀ * P̃(t) * z) ∈ B₀.piece (r - 1)` and `π_t(z) = z - L̃₀ * w_t(z) ∈ B₀.piece r`, define on the fixed space `B₀.piece r` the symmetric bilinear form
     `G_t(z₁, z₂) = (-1)^r * B₀.deg (P̃(t) * π_t(z₁) * π_t(z₂)) + ∑ a, (b.coord a (w_t z₁)) * (b.coord a (w_t z₂))`,
     where `b = finBasisPiece B₀ (r - 1)`.
   * Verify: (i) `(t, z) ↦ G_t(z, z)` is continuous on `[0, 1] × B₀.piece r` (Cramer/adjugate continuity of `invMulPieceMap` in `moduleTopology ℝ`); (ii) for every `t ∈ [0, 1]`, `G_t` is symmetric and nondegenerate on `B₀.piece r` (testing `G_t(z₁, L̃₀ * y) = 0` forces `w_t(z₁) = 0`, then `B₀.poincare_duality` and `IsLefschetzMultiplier B₀ r (P̃ t)` force `z₁ = 0`); (iii) at `t = 0`, `G_0(z, z) > 0` for all `z ≠ 0` by Step 5 (rescaling `L̃₀ = c₀ • (β₀, 1)`).
   * On the compact Euclidean unit sphere `S = {z : B₀.piece r | ∑ i, (br.coord i z)^2 = 1}`, if `G_1(z_*, z_*) ≤ 0` for some `z_* ∈ S`, let `t_* = sInf {t ∈ Set.Icc 0 1 | ∃ z ∈ S, G_t(z, z) ≤ 0}`. Compactness of `S` yields `z₀ ∈ S` with `G_{t_*}(z₀, z₀) ≤ 0` and `0 < t_* ≤ 1`. Continuity from `[0, t_*)` shows `G_{t_*}(z, z) ≥ 0` for all `z ∈ B₀.piece r`; symmetry, positive semidefiniteness, and nondegeneracy of `G_{t_*}` force `G_{t_*}(z₀, z₀) > 0` (by Cauchy–Schwarz `(G u v)^2 ≤ (G u u)(G v v)`), contradiction. For `L̃₀ * P̃(1) * z = 0` (`z ≠ 0`), `w_1(z) = 0` and `π_1(z) = z`, so `(-1)^r * B₀.deg (P̃(1) * z * z) = G_1(z, z) > 0`.

### 3. `BlowupEnlargement.lean` — Colon Descent, Degree-`1` Rank Increment, and `Claim.truncated_mixed_hodge_riemann_blowup`

* **Tautological truncated colon descent**: for any `X : GradedPoincareDualityAlgebra (d + 1)`, `KX ⊆ X.piece 1` satisfying `SatisfiesMixedHodgeRiemannUpTo X KX k` (`2k ≤ d`), and `L_* ∈ KX` with `hpos : 0 < X.deg (L_* ^ (d + 1))`, `C = cutGPDA X L_* hpos` and `KC = cutCone X L_* KX hpos` satisfy `SatisfiesMixedHodgeRiemannUpTo C KC k`: lift `L̄₀, L̄_i ∈ KC` to `L₀, L_i ∈ KX` and `z̄ ∈ C.piece r \ {0}` to `z ∈ X.piece r \ {0}`, prepend `L_*` via `Fin.cons L_* L` to form `(d + 1 - 2r)` polarizations in `KX`, use `cutMk_eq_zero_iff` and `cutDeg_mk`, and deduce `SatisfiesMixedHardLefschetzUpTo C KC k` via `mixedHardLefschetzUpTo_of_mixedHodgeRiemannUpTo`.
* **Degree-`1` isomorphism and `IsOpenConvexCone C KC` for `d ≥ 2`**:
  * For `h ∈ KA` and `hx = ι h + x ∈ KB`, `0 < B.deg (hx ^ (d + 1))` holds by Step 3 of `TruncatedTensorHR`.
  * Suppose `z ∈ B.piece 1` satisfies `cutMk B hx z = 0`, i.e., `hx * z = 0`. Write `z = ι u + c • x` (`u ∈ A.piece 1`, `c : ℝ`). Then `(ι h + x) * (ι u + c • x) = ι (h * u) + ι (u + c • h) * x = 0`. Bijectivity in `IsDualNumbersExtensionWith` gives `h * u = 0` and `u + c • h = 0` (`u = -(c • h)`), hence `c • h^2 = 0`. Since `2 ≤ d`, multiplying by `h^(d - 2)` gives `c • h^d = 0`, and applying `A.deg` with `0 < A.deg (h^d)` yields `c = 0`, `u = 0`, and `z = 0`.
  * Thus `cutPieceOneMap B hx hpos : B.piece 1 →ₗ[ℝ] C.piece 1` is both injective and surjective, yielding a `LinearEquiv` `e₁ : B.piece 1 ≃ₗ[ℝ] C.piece 1`. Hence `Module.finrank ℝ (C.piece 1) = Module.finrank ℝ (B.piece 1) = Module.finrank ℝ (A.piece 1) + 1`, and `e₁` is a homeomorphism in `moduleTopology ℝ`, so `KC = e₁ '' KB` (`cutCone_eq_image`) satisfies `IsOpenConvexCone C KC`.
* **Degree-`d` volume preservation**:
  * For `α : Fin d → A.piece 1`, set `P = ∏ i : Fin d, (α i : A.Carrier) ∈ A.piece d`. Since `(h : A.Carrier) * P ∈ A.piece (d + 1) = ⊥`, `(h : A.Carrier) * P = 0`, so
    `C.deg (∏ i, cutMk B hx (ι (α i))) = C.deg (cutMk B hx (ι P)) = B.deg ((ι h + x) * ι P) = B.deg (ι (h * P) + ι P * x) = A.deg P`.
* Assemble `Claim.truncated_mixed_hodge_riemann_blowup`.

### 4. `VolumePolynomials.lean` — `n`-Step Enlargement and `Claim.truncated_mixed_hr_volume_polynomial_identities`

* **Homogeneity and continuity of `gpdaVolumePoly`**:
  * `gpdaVolumePoly_mem_homogeneousSubmodule`: each `∏ j : Fin d, MvPolynomial.X (f j)` has degree `d` (`MvPolynomial.isHomogeneous_X` and `IsHomogeneous.prod`), so `gpdaVolumePoly A χ ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℝ d`.
  * `continuous_gpdaVolumePoly`: in `moduleTopology ℝ`, `χ ↦ ⟨gpdaVolumePoly A χ, _⟩` is continuous `(Fin n → A.piece 1) → HomogeneousPolySpace d n`.
* **Open convex cone perturbation lemma**:
  * `add_smul_mem_of_mem_closure_openConvexCone`: if `IsOpenConvexCone A K`, `u ∈ closure K`, `h₀ ∈ K`, and `0 < ε`, then `u + ε • h₀ ∈ K`. Proof: `w ↦ h₀ + ε⁻¹ • (u - w)` is continuous in `moduleTopology ℝ (A.piece 1)` and maps `u ↦ h₀ ∈ K`, so `K ∩ {w | h₀ + ε⁻¹ • (u - w) ∈ K}` is nonempty; for `w ∈ K` with `w' = h₀ + ε⁻¹ • (u - w) ∈ K`, `(1/2 : ℝ) • ((2 : ℝ) • w) + (1/2 : ℝ) • ((2 * ε : ℝ) • w') = u + ε • h₀ ∈ K`.
  * In a single blowup step `A → C` (`ι_C : A.piece 1 →ₗ[ℝ] C.piece 1` given by `u ↦ cutPieceOneMap B hx hpos ⟨ι u, _⟩` and `e_C := cutPieceOneMap B hx hpos x`), verify:
    1. `e_C ∉ LinearMap.range ι_C` and `Function.Injective ι_C`;
    2. for all `u ∈ KA` and `c > 0`, `ι_C u + c • e_C ∈ KC`;
    3. for all `u ∈ closure KA`, `ι_C u ∈ closure KC` (as `ε → 0⁺` along `ι_C (u + ε • h₀) + ε • e_C ∈ KC`);
    4. `gpdaVolumePoly C (ι_C ∘ χ) = gpdaVolumePoly A χ`.
* **Proof of `DimEnlargedMixedHRVolumePolys d k n = MixedHRVolumePolys d k n`**:
  * `⊆` is immediate. For `⊇`, iterate the single blowup step `m = n - Module.finrank ℝ (A.piece 1)` times by induction on `m`; each step increments `finrank` by `1`, maps `closure` into `closure`, and preserves `gpdaVolumePoly`.
* **Proof of `closure (StrictMixedHRVolumePolys d k n) = closure (MixedHRVolumePolys d k n)`**:
  * First prove `StrictMixedHRVolumePolys d k n ⊆ MixedHRVolumePolys d k n` via `subset_closure`, hence `closure (StrictMixedHRVolumePolys d k n) ⊆ closure (MixedHRVolumePolys d k n)` by `closure_mono`.
  * Conversely, by `closure_minimal` and `isClosed_closure`, it suffices to prove `MixedHRVolumePolys d k n ⊆ closure (StrictMixedHRVolumePolys d k n)`.
  * Given `F` witnessed by `(A, KA)` and `ℓ : Fin n → A.piece 1` with `ℓ i ∈ closure KA`, iterate the single blowup step `n` times to obtain `(A_n, K_n)`, a linear injection `ι_n : A.piece 1 →ₗ[ℝ] A_n.piece 1` preserving `gpdaVolumePoly`, and `E : Fin n → A_n.piece 1` such that:
    1. `∀ (w : A.piece 1) (a : Fin n → ℝ), ι_n w + ∑ r : Fin n, a r • E r = 0 → w = 0 ∧ ∀ r, a r = 0`;
    2. `∀ u ∈ KA, ∀ c : Fin n → ℝ, (∀ r, 0 < c r) → ι_n u + ∑ r : Fin n, c r • E r ∈ K_n`.
  * Pick `h₀ ∈ KA` (`KA.Nonempty`), define the strictly positive matrix `M (i r : Fin n) : ℝ := (if i = r then 1 else 0) + 1 ≥ 1 > 0`, and for every `ε > 0` define `ℓ̃_ε : Fin n → A_n.piece 1` by
    `ℓ̃_ε i := ι_n (ℓ i + ε • h₀) + ∑ r : Fin n, (ε * M i r) • E r`.
  * For every `ε > 0`: (a) `ℓ i + ε • h₀ ∈ KA` and `ε * M i r > 0`, so `ℓ̃_ε i ∈ K_n`; (b) `LinearIndependent ℝ ℓ̃_ε` holds deterministically without determinants: if `∑ i, λ i • ℓ̃_ε i = 0`, property (1) gives `ε * ∑ i, λ i * M i r = 0`, i.e. `λ r + ∑ i, λ i = 0` for each `r : Fin n`, and summing over `r` yields `(n + 1 : ℝ) * ∑ i, λ i = 0`, so `∑ i, λ i = 0` and `λ r = 0` for all `r`; (c) hence `⟨gpdaVolumePoly A_n ℓ̃_ε, _⟩ ∈ StrictMixedHRVolumePolys d k n`.
  * Letting `ε = (m + 1 : ℝ)⁻¹ → 0` as `m → ∞`, continuity of `gpdaVolumePoly A_n` shows `⟨gpdaVolumePoly A_n ℓ̃_ε, _⟩ → ⟨gpdaVolumePoly A_n (ι_n ∘ ℓ), _⟩ = F`, proving `F ∈ closure (StrictMixedHRVolumePolys d k n)`.

### 5. `Solution.lean` — Public Export

Directly import `TruthMines.Results.TruncatedHodgeRiemannBlowup.Statement`, `BlowupEnlargement`, and `VolumePolynomials`, and export the two public theorems in 1-to-1 bijection with `Claim.*`:

* `public theorem truncated_mixed_hodge_riemann_blowup : Claim.truncated_mixed_hodge_riemann_blowup`
* `public theorem truncated_mixed_hr_volume_polynomial_identities : Claim.truncated_mixed_hr_volume_polynomial_identities`
