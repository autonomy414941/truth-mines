/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Sets.Opens
public import TruthMines.Core.Geometry.Hodge.ChernWeil.DeRham
public import TruthMines.Core.Geometry.Hodge.ChernWeil.HodgeCircleType
public import TruthMines.Core.Geometry.Hodge.ChernWeil.HolomorphicBundleCharts

/-!
# Result Statement: The Rational Hodge Conjecture (Zariski-Support Formulation)

Formalizes the unconditional **Rational Hodge Conjecture** (Pierre Deligne, *The Hodge Conjecture*,
Clay Mathematics Institute, 2000 / rev. 2006; reprinted in *The Millennium Prize Problems*, Clay
Math. Inst. / Amer. Math. Soc., 2006, pp. 45–53, Section 1, p. 2) in its classical codimension-`≥ p`
Zariski-support formulation atop `TruthMines.Core` and `Mathlib`:

> "On a projective non-singular algebraic variety over $\mathbb{C}$, any Hodge class is a rational
> linear combination of classes $\operatorname{cl}(Z)$ of algebraic cycles."
> — P. Deligne, *The Hodge Conjecture*, Clay Mathematics Institute (2000 / rev. 2006), §1, p. 2
> (where a Hodge class in degree $2p$ is defined on the same page as a class in $H^{2p}(X, \mathbb{Q})$
> whose image in $H^{2p}(X, \mathbb{C})$ has Hodge type $(p, p)$).

## Clauses Formalized

1. **Complex Projective Spaces & Embedded Smooth Projective Algebraic Varieties**:
   - `ComplexProjectiveSpace N` (`Projectivization ℂ (Fin (N + 1) → ℂ)`) equipped with the quotient
     Euclidean topology from `{ v : Fin (N + 1) → ℂ // v ≠ 0 }` and the `(N + 1)` standard
     inhomogeneous affine charts `inAffineChart i` / `affineCoord i : U_i → (Fin N → ℂ)`.
   - `IsProjectiveAlgebraicSet Z` (`Z = projectiveZeroLocus S` for a homogeneous polynomial system
     `S ⊆ ℂ[Z₀, …, Z_N]`, closed in the quotient topology via
     `isClosed_of_isProjectiveAlgebraicSet`) and `IsIrreducibleProjectiveVariety V`.
   - `IsSmoothProjectiveVariety X n`: `X ⊆ ℙ^N(ℂ)` is a nonempty connected projective algebraic set
     whose complex manifold structure `[ChartedSpace (Fin n → ℂ) ↥X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ ↥X]`
     makes each standard affine coordinate inclusion `y ↦ affineCoord i y.1` holomorphic with a
     local holomorphic retraction `r : W → ↥X` (`r (affineCoord i y.1) = y` near `x`). By the
     chain rule, this uniquely pins down the `n`-dimensional embedded complex submanifold structure
     on `↥X` up to biholomorphism and excludes singular algebraic sets.

2. **Rational Betti Subspace `H^{2p}(X(ℂ), ℚ)` and Hodge `(p, p)` Subspace `H^{p, p}(X)`**:
   - Cohomology classes live in `Core`'s genuine smooth de Rham quotient
     `VarietyDeRhamCohomology X n (2 * p)` (`SmoothDeRhamCohomology (E := Fin n → ℂ) (M := ↥X) (2 * p)`).
   - `IsRationalDeRhamClass X n p γ`: `γ` is represented by a closed smooth `2p`-form `α` whose
     period integral `chainIntegral c α.val` over every smooth singular `2p`-cycle `c`
     (`IsSmoothSingularCycle (2 * p) c` on `SmoothSingularSimplex (Fin n → ℂ) ↥X (2 * p) →₀ ℤ`)
     belongs to `ℚ ⊂ ℂ`. By de Rham's theorem and smooth approximation of continuous singular
     chains, this characterizes the image of `H^{2p}_sing(X(ℂ), ℚ) → H^{2p}_dR(X(ℂ), ℂ)`.
   - `IsHodgePPClass X n p γ`: `γ` is represented by a closed smooth `2p`-form `α` of pointwise
     Hodge circle type `(p, p)` (`α.val.HasHodgeType p` from `Core`). Because every smooth
     projective complex variety is Kähler (via the Fubini–Study metric), harmonic `(p, p)`
     representatives are simultaneously `d`-closed and of pure bidegree `(p, p)`, so this equals
     `H^{p, p}(X) ⊆ H^{2p}_dR(X(ℂ), ℂ)`.

3. **Rational Classes Supported in Codimension `≥ p` (`IsRationalSupportedInCodimension`)**:
   - `HasCodimensionAtLeast X Z p`: `Z ⊆ X` is a projective algebraic set every nonempty
     irreducible projective subvariety `W ⊆ Z` of which admits a strict chain
     `W = V₀ ⊂ V₁ ⊂ … ⊂ V_p ⊆ X` of irreducible projective subvarieties of `X` (catenary projective
     codimension `codim_X(W) ≥ p`).
   - `IsRationalSupportedInCodimension X n p γ`: `γ` is rational (`IsRationalDeRhamClass X n p γ`)
     and there exists a projective algebraic subset `Z ⊆ X` of codimension at least `p` in `X`
     such that `γ` restricts to zero in the smooth de Rham cohomology of the open complement
     `X \ Z` (`IsExactOnOpen (complementOpen X Z _) (2 * p)`). Building `IsRationalDeRhamClass`
     into the predicate ensures it is genuinely `ℚ`-linear even at `p = 0`.

## Equivalence & Classical Bridge Note

- **Connected Components**: Every smooth projective algebraic variety over `ℂ` decomposes into
  finitely many connected smooth projective components `X₁ ⊔ … ⊔ X_m ⊆ ℙ^N(ℂ)` of pure dimensions
  `n₁, …, n_m`, and both `H^{2p}(-, ℚ) ∩ H^{p, p}(-)` and codimension-`p` algebraic cycles split
  as direct sums across components; quantifying over all `(N, n)` and connected `X ⊆ ℙ^N(ℂ)` is
  therefore equivalent to quantifying over arbitrary smooth projective varieties over `ℂ`.
- **Classical Bridge Between Cycle-Class `ℚ`-Span and Codimension-`≥ p` Zariski Support**
  (unformalized classical comparison step; see P. Deligne, *Théorie de Hodge, III*, Publ. Math.
  IHÉS 44, 1974, Corollary 8.2.8, p. 40, and C. Voisin, *Hodge Theory and Complex Algebraic
  Geometry, I*, §11.1.2): By Deligne's *Théorie de Hodge, III*, Corollary 8.2.8 (applied via
  resolution of singularities `Z̃ → Z` of a projective algebraic subset `Z ⊆ X` with
  `codim_X(Z) ≥ p`), the kernel of the restriction `H^{2p}(X(ℂ), ℚ) → H^{2p}(X(ℂ) \ Z(ℂ), ℚ)` is
  the image of the Gysin pushforward from the pure `(n - p)`-dimensional components of `Z̃`, namely
  the `ℚ`-span `Span_ℚ { cl(Z_i) }` of the fundamental cycle classes of the codimension-`p`
  irreducible components `Z_i ⊆ Z` (components of codimension `> p` have complex dimension `< n - p`
  and contribute zero in degree `2p`). Universal coefficients over `ℚ` and de Rham's theorem on the
  paracompact smooth open manifold `U = X(ℂ) \ Z(ℂ)` make `H^{2p}(U, ℚ) ↪ H^{2p}(U, ℂ) ≅ H^{2p}_dR(U, ℂ)`
  injective, so a rational class `γ ∈ H^{2p}(X(ℂ), ℚ)` lies in
  `Span_ℚ { cl(Z_i) : codim_X Z_i = p }` if and only if `IsRationalSupportedInCodimension X n p γ`
  holds.
- **Companion Sanity Module (`Witness.lean`)**: Machine-checks `∂² = 0` on smooth singular chains,
  a chain-map bridge `smoothToBettiChain` to `Core`'s singular chain complex
  `TruthMines.Core.NumberTheory.Transcendence.Betti.chain`, extension-independence of
  `simplexIntegral`, 1D Stokes sign calibration (`chainIntegral c (dη) = chainIntegral (∂c) η` for
  `0`-forms `η` and `1`-chains `c`), compatibility with `Core`'s `nativeHolomorphicChernTypes`,
  `0`-dimensional non-vacuity and irrational-period exclusion on `ℙ⁰(ℂ)`, and a
  positive-dimensional (`n = 1, p = 1`) witness on `ℙ¹(ℂ)` constructing a nonzero compactly
  supported `(1, 1)` bump form on the finite chart (`p1HodgeClass`) with period `1 ∈ ℚ` on an
  explicit smooth `2`-cycle and exact restriction outside a codimension-`1` point (without proving
  rationality of its periods over arbitrary smooth `2`-cycles on `ℙ¹(ℂ)`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.RationalHodgeConjecture

open Set Filter Topology TopologicalSpace MeasureTheory
open TruthMines.Core.Geometry.Hodge
open scoped Manifold ContDiff LinearAlgebra.Projectivization BigOperators

/-! ## 1. Complex Projective Space `ℙ^N(ℂ)`, Standard Affine Charts, and Algebraic Subsets -/

/-- Complex projective `N`-space `ℙ^N(ℂ) = (ℂ^{N+1} \ {0}) / ℂˣ`. -/
abbrev ComplexProjectiveSpace (N : ℕ) : Type :=
  Projectivization ℂ (Fin (N + 1) → ℂ)

/-- Quotient Euclidean topology on `ℙ^N(ℂ)` inherited from `{ v : Fin (N + 1) → ℂ // v ≠ 0 }`. -/
instance instTopologicalSpaceComplexProjectiveSpace (N : ℕ) :
    TopologicalSpace (ComplexProjectiveSpace N) :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance

/-- Standard `i`-th affine open chart `U_i = { [z₀ : … : z_N] ∈ ℙ^N(ℂ) | z_i ≠ 0 }`. -/
def inAffineChart {N : ℕ} (i : Fin (N + 1)) (x : ComplexProjectiveSpace N) : Prop :=
  Projectivization.lift (fun v : { v : Fin (N + 1) → ℂ // v ≠ 0 } => v.1 i ≠ 0)
    (fun a b t h => by
      have ht : t ≠ 0 := by
        intro ht0
        rw [ht0, zero_smul] at h
        exact a.2 h
      exact propext ⟨fun hai hbi => hai (by rw [h, Pi.smul_apply, smul_eq_mul, hbi, mul_zero]),
        fun hbi hai => hbi ((mul_eq_zero.mp (by
          simpa [h, Pi.smul_apply, smul_eq_mul] using hai)).resolve_left ht)⟩)
    x

/-- Inhomogeneous affine coordinates `U_i → ℂ^N`, sending `[z₀ : … : z_N]` to
`j ↦ z_{i.succAbove j} / z_i`. -/
def affineCoord {N : ℕ} (i : Fin (N + 1)) (x : ComplexProjectiveSpace N) : Fin N → ℂ :=
  Projectivization.lift
    (fun v : { v : Fin (N + 1) → ℂ // v ≠ 0 } => fun j : Fin N => v.1 (i.succAbove j) / v.1 i)
    (fun a b t h => by
      have ht : t ≠ 0 := by
        intro ht0
        rw [ht0, zero_smul] at h
        exact a.2 h
      funext j
      have hj : a.1 (i.succAbove j) = t * b.1 (i.succAbove j) := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun h (i.succAbove j)
      have hi : a.1 i = t * b.1 i := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrFun h i
      rw [hj, hi, mul_div_mul_left _ _ ht])
    x

/-- A family of homogeneous polynomials in `ℂ[Z₀, …, Z_N]`. -/
def IsHomogeneousSystem (N : ℕ) (S : Set (MvPolynomial (Fin (N + 1)) ℂ)) : Prop :=
  ∀ F ∈ S, ∃ d : ℕ, F.IsHomogeneous d

/-- Common projective zero locus `V_+(S) ⊆ ℙ^N(ℂ)` of a polynomial family `S`. -/
def projectiveZeroLocus {N : ℕ} (S : Set (MvPolynomial (Fin (N + 1)) ℂ)) :
    Set (ComplexProjectiveSpace N) :=
  { x | ∀ (v : Fin (N + 1) → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = x →
      ∀ F ∈ S, MvPolynomial.eval v F = 0 }

/-- Subset `Z ⊆ ℙ^N(ℂ)` cut out by a family of homogeneous polynomials. -/
def IsProjectiveAlgebraicSet {N : ℕ} (Z : Set (ComplexProjectiveSpace N)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin (N + 1)) ℂ), IsHomogeneousSystem N S ∧ Z = projectiveZeroLocus S

/-- Every projective algebraic subset `Z ⊆ ℙ^N(ℂ)` is closed in the classical quotient topology. -/
theorem isClosed_of_isProjectiveAlgebraicSet {N : ℕ} {Z : Set (ComplexProjectiveSpace N)}
    (hZ : IsProjectiveAlgebraicSet Z) : IsClosed Z := by
  rcases hZ with ⟨S, hS, rfl⟩
  rw [isClosed_coinduced]
  have hpre : (Projectivization.mk' ℂ : { v : Fin (N + 1) → ℂ // v ≠ 0 } → ComplexProjectiveSpace N) ⁻¹'
      projectiveZeroLocus S =
      ⋂ F ∈ S, (fun v : { v : Fin (N + 1) → ℂ // v ≠ 0 } => MvPolynomial.eval v.1 F) ⁻¹' {0} := by
    ext ⟨v, hv⟩
    simp only [mem_preimage, projectiveZeroLocus, Set.mem_ofPred_eq, mem_iInter, mem_singleton_iff]
    constructor
    · intro h F hF
      exact h v hv rfl F hF
    · intro h w hw hmk F hF
      obtain ⟨d, hd⟩ := hS F hF
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ w v hw hv).mp hmk
      have hscale : MvPolynomial.eval ((a : ℂ) • v) F = (a : ℂ) ^ d * MvPolynomial.eval v F := by
        rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hdeg : (∑ i ∈ m.support, m i) = d := by
          simpa [Finsupp.sum, Finsupp.weight_apply] using hd (MvPolynomial.mem_support_iff.mp hm)
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
        ring
      have hwv : w = (a : ℂ) • v := by simpa [Units.smul_def] using ha.symm
      rw [hwv, hscale, h F hF, mul_zero]
  rw [hpre]
  refine isClosed_biInter fun F _ => isClosed_singleton.preimage ?_
  have hcont : Continuous (fun v : Fin (N + 1) → ℂ => MvPolynomial.eval v F) := by
    rw [funext (fun v => MvPolynomial.eval_eq v F)]
    exact continuous_finsetSum _ fun m _ =>
      continuous_const.mul (continuous_finsetProd _ fun i _ => (continuous_apply i).pow _)
  exact hcont.comp continuous_subtype_val

/-- Nonempty Zariski-irreducible projective subvariety `V ⊆ ℙ^N(ℂ)`. -/
def IsIrreducibleProjectiveVariety {N : ℕ} (V : Set (ComplexProjectiveSpace N)) : Prop :=
  V.Nonempty ∧ IsProjectiveAlgebraicSet V ∧
    ∀ A B : Set (ComplexProjectiveSpace N),
      IsProjectiveAlgebraicSet A → IsProjectiveAlgebraicSet B → V ⊆ A ∪ B → V ⊆ A ∨ V ⊆ B

/-- Connected smooth `n`-dimensional projective algebraic subvariety `X ⊆ ℙ^N(ℂ)`, whose complex
manifold structure on `↥X` embeds holomorphically into each standard affine chart `U_i` with a
local holomorphic retraction. -/
def IsSmoothProjectiveVariety {N : ℕ} (X : Set (ComplexProjectiveSpace N)) (n : ℕ)
    [ChartedSpace (Fin n → ℂ) ↥X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ ↥X] : Prop :=
  IsProjectiveAlgebraicSet X ∧
  Nonempty ↥X ∧
  ConnectedSpace ↥X ∧
  ∀ (x : ↥X) (i : Fin (N + 1)), inAffineChart i x.1 →
    ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) ∞ (fun y : ↥X => affineCoord i y.1) x ∧
    ∃ (W : Set (Fin N → ℂ)) (r : (Fin N → ℂ) → ↥X),
      IsOpen W ∧ affineCoord i x.1 ∈ W ∧
      ContMDiffOn 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ r W ∧
      ∀ᶠ y : ↥X in 𝓝 x, affineCoord i y.1 ∈ W ∧ r (affineCoord i y.1) = y

/-! ## 2. Smooth Singular Cycles and Rational / Hodge `(p, p)` de Rham Classes -/

/-- Standard geometric `k`-simplex `Δ^k = { t ∈ ℝ^k | (∀ i, 0 ≤ t_i) ∧ ∑_i t_i ≤ 1 }`. -/
def stdGeomSimplex (k : ℕ) : Set (Fin k → ℝ) :=
  { t | (∀ i : Fin k, 0 ≤ t i) ∧ (∑ i : Fin k, t i) ≤ 1 }

/-- `j`-th affine face inclusion `δ_j : ℝ^k → ℝ^{k+1}` mapping `Δ^k` onto the `j`-th face of
`Δ^{k+1}` (`j = 0` omits the origin vertex `0`; `j = i.succ` omits `e_i`). -/
def simplexFaceMap (k : ℕ) (j : Fin (k + 2)) (t : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cases (@Fin.cons k (fun _ => ℝ) (1 - ∑ r : Fin k, t r) t)
    (fun i => @Fin.insertNth k (fun _ => ℝ) i (0 : ℝ) t) j

/-- `simplexFaceMap k j` maps `Δ^k` into `Δ^{k+1}`. -/
theorem simplexFaceMap_mem {k : ℕ} (j : Fin (k + 2)) {t : Fin k → ℝ}
    (ht : t ∈ stdGeomSimplex k) : simplexFaceMap k j t ∈ stdGeomSimplex (k + 1) := by
  rcases ht with ⟨hnonneg, hsum⟩
  refine Fin.cases ?_ ?_ j
  · constructor
    · intro r
      refine Fin.cases ?_ ?_ r
      · simp only [simplexFaceMap, Fin.cases_zero, Fin.cons_zero]
        linarith
      · intro s
        simpa [simplexFaceMap] using hnonneg s
    · simp [simplexFaceMap, Fin.sum_univ_succ]
  · intro i
    constructor
    · intro r
      by_cases hri : r = i
      · subst hri
        simp [simplexFaceMap]
      · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hri
        simpa [simplexFaceMap] using hnonneg s
    · simp [simplexFaceMap, Fin.sum_univ_succAbove _ i, hsum]

/-- Smooth singular `k`-simplex `Δ^k → M` admitting a `C^∞` extension to an open neighborhood of
`Δ^k` in `ℝ^k`. Equality of `SmoothSingularSimplex` values depends only on `toFun : Δ^k → M`. -/
structure SmoothSingularSimplex (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (k : ℕ) where
  toFun : stdGeomSimplex k → M
  exists_smooth_ext :
    ∃ (U : Set (Fin k → ℝ)) (Φ : (Fin k → ℝ) → M),
      IsOpen U ∧ stdGeomSimplex k ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) ∞ Φ U ∧
      ∀ t : stdGeomSimplex k, Φ t.1 = toFun t

/-- `j`-th `k`-dimensional face of a smooth singular `(k + 1)`-simplex. -/
def SmoothSingularSimplex.face {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {k : ℕ}
    (σ : SmoothSingularSimplex E M (k + 1)) (j : Fin (k + 2)) :
    SmoothSingularSimplex E M k where
  toFun t := σ.toFun ⟨simplexFaceMap k j t.1, simplexFaceMap_mem j t.2⟩
  exists_smooth_ext := by
    obtain ⟨U, Φ, hUo, hUsub, hΦ, hΦeq⟩ := σ.exists_smooth_ext
    have hface_smooth : ContDiff ℝ ∞ (simplexFaceMap k j) := by
      refine Fin.cases ?_ ?_ j
      · change ContDiff ℝ ∞
          (fun t : Fin k → ℝ => @Fin.cons k (fun _ => ℝ) (1 - ∑ r : Fin k, t r) t)
        rw [contDiff_pi]
        intro r
        refine Fin.cases ?_ ?_ r
        · simpa using contDiff_const.sub
            (ContDiff.sum fun s _ => contDiff_apply ℝ (fun _ : Fin k => ℝ) s)
        · intro s
          simpa using contDiff_apply ℝ (fun _ : Fin k => ℝ) s
      · intro i
        change ContDiff ℝ ∞ (fun t : Fin k → ℝ => @Fin.insertNth k (fun _ => ℝ) i (0 : ℝ) t)
        rw [contDiff_pi]
        intro r
        by_cases hri : r = i
        · subst hri
          simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin k → ℝ => (0 : ℝ)))
        · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hri
          simpa using contDiff_apply ℝ (fun _ : Fin k => ℝ) s
    refine ⟨simplexFaceMap k j ⁻¹' U, Φ ∘ simplexFaceMap k j,
      hUo.preimage hface_smooth.continuous,
      fun t ht => hUsub (simplexFaceMap_mem j ht),
      hΦ.comp hface_smooth.contMDiff.contMDiffOn (fun _ hx => hx),
      fun t => hΦeq ⟨simplexFaceMap k j t.1, simplexFaceMap_mem j t.2⟩⟩

/-- Boundary operator `∂_{k+1} : C_{k+1}^∞(M; ℤ) →+ C_k^∞(M; ℤ)` on formal `ℤ`-chains of smooth
singular simplices. -/
def smoothSingularBoundary {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (k : ℕ) :
    (SmoothSingularSimplex E M (k + 1) →₀ ℤ) →+ (SmoothSingularSimplex E M k →₀ ℤ) :=
  Finsupp.liftAddHom fun σ =>
    ∑ j : Fin (k + 2),
      AddMonoidHom.mk' (fun m : ℤ => ((-1 : ℤ) ^ (j : ℕ) * m) • Finsupp.single (σ.face j) (1 : ℤ))
        (fun a b => by simp [mul_add, add_smul])

/-- Predicate that a formal smooth singular `k`-chain `c` is a `k`-cycle (`True` in degree `0`,
and `∂ c = 0` in positive degrees). -/
def IsSmoothSingularCycle {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :
    (k : ℕ) → (SmoothSingularSimplex E M k →₀ ℤ) → Prop
  | 0, _ => True
  | k + 1, c => smoothSingularBoundary k c = 0

/-- Period integral `∫_{Δ^k} σ^* α ∈ ℂ` of a smooth `k`-form `α` over a smooth singular
`k`-simplex `σ`. -/
def simplexIntegral {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}
    (σ : SmoothSingularSimplex E M k) (α : SmoothForm E M k) : ℂ :=
  let Φ : (Fin k → ℝ) → M := Classical.choose (Classical.choose_spec σ.exists_smooth_ext)
  ∫ t in stdGeomSimplex k,
    α.field (Φ t) (fun i : Fin k =>
      mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, E) Φ t (Pi.single i (1 : ℝ)))

/-- `ℤ`-linear period integral `∫_c α ∈ ℂ` of a smooth `k`-form `α` over a smooth singular
`k`-chain `c`. -/
def chainIntegral {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}
    (c : SmoothSingularSimplex E M k →₀ ℤ) (α : SmoothForm E M k) : ℂ :=
  c.sum fun σ m => (m : ℂ) * simplexIntegral σ α

/-- Degree-`k` smooth de Rham cohomology `H^k_dR(X(ℂ), ℂ)` of a complex manifold `↥X` modelled on
`Fin n → ℂ`. -/
abbrev VarietyDeRhamCohomology {N : ℕ} (X : Set (ComplexProjectiveSpace N)) (n k : ℕ)
    [ChartedSpace (Fin n → ℂ) ↥X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ ↥X] : Type :=
  @SmoothDeRhamCohomology (Fin n → ℂ) ↥X _ _ _ _
    (isManifold_real_of_complex (E := Fin n → ℂ) (M := ↥X)) k

/-- `γ ∈ H^{2p}_dR(X(ℂ), ℂ)` lies in the rational Betti subspace `H^{2p}(X(ℂ), ℚ)` (all smooth
singular `2p`-cycle periods belong to `ℚ`). -/
def IsRationalDeRhamClass {N : ℕ} (X : Set (ComplexProjectiveSpace N)) (n p : ℕ)
    [ChartedSpace (Fin n → ℂ) ↥X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ ↥X]
    (γ : VarietyDeRhamCohomology X n (2 * p)) : Prop :=
  letI : IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ ↥X := isManifold_real_of_complex
  ∃ α : ↥(closedForms (E := Fin n → ℂ) (M := ↥X) (2 * p)),
    deRhamClass α = γ ∧
    ∀ c : SmoothSingularSimplex (Fin n → ℂ) ↥X (2 * p) →₀ ℤ,
      IsSmoothSingularCycle (2 * p) c → ∃ q : ℚ, chainIntegral c α.val = (q : ℂ)

/-- `γ ∈ H^{2p}_dR(X(ℂ), ℂ)` has Hodge type `(p, p)` (admits a `d`-closed smooth representative of
pointwise circle weight `(p, p)`). -/
def IsHodgePPClass {N : ℕ} (X : Set (ComplexProjectiveSpace N)) (n p : ℕ)
    [ChartedSpace (Fin n → ℂ) ↥X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ ↥X]
    (γ : VarietyDeRhamCohomology X n (2 * p)) : Prop :=
  letI : IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ ↥X := isManifold_real_of_complex
  ∃ α : ↥(closedForms (E := Fin n → ℂ) (M := ↥X) (2 * p)),
    α.val.HasHodgeType p ∧ deRhamClass α = γ

/-! ## 3. Codimension-`≥ p` Zariski-Closed Support and Algebraic Cohomology Classes -/

/-- Projective algebraic subset `Z ⊆ X` every nonempty irreducible projective subvariety `W ⊆ Z` of
which has catenary projective codimension at least `p` in `X` (`W = V₀ ⊂ V₁ ⊂ … ⊂ V_p ⊆ X`). -/
def HasCodimensionAtLeast {N : ℕ} (X Z : Set (ComplexProjectiveSpace N)) (p : ℕ) : Prop :=
  IsProjectiveAlgebraicSet Z ∧ Z ⊆ X ∧
    ∀ W : Set (ComplexProjectiveSpace N), IsIrreducibleProjectiveVariety W → W ⊆ Z →
      ∃ V : Fin (p + 1) → Set (ComplexProjectiveSpace N),
        V 0 = W ∧
        (∀ r : Fin (p + 1), IsIrreducibleProjectiveVariety (V r) ∧ V r ⊆ X) ∧
        ∀ r : Fin p, V r.castSucc ⊂ V r.succ

/-- Open submanifold `X \ Z` of `↥X` for a projective algebraic subset `Z ⊆ ℙ^N(ℂ)`. -/
def complementOpen {N : ℕ} (X Z : Set (ComplexProjectiveSpace N))
    (hZ : IsProjectiveAlgebraicSet Z) : Opens ↥X :=
  ⟨{ x : ↥X | x.1 ∉ Z },
    ((isClosed_of_isProjectiveAlgebraicSet hZ).preimage continuous_subtype_val).isOpen_compl⟩

/-- Exactness of the pullback of a smooth `k`-form `α` on `↥X` to an open submanifold `U ⊆ ↥X`. -/
def IsExactOnOpen {N n : ℕ} {X : Set (ComplexProjectiveSpace N)}
    [ChartedSpace (Fin n → ℂ) ↥X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ ↥X]
    (U : Opens ↥X) : (k : ℕ) → SmoothForm (Fin n → ℂ) ↥X k → Prop
  | 0, α =>
    letI : IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ ↥X := isManifold_real_of_complex
    ∀ u : U,
      (α.field u.1).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (Subtype.val : U → ↥X) u) = 0
  | k + 1, α =>
    letI : IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ ↥X := isManifold_real_of_complex
    ∃ η : SmoothForm (Fin n → ℂ) U k,
      ∀ u : U,
        η.exteriorDerivative.field u =
          (α.field u.1).compContinuousLinearMap
            (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (Subtype.val : U → ↥X) u)

/-- `γ ∈ H^{2p}_dR(X(ℂ), ℂ)` is a rational class (`IsRationalDeRhamClass X n p γ`) supported on a
Zariski-closed subset `Z ⊆ X` of codimension at least `p` (vanishes in `H^{2p}_dR(X \ Z, ℂ)`; by
Poincaré–Lefschetz duality, Deligne *Théorie de Hodge, III* Cor. 8.2.8, and de Rham's theorem,
equivalent to lying in the `ℚ`-span of cohomology classes of codimension-`p` algebraic
subvarieties of `X`). -/
def IsRationalSupportedInCodimension {N : ℕ} (X : Set (ComplexProjectiveSpace N)) (n p : ℕ)
    [ChartedSpace (Fin n → ℂ) ↥X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ ↥X]
    (γ : VarietyDeRhamCohomology X n (2 * p)) : Prop :=
  letI : IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ ↥X := isManifold_real_of_complex
  IsRationalDeRhamClass X n p γ ∧
    ∃ (Z : Set (ComplexProjectiveSpace N)) (hcodim : HasCodimensionAtLeast X Z p)
      (α : ↥(closedForms (E := Fin n → ℂ) (M := ↥X) (2 * p))),
      deRhamClass α = γ ∧ IsExactOnOpen (complementOpen X Z hcodim.1) (2 * p) α.val

/-! ## 4. Canonical Argument-Free `Claim.*` Proposition -/

namespace Claim

/-- **The Rational Hodge Conjecture** (Deligne, Clay Mathematics Institute, 2000 / rev. 2006, §1,
p. 2, Zariski-support formulation): on every smooth projective complex algebraic variety
`X ⊆ ℙ^N(ℂ)` and for every codimension `p ≥ 0`, every rational de Rham cohomology class
`γ ∈ H^{2p}(X(ℂ), ℚ) ∩ H^{p, p}(X)` is supported on a Zariski-closed algebraic subset of
codimension at least `p` in `X` (`IsRationalSupportedInCodimension X n p γ`). -/
def rationalHodgeConjecture : Prop :=
  ∀ (N n p : ℕ) (X : Set (ComplexProjectiveSpace N))
    [ChartedSpace (Fin n → ℂ) ↥X] [IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ ↥X],
    IsSmoothProjectiveVariety X n →
    ∀ γ : VarietyDeRhamCohomology X n (2 * p),
      IsRationalDeRhamClass X n p γ →
      IsHodgePPClass X n p γ →
      IsRationalSupportedInCodimension X n p γ

end Claim
end TruthMines.Results.RationalHodgeConjecture
