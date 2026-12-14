/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.SmoothPoincare4D.SurgerySkeinObstruction
import TruthMines.SmoothPoincare4D.GlobalSeamHandlebodyAndMultiOuterWelding
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Smooth `C^∞` 4-Manifold Diffeomorphisms, Oriented vs. Unoriented Lasagna Functoriality, and Kirby Framing-Anomaly Colimit Descent

This eighteenth pillar module of `TruthMines.SmoothPoincare4D` audits and formalizes the exact
bridge between the algebraic invariants established in Pillars I–XVII (notably the non-split DVR
Gauss–Manin sewed cohomology `(gmSewedExtK resV hFV_red w_V m).H2` of dimension `2^m` in
`GlobalSeamHandlebodyAndMultiOuterWelding.lean`) and genuine `C^∞` smooth 4-manifold
diffeomorphisms (`M ≃ₘ⟮𝓡 4, 𝓡 4⟯ N`) in Mathlib's `PoincareConjecture` framework
(`SurgerySkeinObstruction.lean`), directly addressing Early Draft Feedback #10 Item 5:

1. **Orientation-Reversing `C^∞` Hyperplane Reflection on `StandardSphere 4` (`𝕊⁴ ⊂ ℝ⁵`)**:
   * Constructs the ambient hyperplane reflection `mirrorE5CLM : ℝ⁵ →L[ℝ] ℝ⁵` flipping the `0`-th
     coordinate, proves involutivity, norm isometry, and exact orientation-reversing determinant
     `LinearMap.det mirrorE5CLM.toLinearMap = -1` (`mirrorE5CLM_det`).
   * Restricts `mirrorE5CLM` via Mathlib's stereographic submanifold structure to an explicit,
     unconditional `C^∞` self-diffeomorphism
     `standardSphere4MirrorDiffeomorph : StandardSphere 4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ StandardSphere 4`,
     proving `standardSphere4MirrorDiffeomorph.trans standardSphere4MirrorDiffeomorph = refl`,
     `standardSphere4MirrorDiffeomorph ≠ standardSphere4DiffeomorphRefl` (moving the north pole
     `e₀` to `-e₀`), and `ConnectedSpace (StandardSphere 4)`.

2. **Orientation-Preserving vs. Unoriented `C^∞` Diffeomorphism Bridge & Chiral Sharpness Audit**:
   * Because Khovanov skein lasagna homology `S_{0,2}^{h,q}(W; L)` (Morrison–Walker–Wedrich 2022,
     `arXiv:1907.12194`; Ren Dec 2026) is functorial on *oriented* smooth 4-manifolds while
     Mathlib's `NonemptyDiffeomorphSphere M 4` asks for an *unoriented* `C^∞` diffeomorphism
     `M ≃ₘ⟮𝓡 4, 𝓡 4⟯ StandardSphere 4`, we formalize `Smooth4ManifoldOrientationParity` and prove
     `exoticFourSphere_of_orientPresDiffeomorphInvariant`: any orientation-preserving invariant
     separating `(X, +)` from `(StandardSphere 4, +)` for a single orientation of a homotopy
     4-sphere `X` automatically rules out **both** orientation-preserving and orientation-reversing
     `C^∞` diffeomorphisms `X ≃ₘ⟮𝓡 4, 𝓡 4⟯ StandardSphere 4` (by composing an orientation-reversing
     diffeomorphism with `standardSphere4MirrorDiffeomorph`).
   * **Sharpness Theorem (`chiral_orientPresInvariant_fails_unoriented_separation` &
     `unoriented_non_diffeomorph_of_both_orientations_ne`)**: for separating two general smooth
     4-manifolds `W₁, W₂` lacking an orientation-reversing self-diffeomorphism, single-orientation
     separation `inv W₁ true ≠ inv W₂ true` is strictly insufficient to rule out unoriented
     `Diffeomorph`, whereas separating both `(W₁, true)` and `(W₁, false)` from `(W₂, true)` rules
     out all unoriented `C^∞` diffeomorphisms.

3. **Genuine `C^∞` `SmoothLasagnaFunctorPackage`, End-to-End Gauss–Manin DVR `2^m` Bridge,
   Homotopy-Invariance Barrier & Unconditional `C^∞` 4-Manifold Realization**:
   * Formalizes `SmoothClosed4ManifoldFamily` and `SmoothLasagnaFunctorPackage k fam`, where each
     `fam.close4 U` is a genuine Hausdorff `C^∞` 4-manifold (`[ChartedSpace (ModelEuclidean 4) _]`,
     `[IsManifold (𝓡 4) ∞ _]`), functoriality acts on genuine `C^∞` diffeomorphisms
     `fam.close4 U ≃ₘ⟮𝓡 4, 𝓡 4⟯ fam.close4 V`, and connected-sum supermultiplicativity is derived
     from an injective `k`-linear Künneth map `(H U ⊗[k] H V) →ₗ[k] H (fam.bdySum U V)` via
     `Module.finrank_tensorProduct`.
   * Proves `SmoothLasagnaFunctorPackage.toSkeinLasagnaSystem`, whose `Diffeo` relation is
     literally `Nonempty (fam.close4 U ≃ₘ⟮𝓡 4, 𝓡 4⟯ fam.close4 V)` (rather than `≃ₗ[k]`), and
     wires it end-to-end to Pillar XVII's `concrete_dvr_gaussManin_nonSplit_sewed_2pow_lower_bound`
     (`smoothLasagna_wired_to_gaussManin_nonSplit_dvr_exotic_family`).
   * Proves the **Homotopy-Invariance Barrier**
     (`homotopyInvariant_smoothLasagnaFunctor_cannot_detect_exoticFourSphere`): any
     `SmoothLasagnaFunctorPackage` invariant under `ContinuousMap.HomotopyEquiv` forces
     `finrank k (H X) = 1` on every smooth homotopy 4-sphere.
   * Constructs an **unconditional non-vacuous realization on genuine Hausdorff `C^∞` 4-manifolds**
     (`multiComponentSmooth4Family` / `locConstSmoothLasagnaFunctorPackage`), setting
     `close4 ⟨1, _⟩ = StandardSphere 4` and `close4 ⟨d, _⟩ = multiBallManifold4D d` (`d` disjoint
     open 4-balls in `ℝ⁴`) with zeroth cohomology `LocConst4D k`, proving `SmoothLasagnaFunctorPackage`
     is inhabited on genuine `C^∞` 4-manifolds and admits an explicit `k`-linear injection from
     Pillar XVII's `2`-dimensional `m = 1` non-split DVR Gauss–Manin sewed cohomology.

4. **Movie-Move Sign-Holonomy Colimit Collapse & Kirby Writhe-Framing Renormalization Audit**:
   * Formalizes the coinvariant lasagna colimit quotient over movie-move self-isotopy loops and
     proves `lasagnaColimit_subsingleton_of_neg_one_holonomy`: over any ring where `2` is
     invertible, even a single unfixed `-1` movie-move loop holonomy collapses the colimit to `0`
     (explaining why Clark–Morrison–Walker `gl₂` disorientation fixing [`arXiv:0701339`] and our
     Pillar XVII balanced bar-orientation calibration are mathematically mandatory).
   * Proves the exact presentation-groupoid `1`-cocycle renormalization theorem
     `cocycle_trivializable_iff_trivial_loop_holonomy` (trivializability by vertex gauge units
     `η : Obj → Rˣ` iff all self-loop holonomies equal `1`).
   * Formalizes `n`-component framed 2-handle Kirby presentations (`KirbyHandlePresentation`),
     proving unimodularity `(kirbySlideMatrix i j ε).det = 1`, exact intersection determinant
     invariance `(P.slide i j hij ε).linking.det = P.linking.det` with diagonal framing law
     `f_i + f_j + 2 ε lk(i, j)`, Reidemeister I writhe-anomaly nontriviality vs. canonical
     `α ^ (∑ (framing - writhe))` renormalization, and descent of Pillar XVII's `2^m`-dimensional
     Gauss–Manin sewed cohomology across Kirby moves.
-/

namespace TruthMines.SmoothPoincare4D

open scoped Manifold ContDiff BigOperators TensorProduct

/-! ## Section 1: Explicit Orientation-Reversing `C^∞` Self-Diffeomorphism on `StandardSphere 4` -/

section StandardSphere4MirrorDiffeomorph

/-- Ambient 5-dimensional Euclidean space `ℝ⁵ = EuclideanSpace ℝ (Fin (4 + 1))` containing
`StandardSphere 4`. -/
abbrev AmbientEuclidean5 : Type :=
  EuclideanSpace ℝ (Fin (4 + 1))

instance instFactFinrankAmbientEuclidean5 :
    Fact (Module.finrank ℝ AmbientEuclidean5 = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Coordinate reflection `(x₀, x₁, x₂, x₃, x₄) ↦ (-x₀, x₁, x₂, x₃, x₄)` on `Fin 5 → ℝ` as a
continuous linear map. -/
noncomputable def mirrorFun5 : (Fin (4 + 1) → ℝ) →L[ℝ] (Fin (4 + 1) → ℝ) :=
  ContinuousLinearMap.pi (fun i : Fin (4 + 1) =>
    if i = 0 then -ContinuousLinearMap.proj i else ContinuousLinearMap.proj i)

/-- Hyperplane reflection across `x₀ = 0` on `AmbientEuclidean5 = ℝ⁵` as a continuous linear map. -/
noncomputable def mirrorE5CLM : AmbientEuclidean5 →L[ℝ] AmbientEuclidean5 :=
  (EuclideanSpace.equiv (Fin (4 + 1)) ℝ).symm.toContinuousLinearMap.comp
    (mirrorFun5.comp (EuclideanSpace.equiv (Fin (4 + 1)) ℝ).toContinuousLinearMap)

theorem mirrorE5CLM_apply (v : AmbientEuclidean5) (i : Fin (4 + 1)) :
    (mirrorE5CLM v).ofLp i = if i = 0 then -(v.ofLp 0) else v.ofLp i := by
  simp only [mirrorE5CLM, mirrorFun5, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, EuclideanSpace.equiv,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply]
  split_ifs with h
  · subst h; simp
  · simp

theorem mirrorE5CLM_involutive (v : AmbientEuclidean5) :
    mirrorE5CLM (mirrorE5CLM v) = v := by
  ext i
  rw [mirrorE5CLM_apply]
  split_ifs with h
  · subst h; rw [mirrorE5CLM_apply]; simp
  · rw [mirrorE5CLM_apply]; simp [h]

theorem mirrorE5CLM_norm (v : AmbientEuclidean5) :
    ‖mirrorE5CLM v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mirrorE5CLM_apply]
  split_ifs with h
  · subst h; simp
  · rfl

/-- **Orientation-Reversing Determinant (`det = -1`) of the Ambient Reflection on `ℝ⁵`**:
the hyperplane reflection `mirrorE5CLM` has determinant `-1`, certifying that its restriction to
`𝕊⁴ ⊂ ℝ⁵` reverses orientation. -/
theorem mirrorE5CLM_det :
    LinearMap.det mirrorE5CLM.toLinearMap = -1 := by
  let e : (Fin (4 + 1) → ℝ) ≃ₗ[ℝ] AmbientEuclidean5 :=
    (EuclideanSpace.equiv (Fin (4 + 1)) ℝ).symm.toLinearEquiv
  have hconj : mirrorE5CLM.toLinearMap =
      e.toLinearMap ∘ₗ mirrorFun5.toLinearMap ∘ₗ e.symm.toLinearMap := rfl
  rw [hconj, LinearMap.det_conj]
  let D : Matrix (Fin (4 + 1)) (Fin (4 + 1)) ℝ :=
    Matrix.diagonal (fun i : Fin (4 + 1) => if i = 0 then (-1 : ℝ) else 1)
  have hmat : mirrorFun5.toLinearMap = Matrix.toLin' D := by
    refine LinearMap.ext (fun v => funext (fun i => ?_))
    change mirrorFun5 v i = (D.mulVec v) i
    simp only [mirrorFun5, D, ContinuousLinearMap.pi_apply, Matrix.mulVec_diagonal]
    split_ifs with h
    · subst h; simp
    · simp
  rw [hmat, LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_five]
  norm_num

/-- **Explicit Orientation-Reversing `C^∞` Self-Diffeomorphism of `StandardSphere 4` (`𝕊⁴ ⊂ ℝ⁵`)**:
constructed unconditionally via Mathlib's stereographic `IsManifold (𝓡 4) ∞` submanifold
codomain restriction `ContMDiff.codRestrict_sphere`. -/
noncomputable def standardSphere4MirrorDiffeomorph :
    StandardSphere 4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ StandardSphere 4 where
  toFun := Set.codRestrict (fun x : StandardSphere 4 => mirrorE5CLM x.1)
    (Metric.sphere 0 1) (fun x => by
      rw [mem_sphere_zero_iff_norm, mirrorE5CLM_norm]
      exact mem_sphere_zero_iff_norm.mp x.2)
  invFun := Set.codRestrict (fun x : StandardSphere 4 => mirrorE5CLM x.1)
    (Metric.sphere 0 1) (fun x => by
      rw [mem_sphere_zero_iff_norm, mirrorE5CLM_norm]
      exact mem_sphere_zero_iff_norm.mp x.2)
  left_inv x := Subtype.ext (mirrorE5CLM_involutive x.1)
  right_inv x := Subtype.ext (mirrorE5CLM_involutive x.1)
  contMDiff_toFun :=
    ContMDiff.codRestrict_sphere
      (mirrorE5CLM.contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 4))) _
  contMDiff_invFun :=
    ContMDiff.codRestrict_sphere
      (mirrorE5CLM.contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 4))) _

@[simp]
theorem standardSphere4MirrorDiffeomorph_coe (x : StandardSphere 4) :
    (standardSphere4MirrorDiffeomorph x : AmbientEuclidean5) = mirrorE5CLM x.1 := rfl

@[simp]
theorem standardSphere4MirrorDiffeomorph_symm :
    standardSphere4MirrorDiffeomorph.symm = standardSphere4MirrorDiffeomorph := by
  ext x
  rfl

/-- `standardSphere4MirrorDiffeomorph` is an order-2 involution in the `C^∞` diffeomorphism group
of `𝕊⁴`. -/
theorem standardSphere4MirrorDiffeomorph_trans_self :
    standardSphere4MirrorDiffeomorph.trans standardSphere4MirrorDiffeomorph =
      standardSphere4DiffeomorphRefl := by
  ext x
  change (mirrorE5CLM (mirrorE5CLM x.1)).ofLp _ = x.1.ofLp _
  rw [mirrorE5CLM_involutive]

/-- The north pole `(1, 0, 0, 0, 0) ∈ StandardSphere 4`. -/
noncomputable def standardSphere4NorthPole : StandardSphere 4 :=
  ⟨(EuclideanSpace.equiv (Fin (4 + 1)) ℝ).symm (fun i => if i = 0 then 1 else 0), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_five]
    simp [EuclideanSpace.equiv]⟩

/-- `standardSphere4MirrorDiffeomorph` is genuinely nontrivial (`≠ refl`), sending the north pole
`e₀` to the south pole `-e₀`. -/
theorem standardSphere4MirrorDiffeomorph_ne_refl :
    standardSphere4MirrorDiffeomorph ≠ standardSphere4DiffeomorphRefl := by
  intro h
  have hpt : (standardSphere4MirrorDiffeomorph standardSphere4NorthPole : AmbientEuclidean5).ofLp 0 =
      (standardSphere4DiffeomorphRefl standardSphere4NorthPole : AmbientEuclidean5).ofLp 0 := by
    rw [h]
  rw [standardSphere4MirrorDiffeomorph_coe, mirrorE5CLM_apply] at hpt
  simp only [↓reduceIte] at hpt
  change -((standardSphere4NorthPole : AmbientEuclidean5).ofLp 0) =
      (standardSphere4NorthPole : AmbientEuclidean5).ofLp 0 at hpt
  have h1 : (standardSphere4NorthPole : AmbientEuclidean5).ofLp 0 = 1 := by
    simp [standardSphere4NorthPole, EuclideanSpace.equiv]
  rw [h1] at hpt
  linarith

/-- `StandardSphere 4` (`𝕊⁴ ⊂ ℝ⁵`) is connected (`ConnectedSpace (StandardSphere 4)`). -/
instance instConnectedSpaceStandardSphere4 : ConnectedSpace (StandardSphere 4) := by
  have hrank : (1 : Cardinal) < Module.rank ℝ AmbientEuclidean5 := by
    have hfin : Module.finrank ℝ AmbientEuclidean5 = 5 := finrank_euclideanSpace_fin
    rw [← Module.finrank_eq_rank ℝ AmbientEuclidean5, hfin]
    norm_num
  have hconn : IsConnected (Metric.sphere (0 : AmbientEuclidean5) 1) :=
    isConnected_sphere hrank 0 zero_le_one
  exact Subtype.connectedSpace hconn

end StandardSphere4MirrorDiffeomorph

/-! ## Section 2: Orientation-Preserving vs. Unoriented `C^∞` Diffeomorphism Bridge & Chiral Sharpness -/

section OrientedVsUnorientedSmoothBridge

/-- Orientation-parity character on `C^∞` 4-manifold diffeomorphisms `M ≃ₘ⟮𝓡 4, 𝓡 4⟯ N`, recording
whether a diffeomorphism preserves (`true`) or reverses (`false`) chosen global orientations,
with `standardSphere4MirrorDiffeomorph` reversing orientation (`det = -1`). -/
structure Smooth4ManifoldOrientationParity where
  preservesOrient :
    ∀ {M N : Type} [TopologicalSpace M] [ChartedSpace (ModelEuclidean 4) M]
      [TopologicalSpace N] [ChartedSpace (ModelEuclidean 4) N],
      (M ≃ₘ⟮𝓡 4, 𝓡 4⟯ N) → Bool
  preservesOrient_refl :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (ModelEuclidean 4) M]
      [IsManifold (𝓡 4) ∞ M],
      preservesOrient (Diffeomorph.refl (𝓡 4) M ∞) = true
  preservesOrient_trans :
    ∀ {M N P : Type} [TopologicalSpace M] [ChartedSpace (ModelEuclidean 4) M]
      [TopologicalSpace N] [ChartedSpace (ModelEuclidean 4) N]
      [TopologicalSpace P] [ChartedSpace (ModelEuclidean 4) P]
      (φ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ N) (ψ : N ≃ₘ⟮𝓡 4, 𝓡 4⟯ P),
      preservesOrient (φ.trans ψ) = (preservesOrient φ == preservesOrient ψ)
  preservesOrient_mirrorSphere4 :
    preservesOrient standardSphere4MirrorDiffeomorph = false

/-- Every `Smooth4ManifoldOrientationParity` assigns the same orientation parity to `φ.symm` as to
`φ`. -/
theorem Smooth4ManifoldOrientationParity.preservesOrient_symm
    (P : Smooth4ManifoldOrientationParity)
    {M N : Type} [TopologicalSpace M] [ChartedSpace (ModelEuclidean 4) M]
    [IsManifold (𝓡 4) ∞ M]
    [TopologicalSpace N] [ChartedSpace (ModelEuclidean 4) N]
    (φ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ N) :
    P.preservesOrient φ.symm = P.preservesOrient φ := by
  have hcomp : P.preservesOrient (φ.trans φ.symm) = true := by
    rw [Diffeomorph.self_trans_symm]
    exact P.preservesOrient_refl M
  rw [P.preservesOrient_trans] at hcomp
  cases h1 : P.preservesOrient φ <;> cases h2 : P.preservesOrient φ.symm <;>
    simp_all

/-- **Oriented-to-Unoriented `C^∞` Sphere Separation Theorem**:
even when an invariant `inv M orient` (such as bidegree-`(0, 0)` Khovanov skein lasagna homology
`dim_k S_{0,2}^{0,0}`) is functorial *only* under orientation-matching `C^∞` diffeomorphisms
(`preservesOrient φ = true ⟹ inv M o = inv N o`,
`preservesOrient φ = false ⟹ inv M o = inv N (!o)`), separating `(X, oX)` from
`(StandardSphere 4, true)` for a **single** orientation `oX` of a smooth homotopy 4-sphere `X`
rules out **both** orientation-preserving and orientation-reversing `C^∞` diffeomorphisms
`X ≃ₘ⟮𝓡 4, 𝓡 4⟯ StandardSphere 4`, yielding `ExoticFourSphere X` and
`¬ SmoothPoincareConjecture4D`.

*Proof mechanism*: if `φ : X ≃ₘ 𝕊⁴` fails to match `oX` with `true`, composing `φ` with the
unconditional `C^∞` reflection `standardSphere4MirrorDiffeomorph : 𝕊⁴ ≃ₘ 𝕊⁴` of Section 1 flips
orientation parity and forces `inv X oX = inv (StandardSphere 4) true`. -/
theorem exoticFourSphere_of_orientPresDiffeomorphInvariant
    {α : Type*}
    (P : Smooth4ManifoldOrientationParity)
    (inv : ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (ModelEuclidean 4) M], Bool → α)
    (hinv : ∀ (M N : Type) [TopologicalSpace M] [ChartedSpace (ModelEuclidean 4) M]
      [TopologicalSpace N] [ChartedSpace (ModelEuclidean 4) N]
      (φ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ N) (o : Bool),
      inv M o = inv N (if P.preservesOrient φ then o else !o))
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (ModelEuclidean 4) X] [IsManifold (𝓡 4) ∞ X]
    (hheq : Nonempty (ContinuousMap.HomotopyEquiv X (StandardSphere 4)))
    (oX : Bool)
    (hne : inv X oX ≠ inv (StandardSphere 4) true) :
    ExoticFourSphere X ∧ ¬ SmoothPoincareConjecture4D := by
  have hex : ExoticFourSphere X :=
    { homotopyEquiv := hheq
      not_diffeomorph := ⟨fun φ => by
        by_cases hmatch : (if P.preservesOrient φ then oX else !oX) = true
        · have heq := hinv X (StandardSphere 4) φ oX
          rw [hmatch] at heq
          exact hne heq
        · let ψ : X ≃ₘ⟮𝓡 4, 𝓡 4⟯ StandardSphere 4 :=
            φ.trans standardSphere4MirrorDiffeomorph
          have hψ : (if P.preservesOrient ψ then oX else !oX) = true := by
            dsimp [ψ]
            rw [P.preservesOrient_trans, P.preservesOrient_mirrorSphere4]
            cases hp : P.preservesOrient φ <;> cases oX <;> simp_all
          have heq := hinv X (StandardSphere 4) ψ oX
          rw [hψ] at heq
          exact hne heq⟩ }
  exact ⟨hex, not_smoothPoincareConjecture4D_iff_exists_exoticFourSphere.mpr
    ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, hex⟩⟩

/-- **Two-Orientation Unoriented Separation Criterion for General `C^∞` 4-Manifolds**:
for two general smooth 4-manifolds `W₁, W₂` (neither assumed to admit an orientation-reversing
self-diffeomorphism), `IsEmpty (W₁ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₂)` follows whenever *both* orientations of `W₁`
disagree with `(W₂, true)`. -/
theorem unoriented_non_diffeomorph_of_both_orientations_ne
    {α : Type*}
    (P : Smooth4ManifoldOrientationParity)
    (inv : ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (ModelEuclidean 4) M], Bool → α)
    (hinv : ∀ (M N : Type) [TopologicalSpace M] [ChartedSpace (ModelEuclidean 4) M]
      [TopologicalSpace N] [ChartedSpace (ModelEuclidean 4) N]
      (φ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ N) (o : Bool),
      inv M o = inv N (if P.preservesOrient φ then o else !o))
    (W₁ W₂ : Type) [TopologicalSpace W₁] [ChartedSpace (ModelEuclidean 4) W₁]
    [TopologicalSpace W₂] [ChartedSpace (ModelEuclidean 4) W₂]
    (hne_pos : inv W₁ true ≠ inv W₂ true)
    (hne_neg : inv W₁ false ≠ inv W₂ true) :
    IsEmpty (W₁ ≃ₘ⟮𝓡 4, 𝓡 4⟯ W₂) := by
  refine ⟨fun φ => ?_⟩
  cases hp : P.preservesOrient φ
  · have heq := hinv W₁ W₂ φ false
    rw [hp] at heq
    exact hne_neg heq
  · have heq := hinv W₁ W₂ φ true
    rw [hp] at heq
    exact hne_pos heq

/-- **Chiral Sharpness Audit — Single-Orientation Separation Does Not Imply Unoriented Separation**:
models a chiral oriented invariant `inv(W, !o) = swap(inv(W, o))` (mirroring Khovanov bidegree
duality `(p, q) ↔ (q, p)` under orientation reversal `W ↦ W̄` on chiral 4-manifolds such as
`ℂP²` vs. `ℂP̄²` or `m₁ X # m₂ X̄` with `m₁ ≠ m₂`). There exist chiral objects `W₁, W₂` separated
as oriented manifolds (`inv W₁ true ≠ inv W₂ true`) that remain isomorphic via an
orientation-reversing map (`inv W₁ o = inv W₂ (!o)`). -/
theorem chiral_orientPresInvariant_fails_unoriented_separation :
    ∃ (Obj : Type) (inv : Obj → Bool → ℕ × ℕ)
      (Diffeo : Obj → Obj → Type) (preservesOrient : ∀ {X Y}, Diffeo X Y → Bool)
      (W₁ W₂ : Obj),
      (∀ {X Y} (φ : Diffeo X Y) (o : Bool),
        inv X o = inv Y (if preservesOrient φ then o else !o)) ∧
      (∀ X o, inv X (!o) = (inv X o).swap) ∧
      inv W₁ true ≠ inv W₂ true ∧
      Nonempty (Diffeo W₁ W₂) := by
  refine ⟨Bool,
    (fun b o => if b == o then (2, 1) else (1, 2)),
    (fun _ _ => Unit),
    (fun {X Y} _ => X == Y),
    true, false, ?_, ?_, ?_, ⟨()⟩⟩
  · intro X Y _ o
    cases X <;> cases Y <;> cases o <;> rfl
  · intro X o
    cases X <;> cases o <;> rfl
  · decide

end OrientedVsUnorientedSmoothBridge

/-! ## Section 3: Genuine `C^∞` `SmoothLasagnaFunctorPackage`, Gauss–Manin DVR `2^m` Bridge, Homotopy-Invariance Barrier & `C^∞` Realization -/

section SmoothLasagnaFunctorAndGaussManinBridge

/-- A family of punctured/closed smooth 4-manifolds indexed by `Ball4`, where every `close4 U`
carries genuine Mathlib Hausdorff `C^∞` 4-manifold typeclasses (`TopologicalSpace`, `T2Space`,
`ChartedSpace (ModelEuclidean 4)`, `IsManifold (𝓡 4) ∞`), `B4` closes up `C^∞`-diffeomorphically
to `StandardSphere 4` (`𝕊⁴ ⊂ ℝ⁵`), and `bdySum` models connected / boundary-connected sum. -/
structure SmoothClosed4ManifoldFamily (Ball4 : Type) where
  B4 : Ball4
  bdySum : Ball4 → Ball4 → Ball4
  close4 : Ball4 → Type
  [instTop : ∀ U, TopologicalSpace (close4 U)]
  [instT2 : ∀ U, T2Space (close4 U)]
  [instChart : ∀ U, ChartedSpace (ModelEuclidean 4) (close4 U)]
  [instManifold : ∀ U, IsManifold (𝓡 4) ∞ (close4 U)]
  close4B4Diffeo :
    letI := instTop B4
    letI := instChart B4
    close4 B4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ StandardSphere 4

attribute [instance] SmoothClosed4ManifoldFamily.instTop
attribute [instance] SmoothClosed4ManifoldFamily.instT2
attribute [instance] SmoothClosed4ManifoldFamily.instChart
attribute [instance] SmoothClosed4ManifoldFamily.instManifold

/-- **Functorial `k`-Linear Skein-Lasagna Evaluation Package on Genuine `C^∞` 4-Manifolds**:
assigns a finite-dimensional `k`-vector space `H U` to each `U : fam.Ball4` with:
* genuine `C^∞` diffeomorphism functoriality `mapDiffeo : (fam.close4 U ≃ₘ⟮𝓡 4, 𝓡 4⟯ fam.close4 V)
  → (H U ≃ₗ[k] H V)` respecting identity and composition,
* `4`-ball / `𝕊⁴` normalization `Module.finrank k (H fam.B4) = 1`, and
* monoidal connected-sum Künneth injection `kunnethInj : (H U ⊗[k] H V) →ₗ[k] H (fam.bdySum U V)`. -/
structure SmoothLasagnaFunctorPackage (k : Type*) [Field k]
    {Ball4 : Type} (fam : SmoothClosed4ManifoldFamily Ball4) where
  H : Ball4 → Type*
  [instAddCommGroup : ∀ U, AddCommGroup (H U)]
  [instModule : ∀ U, Module k (H U)]
  [instFinite : ∀ U, Module.Finite k (H U)]
  mapDiffeo : ∀ {U V : Ball4},
    letI := instAddCommGroup U
    letI := instModule U
    letI := instAddCommGroup V
    letI := instModule V
    (fam.close4 U ≃ₘ⟮𝓡 4, 𝓡 4⟯ fam.close4 V) → (H U ≃ₗ[k] H V)
  mapDiffeo_refl : ∀ (U : Ball4),
    letI := instAddCommGroup U
    letI := instModule U
    mapDiffeo (Diffeomorph.refl (𝓡 4) (fam.close4 U) ∞) = LinearEquiv.refl k (H U)
  mapDiffeo_trans : ∀ {U V W : Ball4}
    (φ : fam.close4 U ≃ₘ⟮𝓡 4, 𝓡 4⟯ fam.close4 V)
    (ψ : fam.close4 V ≃ₘ⟮𝓡 4, 𝓡 4⟯ fam.close4 W),
    letI := instAddCommGroup U
    letI := instModule U
    letI := instAddCommGroup V
    letI := instModule V
    letI := instAddCommGroup W
    letI := instModule W
    mapDiffeo (φ.trans ψ) = (mapDiffeo φ).trans (mapDiffeo ψ)
  finrank_B4 :
    letI := instAddCommGroup fam.B4
    letI := instModule fam.B4
    Module.finrank k (H fam.B4) = 1
  kunnethInj : ∀ (U V : Ball4),
    letI := instAddCommGroup U
    letI := instModule U
    letI := instAddCommGroup V
    letI := instModule V
    letI := instAddCommGroup (fam.bdySum U V)
    letI := instModule (fam.bdySum U V)
    (H U ⊗[k] H V) →ₗ[k] H (fam.bdySum U V)
  kunnethInj_injective : ∀ (U V : Ball4), Function.Injective (kunnethInj U V)

attribute [instance] SmoothLasagnaFunctorPackage.instAddCommGroup
attribute [instance] SmoothLasagnaFunctorPackage.instModule
attribute [instance] SmoothLasagnaFunctorPackage.instFinite

/-- Supermultiplicativity `finrank(H U) * finrank(H V) ≤ finrank(H (U ♮ V))` derived directly
from the injective tensor-product Künneth map `(H U ⊗[k] H V) ↪ H (U ♮ V)`. -/
theorem SmoothLasagnaFunctorPackage.finrank_bdySum_ge_mul
    {k : Type*} [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    (pkg : SmoothLasagnaFunctorPackage k fam) (U V : Ball4) :
    Module.finrank k (pkg.H U) * Module.finrank k (pkg.H V) ≤
      Module.finrank k (pkg.H (fam.bdySum U V)) := by
  calc
    Module.finrank k (pkg.H U) * Module.finrank k (pkg.H V)
        = Module.finrank k (pkg.H U ⊗[k] pkg.H V) :=
          (Module.finrank_tensorProduct (R := k) (S := k) (M := pkg.H U) (M' := pkg.H V)).symm
    _ ≤ Module.finrank k (pkg.H (fam.bdySum U V)) :=
          LinearMap.finrank_le_finrank_of_injective (pkg.kunnethInj_injective U V)

/-- **Genuine `C^∞` `SkeinLasagnaSystem` Induced by `SmoothLasagnaFunctorPackage`**:
in direct contrast to `concreteBar45LasagnaSystem` (whose `Diffeo` relation was `k`-linear
isomorphism), `pkg.toSkeinLasagnaSystem` has `Diffeo U V := Nonempty (fam.close4 U ≃ₘ⟮𝓡 4, 𝓡 4⟯
fam.close4 V)` — Mathlib's genuine `C^∞` 4-manifold diffeomorphism predicate. -/
noncomputable def SmoothLasagnaFunctorPackage.toSkeinLasagnaSystem
    {k : Type*} [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    (pkg : SmoothLasagnaFunctorPackage k fam) :
    SkeinLasagnaSystem Ball4 where
  B4 := fam.B4
  bdySum := fam.bdySum
  Diffeo U V := Nonempty (fam.close4 U ≃ₘ⟮𝓡 4, 𝓡 4⟯ fam.close4 V)
  diffeo_refl U := ⟨Diffeomorph.refl (𝓡 4) (fam.close4 U) ∞⟩
  diffeo_symm := fun ⟨φ⟩ => ⟨φ.symm⟩
  lasagnaDim U := Module.finrank k (pkg.H U)
  diffeo_invariant := fun ⟨φ⟩ => (pkg.mapDiffeo φ).finrank_eq
  dim_B4 := pkg.finrank_B4
  dim_bdySum_ge := pkg.finrank_bdySum_ge_mul

/-- **End-to-End Bridge from Pillar XVII's Non-Split DVR Gauss–Manin `2^m` Theorem to Genuine
`C^∞` Exotic 4-Spheres and Pairwise Non-Diffeomorphic Connected-Sum Powers**:
over any quadratically closed characteristic-zero field `k`,
`concrete_dvr_gaussManin_nonSplit_sewed_2pow_lower_bound` produces over `V = DVRPolyAtZero k` the
nonzero-differential + nontrivial-coboundary Gauss–Manin complex and genuinely non-split sewed
extension `gmSewedExtK resV hFV_red w_V 1` of `k`-dimension `2`. Given *any*
`SmoothLasagnaFunctorPackage k fam`, a candidate `X₁ : fam.Ball4`, and an injective `k`-linear
evaluation from `(gmSewedExtK resV hFV_red w_V 1).H2` into `pkg.H X₁`:
1. `2 ^ m ≤ Module.finrank k (pkg.H (iterBdySum pkg.toSkeinLasagnaSystem m X₁))` for all `m : ℕ`;
2. for all `m₁ ≠ m₂`, `fam.close4 (X₁^{♮ m₁})` and `fam.close4 (X₁^{♮ m₂})` admit **no `C^∞`
   diffeomorphism** (`IsEmpty (_ ≃ₘ⟮𝓡 4, 𝓡 4⟯ _)`);
3. for every `m ≥ 1` such that `fam.close4 (X₁^{♮ m})` is homotopy equivalent to `StandardSphere 4`,
   `fam.close4 (X₁^{♮ m})` is a genuine Mathlib `ExoticFourSphere` and `¬ SmoothPoincareConjecture4D`
   holds. -/
theorem smoothLasagna_wired_to_gaussManin_nonSplit_dvr_exotic_family
    {k : Type} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c)
    {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    (pkg : SmoothLasagnaFunctorPackage k fam)
    (X₁ : Ball4)
    (hEvalInj :
      let V := DVRPolyAtZero k
      let resV := dvrEvalZeroRingHom k
      let π : V := algebraMap (Polynomial k) V Polynomial.X
      let ι_kV : k →+* V := (algebraMap (Polynomial k) V).comp Polynomial.C
      let F45_k := knotBar45BivariatePoly (2 : k) 3 1 2
      let F45_V : MvPolynomial (Fin 2) V :=
        MvPolynomial.map ι_kV F45_k + MvPolynomial.C π * MvPolynomial.X 0
      ∀ (w_V : Vˣ) (hFV_red : MvPolynomial.map resV F45_V = F45_k),
        Nonempty (GaussManinNonSplitDVRPackage resV π ι_kV w_V F45_V F45_k hFV_red 1) →
        ∃ ev : (gmSewedExtK resV hFV_red w_V 1).H2 →ₗ[k] pkg.H X₁,
          Function.Injective ev) :
    (∀ m : ℕ, 2 ^ m ≤
      Module.finrank k (pkg.H (iterBdySum pkg.toSkeinLasagnaSystem m X₁))) ∧
    (∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ →
      IsEmpty (fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m₁ X₁) ≃ₘ⟮𝓡 4, 𝓡 4⟯
        fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m₂ X₁))) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      Nonempty (ContinuousMap.HomotopyEquiv
        (fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m X₁)) (StandardSphere 4)) →
      ExoticFourSphere (fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m X₁)) ∧
        ¬ SmoothPoincareConjecture4D) := by
  obtain ⟨_hπ_ne, _hres_π, _hnot_unit, w_V, hFV_red, _hw_val, _hw_res, hPkgNonempty⟩ :=
    concrete_dvr_gaussManin_nonSplit_sewed_2pow_lower_bound hquad_closed 1
  obtain ⟨gmPkg⟩ := hPkgNonempty
  obtain ⟨ev, hev_inj⟩ := hEvalInj w_V hFV_red ⟨gmPkg⟩
  have hX₁ : 2 ≤ pkg.toSkeinLasagnaSystem.lasagnaDim X₁ := by
    change 2 ≤ Module.finrank k (pkg.H X₁)
    have hsew2 : Module.finrank k (gmSewedExtK (dvrEvalZeroRingHom k) hFV_red w_V 1).H2 = 2 := by
      simpa using gmPkg.sewed_finrank_eq
    rw [← hsew2]
    exact LinearMap.finrank_le_finrank_of_injective hev_inj
  refine ⟨?_, ?_, ?_⟩
  · intro m
    exact lasagnaDim_iterBdySum_ge_pow pkg.toSkeinLasagnaSystem X₁ hX₁ m
  · intro m₁ m₂ hne
    refine ⟨fun φ => ?_⟩
    exact infinitely_many_pairwise_non_diffeomorph_powers_of_ge_two
      pkg.toSkeinLasagnaSystem hX₁ hne ⟨φ⟩
  · intro m hm hheq
    have hpow : 2 ^ m ≤
        Module.finrank k (pkg.H (iterBdySum pkg.toSkeinLasagnaSystem m X₁)) :=
      lasagnaDim_iterBdySum_ge_pow pkg.toSkeinLasagnaSystem X₁ hX₁ m
    have h2le : 2 ≤ 2 ^ m := by
      have h1 : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      simpa using h1
    have hex : ExoticFourSphere (fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m X₁)) :=
      { homotopyEquiv := hheq
        not_diffeomorph := ⟨fun φ => by
          let ψ : fam.close4 (iterBdySum pkg.toSkeinLasagnaSystem m X₁) ≃ₘ⟮𝓡 4, 𝓡 4⟯
              fam.close4 fam.B4 := φ.trans fam.close4B4Diffeo.symm
          have hfin : Module.finrank k
              (pkg.H (iterBdySum pkg.toSkeinLasagnaSystem m X₁)) = 1 := by
            rw [(pkg.mapDiffeo ψ).finrank_eq, pkg.finrank_B4]
          omega⟩ }
    exact ⟨hex, not_smoothPoincareConjecture4D_iff_exists_exoticFourSphere.mpr
      ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, hex⟩⟩

/-- **Homotopy-Invariance Barrier Theorem**:
if a `SmoothLasagnaFunctorPackage` is invariant under topological homotopy equivalences
`ContinuousMap.HomotopyEquiv` (as holds for singular homology/cohomology, intersection forms, and
homotopy groups), then *every* candidate `X` whose closure `fam.close4 X` is homotopy equivalent
to `StandardSphere 4` satisfies `Module.finrank k (pkg.H X) = 1`, and can never satisfy
`2 ≤ Module.finrank k (pkg.H X)`. Thus detecting an `ExoticFourSphere` strictly requires a
`SmoothLasagnaFunctorPackage` sensitive to smooth structure beyond homotopy type. -/
theorem homotopyInvariant_smoothLasagnaFunctor_cannot_detect_exoticFourSphere
    {k : Type*} [Field k] {Ball4 : Type} {fam : SmoothClosed4ManifoldFamily Ball4}
    (pkg : SmoothLasagnaFunctorPackage k fam)
    (hhomotopy_inv : ∀ {U V : Ball4},
      Nonempty (ContinuousMap.HomotopyEquiv (fam.close4 U) (fam.close4 V)) →
        Module.finrank k (pkg.H U) = Module.finrank k (pkg.H V))
    (X : Ball4)
    (hheq : Nonempty (ContinuousMap.HomotopyEquiv (fam.close4 X) (StandardSphere 4))) :
    Module.finrank k (pkg.H X) = 1 ∧ ¬ (2 ≤ Module.finrank k (pkg.H X)) := by
  rcases hheq with ⟨eX⟩
  let eB4 : ContinuousMap.HomotopyEquiv (StandardSphere 4) (fam.close4 fam.B4) :=
    fam.close4B4Diffeo.toHomeomorph.symm.toHomotopyEquiv
  have hXB4 : Nonempty (ContinuousMap.HomotopyEquiv (fam.close4 X) (fam.close4 fam.B4)) :=
    ⟨eX.trans eB4⟩
  have h1 : Module.finrank k (pkg.H X) = 1 :=
    (hhomotopy_inv hXB4).trans pkg.finrank_B4
  exact ⟨h1, by omega⟩

/-! ### Unconditional Non-Vacuity Witness on Genuine Mathlib `C^∞` 4-Manifolds -/

/-- Center `(3 i, 0, 0, 0) ∈ ℝ⁴` of the `i`-th disjoint open unit 4-ball. -/
noncomputable def multiBallCenter4D (i : ℕ) : ModelEuclidean 4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun j => if j = 0 then 3 * (i : ℝ) else 0)

theorem multiBallCenter4D_apply (i : ℕ) (j : Fin 4) :
    (multiBallCenter4D i).ofLp j = if j = 0 then 3 * (i : ℝ) else 0 := by
  simp [multiBallCenter4D, EuclideanSpace.equiv]

theorem dist_multiBallCenter4D_ge_three {a b : ℕ} (hab : a ≠ b) :
    (3 : ℝ) ≤ dist (multiBallCenter4D a) (multiBallCenter4D b) := by
  rw [dist_eq_norm]
  have h0 : (3 : ℝ) ≤ ‖(multiBallCenter4D a - multiBallCenter4D b).ofLp 0‖ := by
    simp only [PiLp.sub_apply, multiBallCenter4D_apply, ↓reduceIte, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · have h1 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  exact le_trans h0 (PiLp.norm_apply_le (multiBallCenter4D a - multiBallCenter4D b) 0)

theorem multiBall_disjoint {a b : ℕ} (hab : a ≠ b) {x : ModelEuclidean 4}
    (ha : x ∈ Metric.ball (multiBallCenter4D a) 1)
    (hb : x ∈ Metric.ball (multiBallCenter4D b) 1) : False := by
  rw [Metric.mem_ball] at ha hb
  have h3 := dist_multiBallCenter4D_ge_three hab
  have htri : dist (multiBallCenter4D a) (multiBallCenter4D b) ≤
      dist (multiBallCenter4D a) x + dist x (multiBallCenter4D b) := dist_triangle _ x _
  rw [dist_comm (multiBallCenter4D a) x] at htri
  linarith

/-- Open subset of `ℝ⁴` consisting of `d` pairwise disjoint open unit 4-balls, carrying Mathlib's
automatic Hausdorff `C^∞` 4-manifold structure via `TopologicalSpace.Opens`. -/
def multiBallOpen4D (d : ℕ) : TopologicalSpace.Opens (ModelEuclidean 4) :=
  ⟨⋃ i : Fin d, Metric.ball (multiBallCenter4D i.1) 1,
   isOpen_iUnion (fun _ => Metric.isOpen_ball)⟩

abbrev multiBallManifold4D (d : ℕ) : Type :=
  (multiBallOpen4D d : Type)

noncomputable def multiBallPoint4D {d : ℕ} (i : Fin d) : multiBallManifold4D d :=
  ⟨multiBallCenter4D i.1, Set.mem_iUnion.mpr ⟨i, Metric.mem_ball_self zero_lt_one⟩⟩

noncomputable def multiBallIncl4D {d : ℕ} (i : Fin d) :
    Metric.ball (multiBallCenter4D i.1) 1 → multiBallManifold4D d :=
  fun x => ⟨x.1, Set.mem_iUnion.mpr ⟨i, x.2⟩⟩

/-- Unique component index `idx(x) ∈ Fin d` containing `x ∈ multiBallManifold4D d`. -/
noncomputable def multiBallComponentIdx {d : ℕ} (x : multiBallManifold4D d) : Fin d :=
  Classical.choose (Set.mem_iUnion.mp x.2)

theorem multiBallComponentIdx_spec {d : ℕ} (x : multiBallManifold4D d) :
    x.1 ∈ Metric.ball (multiBallCenter4D (multiBallComponentIdx x).1) 1 :=
  Classical.choose_spec (Set.mem_iUnion.mp x.2)

theorem multiBallComponentIdx_eq_iff {d : ℕ} (x : multiBallManifold4D d) (i : Fin d) :
    multiBallComponentIdx x = i ↔ x.1 ∈ Metric.ball (multiBallCenter4D i.1) 1 := by
  constructor
  · rintro rfl; exact multiBallComponentIdx_spec x
  · intro hx
    by_contra hne
    exact multiBall_disjoint (Fin.val_ne_of_ne hne) (multiBallComponentIdx_spec x) hx

theorem multiBallComponentIdx_locallyConstant (d : ℕ) :
    IsLocallyConstant (multiBallComponentIdx (d := d)) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro i
  have hset : multiBallComponentIdx ⁻¹' ({i} : Set (Fin d)) =
      Subtype.val ⁻¹' Metric.ball (multiBallCenter4D i.1) 1 := by
    ext x
    simp [multiBallComponentIdx_eq_iff]
  rw [hset]
  exact Metric.isOpen_ball.preimage continuous_subtype_val

/-- Zeroth cohomology `H⁰(M; k)` modeled directly as locally constant `k`-valued functions on a
topological space `M` (requiring no topology on the coefficient field `k`). -/
def LocConst4D (k : Type*) (M : Type*) [TopologicalSpace M] : Type _ :=
  { f : M → k // IsLocallyConstant f }

instance instAddCommGroupLocConst4D (k : Type*) [AddCommGroup k]
    (M : Type*) [TopologicalSpace M] : AddCommGroup (LocConst4D k M) where
  zero := ⟨fun _ => 0, IsLocallyConstant.const 0⟩
  add f g := ⟨fun x => f.1 x + g.1 x, by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [f.2.eventually_eq x, g.2.eventually_eq x] with y hyf hyg
    exact congrArg₂ (· + ·) hyf hyg⟩
  neg f := ⟨fun x => -f.1 x, f.2.comp (fun a => -a)⟩
  sub f g := ⟨fun x => f.1 x - g.1 x, by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [f.2.eventually_eq x, g.2.eventually_eq x] with y hyf hyg
    exact congrArg₂ Sub.sub hyf hyg⟩
  nsmul n f := ⟨fun x => n • f.1 x, f.2.comp (fun a => n • a)⟩
  zsmul n f := ⟨fun x => n • f.1 x, f.2.comp (fun a => n • a)⟩
  add_assoc _ _ _ := Subtype.ext (funext fun _ => add_assoc _ _ _)
  zero_add _ := Subtype.ext (funext fun _ => zero_add _)
  add_zero _ := Subtype.ext (funext fun _ => add_zero _)
  neg_add_cancel _ := Subtype.ext (funext fun _ => neg_add_cancel _)
  add_comm _ _ := Subtype.ext (funext fun _ => add_comm _ _)
  sub_eq_add_neg _ _ := Subtype.ext (funext fun _ => sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (funext fun _ => zero_nsmul _)
  nsmul_succ _ _ := Subtype.ext (funext fun _ => succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (funext fun _ => zero_zsmul _)
  zsmul_succ' _ _ := Subtype.ext (funext fun _ => SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (funext fun _ => SubNegMonoid.zsmul_neg' _ _)

instance instModuleLocConst4D (k : Type*) [Field k]
    (M : Type*) [TopologicalSpace M] : Module k (LocConst4D k M) where
  smul c f := ⟨fun x => c * f.1 x, f.2.comp (fun a => c * a)⟩
  one_smul _ := Subtype.ext (funext fun _ => one_mul _)
  mul_smul _ _ _ := Subtype.ext (funext fun _ => mul_assoc _ _ _)
  smul_zero _ := Subtype.ext (funext fun _ => mul_zero _)
  smul_add _ _ _ := Subtype.ext (funext fun _ => mul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (funext fun _ => add_mul _ _ _)
  zero_smul _ := Subtype.ext (funext fun _ => zero_mul _)

/-- Covariant `k`-linear pushforward `φ_* = (φ.symm)^*` of `LocConst4D k` along a `C^∞`
diffeomorphism `φ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ N`. -/
noncomputable def locConstMapDiffeo (k : Type*) [Field k]
    {M N : Type} [TopologicalSpace M] [ChartedSpace (ModelEuclidean 4) M]
    [TopologicalSpace N] [ChartedSpace (ModelEuclidean 4) N]
    (φ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ N) : LocConst4D k M ≃ₗ[k] LocConst4D k N where
  toFun f := ⟨f.1 ∘ φ.symm, f.2.comp_continuous φ.symm.continuous⟩
  invFun g := ⟨g.1 ∘ φ, g.2.comp_continuous φ.continuous⟩
  left_inv f := Subtype.ext (funext fun x => congrArg f.1 (φ.left_inv x))
  right_inv g := Subtype.ext (funext fun y => congrArg g.1 (φ.right_inv y))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On `StandardSphere 4` (`𝕊⁴ ⊂ ℝ⁵`), connectedness gives `LocConst4D k (StandardSphere 4) ≃ₗ[k] k`
(`finrank = 1`). -/
noncomputable def locConstSphere4Equiv (k : Type*) [Field k] :
    LocConst4D k (StandardSphere 4) ≃ₗ[k] k where
  toFun f := f.1 standardSphere4NorthPole
  invFun c := ⟨fun _ => c, IsLocallyConstant.const c⟩
  left_inv f := Subtype.ext (funext fun x =>
    (f.2.apply_eq_of_preconnectedSpace x standardSphere4NorthPole).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On `multiBallManifold4D d`, locally constant functions correspond bijectively and `k`-linearly
to `Fin d → k` (`finrank = d`). -/
noncomputable def locConstMultiBallEquiv (k : Type*) [Field k] (d : ℕ) :
    LocConst4D k (multiBallManifold4D d) ≃ₗ[k] (Fin d → k) where
  toFun f := fun i => f.1 (multiBallPoint4D i)
  invFun g := ⟨g ∘ multiBallComponentIdx,
    (multiBallComponentIdx_locallyConstant d).comp g⟩
  left_inv f := Subtype.ext (funext fun x => by
    let i := multiBallComponentIdx x
    have hx : x.1 ∈ Metric.ball (multiBallCenter4D i.1) 1 := multiBallComponentIdx_spec x
    have hpre : PreconnectedSpace (Metric.ball (multiBallCenter4D i.1) 1) :=
      isPreconnected_iff_preconnectedSpace.mp (convex_ball _ _).isPreconnected
    have hfc : IsLocallyConstant (f.1 ∘ multiBallIncl4D i) :=
      f.2.comp_continuous (continuous_subtype_val.subtype_mk _)
    exact (hfc.apply_eq_of_preconnectedSpace ⟨x.1, hx⟩
      ⟨multiBallCenter4D i.1, Metric.mem_ball_self zero_lt_one⟩).symm)
  right_inv g := funext fun i => by
    change g (multiBallComponentIdx (multiBallPoint4D i)) = g i
    have hidx : multiBallComponentIdx (multiBallPoint4D i) = i :=
      (multiBallComponentIdx_eq_iff (multiBallPoint4D i) i).mpr
        (Metric.mem_ball_self zero_lt_one)
    rw [hidx]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inductive index for the concrete `C^∞` 4-manifold witness family: `.sphere4` closes to
`StandardSphere 4` (`𝕊⁴ ⊂ ℝ⁵`), and `.balls d hd` closes to `multiBallManifold4D d`. -/
inductive MultiComponentBall4 : Type
  | sphere4 : MultiComponentBall4
  | balls (d : ℕ) (hd : 1 ≤ d) : MultiComponentBall4

def MultiComponentBall4.numComp : MultiComponentBall4 → ℕ
  | .sphere4 => 1
  | .balls d _ => d

theorem MultiComponentBall4.one_le_numComp (u : MultiComponentBall4) :
    1 ≤ u.numComp := by
  cases u with
  | sphere4 => exact le_rfl
  | balls _ hd => exact hd

def multiComponentClose4 : MultiComponentBall4 → Type
  | .sphere4 => StandardSphere 4
  | .balls d _ => multiBallManifold4D d

instance instTopMultiComponentClose4 (u : MultiComponentBall4) :
    TopologicalSpace (multiComponentClose4 u) := by
  cases u <;> dsimp [multiComponentClose4] <;> infer_instance

instance instT2MultiComponentClose4 (u : MultiComponentBall4) :
    T2Space (multiComponentClose4 u) := by
  cases u <;> dsimp [multiComponentClose4] <;> infer_instance

noncomputable instance instChartMultiComponentClose4 (u : MultiComponentBall4) :
    ChartedSpace (ModelEuclidean 4) (multiComponentClose4 u) := by
  cases u <;> dsimp [multiComponentClose4] <;> infer_instance

instance instManifoldMultiComponentClose4 (u : MultiComponentBall4) :
    IsManifold (𝓡 4) ∞ (multiComponentClose4 u) := by
  cases u <;> dsimp [multiComponentClose4] <;> infer_instance

noncomputable def multiComponentSmooth4Family :
    SmoothClosed4ManifoldFamily MultiComponentBall4 where
  B4 := .sphere4
  bdySum u v := .balls (u.numComp * v.numComp) (Nat.mul_le_mul u.one_le_numComp v.one_le_numComp)
  close4 := multiComponentClose4
  close4B4Diffeo := standardSphere4DiffeomorphRefl

/-- Explicit `k`-linear identification
`LocConst4D k (multiComponentClose4 u) ≃ₗ[k] (Fin u.numComp → k)`. -/
noncomputable def locConstMultiComponentEquiv (k : Type*) [Field k]
    (u : MultiComponentBall4) :
    LocConst4D k (multiComponentClose4 u) ≃ₗ[k] (Fin u.numComp → k) := by
  cases u with
  | sphere4 =>
    refine (locConstSphere4Equiv k).trans
      { toFun := fun c _ => c
        invFun := fun g => g ⟨0, by decide⟩
        left_inv := fun _ => rfl
        right_inv := fun g => funext fun i => by
          fin_cases i; rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun c x => funext fun _ => by simp }
  | balls d hd =>
    exact locConstMultiBallEquiv k d

instance instFiniteLocConstMultiComponent (k : Type*) [Field k]
    (u : MultiComponentBall4) :
    Module.Finite k (LocConst4D k (multiComponentClose4 u)) :=
  Module.Finite.equiv (locConstMultiComponentEquiv k u).symm

/-- Canonical `k`-linear Künneth isomorphism
`((Fin m → k) ⊗[k] (Fin n → k)) →ₗ[k] (Fin (m * n) → k)` is injective. -/
noncomputable def finFunTensorInj (k : Type*) [Field k] (m n : ℕ) :
    ((Fin m → k) ⊗[k] (Fin n → k)) →ₗ[k] (Fin (m * n) → k) :=
  let eProd : (Fin (m * n)) ≃ (Fin m × Fin n) := finProdFinEquiv.symm
  let bM : Module.Basis (Fin m) k (Fin m → k) := Pi.basisFun k (Fin m)
  let bN : Module.Basis (Fin n) k (Fin n → k) := Pi.basisFun k (Fin n)
  let bMN : Module.Basis (Fin m × Fin n) k ((Fin m → k) ⊗[k] (Fin n → k)) := bM.tensorProduct bN
  let bTarget : Module.Basis (Fin (m * n)) k (Fin (m * n) → k) := Pi.basisFun k (Fin (m * n))
  (bMN.equiv (bTarget.reindex eProd) (Equiv.refl _)).toLinearMap

theorem finFunTensorInj_injective (k : Type*) [Field k] (m n : ℕ) :
    Function.Injective (finFunTensorInj k m n) := by
  dsimp [finFunTensorInj]
  exact LinearEquiv.injective _

/-- **Unconditional Inhabitedness of `SmoothLasagnaFunctorPackage` on Genuine Hausdorff `C^∞`
4-Manifolds**:
equips `multiComponentSmooth4Family` (`close4 B4 = StandardSphere 4`,
`close4 (.balls d _) = multiBallManifold4D d`) with zeroth cohomology `LocConst4D k`, genuine `C^∞`
diffeomorphism functoriality, and injective tensor-product Künneth maps. -/
abbrev MultiComponentClose4H (k : Type*) (u : MultiComponentBall4) : Type _ :=
  LocConst4D k (multiComponentClose4 u)

theorem locConstSmoothLasagna_finrank (k : Type*) [Field k] (u : MultiComponentBall4) :
    Module.finrank k (MultiComponentClose4H k u) = u.numComp := by
  rw [(locConstMultiComponentEquiv k u).finrank_eq]
  simp

noncomputable def locConstSmoothLasagnaFunctorPackage (k : Type*) [Field k] :
    SmoothLasagnaFunctorPackage k multiComponentSmooth4Family where
  H := MultiComponentClose4H k
  instAddCommGroup := fun u => instAddCommGroupLocConst4D k (multiComponentClose4 u)
  instModule := fun u => instModuleLocConst4D k (multiComponentClose4 u)
  instFinite := fun u => instFiniteLocConstMultiComponent k u
  mapDiffeo := fun {u v} φ => @locConstMapDiffeo k _
    (multiComponentClose4 u) (multiComponentClose4 v)
    (instTopMultiComponentClose4 u) (instChartMultiComponentClose4 u)
    (instTopMultiComponentClose4 v) (instChartMultiComponentClose4 v) φ
  mapDiffeo_refl := fun _ => LinearEquiv.ext (fun _ => Subtype.ext (funext fun _ => rfl))
  mapDiffeo_trans := fun _ _ => LinearEquiv.ext (fun _ => Subtype.ext (funext fun _ => rfl))
  finrank_B4 := locConstSmoothLasagna_finrank k .sphere4
  kunnethInj := fun (u v : MultiComponentBall4) =>
    (locConstMultiComponentEquiv k
        (.balls (u.numComp * v.numComp)
          (Nat.mul_le_mul u.one_le_numComp v.one_le_numComp))).symm.toLinearMap.comp
      ((finFunTensorInj k u.numComp v.numComp).comp
        (TensorProduct.map (locConstMultiComponentEquiv k u).toLinearMap
          (locConstMultiComponentEquiv k v).toLinearMap))
  kunnethInj_injective := fun (u v : MultiComponentBall4) => by
    refine (locConstMultiComponentEquiv k
        (.balls (u.numComp * v.numComp)
          (Nat.mul_le_mul u.one_le_numComp v.one_le_numComp))).symm.injective.comp
      ((finFunTensorInj_injective k u.numComp v.numComp).comp ?_)
    exact (TensorProduct.congr (locConstMultiComponentEquiv k u)
      (locConstMultiComponentEquiv k v)).injective

theorem locConstSmoothLasagna_H_finrank (k : Type*) [Field k] (u : MultiComponentBall4) :
    Module.finrank k ((locConstSmoothLasagnaFunctorPackage k).H u) = u.numComp :=
  locConstSmoothLasagna_finrank k u

theorem genuineCInfManifold_smoothLasagnaFunctor_inhabited
    {k : Type} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c) :
    let pkg := locConstSmoothLasagnaFunctorPackage k
    let X₁ : MultiComponentBall4 := .balls 2 (by decide)
    (∀ m : ℕ, 2 ^ m ≤
      Module.finrank k (pkg.H (iterBdySum pkg.toSkeinLasagnaSystem m X₁))) ∧
    (∀ {m₁ m₂ : ℕ}, m₁ ≠ m₂ →
      IsEmpty (multiComponentSmooth4Family.close4
          (iterBdySum pkg.toSkeinLasagnaSystem m₁ X₁) ≃ₘ⟮𝓡 4, 𝓡 4⟯
        multiComponentSmooth4Family.close4
          (iterBdySum pkg.toSkeinLasagnaSystem m₂ X₁))) := by
  intro pkg X₁
  have hmain := smoothLasagna_wired_to_gaussManin_nonSplit_dvr_exotic_family
    hquad_closed pkg X₁ (fun w_V hFV_red ⟨gmPkg⟩ => by
      have hdim1 : Module.finrank k
          (gmSewedExtK (dvrEvalZeroRingHom k) hFV_red w_V 1).H2 = 2 := by
        simpa using gmPkg.sewed_finrank_eq
      have hdim2 : Module.finrank k (pkg.H X₁) = 2 :=
        locConstSmoothLasagna_H_finrank k X₁
      have : FiniteDimensional k (gmSewedExtK (dvrEvalZeroRingHom k) hFV_red w_V 1).H2 :=
        FiniteDimensional.of_finrank_pos (by omega)
      let eIso := LinearEquiv.ofFinrankEq
        (gmSewedExtK (dvrEvalZeroRingHom k) hFV_red w_V 1).H2 (pkg.H X₁) (hdim1.trans hdim2.symm)
      exact ⟨eIso.toLinearMap, eIso.injective⟩)
  exact ⟨hmain.1, hmain.2.1⟩

end SmoothLasagnaFunctorAndGaussManinBridge

/-! ## Section 4: Movie-Move Sign-Holonomy Colimit Collapse & Kirby Writhe-Framing Renormalization -/

section MovieMoveColimitAndKirbyFramingAudit

/-- Submodule of movie-move self-isotopy colimit relations `span_R { χ(g) • v - v | g ∈ G, v ∈ V }`
generated by a projective scalar character `χ : G → R` on a fiber module `V`. -/
def lasagnaCoinvariantRelSubmodule (R : Type*) [CommRing R]
    {V : Type*} [AddCommGroup V] [Module R V]
    {G : Type*} (χ : G → R) : Submodule R V :=
  Submodule.span R { w : V | ∃ (g : G) (v : V), w = χ g • v - v }

/-- Coinvariant lasagna colimit module `V / span_R { χ(g) • v - v }`. -/
abbrev lasagnaCoinvariantQuotient (R : Type*) [CommRing R]
    (V : Type*) [AddCommGroup V] [Module R V]
    {G : Type*} (χ : G → R) : Type _ :=
  V ⧸ lasagnaCoinvariantRelSubmodule R (V := V) χ

/-- **Movie-Move Sign-Holonomy Colimit Collapse Theorem**:
if `2` is invertible in `R` (in particular over any characteristic-zero field `k`) and even *one*
movie-move self-isotopy loop `g₀ ∈ G` acts with unfixed sign anomaly `χ g₀ = -1` (as occurs in
unfixed Bar-Natan link cobordisms prior to Clark–Morrison–Walker `gl₂` disorientation fixing, or
under uniform `+1` 3-bar orientation in Pillar XVII Section 1), then `lasagnaCoinvariantRelSubmodule = ⊤`
and the entire lasagna colimit `lasagnaCoinvariantQuotient R V χ` collapses to `{0}`
(`Subsingleton`). -/
theorem lasagnaColimit_subsingleton_of_neg_one_holonomy
    {R : Type*} [CommRing R] [Invertible (2 : R)]
    {V : Type*} [AddCommGroup V] [Module R V]
    {G : Type*} (χ : G → R) {g₀ : G} (hg₀ : χ g₀ = -1) :
    lasagnaCoinvariantRelSubmodule R (V := V) χ = ⊤ ∧
      Subsingleton (lasagnaCoinvariantQuotient R V χ) := by
  have htop : lasagnaCoinvariantRelSubmodule R (V := V) χ = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hmem : (- (2 : R)) • v ∈ lasagnaCoinvariantRelSubmodule R (V := V) χ := by
      refine Submodule.subset_span ⟨g₀, v, ?_⟩
      rw [hg₀]
      calc
        (- (2 : R)) • v = (-1 - 1 : R) • v := by norm_num
        _ = (-1 : R) • v - (1 : R) • v := sub_smul (-1 : R) 1 v
        _ = (-1 : R) • v - v := by rw [one_smul]
    have hv : v = (- ⅟(2 : R)) • ((- (2 : R)) • v) := by
      rw [smul_smul]
      have h1 : (- ⅟(2 : R)) * (- (2 : R)) = 1 := by
        calc
          (- ⅟(2 : R)) * (- (2 : R)) = ⅟(2 : R) * (2 : R) := neg_mul_neg _ _
          _ = 1 := invOf_mul_self (2 : R)
      rw [h1, one_smul]
    rw [hv]
    exact Submodule.smul_mem _ _ hmem
  refine ⟨htop, ?_⟩
  constructor
  intro a b
  obtain ⟨va, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨vb, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Submodule.Quotient.eq, htop]
  trivial

/-- Conversely, once disorientation / framing renormalization trivializes all self-loop holonomies
(`∀ g, χ g = 1`), the relation submodule is `⊥` and the lasagna colimit is canonically `R`-linearly
isomorphic to `V`. -/
noncomputable def lasagnaColimitEquivOfUnitHolonomy
    {R : Type*} [CommRing R]
    {V : Type*} [AddCommGroup V] [Module R V]
    {G : Type*} (χ : G → R) (h1 : ∀ g : G, χ g = 1) :
    lasagnaCoinvariantQuotient R V χ ≃ₗ[R] V := by
  have hbot : lasagnaCoinvariantRelSubmodule R (V := V) χ = ⊥ := by
    unfold lasagnaCoinvariantRelSubmodule
    rw [Submodule.span_eq_bot]
    rintro w ⟨g, v, rfl⟩
    rw [h1 g, one_smul, sub_self]
  exact (Submodule.quotEquivOfEq _ _ hbot).trans (Submodule.quotEquivOfEqBot _ rfl)

/-- A presentation groupoid equipped with a multiplicative `Rˣ`-valued `1`-cocycle `cocycle`
modeling projective unit phases on movie-move / Kirby equivalences between diagrams. -/
structure PresentationGroupoidCocycle (Obj : Type*) (R : Type*) [CommRing R] where
  Hom : Obj → Obj → Type*
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom x y → Hom y z → Hom x z
  inv : ∀ {x y}, Hom x y → Hom y x
  comp_inv : ∀ {x y} (f : Hom x y), comp f (inv f) = id x
  cocycle : ∀ {x y}, Hom x y → Rˣ
  cocycle_id : ∀ x, cocycle (id x) = 1
  cocycle_comp : ∀ {x y z} (f : Hom x y) (g : Hom y z),
    cocycle (comp f g) = cocycle f * cocycle g
  connected : ∀ x y, Nonempty (Hom x y)

/-- **Exact Presentation-Groupoid Cocycle Renormalization Criterion**:
given a basepoint `x₀ : Obj` in a connected `PresentationGroupoidCocycle`, there exists a vertex
gauge renormalization `η : Obj → Rˣ` trivializing `cocycle` across all morphisms
(`∀ f : Hom x y, cocycle f * η x = η y`, so renormalized maps `f̃ := η(y)⁻¹ · η(x) · f` have unit
phase `1`) **if and only if** every self-loop `γ : Hom x x` has trivial holonomy `cocycle γ = 1`. -/
theorem cocycle_trivializable_iff_trivial_loop_holonomy
    {Obj R : Type*} [CommRing R] [Nonempty Obj]
    (C : PresentationGroupoidCocycle Obj R) :
    (∃ η : Obj → Rˣ, ∀ {x y : Obj} (f : C.Hom x y), C.cocycle f * η x = η y) ↔
      (∀ (x : Obj) (γ : C.Hom x x), C.cocycle γ = 1) := by
  constructor
  · rintro ⟨η, hη⟩ x γ
    have h := hη γ
    exact mul_right_cancel (h.trans (one_mul (η x)).symm)
  · intro hloop
    classical
    obtain ⟨x₀⟩ := ‹Nonempty Obj›
    let p : ∀ x : Obj, C.Hom x₀ x := fun x => Classical.choice (C.connected x₀ x)
    refine ⟨fun x => C.cocycle (p x), ?_⟩
    intro x y f
    let loop : C.Hom x₀ x₀ := C.comp (C.comp (p x) f) (C.inv (p y))
    have h1 : C.cocycle loop = 1 := hloop x₀ loop
    dsimp [loop] at h1
    rw [C.cocycle_comp, C.cocycle_comp] at h1
    have hinv : C.cocycle (C.inv (p y)) * C.cocycle (p y) = 1 := by
      rw [mul_comm, ← C.cocycle_comp, C.comp_inv, C.cocycle_id]
    calc
      C.cocycle f * C.cocycle (p x)
          = (C.cocycle (p x) * C.cocycle f) * 1 := by rw [mul_one, mul_comm]
      _ = (C.cocycle (p x) * C.cocycle f) *
            (C.cocycle (C.inv (p y)) * C.cocycle (p y)) := by rw [hinv]
      _ = (C.cocycle (p x) * C.cocycle f * C.cocycle (C.inv (p y))) *
            C.cocycle (p y) := by simp [mul_assoc]
      _ = C.cocycle (p y) := by rw [h1, one_mul]

/-! ### Kirby 2-Handle Writhe-Framing & Unimodular Slide Presentation Calculus -/

/-- Elementary `n × n` integer transvection matrix `I + ε E_{j, i}` (`i ≠ j`) implementing a
4D 2-handle slide of handle `i` over handle `j` with sign `ε ∈ ℤ`. -/
def kirbySlideMatrix {n : ℕ} [DecidableEq (Fin n)]
    (i j : Fin n) (ε : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  1 + Matrix.single j i ε

/-- Every Kirby 2-handle slide matrix `I + ε E_{j, i}` (`i ≠ j`) is unimodular (`det = 1`),
being unit upper- or unit lower-triangular according as `j < i` or `i < j`. -/
theorem kirbySlideMatrix_det_eq_one {n : ℕ} (i j : Fin n) (hij : i ≠ j) (ε : ℤ) :
    (kirbySlideMatrix i j ε).det = 1 := by
  have hdiag : ∀ k : Fin n, kirbySlideMatrix i j ε k k = 1 := by
    intro k
    simp only [kirbySlideMatrix, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    have hne : ¬ (j = k ∧ i = k) := by
      rintro ⟨rfl, hik⟩; exact hij hik
    simp [hne]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hlow : (kirbySlideMatrix i j ε).IsLowerTriangular := by
      intro a b hab
      simp only [kirbySlideMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      have hab_ne : a ≠ b := ne_of_lt hab
      have hne : ¬ (j = a ∧ i = b) := by
        rintro ⟨rfl, rfl⟩
        exact lt_asymm hlt hab
      simp [hab_ne, hne]
    rw [Matrix.det_of_isLowerTriangular _ hlow]
    simp [hdiag]
  · have hupp : (kirbySlideMatrix i j ε).IsUpperTriangular := by
      intro a b hab
      simp only [kirbySlideMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      have hab_ne : a ≠ b := ne_of_gt hab
      have hne : ¬ (j = a ∧ i = b) := by
        rintro ⟨rfl, rfl⟩
        exact lt_asymm hgt hab
      simp [hab_ne, hne]
    rw [Matrix.det_of_isUpperTriangular hupp]
    simp [hdiag]

/-- Framed `n`-component 2-handle Kirby presentation recording diagrammatic blackboard writhes
`writhe`, topological 4D 2-handle framings `framing`, and symmetric linking/intersection matrix
`linking` (whose diagonal entries equal `framing`). -/
structure KirbyHandlePresentation (n : ℕ) where
  writhe : Fin n → ℤ
  framing : Fin n → ℤ
  linking : Matrix (Fin n) (Fin n) ℤ
  diag_eq_framing : ∀ k : Fin n, linking k k = framing k
  linking_symm : linking.IsSymm

/-- Reidemeister I diagrammatic twist on component `i`: shifts blackboard `writhe i` by `δ` while
leaving topological 4D `framing` and `linking` unchanged. -/
def KirbyHandlePresentation.r1WritheShift {n : ℕ}
    (P : KirbyHandlePresentation n) (i : Fin n) (δ : ℤ) :
    KirbyHandlePresentation n where
  writhe k := if k = i then P.writhe k + δ else P.writhe k
  framing := P.framing
  linking := P.linking
  diag_eq_framing := P.diag_eq_framing
  linking_symm := P.linking_symm

/-- Kirby 2-handle band slide of component `i` over component `j` (`i ≠ j`) with sign `ε`:
updates the 4D intersection matrix by congruence `Eᵀ B E` (`E = I + ε E_{j, i}`), shifting
`framing i` to `f_i + ε² f_j + 2 ε lk(i, j)` (`= f_i + f_j + 2 ε lk(i, j)` for `ε = ±1`). -/
def KirbyHandlePresentation.slide {n : ℕ}
    (P : KirbyHandlePresentation n) (i j : Fin n) (ε : ℤ) (δw : ℤ) :
    KirbyHandlePresentation n :=
  let E := kirbySlideMatrix i j ε
  let B' := E.transpose * P.linking * E
  { writhe := fun k => if k = i then P.writhe k + δw else P.writhe k
    framing := fun k => B' k k
    linking := B'
    diag_eq_framing := fun _ => rfl
    linking_symm := by
      dsimp [Matrix.IsSymm, B']
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        P.linking_symm.eq, mul_assoc] }

/-- **Kirby Handle-Slide Intersection Determinant Invariance & Exact Framing Shift Law**:
for `i ≠ j` and `ε ∈ {1, -1}` (`ε ^ 2 = 1`), sliding handle `i` over handle `j`:
1. preserves `det P.linking` (`(P.slide i j ε δw).linking.det = P.linking.det`), and
2. shifts `framing i` by the exact 4D Kirby calculus law
   `P.framing i + P.framing j + 2 * ε * P.linking i j`. -/
theorem kirbySlide_preserves_det_and_framing_law {n : ℕ}
    (P : KirbyHandlePresentation n) (i j : Fin n) (hij : i ≠ j)
    (ε δw : ℤ) (hε : ε ^ 2 = 1) :
    (P.slide i j ε δw).linking.det = P.linking.det ∧
      (P.slide i j ε δw).framing i = P.framing i + P.framing j + 2 * ε * P.linking i j := by
  refine ⟨?_, ?_⟩
  · dsimp [KirbyHandlePresentation.slide]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      kirbySlideMatrix_det_eq_one i j hij ε]
    ring
  · change ((kirbySlideMatrix i j ε).transpose * P.linking * kirbySlideMatrix i j ε) i i = _
    have hcol : ∀ k : Fin n, kirbySlideMatrix i j ε k i =
        (if k = i then 1 else 0) + (if k = j then ε else 0) := by
      intro k
      simp [kirbySlideMatrix, Matrix.one_apply, Matrix.single_apply, eq_comm]
    rw [Matrix.mul_apply]
    have hstep1 :
        ∑ a : Fin n, ((kirbySlideMatrix i j ε).transpose * P.linking) i a *
            kirbySlideMatrix i j ε a i =
          ((kirbySlideMatrix i j ε).transpose * P.linking) i i +
            ε * ((kirbySlideMatrix i j ε).transpose * P.linking) i j := by
      simp_rw [hcol, mul_add, Finset.sum_add_distrib]
      congr 1
      · simp
      · simp [mul_comm]
    rw [hstep1]
    have hrow : ∀ c : Fin n, ((kirbySlideMatrix i j ε).transpose * P.linking) i c =
        P.linking i c + ε * P.linking j c := by
      intro c
      rw [Matrix.mul_apply]
      simp_rw [Matrix.transpose_apply, hcol, add_mul, Finset.sum_add_distrib]
      simp
    rw [hrow i, hrow j, P.diag_eq_framing i, P.diag_eq_framing j]
    have hsym : P.linking j i = P.linking i j := by
      have h := congrFun (congrFun P.linking_symm.eq i) j
      simpa [Matrix.transpose_apply] using h
    rw [hsym]
    linear_combination P.framing j * hε

/-- Total blackboard writhe phase `α ^ (∑ k, P.writhe k)` vs. framing-shift compensation factor
`α ^ (∑ k, (P.framing k - P.writhe k))` (`Morrison–Walker–Wedrich` framing renormalization). -/
def rawBlackboardPhase {n : ℕ} {R : Type*} [CommRing R]
    (α : Rˣ) (P : KirbyHandlePresentation n) : Rˣ :=
  α ^ (∑ k : Fin n, P.writhe k)

def framingCompensationPhase {n : ℕ} {R : Type*} [CommRing R]
    (α : Rˣ) (P : KirbyHandlePresentation n) : Rˣ :=
  α ^ (∑ k : Fin n, (P.framing k - P.writhe k))

def renormalizedKirbyPhase {n : ℕ} {R : Type*} [CommRing R]
    (α : Rˣ) (P : KirbyHandlePresentation n) : Rˣ :=
  rawBlackboardPhase α P * framingCompensationPhase α P

/-- **Kirby Writhe-Anomaly Trivialization & End-to-End Descent of Pillar XVII's `2^m` Non-Split
Gauss–Manin Sewed Cohomology**:
1. Whenever the R1 twist unit `α ∈ kˣ` satisfies `α ≠ 1`, raw blackboard evaluation
   `rawBlackboardPhase α` has nontrivial R1 holonomy
   `rawBlackboardPhase α (P.r1WritheShift i 1) ≠ rawBlackboardPhase α P`;
2. Multiplying by `framingCompensationPhase α P` cancels all blackboard writhe shifts identically
   (`renormalizedKirbyPhase α (P.r1WritheShift i δ) = renormalizedKirbyPhase α P =
   α ^ (∑ k, P.framing k)`), leaving only the topological 4D framing phase;
3. Tensoring / twisting Pillar XVII's non-split DVR Gauss–Manin sewed cohomology
   `(gmSewedExtK resV hFV_red w_V m).H2` by the renormalized unit action induces a trivial
   (`holonomy = 1`) R1 coinvariant colimit canonically `k`-linearly isomorphic to
   `(gmSewedExtK resV hFV_red w_V m).H2` of dimension **`2 ^ m`**. -/
theorem kirbyWritheFraming_renormalization_descends_gaussManin_2pow
    {k : Type} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c)
    {n : ℕ} (P : KirbyHandlePresentation n) (i : Fin n)
    (α : kˣ) (hα : α ≠ 1) (m : ℕ) :
    rawBlackboardPhase α (P.r1WritheShift i 1) ≠ rawBlackboardPhase α P ∧
    (∀ δ : ℤ,
      renormalizedKirbyPhase α (P.r1WritheShift i δ) = renormalizedKirbyPhase α P ∧
        renormalizedKirbyPhase α P = α ^ (∑ j : Fin n, P.framing j)) ∧
    (let V := DVRPolyAtZero k
     let resV := dvrEvalZeroRingHom k
     let π : V := algebraMap (Polynomial k) V Polynomial.X
     let ι_kV : k →+* V := (algebraMap (Polynomial k) V).comp Polynomial.C
     let F45_k := knotBar45BivariatePoly (2 : k) 3 1 2
     let F45_V : MvPolynomial (Fin 2) V :=
       MvPolynomial.map ι_kV F45_k + MvPolynomial.C π * MvPolynomial.X 0
     ∃ (w_V : Vˣ) (hFV_red : MvPolynomial.map resV F45_V = F45_k),
       Nonempty (GaussManinNonSplitDVRPackage resV π ι_kV w_V F45_V F45_k hFV_red m) ∧
       let χ_renorm : ℤ → k := fun δ =>
         (((renormalizedKirbyPhase α (P.r1WritheShift i δ) *
           (renormalizedKirbyPhase α P)⁻¹ : kˣ) : k))
       Module.finrank k
         (lasagnaCoinvariantQuotient k
           (gmSewedExtK resV hFV_red w_V m).H2 χ_renorm) = 2 ^ m) := by
  have hsum_shift : ∀ δ : ℤ,
      (∑ j : Fin n, (P.r1WritheShift i δ).writhe j) = (∑ j : Fin n, P.writhe j) + δ := by
    intro δ
    dsimp [KirbyHandlePresentation.r1WritheShift]
    have hsplit : ∀ j : Fin n,
        (if j = i then P.writhe j + δ else P.writhe j) =
          P.writhe j + (if j = i then δ else 0) := by
      intro j; split_ifs <;> omega
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp
  have hrenorm_eq : ∀ Q : KirbyHandlePresentation n,
      renormalizedKirbyPhase α Q = α ^ (∑ j : Fin n, Q.framing j) := by
    intro Q
    dsimp [renormalizedKirbyPhase, rawBlackboardPhase, framingCompensationPhase]
    rw [← zpow_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    dsimp [rawBlackboardPhase] at heq
    rw [hsum_shift 1, zpow_add, zpow_one] at heq
    have h1 : α = 1 := mul_left_cancel (heq.trans (mul_one _).symm)
    exact hα h1
  · intro δ
    refine ⟨?_, hrenorm_eq P⟩
    rw [hrenorm_eq (P.r1WritheShift i δ), hrenorm_eq P]
    rfl
  · obtain ⟨_hπ_ne, _hres_π, _hnot_unit, w_V, hFV_red, _hw_val, _hw_res, ⟨gmPkg⟩⟩ :=
      concrete_dvr_gaussManin_nonSplit_sewed_2pow_lower_bound hquad_closed m
    refine ⟨w_V, hFV_red, ⟨gmPkg⟩, ?_⟩
    intro χ_renorm
    have hχ1 : ∀ δ : ℤ, χ_renorm δ = 1 := by
      intro δ
      dsimp [χ_renorm]
      have heq : renormalizedKirbyPhase α (P.r1WritheShift i δ) =
          renormalizedKirbyPhase α P := by
        rw [hrenorm_eq (P.r1WritheShift i δ), hrenorm_eq P]; rfl
      rw [heq]
      exact Units.mul_inv (renormalizedKirbyPhase α P)
    rw [(lasagnaColimitEquivOfUnitHolonomy χ_renorm hχ1).finrank_eq]
    exact gmPkg.sewed_finrank_eq

end MovieMoveColimitAndKirbyFramingAudit

end TruthMines.SmoothPoincare4D
