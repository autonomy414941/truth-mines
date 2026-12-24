module

public import TruthMines.Core.NumberTheory.PadicHodge.SequentialModuleMilnor
public import TruthMines.Core.NumberTheory.PadicHodge.ProductCochainComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The short exact sequence of a countable tower of complexes

For a tower of genuine cochain complexes with degreewise surjective
transition maps, compatible sequences form the kernel of the
difference endomorphism on the termwise product. This is the
native short exact sequence of complexes used for the Milnor exact
sequence of homology.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory Limits HomologicalComplex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [CommRing k]
variable (C : ℕ → CochainComplex (ModuleCat k) ℕ)
variable (t : ∀ m, C (m+1) ⟶ C m)

abbrev cochainStageModules (n : ℕ) (m : ℕ) : Type := ((C m).X n : Type)

abbrev cochainStageTransition (n : ℕ) (m : ℕ) :
    cochainStageModules C n (m+1) →ₗ[k] cochainStageModules C n m := ((t m).f n).hom

abbrev compatibleCochainTerms (n : ℕ) :=
  compatibleSequences (cochainStageModules C n) (cochainStageTransition C t n)

/-- The differential preserves actual compatible sequences. -/
def compatibleCochainDifferential (i j : ℕ) :
    compatibleCochainTerms C t i →ₗ[k] compatibleCochainTerms C t j where
  toFun x := ⟨fun m => (C m).d i j (x.val m), fun m => by
    change (t m).f j ((C (m+1)).d i j (x.val (m+1))) =
      (C m).d i j (x.val m)
    have h := congr($((t m).comm i j) (x.val (m+1)))
    exact h.symm.trans (congrArg (fun z : (C m).X i => (C m).d i j z) (x.prop m))⟩
  map_add' x y := by
    apply Subtype.ext
    funext m
    exact map_add ((C m).d i j).hom (x.val m) (y.val m)
  map_smul' a x := by
    apply Subtype.ext
    funext m
    exact map_smul ((C m).d i j).hom a (x.val m)

/-- The termwise compatible-sequence complex. -/
def compatibleCochainComplex : CochainComplex (ModuleCat k) ℕ where
  X n := ModuleCat.of k (compatibleCochainTerms C t n)
  d i j := ModuleCat.ofHom (compatibleCochainDifferential C t i j)
  shape i j hij := by
    ext x m
    change (C m).d i j (x.val m) = 0
    rw [(C m).shape i j hij]
    rfl
  d_comp_d' i j l _ _ := by
    ext x m
    change (C m).d j l ((C m).d i j (x.val m)) = 0
    exact congr($((C m).d_comp_d i j l) (x.val m))

/-- The actual projections of compatible cochains. -/
def compatibleCochainProjection (m : ℕ) : compatibleCochainComplex C t ⟶ C m where
  f n := ModuleCat.ofHom (compatibleProjection _ _ m)
  comm' _ _ _ := by ext x; rfl

/-- Component of the inclusion of the compatible complex into the
termwise product. -/
def compatibleCochainInclusionComponent (n : ℕ) :
    (compatibleCochainComplex C t).X n ⟶ (productCochainComplex C).X n :=
  ModuleCat.ofHom ((productCochainCoordinate C n).symm.toLinearMap.comp
    (compatibleCochainTerms C t n).subtype)

@[simp] theorem compatibleCochainInclusionComponent_coordinate (n m : ℕ)
    (x : (compatibleCochainComplex C t).X n) :
    productCochainCoordinate C n (compatibleCochainInclusionComponent C t n x) m = x.val m := by
  change productCochainCoordinate C n ((productCochainCoordinate C n).symm x.val) m = _
  rw [LinearEquiv.apply_symm_apply]

/-- Include the compatible complex as a morphism of complexes. -/
def compatibleCochainInclusion : compatibleCochainComplex C t ⟶ productCochainComplex C where
  f := compatibleCochainInclusionComponent C t
  comm' i j _ := by
    ext x
    apply (productCochainCoordinate C j).injective
    funext m
    change productCochainCoordinate C j ((productCochainComplex C).d i j
        (compatibleCochainInclusionComponent C t i x)) m =
      productCochainCoordinate C j (compatibleCochainInclusionComponent C t j
        ((compatibleCochainComplex C t).d i j x)) m
    rw [productCochainCoordinate_d, compatibleCochainInclusionComponent_coordinate,
      compatibleCochainInclusionComponent_coordinate]
    rfl

theorem compatibleCochainInclusion_projection (m : ℕ) :
    compatibleCochainInclusion C t ≫ productCochainProjection C m =
      compatibleCochainProjection C t m := by
  ext n x
  change (productCochainProjection C m).f n (compatibleCochainInclusionComponent C t n x) = _
  rw [← productCochainCoordinate_apply, compatibleCochainInclusionComponent_coordinate]
  rfl

/-- The difference endomorphism in one degree, transported through
the genuine product coordinates. -/
def productCochainDifferenceComponent (n : ℕ) :
    (productCochainComplex C).X n ⟶ (productCochainComplex C).X n :=
  ModuleCat.ofHom ((productCochainCoordinate C n).symm.toLinearMap.comp
    ((sequenceDifference _ (cochainStageTransition C t n)).comp
      (productCochainCoordinate C n).toLinearMap))

@[simp] theorem productCochainDifferenceComponent_coordinate (n m : ℕ)
    (x : (productCochainComplex C).X n) :
    productCochainCoordinate C n (productCochainDifferenceComponent C t n x) m =
      productCochainCoordinate C n x m -
        (t m).f n (productCochainCoordinate C n x (m+1)) := by
  change productCochainCoordinate C n ((productCochainCoordinate C n).symm
    (sequenceDifference _ (cochainStageTransition C t n) (productCochainCoordinate C n x))) m = _
  rw [LinearEquiv.apply_symm_apply, sequenceDifference_apply]

/-- The native difference endomorphism of the product complex. -/
def productCochainDifference : productCochainComplex C ⟶ productCochainComplex C where
  f := productCochainDifferenceComponent C t
  comm' i j _ := by
    ext x
    apply (productCochainCoordinate C j).injective
    funext m
    change productCochainCoordinate C j ((productCochainComplex C).d i j
        (productCochainDifferenceComponent C t i x)) m =
      productCochainCoordinate C j (productCochainDifferenceComponent C t j
        ((productCochainComplex C).d i j x)) m
    rw [productCochainCoordinate_d, productCochainDifferenceComponent_coordinate,
      productCochainDifferenceComponent_coordinate, productCochainCoordinate_d,
      productCochainCoordinate_d, map_sub]
    congr 1
    exact congr($((t m).comm i j) (productCochainCoordinate C i x (m+1)))

theorem productCochainDifference_projection (m : ℕ) :
    productCochainDifference C t ≫ productCochainProjection C m =
      productCochainProjection C m - productCochainProjection C (m+1) ≫ t m := by
  ext n x
  change (productCochainProjection C m).f n (productCochainDifferenceComponent C t n x) =
    (productCochainProjection C m).f n x -
      (t m).f n ((productCochainProjection C (m+1)).f n x)
  rw [← productCochainCoordinate_apply, productCochainDifferenceComponent_coordinate,
    productCochainCoordinate_apply, productCochainCoordinate_apply]

/-- The countable short complex of cochain complexes. -/
def sequentialCochainShortComplex :
    ShortComplex (CochainComplex (ModuleCat k) ℕ) :=
  ShortComplex.mk (compatibleCochainInclusion C t) (productCochainDifference C t) (by
    ext n x
    apply (productCochainCoordinate C n).injective
    funext m
    change productCochainCoordinate C n (productCochainDifferenceComponent C t n
      (compatibleCochainInclusionComponent C t n x)) m =
        productCochainCoordinate C n (0 : (productCochainComplex C).X n) m
    rw [productCochainDifferenceComponent_coordinate, compatibleCochainInclusionComponent_coordinate,
      compatibleCochainInclusionComponent_coordinate, map_zero]
    exact sub_eq_zero.mpr (x.prop m).symm)

/-- This native sequence is short exact when each transition is
surjective in every degree. -/
theorem sequentialCochainShortExact
    (ht : ∀ m n, Function.Surjective ((t m).f n)) :
    (sequentialCochainShortComplex C t).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change productCochainDifferenceComponent C t n x = 0 at hx
    let u := productCochainCoordinate C n x
    have hu : ∀ m, (t m).f n (u (m+1)) = u m := by
      intro m
      have h := congrArg (fun z : (productCochainComplex C).X n =>
        productCochainCoordinate C n z m) hx
      rw [productCochainDifferenceComponent_coordinate, map_zero] at h
      exact (sub_eq_zero.mp h).symm
    refine ⟨⟨u,hu⟩,?_⟩
    change compatibleCochainInclusionComponent C t n ⟨u,hu⟩ = x
    apply (productCochainCoordinate C n).injective
    funext m
    rw [compatibleCochainInclusionComponent_coordinate]
  · rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    change compatibleCochainInclusionComponent C t n x =
      compatibleCochainInclusionComponent C t n y at hxy
    apply Subtype.ext
    funext m
    have h := congrArg (fun z : (productCochainComplex C).X n =>
      productCochainCoordinate C n z m) hxy
    simpa only [compatibleCochainInclusionComponent_coordinate] using h
  · rw [ModuleCat.epi_iff_surjective]
    intro y
    obtain ⟨u,hu⟩ := sequenceDifference_surjective _ (cochainStageTransition C t n)
      (fun m => ht m n) (productCochainCoordinate C n y)
    refine ⟨(productCochainCoordinate C n).symm u,?_⟩
    change productCochainDifferenceComponent C t n ((productCochainCoordinate C n).symm u) = y
    apply (productCochainCoordinate C n).injective
    funext m
    rw [productCochainDifferenceComponent_coordinate, LinearEquiv.apply_symm_apply]
    exact congrFun hu m

/-- Homology carries the difference map to the actual difference map
of the tower of stage homology modules. -/
theorem productCochainHomologyDifference_coordinate (n m : ℕ)
    (x : (productCochainComplex C).homology n) :
    productCochainHomologyEquiv C n (homologyMap (productCochainDifference C t) n x) m =
      productCochainHomologyEquiv C n x m -
        homologyMap (t m) n (productCochainHomologyEquiv C n x (m+1)) := by
  simp only [productCochainHomologyEquiv_apply]
  have h := congrArg (fun f : productCochainComplex C ⟶ C m => homologyMap f n)
    (productCochainDifference_projection C t m)
  rw [homologyMap_comp, homologyMap_sub, homologyMap_comp] at h
  exact congr($h x)

end TruthMines.Core.NumberTheory.PadicHodge
