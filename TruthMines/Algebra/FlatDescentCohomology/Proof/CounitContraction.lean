module

public import TruthMines.Algebra.FlatDescentCohomology.Statement

/-!
# Counit Contraction and Faithfully Flat Descent Proofs

Proves the alternating coface identities, counit contracting homotopy after scalar extension,
and faithfully flat reflection of exactness and cohomology for the Amitsur module complex
([Stacks Project, Lemma 59.16.4 (tag 03OA)](https://stacks.math.columbia.edu/tag/03OA)).
-/

@[expose] public section

open CategoryTheory Limits ModuleCat
open scoped TensorProduct ChangeOfRings

universe u v u' v'

noncomputable section

namespace TruthMines.Algebra.FlatDescentCohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

section UnitComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
variable [F.Additive] [G.Additive]
variable (M : C)

omit [Preadditive C] [Preadditive D] [F.Additive] [G.Additive] in
theorem augmentedUnit_naturality (n : ℕ)
    (m : augmentedObj (F := F) (G := G) M n ⟶ augmentedObj (F := F) (G := G) M (n + 1)) :
    m ≫ augmentedUnit adj M (n + 1) =
      augmentedUnit adj M n ≫ augmentedShift M n m :=
  (adj.unit_naturality m).symm

theorem augmentedDifferential_comp (n : ℕ) :
    augmentedDifferential adj M n ≫ augmentedDifferential adj M (n + 1) = 0 := by
  induction n with
  | zero =>
    change augmentedUnit adj M 0 ≫ (augmentedUnit adj M 1 -
      augmentedShift M 0 (augmentedUnit adj M 0)) = 0
    rw [Preadditive.comp_sub, augmentedUnit_naturality, sub_self]
  | succ n ih =>
    let d := augmentedDifferential adj M (n + 1)
    change d ≫ (augmentedUnit adj M (n + 2) - augmentedShift M (n + 1) d) = 0
    rw [Preadditive.comp_sub, augmentedUnit_naturality adj M (n + 1) d]
    change (augmentedUnit adj M (n + 1) ≫ augmentedShift M (n + 1) d) -
      ((augmentedUnit adj M (n + 1) - augmentedShift M n (augmentedDifferential adj M n)) ≫
        augmentedShift M (n + 1) d) = 0
    rw [Preadditive.sub_comp]
    have hm : augmentedShift M n (augmentedDifferential adj M n) ≫
        augmentedShift M (n + 1) d = 0 := by
      change (F ⋙ G).map (augmentedDifferential adj M n) ≫ (F ⋙ G).map d = 0
      rw [← Functor.map_comp, show augmentedDifferential adj M n ≫ d = 0 from ih,
        Functor.map_zero]
    rw [hm, sub_zero, sub_self]

/-- The recursive differential is the full alternating coface sum. -/
theorem augmentedDifferential_eq_sum (n : ℕ) :
    augmentedDifferential adj M n =
      ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) • augmentedFace adj M n i := by
  induction n with
  | zero => simp [augmentedDifferential, augmentedFace]
  | succ n ih =>
    change augmentedUnit adj M (n + 1) -
      augmentedShift M n (augmentedDifferential adj M n) = _
    rw [ih]
    unfold augmentedShift
    rw [Functor.map_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp [augmentedFace, augmentedShift, pow_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]

/-- The adjunction counit provides the extra contracting homotopy after applying `F`. -/
def contraction (n : ℕ) :
    F.obj (augmentedObj (F := F) (G := G) M (n + 1)) ⟶
      F.obj (augmentedObj (F := F) (G := G) M n) :=
  adj.counit.app _

omit [Preadditive C] [Preadditive D] [F.Additive] [G.Additive] in
theorem contraction_unit (n : ℕ) :
    F.map (augmentedUnit adj M n) ≫ contraction adj M n =
      𝟙 (F.obj (augmentedObj (F := F) (G := G) M n)) :=
  adj.left_triangle_components _

omit [Preadditive C] [Preadditive D] [F.Additive] [G.Additive] in
theorem contraction_naturality (n : ℕ)
    (m : augmentedObj (F := F) (G := G) M n ⟶ augmentedObj (F := F) (G := G) M (n + 1)) :
    F.map (augmentedShift M n m) ≫ contraction adj M (n + 1) =
      contraction adj M n ≫ F.map m :=
  adj.counit_naturality (F.map m)

omit [Preadditive D] [F.Additive] [G.Additive] in
theorem contraction_zero :
    F.map (augmentedDifferential adj M 0) ≫ contraction adj M 0 = 𝟙 (F.obj M) :=
  contraction_unit adj M 0

omit [G.Additive] in
theorem contraction_succ (n : ℕ) :
    F.map (augmentedDifferential adj M (n + 1)) ≫ contraction adj M (n + 1) +
      contraction adj M n ≫ F.map (augmentedDifferential adj M n) =
        𝟙 (F.obj (augmentedObj (F := F) (G := G) M (n + 1))) := by
  change F.map (augmentedUnit adj M (n + 1) -
    augmentedShift M n (augmentedDifferential adj M n)) ≫
      contraction adj M (n + 1) + contraction adj M n ≫ F.map (augmentedDifferential adj M n) = _
  rw [Functor.map_sub, Preadditive.sub_comp, contraction_unit, contraction_naturality, sub_add_cancel]

end UnitComplex

/-- Extension of scalars is additive: as a left adjoint it preserves binary coproducts, hence
biproducts. -/
theorem extendScalars_additive {R A : Type u} [CommRing R] [CommRing A]
    (f : R →+* A) : (extendScalars.{u,u,u} f).Additive := by
  let _ := CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (extendScalars.{u,u,u} f)
  exact Functor.additive_of_preservesBinaryBiproducts _

attribute [local instance] extendScalars_additive

section ModuleCoefficients

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
variable (M : ModuleCat.{u} R)

theorem moduleDifferential_comp (n : ℕ) :
    moduleDifferential f M n ≫ moduleDifferential f M (n + 1) = 0 :=
  augmentedDifferential_comp (extendRestrictScalarsAdj.{u,u,u} f) M n

theorem moduleDifferential_eq_sum (n : ℕ) :
    moduleDifferential f M n =
      ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) • moduleFace f M n i :=
  augmentedDifferential_eq_sum (extendRestrictScalarsAdj.{u,u,u} f) M n

theorem moduleFace_zero (n : ℕ) (m : moduleTerm f M n) :
    moduleFace f M n 0 m = (1 : A) ⊗ₜ[R,f] m := by
  cases n <;> rfl

theorem moduleFace_succ (n : ℕ) (i : Fin (n + 1)) (a : A) (m : moduleTerm f M n) :
    moduleFace f M (n + 1) i.succ (a ⊗ₜ[R,f] m) =
      a ⊗ₜ[R,f] (moduleFace f M n i m) := by
  rfl

theorem baseChanged_exact (n : ℕ) :
    Function.Exact ((extendScalars f).map (moduleDifferential f M n))
      ((extendScalars f).map (moduleDifferential f M (n + 1))) := by
  let L := extendScalars.{u,u,u} f
  let a := extendRestrictScalarsAdj.{u,u,u} f
  intro y
  constructor
  · intro hy
    refine ⟨contraction a M n y, ?_⟩
    have h := congrArg (fun (g : L.obj (moduleTerm f M (n + 1)) ⟶
      L.obj (moduleTerm f M (n + 1))) => g y) (contraction_succ a M n)
    change contraction a M (n + 1) (L.map (moduleDifferential f M (n + 1)) y) +
      L.map (moduleDifferential f M n) (contraction a M n y) = y at h
    rw [hy, map_zero, zero_add] at h
    exact h
  · rintro ⟨x, rfl⟩
    have h := congrArg (fun g => (L.map g) x) (augmentedDifferential_comp a M n)
    change L.map (moduleDifferential f M n ≫ moduleDifferential f M (n + 1)) x = L.map 0 x at h
    rw [L.map_comp, L.map_zero] at h
    exact h

theorem baseChanged_injective :
    Function.Injective ((extendScalars f).map (moduleDifferential f M 0)) := by
  let L := extendScalars.{u,u,u} f
  let a := extendRestrictScalarsAdj.{u,u,u} f
  apply Function.LeftInverse.injective (g := fun y => contraction a M 0 y)
  intro x
  exact congrArg (fun (g : L.obj M ⟶ L.obj M) => g x) (contraction_zero a M)

theorem moduleAmitsur_exact (hf : f.FaithfullyFlat) (n : ℕ) :
    Function.Exact (moduleDifferential f M n) (moduleDifferential f M (n + 1)) := by
  algebraize [f]
  exact (Module.FaithfullyFlat.lTensor_exact_iff_exact R A
    (moduleDifferential f M n).hom (moduleDifferential f M (n + 1)).hom).1
      (baseChanged_exact f M n)

theorem moduleAmitsur_injective (hf : f.FaithfullyFlat) :
    Function.Injective (moduleDifferential f M 0) := by
  algebraize [f]
  exact (Module.FaithfullyFlat.lTensor_injective_iff_injective R A
    (moduleDifferential f M 0).hom).1 (baseChanged_injective f M)

end ModuleCoefficients

section Cohomology

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
variable (M : ModuleCat.{u} R)

theorem moduleAmitsur_hcomp :
    ∀ n : ℕ, moduleDifferential f M (n + 1) ≫ moduleDifferential f M (n + 2) = 0 :=
  fun n => moduleDifferential_comp f M (n + 1)

theorem moduleAmitsur_exactAt_succ (hf : f.FaithfullyFlat) (n : ℕ) :
    (moduleAmitsurComplex f M (moduleAmitsur_hcomp f M)).ExactAt (n + 1) := by
  let K := moduleAmitsurComplex f M (moduleAmitsur_hcomp f M)
  rw [K.exactAt_iff' (i := n) (j := n + 1) (k := n + 2) (by simp) (by simp)]
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
  change Function.Exact (K.d n (n + 1)) (K.d (n + 1) ((n + 1) + 1))
  unfold K moduleAmitsurComplex
  simpa only [CochainComplex.of_d] using moduleAmitsur_exact f M hf (n + 1)

theorem moduleAmitsur_homology_isZero (hf : f.FaithfullyFlat) (n : ℕ) :
    IsZero ((moduleAmitsurComplex f M (moduleAmitsur_hcomp f M)).homology (n + 1)) :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (moduleAmitsur_exactAt_succ f M hf n)

def moduleAmitsur_cycles_iso (hf : f.FaithfullyFlat) :
    M ≅ (moduleAmitsurComplex f M (moduleAmitsur_hcomp f M)).cycles 0 := by
  let K := moduleAmitsurComplex f M (moduleAmitsur_hcomp f M)
  let S := ShortComplex.mk (moduleDifferential f M 0) (moduleDifferential f M 1)
    (moduleDifferential_comp f M 0)
  letI : Mono S.f := (ModuleCat.mono_iff_injective _).2 (moduleAmitsur_injective f M hf)
  have hS : S.Exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    (moduleAmitsur_exact f M hf 0)
  let I := hS.fIsKernel
  let J := K.cyclesIsKernel (i := 0) (j := 1) (by simp)
  exact I.conePointUniqueUpToIso J

def moduleAmitsur_homology_zero (hf : f.FaithfullyFlat) :
    M ≅ (moduleAmitsurComplex f M (moduleAmitsur_hcomp f M)).homology 0 :=
  moduleAmitsur_cycles_iso f M hf ≪≫
    (moduleAmitsurComplex f M (moduleAmitsur_hcomp f M)).isoHomologyπ₀

theorem moduleAmitsur_cycles_hom_homologyπ (hf : f.FaithfullyFlat) :
    (moduleAmitsur_cycles_iso f M hf).hom ≫
      (moduleAmitsurComplex f M (moduleAmitsur_hcomp f M)).homologyπ 0 =
        (moduleAmitsur_homology_zero f M hf).hom := by
  rfl

theorem moduleAmitsur_cycles_hom_iCycles (hf : f.FaithfullyFlat) :
    (moduleAmitsur_cycles_iso f M hf).hom ≫
      (moduleAmitsurComplex f M (moduleAmitsur_hcomp f M)).iCycles 0 =
        moduleDifferential f M 0 := by
  let K := moduleAmitsurComplex f M (moduleAmitsur_hcomp f M)
  let S := ShortComplex.mk (moduleDifferential f M 0) (moduleDifferential f M 1)
    (moduleDifferential_comp f M 0)
  let _ : Mono S.f := (ModuleCat.mono_iff_injective _).2 (moduleAmitsur_injective f M hf)
  have hS : S.Exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    (moduleAmitsur_exact f M hf 0)
  let I := hS.fIsKernel
  let J := K.cyclesIsKernel (i := 0) (j := 1) (by simp)
  exact I.conePointUniqueUpToIso_hom_comp J WalkingParallelPair.zero

end Cohomology

section AugmentedExactness

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
variable (M : ModuleCat.{u} R)

theorem moduleAugmentedAmitsur_exactAt (hf : f.FaithfullyFlat) (n : ℕ) :
    (moduleAugmentedAmitsur f M (moduleDifferential_comp f M)).ExactAt n := by
  let K := moduleAugmentedAmitsur f M (moduleDifferential_comp f M)
  cases n with
  | zero =>
    rw [K.exactAt_iff' (i := 0) (j := 0) (k := 1) (by simp) (by simp)]
    apply ((K.sc' 0 0 1).exact_iff_mono (by simp [HomologicalComplex.sc'])).2
    change Mono (K.d 0 1)
    have hd : K.d 0 1 = moduleDifferential f M 0 := by
      change CochainComplex.of.d (augmentedObj (F := extendScalars.{u,u,u} f)
        (G := restrictScalars.{u,u,u} f) M)
        (augmentedDifferential (extendRestrictScalarsAdj.{u,u,u} f) M) 0 (0 + 1) =
        augmentedDifferential (extendRestrictScalarsAdj.{u,u,u} f) M 0
      exact CochainComplex.of_d _ _ 0
    rw [hd]
    exact (ModuleCat.mono_iff_injective _).2 (moduleAmitsur_injective f M hf)
  | succ n =>
    rw [K.exactAt_iff' (i := n) (j := n + 1) (k := n + 2) (by simp) (by simp)]
    apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    change Function.Exact (K.d n (n + 1)) (K.d (n + 1) ((n + 1) + 1))
    unfold K moduleAugmentedAmitsur augmentedComplex
    simpa only [CochainComplex.of_d] using moduleAmitsur_exact f M hf n

end AugmentedExactness

end TruthMines.Algebra.FlatDescentCohomology
