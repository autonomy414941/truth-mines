import CasselsIdeleClassDescentScratch
import CasselsActualIdeleSequenceScratch
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Algebra.Module.NatInt
import Mathlib.GroupTheory.QuotientGroup.Basic

set_option autoImplicit false
noncomputable section

namespace CasselsIdeleClassTowerScratch

open TruthMines.Core.NumberTheory.Arith
open CasselsActualIdeleSequenceScratch CasselsIdeleClassH90Scratch
open CategoryTheory Rep groupCohomology
open scoped Classical

variable (K C W : Type) [Field K] [Field C] [Field W]
    [NumberField K] [NumberField C] [NumberField W]
    [Algebra K C] [Algebra K W] [Algebra C W] [IsScalarTower K C W]
    [IsGalois K C] [IsGalois K W] [IsGalois C W]

local instance : MulDistribMulAction Gal(C/K) (Classes C) := classAction K C
local instance : MulDistribMulAction Gal(W/K) (Classes W) := classAction K W
local instance : MulDistribMulAction Gal(W/C) (Classes W) := classAction C W

abbrev quotientOnAut : Gal(W/K) →* Gal(C/K) := AlgEquiv.restrictNormalHom C
abbrev kernelOnAut := (quotientOnAut K C W).ker

abbrev quotientEquiv : Gal(W/K) ⧸ kernelOnAut K C W ≃* Gal(C/K) :=
  QuotientGroup.quotientKerEquivOfSurjective (quotientOnAut K C W)
    (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := C) (E := W))

/-- The real change of fields on idele classes intertwines restriction
of automorphisms. -/
theorem classMap_smul (g : Gal(W/K)) (x : Classes C) :
    classMap (K := C) (L := W) ((quotientOnAut K C W g) • x) =
      g • classMap (K := C) (L := W) x := by
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (Idele.diag (K := C)).range x
  rw [← projection_smul,classMap_project,classMap_project,← projection_smul]
  apply congrArg (projection W)
  calc
    Idele.map (algebraMap C W) (quotientOnAut K C W g • y) =
      Idele.map ((algebraMap C W).comp (quotientOnAut K C W g : C →+* C)) y := by
        rw [Idele.smul_def,Idele.map_comp]; rfl
    _ = Idele.map ((g : W →+* W).comp (algebraMap C W)) y :=
      congrArg (fun a : C →+* W => Idele.map a y)
        (RingHom.ext fun a => g.restrictNormal_commutes C a)
    _ = _ := by rw [Idele.smul_def,Idele.map_comp]; rfl

theorem action_restrictScalars (g : Gal(W/C)) (x : Classes W) :
    (g.restrictScalars K) • x = g • x := by
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (Idele.diag (K := W)).range x
  rw [← projection_smul,← projection_smul]
  rfl

private def upperToKernel : Gal(W/C) →* kernelOnAut K C W :=
  (AlgEquiv.restrictScalarsHom K : Gal(W/C) →* Gal(W/K)).codRestrict _ (fun g => by
    change quotientOnAut K C W (g.restrictScalars K) = 1
    ext a
    apply (algebraMap C W).injective
    exact ((g.restrictScalars K).restrictNormal_commutes C a).trans (g.commutes a))

/-- The normal kernel is the actual Galois group of the upper field. -/
def upperEquiv : Gal(W/C) ≃* kernelOnAut K C W :=
  MulEquiv.ofBijective (upperToKernel K C W) ⟨fun _ _ h =>
    AlgEquiv.restrictScalarsHom_injective K (congrArg Subtype.val h), fun g => by
    let σ : Gal(W/C) := AlgEquiv.ofRingEquiv (f := g.val.toRingEquiv) (fun a => by
      have hg : quotientOnAut K C W g.val = 1 := g.prop
      exact ((g.val.restrictNormal_commutes C a).symm).trans
        (congrArg (fun s : Gal(C/K) => algebraMap C W (s a)) hg))
    exact ⟨σ,Subtype.ext (AlgEquiv.ext fun _ => rfl)⟩⟩

abbrev fixedClassModule :=
  Representation.invariants ((classRep K W).ρ.comp (kernelOnAut K C W).subtype)

/-- The actual base classes, as the invariants in the upper representation. -/
def fixedClassMap : Additive (Classes C) →+ ↥(fixedClassModule K C W) where
  toFun a := ⟨Additive.ofMul (classMap (K := C) (L := W) a.toMul),by
    intro g
    change Additive.ofMul (g.val • classMap (K := C) (L := W) a.toMul) =
      Additive.ofMul (classMap (K := C) (L := W) a.toMul)
    apply congrArg Additive.ofMul
    rw [← classMap_smul K C W,show quotientOnAut K C W g.val = 1 from g.prop,one_smul]⟩
  map_zero' := by
    apply Subtype.ext
    exact congrArg Additive.ofMul (map_one (classMap (K := C) (L := W)))
  map_add' a b := by
    apply Subtype.ext
    exact congrArg Additive.ofMul (map_mul (classMap (K := C) (L := W)) a.toMul b.toMul)

theorem fixedClassMap_bijective : Function.Bijective (fixedClassMap K C W) := by
  constructor
  · intro a b h
    have h' := congrArg (fun x : ↥(fixedClassModule K C W) =>
      Additive.toMul (show Additive (Classes W) from x.val)) h
    change classMap (K := C) (L := W) a.toMul = classMap (K := C) (L := W) b.toMul at h'
    exact Additive.toMul.injective (classMap_injective h')
  · intro a
    let a₀ : Classes W := Additive.toMul (show Additive (Classes W) from a.val)
    have ha (g : Gal(W/C)) : g • a₀ = a₀ := by
      rw [← action_restrictScalars K C W]
      exact congrArg (fun x : classRep K W => Additive.toMul (show Additive (Classes W) from x))
        (a.prop (upperEquiv K C W g))
    obtain ⟨b,hb⟩ := fixed_class_descent _ ha
    exact ⟨Additive.ofMul b,Subtype.ext (congrArg Additive.ofMul hb)⟩

/-- Actual equivalence, using the invariant submodule of the pinned
representation rather than a parallel fixed-point carrier. -/
def fixedClassEquiv :
    (classRep K C) ≃ₗ[ℤ] ↥(fixedClassModule K C W) := by
  let e := AddEquiv.ofBijective (fixedClassMap K C W) (fixedClassMap_bijective K C W)
  exact { toEquiv := e.toEquiv
          map_add' := e.map_add
          map_smul' := fun z a => map_zsmul e z a }

private theorem fixedClassEquiv_smul (q : Gal(W/K) ⧸ kernelOnAut K C W)
    (a : Additive (Classes C)) :
    fixedClassEquiv K C W ((classRep K C).ρ (quotientEquiv K C W q) a) =
      ((classRep K W).quotientToInvariants (kernelOnAut K C W)).ρ q
        (fixedClassEquiv K C W a) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ q
  apply Subtype.ext
  change Additive.ofMul (classMap (K := C) (L := W) (quotientOnAut K C W g • a.toMul)) =
    Additive.ofMul (g • classMap (K := C) (L := W) a.toMul)
  exact congrArg Additive.ofMul (classMap_smul K C W g a.toMul)

/-- The actual lower term of the finite inflation–restriction sequence. -/
def towerLowerIso (n : ℕ) :
    groupCohomology (classRep K C) n ≅
      groupCohomology ((classRep K W).quotientToInvariants (kernelOnAut K C W)) n :=
  groupCohomology.mapIso (quotientEquiv K C W).symm
    (fixedClassEquiv K C W) (by
      intro g
      apply LinearMap.ext
      intro a
      have h := fixedClassEquiv_smul K C W ((quotientEquiv K C W).symm g) a
      rwa [MulEquiv.apply_symm_apply] at h) n

/-- The restriction target is the actual arithmetic module over the
intermediate field, with exactly the same pointwise idele class action. -/
def towerUpperIso (n : ℕ) :
    groupCohomology (res (kernelOnAut K C W).subtype (classRep K W)) n ≅
      groupCohomology (classRep C W) n :=
  groupCohomology.mapIso (upperEquiv K C W).symm
    (LinearEquiv.refl ℤ (classRep K W)) (by
      intro g
      apply LinearMap.ext
      intro a
      have h := congrArg Subtype.val ((upperEquiv K C W).apply_symm_apply g)
      change ((upperEquiv K C W).symm g).restrictScalars K = g.val at h
      let a₀ : Classes W := Additive.toMul (show Additive (Classes W) from a)
      change Additive.ofMul (g.val • a₀) =
        Additive.ofMul (((upperEquiv K C W).symm g) • a₀)
      apply congrArg Additive.ofMul
      rw [← h,action_restrictScalars K C W]) n

#print axioms towerLowerIso
#print axioms towerUpperIso

end CasselsIdeleClassTowerScratch
