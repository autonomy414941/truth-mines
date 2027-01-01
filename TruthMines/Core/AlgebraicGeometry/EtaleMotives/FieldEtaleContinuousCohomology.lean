module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldGaloisCochains

/-!
# Field étale cohomology is continuous Galois cohomology

For every field, every separable closure, every abelian sheaf on the
actual small étale site, and every natural degree, the native étale
cohomology agrees with Mathlib's native continuous cohomology of the
absolute Galois group acting on the discrete geometric stalk. The
comparison commutes with all coefficient morphisms.

Reference: Stacks Project, Lemma 59.59.2(3), tag 03QU.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite _root_.AlgebraicGeometry TopRep HomologicalComplex AddCommGrpCat
open ContinuousCohomology
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AcyclicResolution

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u
variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "G" => Ω ≃ₐ[K] Ω
local notation "X₀" => Spec (CommRingCat.of K)
local notation "E" => fieldEtaleAbelianGaloisEquivalence K Ω
local notation "Xterminal" => terminalEtale X₀
local notation "D" => DiscreteGaloisModule K Ω

/-- The augmentation identifies the actual coefficient sheaf with the
initial cycle object of its Galois resolution. -/
def fieldEtaleAugmentationIso (F : (Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{u})) :
    F ≅ (fieldGaloisSheafResolution K Ω ((E).functor.obj F)).cycles 0 :=
  (E).unitIso.app F ≪≫ fieldGaloisSheafAugmentationIso K Ω ((E).functor.obj F)

theorem fieldEtaleAugmentationIso_natural {F F' : (Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{u})} (f : F ⟶ F') :
    f ≫ (fieldEtaleAugmentationIso K Ω F').hom =
      (fieldEtaleAugmentationIso K Ω F).hom ≫
        cyclesMap (fieldGaloisSheafResolutionMap K Ω ((E).functor.map f)) 0 := by
  simp only [fieldEtaleAugmentationIso, Iso.trans_hom, ← Category.assoc]
  have hu := (E).unitIso.hom.naturality f
  change f ≫ ((E).unitIso.app F').hom =
    ((E).unitIso.app F).hom ≫ (E).inverse.map ((E).functor.map f) at hu
  rw [hu, Category.assoc, fieldGaloisSheafAugmentationIso_natural, ← Category.assoc]

/-- The degreewise categorical comparison of the actual native groups. -/
def fieldEtaleContinuousCohomologyIso (F : (Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{u})) (n : ℕ) :
    AddCommGrpCat.of (etaleH X₀ F n) ≅ AddCommGrpCat.of
      (continuousCohomology n (fieldGaloisTopRep K Ω ((E).functor.obj F))) := by
  let M := (E).functor.obj F
  let R := fieldGaloisSheafResolution K Ω M
  let hR := fieldGaloisSheafResolution_exact K Ω M
  let hac := fieldGaloisSheafResolution_acyclic K Ω M
  exact (Sheaf.functorH (X₀).smallEtaleTopology n).mapIso (fieldEtaleAugmentationIso K Ω F) ≪≫
    (resolutionCohomologyIso R hR hac (isTerminalEtale X₀) n).symm ≪≫
    homologyMapIso (fieldGaloisCochainsIso K Ω M) n ≪≫
    fieldGaloisNativeCohomologyIso K Ω M n

/-- The Stacks 59.59.2(3) comparison for all degrees, on the native
small étale and continuous cohomology definitions. -/
def fieldEtaleContinuousCohomologyEquiv (F : (Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{u})) (n : ℕ) :
    etaleH X₀ F n ≃+
      continuousCohomology n (fieldGaloisTopRep K Ω ((E).functor.obj F)) :=
  (fieldEtaleContinuousCohomologyIso K Ω F n).addCommGroupIsoToAddEquiv

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The categorical comparison is natural in the actual abelian sheaf. -/
theorem fieldEtaleContinuousCohomologyIso_natural {F F' : (Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{u})} (f : F ⟶ F') (n : ℕ) :
    AddCommGrpCat.ofHom (Sheaf.H.map f n) ≫ (fieldEtaleContinuousCohomologyIso K Ω F' n).hom =
      (fieldEtaleContinuousCohomologyIso K Ω F n).hom ≫
        forgetTopAb.map (ContinuousCohomology.map (ContinuousMonoidHom.id G)
          (fieldGaloisTopRepMap K Ω ((E).functor.map f)) n) := by
  let M := (E).functor.obj F
  let N := (E).functor.obj F'
  let g := (E).functor.map f
  let R := fieldGaloisSheafResolution K Ω M
  let R' := fieldGaloisSheafResolution K Ω N
  let q := fieldGaloisSheafResolutionMap K Ω g
  let H := Sheaf.functorH (X₀).smallEtaleTopology n
  let e := resolutionCohomologyIso R (fieldGaloisSheafResolution_exact K Ω M)
    (fieldGaloisSheafResolution_acyclic K Ω M) (isTerminalEtale X₀) n
  let e' := resolutionCohomologyIso R' (fieldGaloisSheafResolution_exact K Ω N)
    (fieldGaloisSheafResolution_acyclic K Ω N) (isTerminalEtale X₀) n
  let c := fieldGaloisCochainsIso K Ω M
  let c' := fieldGaloisCochainsIso K Ω N
  let p := resolutionSectionsMap (T := Xterminal) R q
  let q' := fieldGaloisNativeCochainsAbMap K Ω g
  have h₁ : H.map f ≫ H.map (fieldEtaleAugmentationIso K Ω F').hom =
      H.map (fieldEtaleAugmentationIso K Ω F).hom ≫ H.map (cyclesMap q 0) := by
    rw [← H.map_comp, ← H.map_comp, fieldEtaleAugmentationIso_natural]
  have h₂ : H.map (cyclesMap q 0) ≫ e'.inv =
      e.inv ≫ homologyMap p n := by
    have h := resolutionCohomologyIso_natural R (fieldGaloisSheafResolution_exact K Ω M)
      (fieldGaloisSheafResolution_acyclic K Ω M) (fieldGaloisSheafResolution_exact K Ω N)
      (fieldGaloisSheafResolution_acyclic K Ω N) (isTerminalEtale X₀) q n
    change homologyMap p n ≫ e'.hom = e.hom ≫ H.map (cyclesMap q 0) at h
    let a : AddCommGrpCat.of (Sheaf.H (R.cycles 0) n) ⟶
      AddCommGrpCat.of (Sheaf.H (R'.cycles 0) n) := AddCommGrpCat.ofHom (Sheaf.H.map (cyclesMap q 0) n)
    change homologyMap p n ≫ e'.hom = e.hom ≫ a at h
    change a ≫ e'.inv = e.inv ≫ homologyMap p n
    calc
      _ = ((e.inv ≫ e.hom) ≫ a) ≫ e'.inv := by rw [e.inv_hom_id, Category.id_comp]
      _ = e.inv ≫ (e.hom ≫ a) ≫ e'.inv := by simp only [Category.assoc]
      _ = e.inv ≫ (homologyMap p n ≫ e'.hom) ≫ e'.inv := by rw [← h]
      _ = _ := by
        simp only [Category.assoc, e'.hom_inv_id]
        exact congrArg (fun z : (resolutionSections (T := Xterminal) R).homology n ⟶
          (resolutionSections (T := Xterminal) R').homology n ↦ e.inv ≫ z)
            (Category.comp_id (homologyMap p n))
  have h₃ : homologyMap p n ≫ (homologyMapIso c' n).hom =
      (homologyMapIso c n).hom ≫ homologyMap q' n := by
    have h := fieldGaloisCochainsIso_natural K Ω g
    change p ≫ c'.hom = c.hom ≫ q' at h
    change homologyMap p n ≫ homologyMap c'.hom n =
      homologyMap c.hom n ≫ homologyMap q' n
    rw [← homologyMap_comp, ← homologyMap_comp, h]
  let a := H.map (cyclesMap q 0)
  let b := homologyMap p n
  let b' := homologyMap q' n
  let uF := H.map (fieldEtaleAugmentationIso K Ω F).hom
  let uF' := H.map (fieldEtaleAugmentationIso K Ω F').hom
  let cM := (homologyMapIso c n).hom
  let cN := (homologyMapIso c' n).hom
  let dM := (fieldGaloisNativeCohomologyIso K Ω M n).hom
  let dN := (fieldGaloisNativeCohomologyIso K Ω N n).hom
  let fH := forgetTopAb.map (ContinuousCohomology.map
    (X := fieldGaloisTopRep K Ω M) (Y := fieldGaloisTopRep K Ω N)
    (ContinuousMonoidHom.id G) (fieldGaloisTopRepMap K Ω g) n)
  have h₄ : b' ≫ dN = dM ≫ fH := fieldGaloisNativeCohomologyIso_natural K Ω g n
  change H.map f ≫ uF' = uF ≫ a at h₁
  change a ≫ e'.inv = e.inv ≫ b at h₂
  change b ≫ cN = cM ≫ b' at h₃
  change H.map f ≫ (uF' ≫ e'.inv ≫ cN ≫ dN) =
    (uF ≫ e.inv ≫ cM ≫ dM) ≫ fH
  calc
    _ = (H.map f ≫ uF') ≫ e'.inv ≫ cN ≫ dN := by simp only [Category.assoc]
    _ = (uF ≫ a) ≫ e'.inv ≫ cN ≫ dN := by rw [h₁]
    _ = uF ≫ (a ≫ e'.inv) ≫ cN ≫ dN := by simp only [Category.assoc]
    _ = uF ≫ (e.inv ≫ b) ≫ cN ≫ dN := by rw [h₂]
    _ = uF ≫ e.inv ≫ (b ≫ cN) ≫ dN := by simp only [Category.assoc]
    _ = uF ≫ e.inv ≫ (cM ≫ b') ≫ dN := by rw [h₃]
    _ = uF ≫ e.inv ≫ cM ≫ (b' ≫ dN) := by simp only [Category.assoc]
    _ = uF ≫ e.inv ≫ cM ≫ (dM ≫ fH) := by rw [h₄]
    _ = _ := by simp only [Category.assoc]

/-- Naturality in terms of the native cohomology classes. -/
theorem fieldEtaleContinuousCohomologyEquiv_natural {F F' : (Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{u})} (f : F ⟶ F') (n : ℕ)
    (x : etaleH X₀ F n) :
    fieldEtaleContinuousCohomologyEquiv K Ω F' n (Sheaf.H.map f n x) =
      ContinuousCohomology.map (ContinuousMonoidHom.id G)
        (fieldGaloisTopRepMap K Ω ((E).functor.map f)) n
          (fieldEtaleContinuousCohomologyEquiv K Ω F n x) :=
  congrArg (fun p ↦ p x) (fieldEtaleContinuousCohomologyIso_natural K Ω f n)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
