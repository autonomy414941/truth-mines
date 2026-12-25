module

public import TruthMines.Core.Geometry.EtaleMotives.IntegerModuleExtension
public import TruthMines.Core.Geometry.EtaleMotives.CechExt
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Generator.Sheaf
public import Mathlib.CategoryTheory.Generator.Presheaf
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Ringed-site induction and acyclicity

For an arbitrary sheaf of commutative rings, the exact forgetful functor
on module sheaves has a left adjoint. This induction preserves the
monomorphism in a short exact sequence whose quotient is torsion-free.
Using free abelian sheaves and effacement, the underlying abelian sheaf
of an injective module sheaf is acyclic for Ext from any torsion-free
abelian sheaf. In particular, no condition on the coefficient ring is needed.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Functor Limits Opposite Abelian
open TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR
universe u v w a b
noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Ringed
variable {D : Type (u+1)} [Category.{u} D] {J : GrothendieckTopology D}
variable [HasSheafify J Ab.{u+1}] [J.WEqualsLocallyBijective Ab.{u+1}]
variable (T : Sheaf J RingCat.{u+1})

abbrev moduleSheafify :=
  PresheafOfModules.sheafification.{u+1} (𝟙 T.obj)

abbrev moduleSheafifyAdj : moduleSheafify T ⊣ SheafOfModules.forget.{u+1} T :=
  PresheafOfModules.sheafificationAdjunction (𝟙 T.obj)

local instance moduleSheafify_additive : (moduleSheafify T).Additive :=
  (moduleSheafifyAdj T).left_adjoint_additive

/-- Forgetting module structure commutes with finite colimits of sheaves.
Unlike the topological-space case, the site here need not be a category of opens. -/
theorem ringedSite_toAb_finiteColimits : PreservesFiniteColimits (SheafOfModules.toSheaf.{u+1} T) where
  preservesFiniteColimits K _ _ := by
    constructor
    intro F
    let G := SheafOfModules.toSheaf.{u+1} T
    let E := SheafOfModules.forget.{u+1} T
    let L := moduleSheafify T
    have : PreservesFiniteColimits (L ⋙ G) :=
      preservesFiniteColimits_of_natIso (PresheafOfModules.sheafificationCompToSheaf (𝟙 T.obj)).symm
    have : PreservesColimit ((F ⋙ E) ⋙ L) G :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves L (colimit.isColimit (F ⋙ E)))
        (isColimitOfPreserves (L ⋙ G) (colimit.isColimit (F ⋙ E)))
    let e : ((F ⋙ E) ⋙ L) ≅ F :=
      Functor.isoWhiskerLeft F (asIso (moduleSheafifyAdj T).counit) ≪≫ Functor.rightUnitor F
    exact preservesColimit_of_iso_diagram G e

attribute [local instance] ringedSite_toAb_finiteColimits

variable (S : Sheaf J CommRingCat.{u+1}) [J.HasSheafCompose (forget₂ CommRingCat.{u+1} RingCat.{u+1})]

abbrev asRingSheaf := (sheafCompose J (forget₂ CommRingCat RingCat)).obj S

/-- Induction of an abelian sheaf to a module sheaf, by integer scalar
extension on presheaves followed by module sheafification. -/
def sheafInduced : Sheaf J Ab.{u+1} ⥤ SheafOfModules.{u+1} (asRingSheaf S) :=
  sheafToPresheaf J Ab ⋙ lowExtension S.obj ⋙ moduleSheafify (asRingSheaf S)

def sheafInducedAdj : sheafInduced S ⊣ SheafOfModules.toSheaf.{u+1} (asRingSheaf S) :=
  ((lowExtensionAdj S.obj).comp (moduleSheafifyAdj (asRingSheaf S))).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf J Ab) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

instance : (sheafInduced S).IsLeftAdjoint := (sheafInducedAdj S).isLeftAdjoint

instance : (sheafInduced S).Additive := (sheafInducedAdj S).left_adjoint_additive

end Ringed

end TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Core.Geometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{a} C]

/-- Positive Ext classes are effaceable in the first variable by an epimorphism,
even in an abelian category which has injectives but not projectives. -/
private theorem extEffaceByEpi {A B : C} (n : ℕ) (x : Ext.{a} A B (n+1)) :
    ∃ (E : C) (p : E ⟶ A), Epi p ∧ (Ext.mk₀ p).comp x (zero_add (n+1)) = 0 := by
  induction n generalizing A B with
  | zero =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι B))
    have hS : S.ShortExact := {
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ A hS x (Ext.eq_zero_of_injective _) rfl
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
    let E := pullback g S.g
    let p := pullback.fst g S.g
    have he : Epi S.g := hS.epi_g
    refine ⟨E, p, inferInstance, ?_⟩
    rw [← hz, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    change (Ext.mk₀ (p ≫ g)).comp hS.extClass _ = 0
    rw [show p ≫ g = pullback.snd g S.g ≫ S.g from pullback.condition]
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι B))
    have hS : S.ShortExact := {
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ A hS x (Ext.eq_zero_of_injective _) rfl
    obtain ⟨E, p, hp, hz'⟩ := ih z
    refine ⟨E, p, hp, ?_⟩
    rw [← hz, ← Ext.comp_assoc (Ext.mk₀ p) z hS.extClass (zero_add (n+1)) rfl (by omega),
      hz', Ext.zero_comp]

end TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Core.Geometry.EtaleMotives
open TruthMines.Core.Geometry.EtaleMotives.CechExt
variable {D : Type u} [Category.{v} D] {J : GrothendieckTopology D}
variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]

/-- Torsion-freeness of an abelian sheaf, expressed in its actual section groups. -/
def IsTorsionFreeSheaf (A : Sheaf J Ab.{w}) : Prop :=
  ∀ U : Dᵒᵖ, Module.IsTorsionFree ℤ (A.obj.obj U)

theorem torsionFreeSheaf_of_mono {A B : Sheaf J Ab.{w}} (i : A ⟶ B) [Mono i]
    (hB : IsTorsionFreeSheaf B) : IsTorsionFreeSheaf A := by
  intro U
  letI := hB U
  have hi : Mono (i.hom.app U) := inferInstance
  exact ((AddCommGrpCat.mono_iff_injective _).mp hi).moduleIsTorsionFree
    (i.hom.app U) (fun _ _ => map_zsmul _ _ _)

theorem torsionFreeSheaf_sheafify (P : Dᵒᵖ ⥤ Ab.{w})
    (hP : ∀ U, Module.IsTorsionFree ℤ (P.obj U)) :
    IsTorsionFreeSheaf ((presheafToSheaf J Ab.{w}).obj P) := by
  intro U
  refine ⟨fun r hr => ?_⟩
  let f : P ⟶ P := r • 𝟙 P
  have hf : Mono f := by
    rw [NatTrans.mono_iff_mono_app]
    intro V
    letI := hP V
    apply (AddCommGrpCat.mono_iff_injective _).mpr
    exact hr.smul_right_injective (P.obj V)
  let G := presheafToSheaf J Ab.{w}
  have hg : Mono (G.map f) := inferInstance
  have he : G.map f = r • 𝟙 (G.obj P) := by simp [f]
  have h : Mono ((r • 𝟙 (G.obj P) : G.obj P ⟶ G.obj P).hom.app U) := by
    rw [← he]
    infer_instance
  exact (AddCommGrpCat.mono_iff_injective _).mp h

/-- The free abelian sheaf on a presheaf of sets. -/
def freeAbSheaf (P : Dᵒᵖ ⥤ Type w) :=
  (presheafToSheaf J Ab.{w}).obj (freePresheaf P)

theorem freeAbSheaf_torsionFree (P : Dᵒᵖ ⥤ Type w) :
    IsTorsionFreeSheaf (freeAbSheaf (J:=J) P) :=
  torsionFreeSheaf_sheafify (freePresheaf P) (fun U => by
    change Module.IsTorsionFree ℤ (FreeAbelianGroup (P.obj U))
    let e := FreeAbelianGroup.equivFinsupp (P.obj U)
    letI : Module.IsTorsionFree ℤ (P.obj U →₀ ℤ) :=
      ⟨fun r hr x y h => Finsupp.ext (fun i =>
        hr.smul_right_injective ℤ (congrArg (fun f : P.obj U →₀ ℤ => f i) h))⟩
    exact e.injective.moduleIsTorsionFree e (fun r x => map_zsmul e r x))

/-- The canonical epimorphism from the free abelian sheaf on the underlying sections. -/
def freeAbSheafCover (A : Sheaf J Ab.{w}) :
    freeAbSheaf (J:=J) (A.obj ⋙ forget Ab.{w}) ⟶ A :=
  (sheafificationAdjunction J Ab.{w}).homEquiv _ _ |>.symm (freeEvaluation (𝟙 _))

instance (A : Sheaf J Ab.{w}) : Epi (freeAbSheafCover A) := by
  have h : Epi (freeEvaluation (𝟙 (A.obj ⋙ forget Ab.{w}))) := by
    rw [NatTrans.epi_iff_epi_app]
    intro U
    apply (AddCommGrpCat.epi_iff_surjective _).mpr
    intro x
    exact ⟨FreeAbelianGroup.of x, FreeAbelianGroup.lift_apply_of _ _⟩
  let G := presheafToSheaf J Ab.{w}
  letI : G.IsLeftAdjoint := (sheafificationAdjunction J Ab.{w}).isLeftAdjoint
  letI : Epi (G.map (freeEvaluation (𝟙 (A.obj ⋙ forget Ab.{w})))) := inferInstance
  letI : IsIso ((sheafificationAdjunction J Ab.{w}).counit.app A) := inferInstance
  rw [freeAbSheafCover, Adjunction.homEquiv_counit]
  change Epi (G.map _ ≫ (sheafificationAdjunction J Ab.{w}).counit.app A)
  infer_instance

end TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Core.Geometry.EtaleMotives
open Opposite CategoryTheory.Functor
open TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR
variable {D : Type (u+1)} [Category.{u} D] {J : GrothendieckTopology D}
variable [HasSheafify J Ab.{u+1}] [J.WEqualsLocallyBijective Ab.{u+1}]
variable (S : Sheaf J CommRingCat.{u+1}) [J.HasSheafCompose (forget₂ CommRingCat.{u+1} RingCat.{u+1})]

/-- For any scalar sheaf, induction preserves the monomorphism in a
short exact sequence with pointwise torsion-free quotient. -/
theorem induced_mono_of_torsionFree_quotient
    (Q : ShortComplex (Sheaf J Ab.{u+1})) (hQ : Q.ShortExact)
    (hA : IsTorsionFreeSheaf Q.X₃) : Mono ((sheafInduced S).map Q.f) := by
  let E := sheafToPresheaf J Ab.{u+1}
  let M := lowExtension S.obj
  have hm : Mono (M.map (E.map Q.f)) := by
    apply PresheafOfModules.mono_of_injective
    intro U
    let F := E ⋙ (evaluation Dᵒᵖ Ab.{u+1}).obj U
    have hmono : Mono Q.f := hQ.mono_f
    have hExact : (Q.map F).Exact :=
      hQ.exact.map_of_mono_of_preservesKernel F inferInstance inferInstance
    let K := (Q.map F).X₁
    let L := (Q.map F).X₂
    let A := (Q.map F).X₃
    let f : K →ₗ[ULift.{u+1} ℤ] L :=
      { toFun := (Q.map F).f
        map_add' := map_add _
        map_smul' := fun r x => map_zsmul _ r.down x }
    let g : L →ₗ[ULift.{u+1} ℤ] A :=
      { toFun := (Q.map F).g
        map_add' := map_add _
        map_smul' := fun r x => map_zsmul _ r.down x }
    letI : Module.IsTorsionFree ℤ A := hA U
    letI : Module.IsTorsionFree ℤ g.range := Subtype.val_injective.moduleIsTorsionFree
      g.range.subtype (fun _ _ => rfl)
    letI : Module.Flat (ULift.{u+1} ℤ) g.range :=
      Module.Flat.ulift_left_iff.mpr inferInstance
    have hf : Function.Injective f := (AddCommGrpCat.mono_iff_injective _).mp (inferInstanceAs (Mono (F.map Q.f)))
    have he : Function.Exact f g.rangeRestrict := by
      intro x
      change g.rangeRestrict x = 0 ↔ x ∈ Set.range f
      rw [← Subtype.val_injective.eq_iff]
      exact (ShortComplex.ab_exact_iff_function_exact _).mp hExact x
    let R := S.obj.obj U
    letI : Module (ULift.{u+1} ℤ) R :=
      Module.compHom R ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom)
    have h := LinearMap.lTensor_injective_of_exact_of_flat g.rangeRestrict
      (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict g)) f hf he R
    exact h
  change Mono ((moduleSheafify (asRingSheaf S)).map (M.map (E.map Q.f)))
  letI : Mono (M.map (E.map Q.f)) := hm
  letI : PreservesFiniteLimits (moduleSheafify (asRingSheaf S)) := inferInstanceAs
    (PreservesFiniteLimits (PresheafOfModules.sheafification (𝟙 (asRingSheaf S).obj)))
  exact @Functor.map_mono _ _ _ _ (moduleSheafify (asRingSheaf S)) _ _ _ _ hm

/-- Modules on this ringed site form a Grothendieck abelian category. -/
instance ringedSiteModuleGrothendieck :
    IsGrothendieckAbelian.{u+1} (SheafOfModules.{u+1} (asRingSheaf S)) := by
  let R := asRingSheaf S
  letI : IsGrothendieckAbelian.{u+1} (PresheafOfModules.{u+1} R.obj) :=
    IsGrothendieckAbelian.of_equivalence (highModuleEquivalence S.obj).symm
  exact {
    hasFilteredColimitsOfSize := ⟨fun _ => ⟨fun _ => inferInstance⟩⟩
    ab5OfSize := ⟨fun K _ _ => (moduleSheafifyAdj R).hasExactColimitsOfShape K⟩
    hasSeparator := .of_adjunction (moduleSheafifyAdj R) }


/-- Abelian sheaves on the underlying site form a Grothendieck abelian category. -/
instance ringedSiteAbGrothendieck :
    IsGrothendieckAbelian.{u+1} (Sheaf J Ab.{u+1}) := by
  exact { hasSeparator := inferInstance }

variable [HasExt.{a} (Sheaf J Ab.{u+1})]

/-- Forgetting an injective module gives an acyclic target for Ext from any
torsion-free abelian sheaf. -/
theorem ext_forget_injective_vanishes
    (I : SheafOfModules.{u+1} (asRingSheaf S)) [Injective I]
    (n : ℕ) {A : Sheaf J Ab.{u+1}} (hA : IsTorsionFreeSheaf A)
    (x : Ext.{a} A ((SheafOfModules.toSheaf (asRingSheaf S)).obj I) (n+1)) : x = 0 := by
  let G := SheafOfModules.toSheaf (asRingSheaf S)
  induction n generalizing A with
  | zero =>
    obtain ⟨E, p, hp, h⟩ := extEffaceByEpi 0 x
    let q := freeAbSheafCover E ≫ p
    have hq : Epi q := inferInstance
    let Q := ShortComplex.mk _ _ (kernel.condition q)
    have hQ : Q.ShortExact := {
      exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel q) }
    have hkill : (Ext.mk₀ q).comp x (zero_add 1) = 0 := by
      rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, h, Ext.comp_zero]
    obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ hQ (G.obj I) x hkill (show 1+0=0+1 by decide)
    obtain ⟨m, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
    have hmono : Mono ((sheafInduced S).map Q.f) := induced_mono_of_torsionFree_quotient S Q hQ hA
    let adj := sheafInducedAdj S
    let t := adj.homEquiv _ I |>.symm m
    let k := Injective.factorThru t ((sheafInduced S).map Q.f)
    let j := adj.homEquiv _ I k
    have hj : Q.f ≫ j = m := by
      apply (adj.homEquiv _ I).symm.injective
      rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
      exact Injective.comp_factorThru _ _
    rw [← hz, ← hj, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, hQ.extClass_comp, Ext.zero_comp]
  | succ n ih =>
    obtain ⟨E, p, hp, h⟩ := extEffaceByEpi (n+1) x
    let q := freeAbSheafCover E ≫ p
    have hq : Epi q := inferInstance
    let Q := ShortComplex.mk _ _ (kernel.condition q)
    have hQ : Q.ShortExact := {
      exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel q) }
    have hkill : (Ext.mk₀ q).comp x (zero_add (n+2)) = 0 := by
      rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, h, Ext.comp_zero]
    obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ hQ (G.obj I) x hkill (show 1+(n+1)=n+2 by omega)
    have hK : IsTorsionFreeSheaf Q.X₁ := torsionFreeSheaf_of_mono Q.f (freeAbSheaf_torsionFree _)
    rw [← hz, ih hK z, Ext.comp_zero]


end TruthMines.Core.Geometry.EtaleMotives
