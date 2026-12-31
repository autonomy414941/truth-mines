module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ZariskiHKRPresheaf
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Algebra.Module.Projective

/-!
# Smooth affine-chart Hochschild homology is a Zariski sheaf

For a smooth scheme over an affine ground scheme, the independently
defined diagonal-Tor presheaf on the actual small affine Zariski site
is a module sheaf. Its restriction to each basic open exhibits the
native étale scalar extension. The intrinsic HKR map identifies it
with the exterior relative differential sheaf. The dense-subsite
equivalence gives the corresponding additive sheaf on the usual
Zariski opens.

The sheaf criterion used here glues a presheaf of finite projective
modules with genuine scalar-extension maps: over each fixed object,
a finite free splitting extends to restrictions and commutes with
further restrictions, giving a retract of the structure-sheaf power.

This is the smooth Zariski homology-sheaf assertion of Weibel–Geller,
Corollary 0.4 and Section 4, in the ordinary affine Ext/Tor model.
No global hypercohomology decomposition or Todd correction is asserted.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct ChangeOfRings

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR
universe u v w

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ CommRingCat.{w}}
variable (M N : PresheafOfModulesOfCommRing.{w} R)

/-- Categorical extension along the restriction of the structure ring. -/
abbrev extensionFunctor {U V : Cᵒᵖ} (e : U ⟶ V) :=
  ModuleCat.extendScalars.{w,w,w} (R.map e).hom

/-- Categorical restriction along the restriction of the structure ring. -/
abbrev restrictionFunctor {U V : Cᵒᵖ} (e : U ⟶ V) :=
  ModuleCat.restrictScalars.{w,w,w} (R.map e).hom

/-- Compare scalar extension of sections with sections on the smaller object. -/
def comparison {U V : Cᵒᵖ} (e : U ⟶ V) : (extensionFunctor e).obj (M.obj U) ⟶ M.obj V :=
  ((ModuleCat.extendRestrictScalarsAdj (R.map e).hom).homEquiv _ _).symm (M.map e)

set_option backward.isDefEq.respectTransparency false in
/-- On unit tensors, the comparison is the original restriction. -/
theorem comparison_one {U V : Cᵒᵖ} (e : U ⟶ V) (m : M.obj U) :
    comparison M e ((1 : R.obj V) ⊗ₜ[R.obj U,(R.map e).hom] m) = M.map e m := by
  let h := (ModuleCat.extendRestrictScalarsAdj (R.map e).hom).homEquiv (M.obj U) (M.obj V)
  exact congrArg (fun k : M.obj U ⟶ (restrictionFunctor e).obj (M.obj V) => k m) (h.apply_symm_apply (M.map e))

/-- Transport a linear map of section modules along their native scalar-extension maps. -/
def extensionAt {U V : Cᵒᵖ} (e : U ⟶ V) [IsIso (comparison M e)]
    (a : M.obj U ⟶ N.obj U) : M.obj V ⟶ N.obj V :=
  (asIso (comparison M e)).inv ≫ (extensionFunctor e).map a ≫ comparison N e

set_option backward.isDefEq.respectTransparency false in
/-- An extended section map commutes with the original restriction. -/
theorem extensionAt_restrict {U V : Cᵒᵖ} (e : U ⟶ V) [IsIso (comparison M e)]
    (a : M.obj U ⟶ N.obj U) (m : M.obj U) :
    extensionAt M N e a (M.map e m) = N.map e (a m) := by
  let t : (extensionFunctor e).obj (M.obj U) := (1 : R.obj V) ⊗ₜ[R.obj U,(R.map e).hom] m
  have h : comparison M e ≫ extensionAt M N e a = (extensionFunctor e).map a ≫ comparison N e := by
    simp [extensionAt, ← Category.assoc]
  have ht := congrArg (fun p : (extensionFunctor e).obj (M.obj U) ⟶ N.obj V => p t) h
  change extensionAt M N e a (comparison M e t) = comparison N e ((extensionFunctor e).map a t) at ht
  rw [show comparison M e t = _ from comparison_one M e m,
    show (extensionFunctor e).map a t = (1 : R.obj V) ⊗ₜ[R.obj U,(R.map e).hom] a m from rfl,
    comparison_one] at ht
  exact ht

set_option backward.isDefEq.respectTransparency false in
/-- Scalar-extended section maps are compatible with successive restrictions. -/
theorem extensionAt_natural {U V W : Cᵒᵖ} (e : U ⟶ V) (g : V ⟶ W)
    [IsIso (comparison M e)] [IsIso (comparison M (e ≫ g))]
    (a : M.obj U ⟶ N.obj U) (m : M.obj V) :
    N.map g (extensionAt M N e a m) =
      extensionAt M N (e ≫ g) a (M.map g m) := by
  let i := extensionAt M N e a ≫ N.map g
  let j := M.map g ≫ (restrictionFunctor g).map (extensionAt M N (e ≫ g) a)
  suffices i = j from congrArg (fun k : M.obj V ⟶ (restrictionFunctor g).obj (N.obj W) => k m) this
  apply (cancel_epi (comparison M e)).mp
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change i (comparison M e ((1 : R.obj V) ⊗ₜ[R.obj U,(R.map e).hom] x)) =
     j (comparison M e ((1 : R.obj V) ⊗ₜ[R.obj U,(R.map e).hom] x))
  rw [comparison_one]
  change N.map g (extensionAt M N e a (M.map e x)) =
    extensionAt M N (e ≫ g) a (M.map g (M.map e x))
  calc
    _ = N.map g (N.map e (a x)) :=
      congrArg (fun z : N.obj V => N.map g z) (extensionAt_restrict M N e a x)
    _ = N.map (e ≫ g) (a x) := (N.map_comp_apply e g (a x)).symm
    _ = extensionAt M N (e ≫ g) a (M.map (e ≫ g) x) :=
      (extensionAt_restrict M N (e ≫ g) a x).symm
    _ = _ := congrArg (fun z : M.obj W => extensionAt M N (e ≫ g) a z)
      (M.map_comp_apply e g x)

set_option backward.isDefEq.respectTransparency false in
/-- A split pair of section maps remains split on restrictions. -/
theorem extensionAt_split {U V : Cᵒᵖ} (e : U ⟶ V)
    [IsIso (comparison M e)] [IsIso (comparison N e)]
    (a : M.obj U ⟶ N.obj U) (b : N.obj U ⟶ M.obj U)
    (hs : a ≫ b = 𝟙 _) (m : M.obj V) :
    extensionAt N M e b (extensionAt M N e a m) = m := by
  have h : extensionAt M N e a ≫ extensionAt N M e b = 𝟙 (M.obj V) := by
    apply (cancel_epi (comparison M e)).mp
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change extensionAt N M e b (extensionAt M N e a
        (comparison M e ((1 : R.obj V) ⊗ₜ[R.obj U,(R.map e).hom] x))) =
      comparison M e ((1 : R.obj V) ⊗ₜ[R.obj U,(R.map e).hom] x)
    rw [comparison_one, extensionAt_restrict, extensionAt_restrict]
    exact congrArg (fun z : M.obj U => M.map e z)
      (congrArg (fun k : M.obj U ⟶ M.obj U => k x) hs)
  exact congrArg (fun k : M.obj V ⟶ M.obj V => k m) h

open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

abbrev powerObj (n : ℕ) (U : Cᵒᵖ) : ModuleCat.{w} (R.obj U) :=
  ModuleCat.of (R.obj U) (Fin n → R.obj U)

set_option backward.isDefEq.respectTransparency false in
def powerRes (n : ℕ) {U V : Cᵒᵖ} (e : U ⟶ V) :
    powerObj (R := R) n U ⟶ (restrictionFunctor e).obj (powerObj (R := R) n V) :=
  ModuleCat.ofHom (X := powerObj n U) (Y := (restrictionFunctor e).obj (powerObj n V)) {
    toFun := fun a j => R.map e (a j)
    map_add' := by
      intro v₁ v₂
      funext j
      exact (R.map e).hom.map_add _ _
    map_smul' := by
      intro r v
      funext j
      exact (R.map e).hom.map_mul _ _ }

set_option backward.isDefEq.respectTransparency false in
/-- The finite free module diagram with componentwise ring restriction. -/
def powerModules (n : ℕ) : PresheafOfModulesOfCommRing.{w} R := by
  refine PresheafOfModulesOfCommRing.mk (powerObj n) (powerRes n) ?_ ?_
  · intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext j
    change R.map (𝟙 U) (a j) = a j
    simp only [R.map_id, CommRingCat.id_apply]
  · intro U V W e g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    funext j
    change R.map (e ≫ g) (a j) = R.map g (R.map e (a j))
    simp only [R.map_comp, CommRingCat.comp_apply]

set_option backward.isDefEq.respectTransparency false in
theorem powerModules_comparison_iso (n : ℕ) {U V : Cᵒᵖ} (e : U ⟶ V) :
    IsIso (comparison (powerModules (R := R) n) e) := by
  let A := R.obj U
  let B := R.obj V
  let := (R.map e).hom.toAlgebra
  let h := IsBaseChange.finitePow (Fin n) (IsBaseChange.linearMap A B)
  let j := extendScalarsTensorIso (D := A) (B := B) (powerObj (R := R) n U)
  let k := j ≪≫ h.equiv.toModuleIso
  have hk : comparison (powerModules (R := R) n) e = k.hom := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro a
    rw [comparison_one]
    change (fun i => R.map e (a i)) = h.equiv
      (j.hom ((1 : B) ⊗ₜ[A,(R.map e).hom] a))
    rw [extendScalarsTensorIso_tmul, IsBaseChange.equiv_tmul, one_smul]; rfl
  rw [hk]
  infer_instance

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR

universe uc vc wc w
variable {C : Type uc} [Category.{vc} C]

/-- An objectwise power of a presheaf of types. -/
def pointwisePower (Q : Cᵒᵖ ⥤ Type wc) (ι : Type) : Cᵒᵖ ⥤ Type wc where
  obj U := ι → Q.obj U
  map f := ↾fun a j => Q.map f (a j)
  map_id U := by
    ext a j
    change Q.map (𝟙 U) (a j) = a j
    simp only [Q.map_id, ConcreteCategory.id_apply]
  map_comp f g := by
    ext a j
    change Q.map (f ≫ g) (a j) = Q.map g (Q.map f (a j))
    simp only [Q.map_comp, ConcreteCategory.comp_apply]

theorem isSheafFor_pointwisePower {Q : Cᵒᵖ ⥤ Type wc} {X : C} {R : Presieve X}
    (hq : R.IsSheafFor Q) (ι : Type) : R.IsSheafFor (pointwisePower Q ι) := by
  classical
  intro x hx
  let y (j : ι) : R.FamilyOfElements Q := fun {_} e he => x e he j
  have hc (j : ι) : (y j).Compatible := by
    intro V₁ V₂ W g₁ g₂ e₁ e₂ h₁ h₂ he
    exact congrFun (hx g₁ g₂ h₁ h₂ he) j
  choose u hu huniq using fun j => hq (y j) (hc j)
  refine ⟨u, ?_, ?_⟩
  · intro V e he
    funext j
    exact hu j e he
  · intro t ht
    funext j
    exact huniq j (t j) (fun {_} e he => congrFun (ht e he) j)

theorem isSheafFor_ofOverRetract {P Q : Cᵒᵖ ⥤ Type wc} {X : C} {S : Sieve X}
    (hQ : (S : Presieve X).IsSheafFor Q)
    (i : ∀ ⦃V : C⦄, (V ⟶ X) → (P.obj (op V) → Q.obj (op V)))
    (r : ∀ ⦃V : C⦄, (V ⟶ X) → (Q.obj (op V) → P.obj (op V)))
    (hi : ∀ ⦃V W : C⦄ (e : V ⟶ X) (g : W ⟶ V) (m : P.obj (op V)),
      i (g ≫ e) (P.map g.op m) = Q.map g.op (i e m))
    (hr : ∀ ⦃V W : C⦄ (e : V ⟶ X) (g : W ⟶ V) (m : Q.obj (op V)),
      r (g ≫ e) (Q.map g.op m) = P.map g.op (r e m))
    (hs : ∀ ⦃V : C⦄ (e : V ⟶ X) (m : P.obj (op V)), r e (i e m) = m) :
    (S : Presieve X).IsSheafFor P := by
  intro x hx
  let y : (S : Presieve X).FamilyOfElements Q := fun {_} e he => i e (x e he)
  have hy : y.Compatible := (Presieve.compatible_iff_sieveCompatible y).mpr (by
    intro V W e g he
    change i (g ≫ e) (x (g ≫ e) (S.downward_closed he g)) =
      Q.map g.op (i e (x e he))
    rw [(Presieve.compatible_iff_sieveCompatible x).mp hx e g he, hi])
  obtain ⟨b, hb, huniq⟩ := hQ y hy
  refine ⟨r (𝟙 X) b, ?_, ?_⟩
  · intro V e he
    have h := hr (𝟙 X) e b
    rw [Category.comp_id, hb e he] at h
    exact h.symm.trans (hs e (x e he))
  · intro t ht
    have h : y.IsAmalgamation (i (𝟙 X) t) := by
      intro V e he
      have k := hi (𝟙 X) e t
      rw [Category.comp_id, ht e he] at k
      exact k.symm
    rw [← hs (𝟙 X) t, huniq _ h]

set_option backward.isDefEq.respectTransparency false in
/-- A finite projective chart module is a retract of a finite free chart module. -/
theorem exists_chartPowerRetract {C : Type w} [Category.{w} C] {R : Cᵒᵖ ⥤ CommRingCat.{w}}
    (M : PresheafOfModulesOfCommRing.{w} R) (U : Cᵒᵖ)
    [Module.Finite (R.obj U) (M.obj U)] [Module.Projective (R.obj U) (M.obj U)] :
    ∃ n, ∃ a : M.obj U ⟶ (powerModules (R := R) n).obj U,
      ∃ b : (powerModules (R := R) n).obj U ⟶ M.obj U, a ≫ b = 𝟙 _ := by
  obtain ⟨n, p, i, _, _, hi⟩ := Module.Finite.exists_comp_eq_id_of_projective (R.obj U) (M.obj U)
  let N : PresheafOfModulesOfCommRing.{w} R := powerModules n
  let a : M.obj U ⟶ N.obj U := ModuleCat.ofHom (R := R.obj U) (X := M.obj U) (Y := N.obj U) i
  let b : N.obj U ⟶ M.obj U := ModuleCat.ofHom (R := R.obj U) (X := N.obj U) (Y := M.obj U) p
  exact ⟨n, a, b, ModuleCat.hom_ext (LinearMap.ext (fun x => LinearMap.congr_fun hi x))⟩

set_option backward.isDefEq.respectTransparency false in
/-- A module presheaf with finite projective fibers and scalar-extension restriction maps is a sheaf. -/
theorem module_isSheaf_of_projective {C : Type w} [Category.{w} C] (J : GrothendieckTopology C)
    {R : Cᵒᵖ ⥤ CommRingCat.{w}} (hR : Presheaf.IsSheaf J R)
    (M : PresheafOfModulesOfCommRing.{w} R)
    (hBC : ∀ ⦃U V : Cᵒᵖ⦄ (e : U ⟶ V), IsIso (comparison M e))
    (hFinite : ∀ U, Module.Finite (R.obj U) (M.obj U))
    (hProjective : ∀ U, Module.Projective (R.obj U) (M.obj U)) :
    Presheaf.IsSheaf J M.presheaf := by
  let P := M.presheaf ⋙ forget AddCommGrpCat
  apply (Presheaf.isSheaf_iff_isSheaf_forget J M.presheaf (forget AddCommGrpCat)).mpr
  apply (isSheaf_iff_isSheaf_of_type J P).mpr
  intro X S hS
  let := hFinite (Opposite.op X)
  let := hProjective (Opposite.op X)
  obtain ⟨n, a, b, hab⟩ := exists_chartPowerRetract M (op X)
  let N : PresheafOfModulesOfCommRing.{w} R := powerModules n
  let _ (U V : Cᵒᵖ) (e : U ⟶ V) : IsIso (comparison M e) := hBC e
  let _ (U V : Cᵒᵖ) (e : U ⟶ V) : IsIso (comparison N e) := powerModules_comparison_iso n e
  have hR' : Presheaf.IsSheaf J (R ⋙ forget CommRingCat) :=
    Presheaf.isSheaf_comp_of_isSheaf J R (forget CommRingCat) hR
  have hQ : (S : Presieve X).IsSheafFor (N.presheaf ⋙ forget AddCommGrpCat) :=
    isSheafFor_pointwisePower (hR'.isSheafFor S hS) (Fin n)
  refine isSheafFor_ofOverRetract hQ
    (fun {_} e m => extensionAt M N e.op a m)
    (fun {_} e m => extensionAt N M e.op b m)
    ?_ ?_ ?_
  · intro V W e g m
    exact (extensionAt_natural M N e.op g.op a m).symm
  · intro V W e g m
    exact (extensionAt_natural N M e.op g.op b m).symm
  · intro V e m
    exact extensionAt_split M N e.op a b hab m

open _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.EtaleHKR

/-- Restrict the structure sheaf to the small affine Zariski site. -/
def siteCommRingSheaf (X : Scheme.{w}) :
    Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) CommRingCat.{w} :=
  ((Scheme.AffineZariskiSite.toOpensFunctor X).sheafPushforwardContinuous CommRingCat
    (Scheme.AffineZariskiSite.grothendieckTopology X) (Opens.grothendieckTopology X)).obj X.sheaf

set_option backward.isDefEq.respectTransparency false in
/-- On every basic-open arrow, the native homology restriction is the
actual étale scalar-extension isomorphism. -/
theorem siteNativeComparisonIso {X S : Scheme.{w}} (f : X ⟶ S)
    [IsAffine S] [Smooth f] (n : ℕ) {U V : X.AffineZariskiSiteᵒᵖ} (e : U ⟶ V) :
    IsIso (comparison (siteNativePresheaf f n) e) := by
  let := siteGroundAlgebra f U.unop
  let := siteGroundAlgebra f V.unop
  let := siteResAlgebra e.unop
  let := siteResTower f e.unop
  let := siteResEtale e.unop
  let d := etaleBaseChange (baseGlobalSections S) (affineSectionRing U.unop)
    (affineSectionRing V.unop) n
  let a := (ModuleCat.extendRestrictScalarsAdj (siteRes e.unop).hom).homEquiv
    (nativeSections f n U.unop) (nativeSections f n V.unop)
  have h : comparison (siteNativePresheaf f n) e = d.hom := by
    change a.symm (a (baseChangeMap (baseGlobalSections S) (affineSectionRing U.unop)
      (affineSectionRing V.unop) n)) = _
    exact (a.symm_apply_apply _).trans (etaleBaseChange_hom _ _ _ _).symm
  rw [h]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The native Hochschild homology presheaf of a smooth scheme over an
affine base is a sheaf on the actual small affine Zariski site. -/
theorem siteNativeIsSheaf {X S : Scheme.{w}} (f : X ⟶ S)
    [IsAffine S] [Smooth f] (n : ℕ) :
    Presheaf.IsSheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      (siteNativePresheaf f n).presheaf := by
  apply module_isSheaf_of_projective _ (siteCommRingSheaf X).property (siteNativePresheaf f n)
  · intro U V e
    exact siteNativeComparisonIso f n e
  · intro U
    let := siteGroundAlgebra f U.unop
    let := siteGroundSmooth f U.unop
    let : Module.Finite (affineSectionRing U.unop) (siteForms f n U.unop) := inferInstance
    change Module.Finite (affineSectionRing U.unop) (nativeSections f n U.unop)
    exact Module.Finite.equiv (R := affineSectionRing U.unop)
      (siteIntrinsicHKR f U.unop n).toLinearEquiv.symm
  · intro U
    let := siteGroundAlgebra f U.unop
    let := siteGroundSmooth f U.unop
    let : Module.Projective (affineSectionRing U.unop) (siteForms f n U.unop) :=
      exteriorPower_projective (affineSectionRing U.unop)
        Ω[affineSectionRing U.unop⁄baseGlobalSections S] n
    change Module.Projective (affineSectionRing U.unop) (nativeSections f n U.unop)
    exact Module.Projective.of_equiv' (R := affineSectionRing U.unop)
      (siteIntrinsicHKR f U.unop n).toLinearEquiv.symm

/-- The intrinsic HKR presheaf isomorphism identifies the exterior
relative differential powers with the native homology sheaf. -/
theorem siteFormsIsSheaf {X S : Scheme.{w}} (f : X ⟶ S)
    [IsAffine S] [Smooth f] (n : ℕ) :
    Presheaf.IsSheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      (siteFormsPresheaf f n).presheaf :=
  (Presheaf.isSheaf_of_iso_iff
    ((PresheafOfModules.toPresheaf _).mapIso (siteHKRIso f n))).mp (siteNativeIsSheaf f n)

/-- The same structure sheaf as a ring sheaf on the small affine site. -/
def siteRingSheaf (X : Scheme.{w}) :
    Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) RingCat.{w} :=
  (sheafCompose (Scheme.AffineZariskiSite.grothendieckTopology X)
    (forget₂ CommRingCat.{w} RingCat.{w})).obj (siteCommRingSheaf X)

/-- The ordinary diagonal-Tor sheaf of modules on the small affine site. -/
def nativeZariskiSheaf {X S : Scheme.{w}} (f : X ⟶ S)
    [IsAffine S] [Smooth f] (n : ℕ) : SheafOfModules (siteRingSheaf X) :=
  ⟨siteNativePresheaf f n, siteNativeIsSheaf f n⟩

/-- The exterior differential forms as a sheaf of modules on the small affine site. -/
def formsZariskiSheaf {X S : Scheme.{w}} (f : X ⟶ S)
    [IsAffine S] [Smooth f] (n : ℕ) : SheafOfModules (siteRingSheaf X) :=
  ⟨siteFormsPresheaf f n, siteFormsIsSheaf f n⟩

/-- The intrinsic HKR isomorphism of sheaves of modules on the small affine site. -/
def zariskiHKRSheafIso {X S : Scheme.{w}} (f : X ⟶ S)
    [IsAffine S] [Smooth f] (n : ℕ) : nativeZariskiSheaf f n ≅ formsZariskiSheaf f n :=
  (SheafOfModules.fullyFaithfulForget (siteRingSheaf X)).preimageIso (siteHKRIso f n)

/-- The HKR comparison on ordinary Zariski opens via the dense-subsite equivalence. -/
def schemeHKRAdditiveSheafIso {X S : Scheme.{w}} (f : X ⟶ S)
    [IsAffine S] [Smooth f] (n : ℕ) :
    let extensionFunctor := (Scheme.AffineZariskiSite.sheafEquiv (X := X) (A := AddCommGrpCat)).functor
    let F := SheafOfModules.toSheaf (siteRingSheaf X)
    extensionFunctor.obj (F.obj (nativeZariskiSheaf f n)) ≅ extensionFunctor.obj (F.obj (formsZariskiSheaf f n)) :=
  (SheafOfModules.toSheaf (siteRingSheaf X) ⋙
    (Scheme.AffineZariskiSite.sheafEquiv (X := X) (A := AddCommGrpCat)).functor).mapIso
      (zariskiHKRSheafIso f n)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR
