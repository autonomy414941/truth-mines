/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveTwistPullback
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundlePullbackFrames
public import Mathlib.CategoryTheory.Sites.LocalProperties
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization

/-! # Invertibility of the canonical twisting map on degree-one charts

The proof is local on the genuine sheaves. Surjectivity on all global
sections is neither required nor presumed. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace HomogeneousIdeal
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u

private theorem line_map_bijective {R : Type u} [CommRing R] {M N : Type u}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : R ≃ₗ[R] M) (v : R ≃ₗ[R] N) (g : M →ₗ[R] N) (x : M) (hx : g x = v 1) :
    Function.Bijective g := by
  let c := v.symm (g (e 1))
  have h (t : R) : v.symm (g (e t)) = t*c := by
    calc _ = v.symm (g (e (t • (1:R)))) := by rw [smul_eq_mul,mul_one]
         _ = _ := by rw [map_smul,map_smul,map_smul,smul_eq_mul]
  let b := e.symm x
  have hb : b*c = 1 := (h b).symm.trans (by rw [show e b=x from e.apply_symm_apply x,hx,v.symm_apply_apply])
  constructor
  · intro m n eq
    obtain ⟨r,rfl⟩ := e.surjective m
    obtain ⟨s,rfl⟩ := e.surjective n
    have ht := congrArg v.symm eq
    rw [h,h] at ht
    apply congrArg e
    calc r = (r*c)*b := by rw [mul_assoc,mul_comm c b,hb,mul_one]
         _ = (s*c)*b := congrArg (·*b) ht
         _ = s := by rw [mul_assoc,mul_comm c b,hb,mul_one]
  · intro n
    obtain ⟨s,rfl⟩ := v.surjective n
    refine ⟨e (s*b),v.symm.injective ?_⟩
    rw [h,v.symm_apply_apply,mul_assoc,hb,mul_one]

/-- Sheaf morphisms that are bijective on the subopens of a genuine
open cover are isomorphisms of module sheaves. -/
theorem iso_on_module_cover {X : Scheme.{u}} {M N : X.Modules} (g : M ⟶ N)
    {ι : Type u} (U : ι → X.Opens) (hc : ⨆ i, U i = ⊤)
    (h : ∀ i (V : X.Opens), V ≤ U i → Function.Bijective (g.app V)) : IsIso g := by
  let J := Opens.grothendieckTopology X
  have hU : J.CoversTop U := by
    intro W x hx
    have hh : x ∈ ⨆ i, U i := by rw [hc]; trivial
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hh
    exact ⟨W ⊓ U i,Opens.infLELeft _ _,⟨i,⟨Opens.infLERight _ _⟩⟩,hx,hi⟩
  let α : (SheafOfModules.toSheaf X.ringCatSheaf).obj M ⟶ (SheafOfModules.toSheaf X.ringCatSheaf).obj N :=
    ⟨g.mapPresheaf⟩
  have ha : IsIso α := by
    apply CategoryTheory.Sheaf.isIso_of_coversTop hU
    intro i
    rw [← ObjectProperty.isIso_hom_iff,NatTrans.isIso_iff_isIso_app]
    intro V
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (h i V.unop.left V.unop.hom.le)
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  have hα : IsIso α.hom := by rwa [ObjectProperty.isIso_hom_iff]
  exact (NatTrans.isIso_iff_isIso_app α.hom).mp hα (op V)

namespace ProjTwist
variable {A B σ τ : Type u} [CommRing A] [CommRing B] [SetLike σ A] [SetLike τ B]
  [AddSubgroupClass σ A] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ}
  [GradedRing 𝒜] [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ) (hf : ℬ₊ ≤ 𝒜₊.map f)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On the degree-one locus the pullback of O(n) is actually O(n).
The source is covered by the nonvanishing loci of images of the specified
degree-one elements; no flatness of the underlying ring map is needed. -/
theorem isIso_mapPullback_of_cover (n : ℕ) {ι : Type u} (a : ι → 𝒜 1)
    (hc : ⨆ i, Proj.basicOpen ℬ (f (a i).val) = ⊤) : IsIso (mapPullback f hf n) := by
  let g := Proj.map f hf
  let α := mapPullback f hf n
  let U (i : ι) := Proj.basicOpen 𝒜 (a i).val
  apply iso_on_module_cover α (fun i ↦ g ⁻¹ᵁ U i) hc
  intro i W hW
  let b := f.gradedAddHom 1 (a i)
  let d : 𝒜 n := ⟨(a i).val^n,power_degree 𝒜 n (a i)⟩
  let E := openFrameEquiv (pullbackOpenModuleFrame g (coordinateFrame 𝒜 n (a i))) hW
  let F := openFrameEquiv (coordinateFrame ℬ n b) (show W ≤ Proj.basicOpen ℬ b.val from hW)
  let t := pullModuleSection g (moduleSheaf 𝒜 n) (U i) (polynomialSection 𝒜 n _ d)
  let x := ((Scheme.Modules.pullback g).obj (moduleSheaf 𝒜 n)).presheaf.map (homOfLE hW).op t
  apply line_map_bijective E F (α.val.app (op W)).hom x
  have hres := PresheafOfModules.naturality_apply α.val (homOfLE hW).op t
  change α.app W x = F 1
  change (α.val.app (op W)) (((Scheme.Modules.pullback g).obj (moduleSheaf 𝒜 n)).val.map (homOfLE hW).op t) = _
  rw [hres]
  change (moduleSheaf ℬ n).presheaf.map (homOfLE hW).op ((mapPullback f hf n).app _ (pullModuleSection g _ _ (polynomialSection 𝒜 n _ d))) = _
  rw [mapPullback_section]
  let v := polynomialSection ℬ n (op W) ⟨b.val^n,power_degree ℬ n b⟩
  have hF : F 1 = v := by change (1 : Γ(Proj ℬ,W)) • v = v; exact one_smul _ v
  rw [hF]
  apply Subtype.ext
  funext z
  change algebraMap B (fiber ℬ z.val) (f ((a i).val^n)) = algebraMap B (fiber ℬ z.val) ((f (a i).val)^n)
  rw [map_pow]

end ProjTwist
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
