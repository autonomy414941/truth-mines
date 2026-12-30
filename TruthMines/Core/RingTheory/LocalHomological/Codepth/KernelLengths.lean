module

public import TruthMines.Core.RingTheory.LocalHomological.Codepth.ProductCuts
public import TruthMines.Core.RingTheory.LocalHomological.BaseLength

@[expose] public noncomputable section

universe u

namespace TruthMines.Core.RingTheory.LocalHomological.Codepth

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open HomologicalComplex ComplexShape IsLocalRing
open TruthMines.Core.RingTheory.LocalHomological
open TruthMines.Core.RingTheory.LocalHomological.ComplexTensor
open TruthMines.Core.RingTheory.LocalHomological.HomologyBasics

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev realLength (M : Type u) [AddCommGroup M] [Module R M] : ℝ :=
  ((Module.length R M).toNat:ℝ)

def kernelLength {M N : ModuleCat.{u} R} (f : M ⟶ N) : ℝ :=
  realLength (R:=R) (LinearMap.ker f.hom)

theorem kernel_length_finite {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (h : Module.length R M ≠ ⊤) :
    Module.length R (LinearMap.ker f.hom) ≠ ⊤ :=
  ne_of_lt ((Module.length_le_of_injective (LinearMap.ker f.hom).subtype
    (Submodule.subtype_injective _)).trans_lt (lt_top_iff_ne_top.mpr h))

theorem kernelLength_le_source {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (h : Module.length R M ≠ ⊤) :
    kernelLength f ≤ realLength (R:=R) M := by
  unfold kernelLength
  exact_mod_cast ENat.toNat_le_toNat (Module.length_le_of_injective (LinearMap.ker f.hom).subtype
    (Submodule.subtype_injective _)) h

theorem kernelLength_le_exact {L M N : ModuleCat.{u} R}
    (f : L ⟶ M) (g : M ⟶ N) (he : Function.Exact f.hom g.hom)
    (hL : Module.length R L ≠ ⊤) :
    kernelLength g ≤ realLength (R:=R) L := by
  have hr : LinearMap.range f.hom=LinearMap.ker g.hom := (LinearMap.exact_iff.mp he).symm
  unfold kernelLength
  rw [← hr]
  exact_mod_cast ENat.toNat_le_toNat (Module.length_le_of_surjective f.hom.rangeRestrict
    (LinearMap.surjective_rangeRestrict _)) hL

/-- The kernel of the composite is an extension of the first kernel by
a submodule of the second kernel. The length bound uses that actual
three-term exact sequence of modules. -/
theorem kernelLength_comp {M N P : ModuleCat.{u} R}
    (f : M ⟶ N) (g : N ⟶ P)
    (hM : Module.length R M ≠ ⊤) (hN : Module.length R N ≠ ⊤) :
    kernelLength (f≫g) ≤ kernelLength f + kernelLength g := by
  let U := LinearMap.ker f.hom
  let V := LinearMap.ker (f≫g).hom
  let W := LinearMap.ker g.hom
  let a : U →ₗ[R] V := U.inclusion (by intro x hx; change g.hom (f.hom x)=0; rw [hx,map_zero])
  let b : V →ₗ[R] W := (f.hom.comp V.subtype).codRestrict W (fun x => x.property)
  have he : Function.Exact a b := by
    intro y
    constructor
    · intro hy
      refine ⟨⟨y.1,congrArg Subtype.val hy⟩,?_⟩
      rfl
    · rintro ⟨z,rfl⟩
      apply Subtype.ext
      exact z.property
  let S := ShortComplex.mk (ModuleCat.ofHom a) (ModuleCat.ofHom b) (by
    ext x
    exact x.property)
  have hS : S.Exact := by rw [ShortComplex.moduleCat_exact_iff]; intro y hy; exact (he y).mp hy
  exact real_length_of_exact S hS (kernel_length_finite f hM) (kernel_length_finite g hN)

theorem kernelLength_zero {M N : ModuleCat.{u} R} :
    kernelLength (0 : M ⟶ N)=realLength (R:=R) M := by
  unfold kernelLength
  rw [ModuleCat.hom_zero, LinearMap.ker_zero]
  exact congrArg (fun x : ℕ∞ => (x.toNat:ℝ)) ((Submodule.topEquiv : (⊤ : Submodule R M) ≃ₗ[R] M).length_eq)

/-- The true connecting arrow in one tensor factor has kernel bounded
by the homology length of the middle complex of the cut sequence. -/
theorem cutConnector_kernel_bound (G : MaximalGenerators R) (X : FiniteMod R)
    (A : FiniteComplex R) (n : ℕ) (ns : List ℕ) (i : ℤ) :
    kernelLength (homologyMap (map (𝟙 G.complex.obj) (cutConnector X A n ns)) (-i)) ≤
      min (G.length (tailProduct X A (n::ns)) i) (G.length (middleProduct X A ns) i) := by
  let K := G.complex.obj
  let S := cutSequence X A n ns
  let J := S.map (leftFunctor K)
  let s := cutSplit X A n ns
  let hJ := HomologicalComplex.shortExact_of_degreewise_shortExact J (fun j => (splitLeft K S s j).shortExact)
  let F := leftFunctor K
  let H := HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) (-i)
  let e₃ := H.mapIso (F.mapIso (cutTailIso X A n ns))
  let eₘ := H.mapIso (F.mapIso (cutMiddleIso X A n ns))
  let e₂ := H.mapIso ((F.mapIso (cutTargetIso X A n ns)).symm ≪≫
      (CochainComplex.mapBifunctorShift₂Iso K S.X₁ (curriedTensor (ModuleCat R)) 1)) ≪≫
    shiftHomologyIso J.X₁ 1 (-i)
  let f := homologyMap (map (𝟙 K) (cutConnector X A n ns)) (-i)
  have hc : f ≫ e₂.hom = e₃.inv ≫ hJ.δ (-i) (-i+1) (by simp) := by
    have hchain : F.map (cutConnector X A n ns) ≫
        F.map (cutTargetIso X A n ns).inv ≫
        (CochainComplex.mapBifunctorShift₂Iso K S.X₁ (curriedTensor (ModuleCat R)) 1).hom =
      F.map (cutTailIso X A n ns).inv ≫ connector J (splitLeft K S s) := by
      dsimp only [cutConnector]
      simp only [Functor.map_comp, Category.assoc]
      have hcancel : F.map (cutTargetIso X A n ns).hom ≫ F.map (cutTargetIso X A n ns).inv = 𝟙 _ := by
        rw [← Functor.map_comp, Iso.hom_inv_id]
        exact F.map_id _
      rw [reassoc_of% hcancel]
      change _ ≫ map (𝟙 K) (connector S s) ≫ _ = _
      rw [connector_tensorLeft]
    change H.map (F.map (cutConnector X A n ns)) ≫
      H.map (F.map (cutTargetIso X A n ns).inv ≫
        (CochainComplex.mapBifunctorShift₂Iso K S.X₁ (curriedTensor (ModuleCat R)) 1).hom) ≫
      (shiftHomologyIso J.X₁ 1 (-i)).hom = _
    rw [← Functor.map_comp_assoc, hchain, Functor.map_comp, Category.assoc]
    change e₃.inv ≫ homologyMap (connector J (splitLeft K S s)) (-i) ≫ _ = _
    rw [connector_homology J (splitLeft K S s) (-i)]
  let g := homologyMap J.g (-i) ≫ e₃.hom
  have he : Function.Exact g.hom f.hom := by
    have hex : Function.Exact (homologyMap J.g (-i)).hom (hJ.δ (-i) (-i+1) (by simp)).hom := by
      have he' := (ShortComplex.moduleCat_exact_iff _).mp (hJ.homology_exact₃ (-i) (-i+1) (by simp))
      intro y
      constructor
      · exact he' y
      · rintro ⟨z,rfl⟩
        exact congrArg (fun f => f.hom z) (hJ.comp_δ (-i) (-i+1) (by simp))
    intro y
    have hy : f.hom y=0 ↔ (hJ.δ (-i) (-i+1) (by simp)).hom (e₃.inv.hom y)=0 := by
      have h := congrArg (fun h => h.hom y) hc
      change e₂.hom.hom (f.hom y) = (hJ.δ (-i) (-i+1) (by simp)).hom (e₃.inv.hom y) at h
      rw [← h]
      constructor
      · intro hz; rw [hz,map_zero]
      · intro hz; exact e₂.toLinearEquiv.injective (by simpa using hz)
    rw [hy, hex]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z,by change e₃.hom.hom ((homologyMap J.g (-i)).hom z)=y; rw [hz]; exact e₃.toLinearEquiv.apply_symm_apply y⟩
    · rintro ⟨z,hz⟩
      refine ⟨z,?_⟩
      change e₃.hom.hom ((homologyMap J.g (-i)).hom z)=y at hz
      rw [← hz]
      exact (e₃.toLinearEquiv.symm_apply_apply _).symm
  apply le_min
  · exact kernelLength_le_source f (G.tensor_homology_length_ne_top _ _)
  · have hlen : Module.length R (J.X₂.homology (-i)) ≠ ⊤ := by
      change Module.length R (H.obj (F.obj S.X₂)) ≠ ⊤
      rw [eₘ.toLinearEquiv.length_eq]
      exact G.tensor_homology_length_ne_top _ _
    have h := kernelLength_le_exact g f he hlen
    change kernelLength f ≤ _
    unfold MaximalGenerators.length
    change kernelLength f ≤ ((Module.length R (H.obj (F.obj (middleProduct X A ns).obj))).toNat:ℝ)
    rw [← eₘ.toLinearEquiv.length_eq]
    exact h

end TruthMines.Core.RingTheory.LocalHomological.Codepth
