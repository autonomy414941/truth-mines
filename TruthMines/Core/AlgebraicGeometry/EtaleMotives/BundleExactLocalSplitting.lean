/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.BundleQuotientFrameCover
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocallySplitBundleExact
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ComposedModuleSectionPullback

/-! # Exact sequences of vector bundles split Zariski locally

Lift the marked columns of a frame over a simultaneous affine neighborhood.
No global splitting, flatness of a later inverse image, or choice of a
complement is an input. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace.Opens
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open Projectivization Projectivization.Relative
universe u
variable {X : Scheme.{u}}
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def sliceSection {M : X.Modules} (U : X.Opens) (v : Γ(M,U)) : (M.over U).sections :=
  PresheafOfModules.sectionsMk (fun V ↦ M.presheaf.map V.unop.hom.op v) (by
    intro A B g
    change M.presheaf.map g.unop.left.op (M.presheaf.map A.unop.hom.op v) =
      M.presheaf.map B.unop.hom.op v
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl)

private theorem frameColumn_lift {E F : X.Modules} (q : E ⟶ F)
    {U : X.Opens} {d : ℕ} (c : OpenVectorFrame F U d) (i : Fin d)
    (v : Γ(E,U)) (hv : q.app U v = sectionBasis c (le_refl U) i) :
    (E.over U).unitHomEquiv.symm (sliceSection U v) ≫ q.over U = biproduct.ι _ i ≫ c.hom := by
  apply (F.over U).unitHomEquiv.injective
  rw [SheafOfModules.unitHomEquiv_comp_apply, Equiv.apply_symm_apply]
  apply PresheafOfModules.sections_ext
  intro V
  let W := V.unop.left
  let h : W ≤ U := leOfHom V.unop.hom
  change q.app W (E.presheaf.map (homOfLE h).op v) = _
  rw [hom_on_restricted_section, hv]
  exact (sectionBasis_restrict c (le_refl U) h i).trans (column_at_one c h i).symm

/-- A short exact sequence whose middle and quotient are vector sheaves
splits on actual Zariski open neighborhoods. -/
theorem locallySplit_of_shortExact {S : ShortComplex X.Modules} (hs : S.ShortExact)
    {e f : ℕ} (he : HasLocalFrames S.X₂ e) (hf : HasLocalFrames S.X₃ f) :
    LocallySplit S := by
  rw [locallySplit_iff_over]
  intro x
  obtain ⟨_,⟨A,rfl⟩,hx,_⟩ := isBasis_iff_nbhd.mp (Quotient.index_basis he hf) (mem_top x)
  let U := A.tgt.val.val
  let c := restrictVectorFrame A.src.property.choose_spec.2.some A.src.property.choose_spec.1
  have := hs.epi_g
  choose v hv using fun i : Fin f ↦ Quotient.sections_surjective he hf S.g A.tgt.val
    (sectionBasis c (le_refl U) i)
  let γ (i : Fin f) := (S.X₂.over U).unitHomEquiv.symm (sliceSection U (v i))
  let σ := c.inv ≫ biproduct.desc γ
  have hσ : σ ≫ S.g.over U = 𝟙 _ := by
    apply (cancel_epi c.hom).mp
    simp only [σ, Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]
    apply biproduct.hom_ext'
    intro i
    rw [← Category.assoc, biproduct.ι_desc]
    exact frameColumn_lift S.g c i (v i) (hv i)
  let := schemeOverAdditive X U
  let F := SheafOfModules.overFunctor X.ringCatSheaf U
  have : F.IsRightAdjoint := by dsimp [F,SheafOfModules.overFunctor]; infer_instance
  let T := S.map F
  have hk : IsLimit (KernelFork.ofι T.f T.zero) :=
    KernelFork.mapIsLimit (KernelFork.ofι S.f S.zero) hs.fIsKernel F
  exact ⟨U,hx,⟨ShortComplex.Splitting.ofExactOfSection T (T.exact_of_f_is_kernel hk)
    σ hσ (mono_of_isLimit_fork hk)⟩⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
