/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LocallySplitBundleSequence
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineQuotientKernelFrame
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeTautologicalEpimorphism
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveTwistIsomorphism

/-! # Zariski descent for a split short exact sequence

For a locally split sequence the first map is the true categorical kernel
of the second. The second map need only lift sections locally. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem isIso_of_over {A B : X.Modules} (u : A ⟶ B)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsIso (u.over U)) : IsIso u := by
  choose U hx hi using h
  apply iso_on_module_cover u U (top_unique (fun z _ ↦ Opens.mem_iSup.mpr ⟨z,hx z⟩))
  intro x V hv
  let F := SheafOfModules.evaluation (R := X.ringCatSheaf.over (U x)) (op (Over.mk (homOfLE hv)))
  have := hi x
  exact ConcreteCategory.bijective_of_isIso (F.map (u.over (U x)))

private theorem kernelComparison_isIso {C : Type*} [Category* C] [Abelian C]
    (S : ShortComplex C) (b : S.Splitting) :
    IsIso (kernel.lift S.g S.f S.zero) := by
  let e := b.fIsKernel.conePointUniqueUpToIso (kernelIsKernel S.g)
  have he : kernel.lift S.g S.f S.zero = e.hom := by
    apply (cancel_mono (kernel.ι S.g)).mp
    rw [kernel.lift_ι]
    exact (b.fIsKernel.conePointUniqueUpToIso_hom_comp (kernelIsKernel S.g) WalkingParallelPair.zero).symm
  rw [he]
  infer_instance

/-- A locally split short complex of actual scheme modules is globally short exact. -/
theorem LocallySplit.shortExact {S : ShortComplex X.Modules} (h : LocallySplit S) : S.ShortExact := by
  let z := kernel.lift S.g S.f S.zero
  have hslice := (locallySplit_iff_over S).mp h
  have hz : IsIso z := by
    apply isIso_of_over
    intro x
    obtain ⟨U,hu,⟨b⟩⟩ := hslice x
    let := schemeOverAdditive X U
    let F := SheafOfModules.overFunctor X.ringCatSheaf U
    have : F.IsRightAdjoint := by dsimp [F,SheafOfModules.overFunctor]; infer_instance
    let i := Projectivization.kernelOnOpen S.g U
    have he : z.over U ≫ i.hom = kernel.lift ((S.map F).g) ((S.map F).f) (S.map F).zero := by
      apply (cancel_mono (kernel.ι ((S.map F).g))).mp
      rw [Category.assoc,kernel.lift_ι]
      change F.map z ≫ (PreservesKernel.iso F S.g).hom ≫ kernel.ι (F.map S.g) = F.map S.f
      rw [PreservesKernel.iso_hom,kernelComparison_comp_ι,← F.map_comp,kernel.lift_ι]
    have : IsIso (z.over U ≫ i.hom) := he ▸ kernelComparison_isIso (S.map F) b
    exact ⟨U,hu,IsIso.of_isIso_comp_right (z.over U) i.hom⟩
  have hker : IsLimit (KernelFork.ofι S.f S.zero) := by
    refine Fork.isLimitOfIsos _ (kernelIsKernel S.g) _ (Iso.refl _) (Iso.refl _) (asIso z).symm ?_ ?_ ?_ <;> simp [z]
  obtain ⟨hex,hm⟩ := S.exact_and_mono_f_iff_f_is_kernel.mpr ⟨hker⟩
  apply ShortComplex.ShortExact.mk' hex hm
  apply Projectivization.Relative.epi_of_local_section_lifts
  intro x
  obtain ⟨U,hu,⟨b⟩⟩ := hslice x
  refine ⟨U,hu,fun V hv y ↦ ?_⟩
  let W := op (Over.mk (homOfLE hv))
  exact ⟨b.s.val.app W y, congrArg (fun k ↦ (SheafOfModules.Hom.val k).app W y) b.s_g⟩
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
