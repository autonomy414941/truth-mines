/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.BundleExactLocalSplitting
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AugmentedVectorFrames
public import Mathlib.Algebra.Homology.ShortComplex.Pushout

/-! # Subquotient bundles in a change of kernel

Pushing a vector bundle extension out along a quotient of its kernel produces
the two actual short exact sequences used in the rank induction for Whitney.
No global frame, complement, or splitting is chosen. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
open Projectivization
universe u
variable {X : Scheme.{u}}
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts preservesBinaryBiproduct_of_preservesBiproduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The extension after change of kernel splits wherever the original did. -/
theorem LocallySplit.push {S : ShortComplex X.Modules} (h : LocallySplit S)
    {L : X.Modules} (q : S.X₁ ⟶ L) : LocallySplit (S.push q) := by
  rw [locallySplit_iff_over]
  intro x
  obtain ⟨U,hx,⟨b⟩⟩ := (locallySplit_iff_over S).mp h x
  let := schemeOverAdditive X U
  let F := SheafOfModules.overFunctor X.ringCatSheaf U
  have : F.IsRightAdjoint := by dsimp [F,SheafOfModules.overFunctor]; infer_instance
  let T := S.push q
  have ht : T.ShortExact := h.shortExact.push q
  have hk : IsLimit (KernelFork.ofι (T.map F).f (T.map F).zero) :=
    KernelFork.mapIsLimit (KernelFork.ofι T.f T.zero) ht.fIsKernel F
  refine ⟨U,hx,⟨ShortComplex.Splitting.ofExactOfSection (T.map F)
    ((T.map F).exact_of_f_is_kernel hk) (b.s ≫ F.map (pushout.inl S.f q)) ?_
    (mono_of_isLimit_fork hk)⟩⟩
  change (b.s ≫ F.map _) ≫ F.map T.g = _
  rw [Category.assoc,← F.map_comp,show pushout.inl S.f q ≫ T.g = S.g by simp [T]]
  exact b.s_g

/-- The middle of a locally split extension has the sum of the two ranks.
The trivializations on both ends and the splitting may have different opens. -/
theorem LocallySplit.frames_middle {S : ShortComplex X.Modules} (h : LocallySplit S)
    {k f : ℕ} (hk : HasLocalFrames S.X₁ k) (hf : HasLocalFrames S.X₃ f) :
    HasLocalFrames S.X₂ (k+f) := by
  intro x
  obtain ⟨U,hu,⟨b⟩⟩ := (locallySplit_iff_over S).mp h x
  obtain ⟨W,hw,⟨e⟩⟩ := hk x
  obtain ⟨Z,hz,⟨g⟩⟩ := hf x
  let A := U ⊓ W ⊓ Z
  have d₁ : A ≤ U := inf_le_left.trans inf_le_left
  have d₂ : A ≤ W := inf_le_left.trans inf_le_right
  have d₃ : A ≤ Z := inf_le_right
  let G := SheafOfModules.overMap X.ringCatSheaf (homOfLE d₁)
  have : G.Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  let I := SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE d₁)
  let I₁ := ULift.{u} (Fin k)
  let I₃ := ULift.{u} (Fin f)
  let c : ULift.{u} (Fin (k+f)) ≃ I₁ ⊕ I₃ := Fintype.equivOfCardEq (by simp [I₁,I₃])
  refine ⟨A,⟨⟨hu,hw⟩,hz⟩,⟨?_⟩⟩
  exact (nativeFrameIso A (k+f)).symm ≪≫
    (SheafOfModules.freeFunctor (R := X.ringCatSheaf.over A)).mapIso c.toIso ≪≫
    (SheafOfModules.freeSumIso I₁ I₃).symm ≪≫ (biprod.isoCoprod _ _).symm ≪≫
    biprod.mapIso (toNativeFreeFrame _ _ _ (restrictVectorFrame e d₂))
      (toNativeFreeFrame _ _ _ (restrictVectorFrame g d₃)) ≪≫
    biprod.mapIso (I.app S.X₁).symm (I.app S.X₃).symm ≪≫
    (G.mapBiprod _ _).symm ≪≫ G.mapIso b.isoBinaryBiproduct.symm ≪≫ I.app S.X₂

section
variable {C : Type*} [Category* C] [Abelian C]

/-- The kernel of the quotient of the middle object by the kernel of q. -/
def kernelSubquotient (S : ShortComplex C) {L : C} (q : S.X₁ ⟶ L) : ShortComplex C :=
  ShortComplex.mk (kernel.ι q ≫ S.f) (pushout.inl S.f q) (by
    rw [Category.assoc,pushout.condition,← Category.assoc,kernel.condition,zero_comp])

theorem kernelSubquotient_shortExact {S : ShortComplex C} (hs : S.ShortExact)
    {L : C} (q : S.X₁ ⟶ L) [Epi q] : (kernelSubquotient S q).ShortExact := by
  let Q := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
  have hq : Q.ShortExact := ShortComplex.ShortExact.mk'
    (Q.exact_of_f_is_kernel (kernelIsKernel q)) (by dsimp [Q]; infer_instance) (by assumption)
  let T := kernelSubquotient S q
  have hn : Mono T.f := by
    have := hs.mono_f
    dsimp [T,kernelSubquotient]
    infer_instance
  obtain ⟨hex,hep⟩ := T.exact_and_epi_g_iff_g_is_cokernel.mpr ⟨by
    refine Cofork.IsColimit.mk' _ (fun c ↦ ?_)
    obtain ⟨g,hg⟩ := CokernelCofork.IsColimit.desc' hq.gIsCokernel (S.f ≫ c.π)
      (by change kernel.ι q ≫ S.f ≫ c.π = 0; rw [← Category.assoc]; exact c.condition.trans zero_comp)
    change q ≫ g = S.f ≫ c.π at hg
    let t : pushout S.f q ⟶ c.pt := pushout.desc c.π g hg.symm
    refine ⟨t,by simp [T,kernelSubquotient,t],fun {v} hv ↦ ?_⟩
    apply (cancel_epi (pushout.inl S.f q)).mp
    exact hv.trans (by simp [T,kernelSubquotient,t])⟩
  exact ShortComplex.ShortExact.mk' hex hn hep
end

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
