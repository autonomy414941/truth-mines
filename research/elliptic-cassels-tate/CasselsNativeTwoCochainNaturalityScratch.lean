import CasselsUnramifiedPrereq
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

open CategoryTheory TopRep NativeBarScratch CasselsNativeResidualScratch

set_option autoImplicit false
noncomputable section

namespace CasselsNativeTwoCochainNaturalityScratch

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private abbrev twoCycleKernelIso (X : TopRep.{0,0,0} ℤ G) :
    (homogeneousCochains X).cycles 2 ≅
      TopModuleCat.ker ((homogeneousCochains X).d 2 3) :=
  let D := homogeneousCochains X
  Limits.KernelFork.mapIsoOfIsLimit (D.cyclesIsKernel 2 3 (by simp))
    (TopModuleCat.isLimitKer (D.d 2 3)) (Iso.refl _)

private theorem twoCycleKernelIso_inv_i (X : TopRep.{0,0,0} ℤ G) :
    (twoCycleKernelIso X).inv ≫ (homogeneousCochains X).iCycles 2 =
      TopModuleCat.kerι ((homogeneousCochains X).d 2 3) := by
  let D := homogeneousCochains X
  have hι := Limits.KernelFork.mapOfIsLimit_ι
    (Limits.KernelFork.ofι (TopModuleCat.kerι (D.d 2 3)) (TopModuleCat.kerι_comp _))
    (D.cyclesIsKernel 2 3 (by simp)) (𝟙 (CategoryTheory.Arrow.mk (D.d 2 3)))
  exact hι

private theorem twoCycle_i_injective (X : TopRep.{0,0,0} ℤ G) :
    Function.Injective ((homogeneousCochains X).iCycles 2).hom := by
  let D := homogeneousCochains X
  let e := twoCycleKernelIso X
  have hi : D.iCycles 2 = e.hom ≫ TopModuleCat.kerι (D.d 2 3) := by
    rw [← twoCycleKernelIso_inv_i X,Iso.hom_inv_id_assoc]
  intro z w h
  have hz (u : D.cycles 2) : (e.hom.hom u : TopModuleCat.ker (D.d 2 3)).val =
      (D.iCycles 2).hom u :=
    (congrArg (fun a : D.cycles 2 ⟶ D.X 2 => a.hom u) hi).symm
  have hm : e.hom.hom z = e.hom.hom w := Subtype.ext ((hz z).trans (h.trans (hz w).symm))
  have hη (u : D.cycles 2) : e.inv.hom (e.hom.hom u) = u :=
    congrArg (fun a : D.cycles 2 ⟶ D.cycles 2 => a.hom u) e.hom_inv_id
  exact (hη z).symm.trans ((congrArg e.inv.hom hm).trans (hη w))

variable [LocallyCompactSpace G]

private def nativeBarCycle (X : TopRep.{0,0,0} ℤ G) [DiscreteTopology X] (r : G → G → X)
    (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y))
    (hd : ∀ g h k, X.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h = 0) :
    (homogeneousCochains X).cycles 2 :=
  let P := native_homogeneous_two_cycle_exists X r hr ho hd
  (twoCycleKernelIso X).inv.hom ⟨P.choose,P.choose_spec.1⟩

private theorem nativeBarCycle_eval (X : TopRep.{0,0,0} ℤ G) [DiscreteTopology X] (r : G → G → X)
    (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
    (ho : ∀ y : X, IsLocallyConstant (fun g : G => X.ρ g y))
    (hd : ∀ g h k, X.ρ g (r h k) - r (g*h) k + r g (h*k) - r g h = 0)
    (q : Fin 3 → G) :
    resolutionEval X 3 (((homogeneousCochains X).iCycles 2).hom
      (nativeBarCycle X r hr ho hd)).val q = barTwo X r q := by
  let D := homogeneousCochains X
  let P := native_homogeneous_two_cycle_exists X r hr ho hd
  let a : TopModuleCat.ker (D.d 2 3) := ⟨P.choose,P.choose_spec.1⟩
  have hi := congrArg (fun m : TopModuleCat.ker (D.d 2 3) ⟶ D.X 2 => m.hom a)
    (twoCycleKernelIso_inv_i X)
  change (D.iCycles 2).hom (nativeBarCycle X r hr ho hd) = P.choose at hi
  rw [hi]
  exact P.choose_spec.2 q

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
variable {X : TopRep.{0,0,0} ℤ G} {Y : TopRep.{0,0,0} ℤ H} [DiscreteTopology X] [DiscreteTopology Y]

/-- On genuine absolute H², the usual continuous-cohomology map acts on
inhomogeneous representatives by their actual pullback and coefficient map. -/
theorem nativeTwoClass_natural (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y)
    (u : G → G → X) (v : H → H → Y)
    (hu : IsLocallyConstant (fun p : G × G => u p.1 p.2))
    (hv : IsLocallyConstant (fun p : H × H => v p.1 p.2))
    (hoX : ∀ z : X, IsLocallyConstant (fun g : G => X.ρ g z))
    (hoY : ∀ z : Y, IsLocallyConstant (fun g : H => Y.ρ g z))
    (hdu : ∀ g h k, X.ρ g (u h k) - u (g*h) k + u g (h*k) - u g h = 0)
    (hdv : ∀ g h k, Y.ρ g (v h k) - v (g*h) k + v g (h*k) - v g h = 0)
    (hm : ∀ a b, f.hom (u (φ a) (φ b)) = v a b) :
    ContinuousCohomology.map φ f 2 (nativeTwoClass X u hu hoX hdu) =
      nativeTwoClass Y v hv hoY hdv := by
  let c := nativeBarCycle X u hu hoX hdu
  let d := nativeBarCycle Y v hv hoY hdv
  let DX := homogeneousCochains X
  let DY := homogeneousCochains Y
  have hc : (ContinuousCohomology.cocyclesMap φ f 2).hom c = d := by
    apply twoCycle_i_injective Y
    apply Subtype.ext
    apply resolutionEval_injective Y 3
    funext q
    have hπ := congrArg (fun m : DX.cycles 2 ⟶ DY.X 2 => m.hom c)
      (HomologicalComplex.cyclesMap_i (ContinuousCohomology.cochainsMap φ f) 2)
    change (DY.iCycles 2).hom ((ContinuousCohomology.cocyclesMap φ f 2).hom c) =
      ((ContinuousCohomology.cochainsMap φ f).f 2).hom ((DX.iCycles 2).hom c) at hπ
    rw [hπ]
    change f.hom (resolutionEval X 3 ((DX.iCycles 2).hom c).val (fun i => φ (q i))) =
      resolutionEval Y 3 ((DY.iCycles 2).hom d).val q
    change f.hom (resolutionEval X 3 ((DX.iCycles 2).hom
      (nativeBarCycle X u hu hoX hdu)).val (fun i => φ (q i))) =
      resolutionEval Y 3 ((DY.iCycles 2).hom (nativeBarCycle Y v hv hoY hdv)).val q
    rw [nativeBarCycle_eval,nativeBarCycle_eval]
    simp only [barTwo,← map_inv,← map_mul]
    let v₁ := (q 0)⁻¹ * q 1
    let v₂ := (q 1)⁻¹ * q 2
    have h₁ := TopRep.hom_comm_apply f (q 0) (u (φ v₁) (φ v₂))
    change f.hom (X.ρ (φ (q 0)) (u (φ v₁) (φ v₂))) =
      Y.ρ (q 0) (f.hom (u (φ v₁) (φ v₂))) at h₁
    exact h₁.trans (congrArg (Y.ρ (q 0)) (hm v₁ v₂))
  change (ContinuousCohomology.map φ f 2).hom ((ContinuousCohomology.π X 2).hom c) =
    (ContinuousCohomology.π Y 2).hom d
  have hπ := congrArg (fun m : DX.cycles 2 ⟶ continuousCohomology 2 Y => m.hom c)
    (ContinuousCohomology.π_map φ f 2)
  exact hπ.trans (congrArg (ContinuousCohomology.π Y 2).hom hc)

#print axioms nativeTwoClass_natural

end CasselsNativeTwoCochainNaturalityScratch
