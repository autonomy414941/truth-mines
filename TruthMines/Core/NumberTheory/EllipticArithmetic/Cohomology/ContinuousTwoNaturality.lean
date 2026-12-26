/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ContinuousTwo
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.DiscreteResolutionFunctions
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopRep ContRepresentation
open _root_.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open NativeBar ContinuousCocycles

set_option backward.isDefEq.respectTransparency false

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]

/-- The already-adopted bar-class construction commutes with the actual
native continuous cohomology group/coefficients map. -/
theorem nativeTwoClass_map
    {A : Rep.{0,0,0} ℤ G} {B : Rep.{0,0,0} ℤ H}
    (φ : H →ₜ* G) (f : Rep.res φ A ⟶ B)
    (r : G → G → A) (s : H → H → B)
    (hr : IsLocallyConstant (fun p : G × G => r p.1 p.2))
    (hs : IsLocallyConstant (fun p : H × H => s p.1 p.2))
    (hoA : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (hoB : ∀ b : B, IsLocallyConstant (fun h : H => B.ρ h b))
    (hc : ∀ g h k, A.ρ g (r h k)-r (g*h) k+r g (h*k)-r g h = 0)
    (hd : ∀ g h k, B.ρ g (s h k)-s (g*h) k+s g (h*k)-s g h = 0)
    (he : ∀ a b, s a b = f.hom (r (φ a) (φ b))) :
    _root_.ContinuousCohomology.map φ (discreteTopHom f) 2
        (nativeTwoClass (discreteTopRep A) r hr hoA hc) =
      nativeTwoClass (discreteTopRep B) s hs hoB hd := by
  let X := discreteTopRep A
  let Y := discreteTopRep B
  let C := homogeneousCochains X
  let D := homogeneousCochains Y
  let P := native_homogeneous_two_cycle_exists X r hr hoA hc
  let Q := native_homogeneous_two_cycle_exists Y s hs hoB hd
  let J := KernelFork.mapIsoOfIsLimit (C.cyclesIsKernel 2 3 (by simp))
    (TopModuleCat.isLimitKer (C.d 2 3)) (Iso.refl _)
  let K := KernelFork.mapIsoOfIsLimit (D.cyclesIsKernel 2 3 (by simp))
    (TopModuleCat.isLimitKer (D.d 2 3)) (Iso.refl _)
  let a₀ : TopModuleCat.ker (C.d 2 3) := ⟨P.choose,P.choose_spec.1⟩
  let b₀ : TopModuleCat.ker (D.d 2 3) := ⟨Q.choose,Q.choose_spec.1⟩
  let a : C.cycles 2 := J.inv a₀
  let b : D.cycles 2 := K.inv b₀
  have haι : J.inv ≫ C.iCycles 2 = TopModuleCat.kerι (C.d 2 3) := by
    have h := KernelFork.mapOfIsLimit_ι
      (KernelFork.ofι (TopModuleCat.kerι (C.d 2 3)) (TopModuleCat.kerι_comp _))
      (C.cyclesIsKernel 2 3 (by simp)) (𝟙 (CategoryTheory.Arrow.mk (C.d 2 3)))
    simpa [J] using h
  have hbι : K.inv ≫ D.iCycles 2 = TopModuleCat.kerι (D.d 2 3) := by
    have h := KernelFork.mapOfIsLimit_ι
      (KernelFork.ofι (TopModuleCat.kerι (D.d 2 3)) (TopModuleCat.kerι_comp _))
      (D.cyclesIsKernel 2 3 (by simp)) (𝟙 (CategoryTheory.Arrow.mk (D.d 2 3)))
    simpa [K] using h
  have ha : C.iCycles 2 a = P.choose :=
    congrArg (fun m : TopModuleCat.ker (C.d 2 3) ⟶ C.X 2 => m.hom a₀) haι
  have hb : D.iCycles 2 b = Q.choose :=
    congrArg (fun m : TopModuleCat.ker (D.d 2 3) ⟶ D.X 2 => m.hom b₀) hbι
  have hm : _root_.ContinuousCohomology.cocyclesMap φ (discreteTopHom f) 2 a = b := by
    let F := forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)
    apply (ModuleCat.mono_iff_injective (F.map (D.iCycles 2))).1 inferInstance
    change D.iCycles 2 (_root_.ContinuousCohomology.cocyclesMap φ (discreteTopHom f) 2 a) =
      D.iCycles 2 b
    rw [show D.iCycles 2 (_root_.ContinuousCohomology.cocyclesMap φ (discreteTopHom f) 2 a) =
      (_root_.ContinuousCohomology.cochainsMap φ (discreteTopHom f)).f 2 (C.iCycles 2 a) from
      congr($(HomologicalComplex.cyclesMap_i
        (_root_.ContinuousCohomology.cochainsMap φ (discreteTopHom f)) 2) a),ha,hb]
    apply Subtype.ext
    apply resolutionEval_injective
    funext v
    change resolutionEval Y 3 ((resolutionMap φ (discreteTopHom f) 3).hom P.choose.val) v =
      resolutionEval Y 3 Q.choose.val v
    rw [resolutionEval_map,P.choose_spec.2,Q.choose_spec.2]
    dsimp [barTwo]
    rw [he]
    simp only [Function.comp_apply,map_mul,map_inv]
    change f.hom (A.ρ (φ (v 0)) (r ((φ (v 0))⁻¹*φ (v 1)) ((φ (v 1))⁻¹*φ (v 2)))) =
      B.ρ (v 0) (f.hom (r ((φ (v 0))⁻¹*φ (v 1)) ((φ (v 1))⁻¹*φ (v 2))))
    exact Rep.hom_comm_apply f (v 0) _
  have hπ := congr($(_root_.ContinuousCohomology.π_map φ (discreteTopHom f) 2) a)
  change _root_.ContinuousCohomology.map φ (discreteTopHom f) 2 (C.homologyπ 2 a) =
    D.homologyπ 2 (_root_.ContinuousCohomology.cocyclesMap φ (discreteTopHom f) 2 a) at hπ
  rw [hm] at hπ
  exact hπ

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
