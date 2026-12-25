/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.PeriodicParameterChange
public import TruthMines.Core.Geometry.EtaleMotives.CurveBranchSeparation

/-! # Invariance of the periodic scalar index under finite-length errors -/

@[expose] public noncomputable section
open Function CategoryTheory Module LinearMap
namespace TruthMines.Core.Geometry.EtaleMotives.PeriodicIndex
universe u v
variable {R : Type u} [CommRing R] (a b : R)

theorem scalarHomology_finite_of_finite (M : ModuleCat.{v} R) (h : ∀ x : M, (a*b) • x = 0)
    (hm : IsFiniteLength R M) (i : ZMod 2) :
    IsFiniteLength R ((scalarComplex a b M h).homology i) := by
  rcases twoCases i with rfl|rfl
  · exact ((hm.of_injective (scalarOp b M).ker.injective_subtype).of_surjective
      ((scalarOp a M).range.comap (scalarOp b M).ker.subtype).mkQ_surjective).of_surjective
        (evenHomologyRelative a b M h).toLinearEquiv.symm.surjective
  · exact ((hm.of_injective (scalarOp a M).ker.injective_subtype).of_surjective
      ((scalarOp b M).range.comap (scalarOp a M).ker.subtype).mkQ_surjective).of_surjective
        (oddHomologyRelative a b M h).toLinearEquiv.symm.surjective

variable {M N : ModuleCat.{v} R} (f : M →ₗ[R] N)
    (hM : ∀ x : M, (a*b) • x = 0) (hN : ∀ x : N, (a*b) • x = 0)
    (hk : IsFiniteLength R f.ker) (hc : IsFiniteLength R (N ⧸ f.range))

include hk hc in
/-- Finite homology at the source is enough.  The target then has finite homology
and the identical signed index; no split or flatness hypothesis on the map. -/
theorem finiteError_invariance
    (hf : ∀ i, IsFiniteLength R ((scalarComplex a b M hM).homology i)) :
    (∀ i, IsFiniteLength R ((scalarComplex a b N hN).homology i)) ∧
      herbrand a b M hM = herbrand a b N hN := by
  let I := ModuleCat.of R f.range
  let K := ModuleCat.of R f.ker
  let Q := ModuleCat.of R (N ⧸ f.range)
  have hI : ∀ x : I, (a*b) • x = 0 := fun x ↦ Subtype.ext (hN x.val)
  have hK : ∀ x : K, (a*b) • x = 0 := fun x ↦ Subtype.ext (hM x.val)
  have hQ : ∀ x : Q, (a*b) • x = 0 := by
    intro x
    obtain ⟨y,rfl⟩ := f.range.mkQ_surjective x
    rw [← map_smul,hN,map_zero]
  let D := ModuleCat.shortComplexOfCompEqZero f.ker.subtype f.rangeRestrict
    (by apply LinearMap.ext; intro x; exact Subtype.ext (show f x.val = 0 from x.property))
  have HD := ModuleCat.shortComplex_shortExact D (by
    change Function.Exact f.ker.subtype f.rangeRestrict
    rw [LinearMap.exact_iff,ker_rangeRestrict,Submodule.range_subtype])
    f.ker.injective_subtype f.surjective_rangeRestrict
  let E := ModuleCat.shortComplexOfCompEqZero f.range.subtype f.range.mkQ
    (by ext; simp)
  have HE := ModuleCat.shortComplex_shortExact E (LinearMap.exact_subtype_mkQ f.range)
    f.range.injective_subtype f.range.mkQ_surjective
  let H := scalarSequence_shortExact a b D hK hM hI HD
  let J := scalarSequence_shortExact a b E hI hN hQ HE
  have fK := scalarHomology_finite_of_finite a b K hK hk
  have fQ := scalarHomology_finite_of_finite a b Q hQ hc
  have fI (i : ZMod 2) : IsFiniteLength R ((scalarComplex a b I hI).homology i) := by
    have hij : (ComplexShape.down (ZMod 2)).Rel i (i-1) := sub_add_cancel i 1
    exact finite_exact_middle (H.homology_exact₃ i (i-1) hij) (hf i) (fK _)
  have fN (i : ZMod 2) : IsFiniteLength R ((scalarComplex a b N hN).homology i) :=
    finite_exact_middle (J.homology_exact₂ i) (fI i) (fQ i)
  refine ⟨fN,?_⟩
  have eD := euler_shortExact H fK hf fI
  have eE := euler_shortExact J fI fN fQ
  change euler (scalarComplex a b M hM) = euler (scalarComplex a b K hK) + _ at eD
  change euler (scalarComplex a b N hN) = _ + euler (scalarComplex a b Q hQ) at eE
  rw [scalarEuler_finite a b K hK hk,zero_add] at eD
  rw [scalarEuler_finite a b Q hQ hc,add_zero] at eE
  exact congrArg (- ·) (eD.trans eE.symm)

end TruthMines.Core.Geometry.EtaleMotives.PeriodicIndex
