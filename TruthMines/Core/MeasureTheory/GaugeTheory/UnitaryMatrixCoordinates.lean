module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphFourier
public import TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryCoefficientReduction

/-!
# Unitary matrix coordinates for finite representations

The representation type and its irreducibility are those of Mathlib.
Continuous unitary actions can be written in orthonormal coordinates
and compared with the matrix representatives used for Haar coefficients.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace MonoidAlgebra

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

open RepCoeff

universe u v
variable {G : Type u} {H : Type v} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def representationLinearEquiv (ρ : Representation ℂ G H) (g : G) : H ≃ₗ[ℂ] H where
  __ := ρ g
  invFun := ρ g⁻¹
  left_inv x := by
    change (ρ g⁻¹ * ρ g) x = x
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv x := by
    change (ρ g * ρ g⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl

section Coordinates
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (ρ : Representation ℂ G H) (hρ : PreservesInner ρ) (b : OrthonormalBasis I ℂ H)

def unitaryMatrixCoordinates : G →* Matrix.unitaryGroup I ℂ where
  toFun g :=
    ⟨(ρ g).toMatrix b.toBasis b.toBasis,
      ((representationLinearEquiv ρ g).isometryOfInner (hρ g)).toMatrix_mem_unitaryGroup b b⟩
  map_one' := by
    apply Subtype.ext
    change (ρ 1).toMatrix b.toBasis b.toBasis = 1
    rw [map_one, LinearMap.toMatrix_one]
  map_mul' g h := by
    apply Subtype.ext
    change (ρ (g * h)).toMatrix b.toBasis b.toBasis =
      (ρ g).toMatrix b.toBasis b.toBasis * (ρ h).toMatrix b.toBasis b.toBasis
    rw [map_mul, LinearMap.toMatrix_mul]

theorem continuous_unitaryMatrixCoordinates [FiniteDimensional ℂ H] (hc : ContinuousOrbits ρ) :
    Continuous (unitaryMatrixCoordinates ρ hρ b) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous fun g : G => (ρ g).toMatrix b.toBasis b.toBasis i j
  simp only [LinearMap.toMatrix_apply]
  let coord : H →L[ℂ] (I → ℂ) := b.toBasis.equivFun.toLinearMap.toContinuousLinearMap
  have hcomp := ((continuous_apply i).comp coord.continuous).comp (hc (b j))
  exact hcomp

def unitaryMatrixCoordinates_equiv :
    Representation.Equiv ρ (asRepresentation (unitaryMatrixCoordinates ρ hρ b)) := by
  refine Representation.Equiv.mk b.toBasis.equivFun ?_
  intro g
  ext x i
  change b.toBasis.repr (ρ g x) i =
    ((ρ g).toMatrix b.toBasis b.toBasis).mulVec (b.toBasis.repr x) i
  exact congrFun ((ρ g).toMatrix_mulVec_repr b.toBasis b.toBasis x).symm i

end Coordinates

omit [TopologicalSpace G] in
private theorem isIrreducible_congr_of_equiv
    {K : Type*} [AddCommGroup K] [Module ℂ K]
    {ρ : Representation ℂ G H} {σ : Representation ℂ G K}
    (e : Representation.Equiv ρ σ) (h : Representation.IsIrreducible ρ) :
    Representation.IsIrreducible σ := by
  let L := Representation.IntertwiningMap.equivLinearMapAsModule ρ σ e.toIntertwiningMap
  let E := LinearEquiv.ofBijective L (show Function.Bijective L from e.bijective)
  exact (Representation.irreducible_iff_isSimpleModule_asModule σ).2 <|
    E.isSimpleModule_iff.1 ((Representation.irreducible_iff_isSimpleModule_asModule ρ).1 h)

theorem exists_irrepModel_equiv [FiniteDimensional ℂ H] [Nontrivial H]
    (ρ : Representation ℂ G H) (hρ : PreservesInner ρ) (hc : ContinuousOrbits ρ)
    (hr : Representation.IsIrreducible ρ) :
    ∃ A : IrrepModel G, Nonempty (Representation.Equiv ρ (asRepresentation A.matrices)) := by
  let n := Module.finrank ℂ H - 1
  have hn : Module.finrank ℂ H = n + 1 := (Nat.sub_add_cancel Module.finrank_pos).symm
  let B : OrthonormalBasis (Fin (n + 1)) ℂ H :=
    (stdOrthonormalBasis ℂ H).reindex (finCongr hn)
  let A : IrrepModel G :=
    ⟨n, unitaryMatrixCoordinates ρ hρ B, continuous_unitaryMatrixCoordinates ρ hρ B hc,
      isIrreducible_congr_of_equiv (unitaryMatrixCoordinates_equiv ρ hρ B) hr⟩
  exact ⟨A, ⟨unitaryMatrixCoordinates_equiv ρ hρ B⟩⟩

theorem exists_irrepClass_equiv [FiniteDimensional ℂ H] [Nontrivial H]
    (ρ : Representation ℂ G H) (hρ : PreservesInner ρ) (hc : ContinuousOrbits ρ)
    (hr : Representation.IsIrreducible ρ) :
    ∃ a : IrrepClass G, Nonempty (Representation.Equiv ρ (asRepresentation a.representative.matrices)) := by
  obtain ⟨A, ⟨e⟩⟩ := exists_irrepModel_equiv ρ hρ hc hr
  let a : IrrepClass G := Quotient.mk _ A
  have h : A ≈ a.representative := Quotient.exact (Quotient.out_eq a).symm
  have he : Nonempty (Representation.Equiv
      (asRepresentation A.matrices) (asRepresentation a.representative.matrices)) := h
  obtain ⟨f⟩ := he
  exact ⟨a, ⟨e.trans f⟩⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
