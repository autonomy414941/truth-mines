/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.NumericalIntersectionRing
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.IntersectionNormalization
/-! # Normalization at the spectrum of a field
The actual degree of zero-cycles induces the rational algebra isomorphism;
this computes the quotient, not just the dimension of its point component. -/
open AlgebraicGeometry CategoryTheory
open scoped DirectSum TensorProduct
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
open ChowPush
@[expose] public noncomputable section
universe u
variable (K : Type u) [Field K]
local notation "P" => Spec (CommRingCat.of K)
local notation "f" => 𝟙 (P)
local instance pointSemiring : Semiring (rationalChowRing (f) 0) :=
  (inferInstance : CommRing (rationalChowRing (f) 0)).toCommSemiring.toSemiring
local instance pointModule : Module ℚ (numericalIntersectionRing (f) 0) :=
  Algebra.toModule
private theorem point_one_value :
    chowPointEquivInt K (codimensionOne (f) 0) = 1 := by
  exact pointFund_value K

private theorem pointCycSurj : Function.Surjective (Int.castRingHom (chowRing (f) 0)) := by
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0,map_zero _⟩
  | add a b h₁ h₂ =>
    obtain ⟨x,rfl⟩ := h₁
    obtain ⟨y,rfl⟩ := h₂
    exact ⟨x+y,map_add _ _ _⟩
  | of i v =>
    by_cases hi : i=0
    · subst i
      let n := chowPointEquivInt K v
      have hv : n • codimensionOne (f) 0 = v := (chowPointEquivInt K).injective (by
        change chowPointEquivInt K (n • (codimensionOne (f) 0 : ChowGroup _ 0)) = _
        exact (map_zsmul (chowPointEquivInt K) n (show ChowGroup (.ofField (f)) 0 from codimensionOne (f) 0)).trans (by rw [point_one_value]; simp [n]))
      refine ⟨n,?_⟩
      rw [← hv,map_zsmul, chowRing_of_fundamental]
      simp
    · have h := chowPoint_subsingleton K (k:=(0:ℤ)-i) (by omega)
      have hv : v=0 := h.elim _ _
      exact ⟨0,(map_zero _).trans (by rw [hv,map_zero])⟩

private theorem pointTraceOne : numericalRingDegree (f) 0 1=1 := by
  trans numericalRingDegree (f) 0 (numericalQuotientMap (f) 0 1)
  · exact congrArg _ (numericalQuotientMap (f) 0).map_one.symm
  rw [numericalRingDegree_mk]
  change rationalRingDegree (f) 0 ((1:ℚ) ⊗ₜ[ℤ] (1:chowRing (f) 0))=_
  rw [rationalRingDegree_tmul,one_mul]
  norm_cast
  rw [← chowRing_of_fundamental, chowRingDegree_of]
  simp only [Nat.cast_zero, sub_zero, dite_true]
  change chowDegree (f) (codimensionOne (f) 0)=1
  rw [chowDegree_eq_structural, properChowPush_id]
  exact point_one_value K

private theorem pointRatSurj : Function.Surjective (algebraMap ℚ (rationalChowRing (f) 0)) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | add a b h₁ h₂ =>
    obtain ⟨r,rfl⟩ := h₁
    obtain ⟨s,rfl⟩ := h₂
    exact ⟨r+s,map_add _ _ _⟩
  | tmul q x =>
    obtain ⟨n,rfl⟩ := pointCycSurj K x
    refine ⟨q*n,?_⟩
    change (q*(n:ℚ)) ⊗ₜ[ℤ] (1:chowRing (f) 0) = q ⊗ₜ[ℤ] (n:chowRing (f) 0)
    calc
      _ = (n • q) ⊗ₜ[ℤ] (1:chowRing (f) 0) := by rw [zsmul_eq_mul,mul_comm]
      _ = q ⊗ₜ[ℤ] (n • (1:chowRing (f) 0)) := TensorProduct.smul_tmul _ _ _
      _ = _ := by rw [zsmul_one]

private theorem pointNumSurj : Function.Surjective (algebraMap ℚ (numericalIntersectionRing (f) 0)) := by
  intro x
  obtain ⟨a,rfl⟩ := numericalQuotientMap_surjective (f) 0 x
  obtain ⟨b,rfl⟩ := pointRatSurj K a
  exact ⟨b,((numericalQuotientMap (f) 0).commutes b).symm⟩

private theorem pointTraceScalar (a : ℚ) :
    numericalRingDegree (f) 0 (algebraMap ℚ (numericalIntersectionRing (f) 0) a) = a := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul,pointTraceOne]
  simp

/-- Geometric zero-cycle degree is an algebra isomorphism on the spectrum of a field. -/
@[no_expose] def numericalFieldPointEquiv : numericalIntersectionRing (f) 0 ≃ₐ[ℚ] ℚ :=
  (AlgEquiv.ofBijective (Algebra.ofId ℚ _) ⟨fun x y e ↦
    (pointTraceScalar K x).symm.trans ((congrArg (numericalRingDegree (f) 0) e).trans (pointTraceScalar K y)), pointNumSurj K⟩).symm

@[simp] theorem numericalFieldPointEquiv_apply (z : numericalIntersectionRing (f) 0) :
    numericalFieldPointEquiv K z = numericalRingDegree (f) 0 z := by
  obtain ⟨q,rfl⟩ := pointNumSurj K z
  rw [pointTraceScalar]
  exact (numericalFieldPointEquiv K).commutes q

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.SmoothDiagonal
