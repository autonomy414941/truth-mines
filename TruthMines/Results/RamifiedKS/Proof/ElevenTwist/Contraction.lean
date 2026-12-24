module

public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Coevaluation and transport of the full tensor

For a pairing with values in a cohomology group, contracting
against an endomorphism uses coevaluation. Pulling back its
two factors acts on the endomorphism by left and right composition.
The two bases on the source and target are unrelated.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open Module

variable {X Y Z T : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup Z] [Module ℚ Z] [AddCommGroup T] [Module ℚ T]
  {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def contract (b : Basis I ℚ X) (a : X →ₗ[ℚ] Dual ℚ X →ₗ[ℚ] T) :
    End ℚ X →ₗ[ℚ] T where
  toFun u := ∑ i, a (u (b i)) (b.dualBasis i)
  map_add' u v := by
    simp only [LinearMap.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [LinearMap.smul_apply, map_smul, RingHom.id_apply,Finset.smul_sum]

theorem contract_apply (b : Basis I ℚ X) (a : X →ₗ[ℚ] Dual ℚ X →ₗ[ℚ] T) (u : End ℚ X) :
    contract b a u = ∑ i, a (u (b i)) (b.dualBasis i) := rfl

theorem dual_expansion (b : Basis J ℚ Y) (v : Dual ℚ Y) :
    (∑ j, v (b j) • b.dualBasis j) = v := by
  apply b.ext
  intro i
  simp

theorem primal_expansion (b : Basis I ℚ X) (x : X) :
    (∑ i, b.dualBasis i x • b i) = x := by
  simpa only [Basis.dualBasis_apply] using b.sum_repr x

theorem contract_map (b : Basis I ℚ X) (c : Basis J ℚ Y)
    (a : X →ₗ[ℚ] Dual ℚ X →ₗ[ℚ] T) (e : Y →ₗ[ℚ] Dual ℚ Y →ₗ[ℚ] Z)
    (p : X →ₗ[ℚ] Y) (q : Y →ₗ[ℚ] X) (f : T →ₗ[ℚ] Z) (d : ℚ)
    (h : ∀ x φ, f (a x φ) = d • e (p x) (q.dualMap φ)) (u : End ℚ X) :
    f (contract b a u) = d • contract c e (p ∘ₗ u ∘ₗ q) := by
  rw [contract_apply, map_sum, contract_apply]
  simp_rw [h]
  rw [← Finset.smul_sum]
  apply congrArg (d • ·)
  calc
    _ = ∑ i, ∑ j, b.dualBasis i (q (c j)) • e (p (u (b i))) (c.dualBasis j) := by
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => rw [← dual_expansion c (q.dualMap (b.dualBasis i))]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact map_smul _ _ _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      let L := (e.flip (c.dualBasis j)) ∘ₗ p ∘ₗ u
      have h' := congrArg L (primal_expansion b (q (c j)))
      rw [map_sum] at h'
      simp only [map_smul] at h'
      exact h'

theorem contract_basis (b : Basis I ℚ X) (c : Basis J ℚ X)
    (a : X →ₗ[ℚ] Dual ℚ X →ₗ[ℚ] T) (u : End ℚ X) :
    contract b a u = contract c a u := by
  have h := contract_map b c a a LinearMap.id LinearMap.id LinearMap.id 1
    (fun x φ => (one_smul ℚ (a x φ)).symm) u
  rwa [one_smul] at h

end

end TruthMines.ElevenTwist
