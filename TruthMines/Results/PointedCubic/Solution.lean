module

public import TruthMines.Results.PointedCubic.Statement
import TruthMines.Results.PointedCubic.Orbits
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Tactic.Ring

namespace TruthMines.Results.PointedCubic

variable {R : Type*} [CommRing R] [Algebra ℚ R] (x : Fin 7 → R) (z : R)

private theorem easy :
    Submodule.span ℚ (variations x z) ≤ Submodule.span ℚ (pointed x z) := by
  apply Submodule.span_le.mpr
  have hz (i j : Fin 7) : x i * (x j * z) ∈ Submodule.span ℚ (pointed x z) :=
    Submodule.subset_span ⟨i, j, Or.inl rfl⟩
  have ha (i j k : Fin 7) : x i * (x j * x k) ∈ Submodule.span ℚ (pointed x z) :=
    Submodule.subset_span ⟨i, j, Or.inr ⟨k, rfl⟩⟩
  have ht (i k : Fin 7) : x i * cyclicPair x k ∈ Submodule.span ℚ (pointed x z) := by
    rw [cyclicPair, Finset.mul_sum]
    exact Submodule.sum_mem _ fun j _ => ha _ _ _
  rintro _ ⟨i,q,hq,rfl⟩
  rcases hq with ⟨j,rfl⟩ | ⟨j,rfl⟩ | rfl | rfl
  · exact ha _ _ _
  · rw [mul_add, mul_add]
    exact Submodule.add_mem _ (hz i j) (ha i j (j+1))
  · exact ht i 2
  · exact ht i 3

private theorem relations {M : Type*} [AddCommGroup M] [Module ℚ M] (f : R →ₗ[ℚ] M)
    (hf : ∀ i q, q ∈ derivatives x z → f (x i * q) = 0) :
    Relations (fun i a b => f (x i * (x (i+a) * x (i+b)))) := by
  refine ⟨fun i a => ?_, fun i a b => ?_, fun i a b => ?_, fun i a => ?_,
    fun i k hk => ?_⟩
  · exact hf i _ (Or.inl ⟨i+a,rfl⟩)
  · rw [mul_comm (x (i+a))]
  · rw [add_add_sub_cancel, add_neg_cancel_right]
    congr 1
    ring
  · have h (s u : Fin 7) := hf s _ (Or.inr (Or.inl ⟨u,rfl⟩))
    have ha := h (i+a) i
    have hb := h i (i+a)
    rw [mul_add, mul_add, map_add, mul_left_comm (x (i+a)) (x i) z,
      mul_left_comm (x (i+a)) (x i) (x (i+1))] at ha
    rw [mul_add, mul_add, map_add, add_assoc i] at hb
    exact add_left_cancel (ha.trans hb.symm)
  · have v : f (x i * cyclicPair x k) = 0 :=
      hf i _ (Or.inr (Or.inr (hk.imp (fun h => by rw [h]) (fun h => by rw [h]))))
    rw [cyclicPair, Finset.mul_sum, map_sum] at v
    refine (Fintype.sum_equiv (Equiv.addLeft i) _ _ ?_).trans v
    intro j
    change f (x i * (x (i+j) * x (i+(j+k)))) = f (x i * (x (i+j) * x (i+j+k)))
    rw [add_assoc i]

private theorem hard :
    Submodule.span ℚ (pointed x z) ≤ Submodule.span ℚ (variations x z) := by
  let W := Submodule.span ℚ (variations x z)
  let f := W.mkQ
  have iff_zero (y : R) : f y = 0 ↔ y ∈ W := Submodule.Quotient.mk_eq_zero W
  have hf (i : Fin 7) (q : R) (h : q ∈ derivatives x z) : f (x i * q) = 0 :=
    (iff_zero _).mpr (Submodule.subset_span ⟨i,q,h,rfl⟩)
  have ht (i j k : Fin 7) : f (x i * (x j * x k)) = 0 := by
    have h := (relations x z f hf).zero i (j-i) (k-i)
    simpa only [add_sub_cancel] using h
  apply Submodule.span_le.mpr
  rintro y ⟨i,j,h⟩
  apply (iff_zero y).mp
  rcases h with rfl | ⟨k,rfl⟩
  · have v := hf i _ (Or.inr (Or.inl ⟨j,rfl⟩))
    rwa [mul_add, mul_add, map_add, ht, add_zero] at v
  · exact ht _ _ _

public theorem cubicSpan : Claim.cubicSpan := by
  intro R _ _ x z
  exact le_antisymm (easy x z) (hard x z)

end TruthMines.Results.PointedCubic
