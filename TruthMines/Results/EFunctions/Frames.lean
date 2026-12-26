module

public import TruthMines.Results.EFunctions.Tests
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Polynomial frames, their maximal minors and induced connections -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Module Finset

section

variable {R I J : Type} [CommRing R] [IsDomain R] [Fintype I] [Fintype J] [DecidableEq J]

lemma exists_minor {b : J → I → R} (hb : LinearIndependent R b) :
    ∃ t : J → I, minors b t ≠ 0 := by
  classical
  let c (i : I) (j : J) := b j i
  obtain ⟨s,hs,hm⟩ := exists_maximal_linearIndepOn R c
  have hr : LinearIndependent R (fun j (i : s) => b j i) := by
    refine Fintype.linearIndependent_iff.mpr fun y hy j => Fintype.linearIndependent_iff.mp hb y ?_ j
    funext i
    have hc : ∀ a ∈ s, y ⬝ᵥ c a = 0 := by
      intro a ha
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, dotProduct, c]
        using congrFun hy ⟨a, ha⟩
    change (∑ j, y j • b j) i = 0
    rw [Finset.sum_apply]
    change y ⬝ᵥ c i = 0
    by_cases h : i ∈ s
    · exact hc _ h
    obtain ⟨d,hd,hdc⟩ := hm i h
    have he : y ⬝ᵥ (d • c i) = 0 := by
      generalize d • c i = z at hdc ⊢
      induction hdc using Submodule.span_induction with
      | mem x hx => obtain ⟨a,h,rfl⟩ := hx; exact hc _ h
      | zero => exact dotProduct_zero _
      | add x z _ _ hx hz => rw [dotProduct_add, hx, hz, add_zero]
      | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
    rw [dotProduct_smul, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hd
  have h₁ := hr.fintype_card_le_finrank
  have h₂ := hs.fintype_card_le_finrank
  rw [Module.finrank_pi] at h₁ h₂
  let e : J ≃ s := Fintype.equivOfCardEq (le_antisymm h₁ h₂)
  refine ⟨fun j => (e j).val, fun hz => ?_⟩
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hi : LinearIndependent R (fun j => c (e j)) := hs.comp e e.injective
  apply hx
  funext j
  refine Fintype.linearIndependent_iff.mp hi x ?_ j
  ext i : 1
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mulVec,
    dotProduct, minorMat, of_apply, c, mul_comm] using congrFun he i

omit [Fintype I] in
lemma det_ne_zero_of_independent {M : Matrix J J R}
    (h : LinearIndependent R (fun i => M i)) : M.det ≠ 0 := by
  intro hz
  obtain ⟨x,hx,he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
  apply hx
  ext j : 1
  refine Fintype.linearIndependent_iff.mp h x ?_ j
  ext i : 1
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    vecMul, dotProduct] using congrFun he i

end

variable {I J L : Type} [Fintype J]

def combine (b : J → I → Poly) : (J → Poly) →ₗ[Poly] (I → Poly) where
  toFun x := ∑ j, x j • b j
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' c x := by simp [mul_smul, Finset.smul_sum]

lemma combine_apply (b : J → I → Poly) (x : J → Poly) :
    combine b x = ∑ j, x j • b j := rfl

lemma combine_injective {b : J → I → Poly} (hb : LinearIndependent Poly b) :
    Function.Injective (combine b) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  exact funext (Fintype.linearIndependent_iff.mp hb x hx)

def restrictTests (f : L → Test I) (b : J → I → Poly) (l : L) : Test J :=
  (f l).comp (combine b)

def Stable {g : Poly} (D : Connection g (I → Poly)) (b : J → I → Poly)
    (C : Matrix J J Poly) : Prop := ∀ j, D.op (b j) = mix C b j

lemma Stable.combine_op {g : Poly} {D : Connection g (I → Poly)} {b : J → I → Poly}
    {C : Matrix J J Poly} (h : Stable D b C) (x : J → Poly) :
    D.op (combine b x) = combine b ((Connection.coordinates g Cᵀ).op x) := by
  simp only [combine_apply, map_sum, D.rule, h _, mix, Finset.smul_sum, smul_smul,
    coordinates_op, transpose_apply, add_smul, sum_smul, sum_add_distrib]
  congr 1
  rw [sum_comm]
  simp only [mul_comm]

end TruthMines.EFunctions
