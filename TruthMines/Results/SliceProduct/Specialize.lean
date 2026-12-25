module

public import TruthMines.Results.SliceProduct.BaseChange
public import Mathlib.RingTheory.Nullstellensatz

/-! Specialize a vanishing product of subspaces from an arbitrary extension
to an algebraic closure, preserving dimensions using dual coordinates. -/

@[expose] public section

namespace TruthMines.Results.SliceProduct
open Finset Module Core.Algebra.SliceRank MvPolynomial
noncomputable section

private theorem specialize (K E : Type) [Field K] [Field E] [Algebra K E] [IsAlgClosed E]
    {L σ : Type} [Field L] [Algebra K L] [Finite σ] (x : σ → L) :
    ∃ y : σ → E, ∀ P : MvPolynomial σ K, aeval x P = 0 → aeval y P = 0 := by
  obtain ⟨M,hm,hk⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top (aeval (R := K) x))
  obtain ⟨y,hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal E hm
  rw [hy] at hk
  exact ⟨y,fun P hp => (mem_vanishingIdeal_singleton_iff _ _).mp (hk (RingHom.mem_ker.mpr hp))⟩

variable {K E L S I : Type} [Field K] [Field E] [Field L] [Fintype I]

private theorem dual (U : Submodule L (I → L)) :
    ∃ w : Fin (finrank L U) → I → L, ∀ j k,
      ∑ a, (finBasis L U j).val a * w k a = if j = k then 1 else 0 := by
  classical
  obtain ⟨g,hg⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  let f := (finBasis L U).equivFun.toLinearMap.comp g
  refine ⟨fun k a => f (fun i => if a = i then 1 else 0) k,fun j k => ?_⟩
  have he : f (finBasis L U j).val k = if j = k then 1 else 0 := by
    have hh := DFunLike.congr_fun hg (finBasis L U j)
    change g (finBasis L U j).val = finBasis L U j at hh
    exact (congrArg (fun u => (finBasis L U).equivFun u k) hh).trans
      ((finBasis L U).equivFun_self j k)
  rw [pi_eq_sum_univ (finBasis L U j).val,map_sum,Finset.sum_apply] at he
  simpa only [map_smul,Pi.smul_apply,smul_eq_mul] using he

private theorem dual_independent {J : Type} [Fintype J] [DecidableEq J] (v w : J → I → E)
    (hw : ∀ j k, ∑ a, v j a * w k a = if j = k then 1 else 0) : LinearIndependent E v := by
  refine Fintype.linearIndependent_iff.mpr fun c hc k => ?_
  have h : ∑ a, (∑ j, c j • v j) a * w k a = 0 := by rw [hc]; simp
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc] at h
  rw [sum_comm] at h
  simpa only [← mul_sum,hw,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using h

variable [Fintype S] [DecidableEq S] [Nonempty S]

theorem closed_le (E L : Type) [Field E] [Field L] [Algebra K E] [Algebra K L] [IsAlgClosed E]
    (T : (S → I) → K) : sliceRank (change E T) ≤ sliceRank (change L T) := by
  obtain ⟨U,hu,hc⟩ := optimal (change L T)
  let V (i) := Fin (finrank L (U i))
  choose w hw using fun i => dual (U i)
  let σ := Σ i, V i × I × Bool
  let x : σ → L := fun ⟨i,j,a,b⟩ => if b then w i j a else (finBasis L (U i) j).val a
  obtain ⟨y,hy⟩ := specialize K E x
  let v (i) (j : V i) (a : I) := y ⟨i,j,a,false⟩
  have hi (i) : LinearIndependent E (v i) := by
    apply dual_independent (v i) (fun k a => y ⟨i,k,a,true⟩)
    intro j k
    have h := hy ((∑ a : I, X ⟨i,j,a,false⟩ * X ⟨i,k,a,true⟩) -
      (if j = k then 1 else 0)) (by by_cases h : j = k <;> simp [x,hw,h])
    by_cases hj : j = k <;> simpa [sub_eq_zero,v,hj] using h
  have hz (f : ∀ i, V i) : form (change E T) (fun i => v i (f i)) = 0 := by
    have h₀ := hu (fun i => (finBasis L (U i) (f i)).val)
      (fun i => (finBasis L (U i) (f i)).property)
    have h := hy (∑ j : S → I, C (T j) * ∏ i, X ⟨i,f i,j i,false⟩)
      (by simpa [x,form,change] using h₀)
    simpa [form,change,v] using h
  refine sliceRank_le ⟨_,span_zero (change E T) V v hz,le_trans ?_ hc⟩
  apply sum_le_sum
  intro i _
  rw [finrank_span_eq_card (hi i)]
  simp [V]

end
end TruthMines.Results.SliceProduct
