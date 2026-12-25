module

public import TruthMines.Results.MultilinearStrength.TwoCuts

/-! A partition product in the existing coordinate definition has one of
the seven cuts. The lower bound therefore applies to ordinary partition rank. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Finset TruthMines.Core.Algebra TruthMines.Core.Algebra.PartitionRank
noncomputable section

variable {K I : Type} [Field K] [Fintype I]

private theorem masks : ∀ s : Finset (Fin 3), s.Nonempty →
    s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {0,1} ∨ s = {0,2} ∨ s = {1,2} ∨ s = univ := by
  decide

private def a (P : Piece 3 (Idx I) (Idx I) K) (i j k : Idx I) :=
  P.coeff (fun t => ![i,j,k] t.val)

private def b (P : Piece 3 (Idx I) (Idx I) K) (i j k l : Idx I) :=
  P.other (fun t => ![i,j,k] t.val) l

omit [Fintype I] in
private theorem split (P : Piece 3 (Idx I) (Idx I) K) (i j k l u v w r s t : Idx I)
    (ha : ∀ h ∈ P.mask, ![i,j,k] h = ![u,v,w] h)
    (hb : ∀ h ∉ P.mask, ![i,j,k] h = ![r,s,t] h) :
    P.entry ![i,j,k] l = a P u v w * b P r s t l := by
  unfold Piece.entry a b
  rw [show (fun h : ↥P.mask => ![i,j,k] h.val) = (fun h => ![u,v,w] h.val) from
      funext fun h => ha h h.property,
    show (fun h : {h // h ∉ P.mask} => ![i,j,k] h.val) = (fun h => ![r,s,t] h.val) from
      funext fun h => hb h h.property]

theorem piece_atom (P : Piece 3 (Idx I) (Idx I) K) : Atom (value P.entry) := by
  rcases masks P.mask P.active with h|h|h|h|h|h|h
  · apply atom_x _ (fun i => a P i i i) (fun j k l => b P j j k l)
    intro i j k l
    apply split <;> intro t ht <;> fin_cases t <;> simp [h] at ht ⊢
  · apply atom_y _ (fun j => a P j j j) (fun i k l => b P i i k l)
    intro i j k l
    apply split <;> intro t ht <;> fin_cases t <;> simp [h] at ht ⊢
  · apply atom_z _ (fun k => a P k k k) (fun i j l => b P i j j l)
    intro i j k l
    apply split <;> intro t ht <;> fin_cases t <;> simp [h] at ht ⊢
  · apply atom_xy _ (fun i j => a P i j j) (fun k l => b P k k k l)
    intro i j k l
    apply split <;> intro t ht <;> fin_cases t <;> simp [h] at ht ⊢
  · apply atom_xz _ (fun i k => a P i i k) (fun j l => b P j j j l)
    intro i j k l
    apply split <;> intro t ht <;> fin_cases t <;> simp [h] at ht ⊢
  · apply atom_xw _ (fun j k => a P j j k) (fun i l => b P i i i l)
    intro i j k l
    apply split <;> intro t ht <;> fin_cases t <;> simp [h] at ht ⊢
  apply atom_w _ (fun l => b P l l l l) (a P)
  intro i j k l
  apply split <;> intro t ht <;> fin_cases t <;> simp [h] at ht ⊢

theorem partition_lower [Infinite K] [NeZero (2 : K)] :
    25 * Fintype.card I ≤ 4 * PartitionRank.rank (table I K) := by
  obtain ⟨A,hA,P,hc,hP⟩ := attained (by decide : 0 < 3) (table I K)
  refine (atom_lower (fun i => value (P i).entry) (fun i => piece_atom (P i)) ?_).trans
    (Nat.mul_le_mul_left 4 hc)
  funext x y z w
  rw [← eval_table]
  unfold Represents at hP
  simp only [Finset.sum_apply,value,hP,mul_sum]
  rw [sum_comm (f := fun a i => ∑ j, ∑ k, ∑ l,
    coord x i * coord y j * coord z k * coord w l * (P a).entry ![i,j,k] l)]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_comm

end
end TruthMines.Results.MultilinearStrength
