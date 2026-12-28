module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Basic

/-! # A real traversal key lists a specified number of target marks -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- A finite set with an injective key admits an enumeration of
as many increasing targets as are needed. -/
theorem exists_monotone_target_enumeration {X : Type*} (T : Finset X) (K : X → ℝ)
    (hK : Set.InjOn K (T : Set X)) (N : ℕ) (hN : N+1≤T.card) :
    ∃ A : ℕ → X,(∀ i≤N,A i∈T) ∧ ∀ i j : ℕ,i<j → j≤N → K (A i)<K (A j) := by
  classical
  obtain ⟨U,hUT,hU⟩ := Finset.exists_subset_card_eq hN
  let Q := U.image K
  have hQ : Q.card=N+1 := (Finset.card_image_of_injOn (fun _ ha _ hb hh =>
    hK (hUT ha) (hUT hb) hh)).trans hU
  let e := Q.orderEmbOfFin hQ
  have he (i : Fin (N+1)) : ∃ x∈U,K x=e i := Finset.mem_image.mp (Q.orderEmbOfFin_mem hQ i)
  let p (i : Fin (N+1)) : X := Classical.choose (he i)
  have hp (i : Fin (N+1)) : p i∈T ∧ K (p i)=e i :=
    ⟨hUT (Classical.choose_spec (he i)).1,(Classical.choose_spec (he i)).2⟩
  let A (i : ℕ) := if h : i≤N then p ⟨i,Nat.lt_succ_of_le h⟩ else p 0
  refine ⟨A,?_,?_⟩
  · intro i hi
    simpa only [A,dite_eq_left hi] using (hp ⟨i,Nat.lt_succ_of_le hi⟩).1
  · intro i j hij hj
    have hi := hij.le.trans hj
    rw [show A i=p ⟨i,Nat.lt_succ_of_le hi⟩ by simp only [A,dite_eq_left hi],
      show A j=p ⟨j,Nat.lt_succ_of_le hj⟩ by simp only [A,dite_eq_left hj],(hp _).2,(hp _).2]
    exact e.strictMono hij

end TruthMines.FewDistances.ThreeDistance64
