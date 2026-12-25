module

public import TruthMines.Results.AperiodicReset.Region

/-!
# Short exit paths past an independent set

A shortest route never repeats a vertex. In each disjoint pair
of successive vertices before the exit, one vertex must be outside
a fixed independent set. This bounds all exit distances even after
the independent set has moved.
-/

@[expose] public section


open Finset TruthMines.Core.Automata

namespace TruthMines.Results.AperiodicReset

variable {Q α : Type*} [DecidableEq Q] {A : Automaton Q α} {U X S : Finset Q}


private lemma walk (R : Region A U) {x : Q} (hx : x ∈ U) :
    ∃ w : List α, A.eval x w ∉ U ∧
      (∀ i < w.length, A.eval x (w.take i) ∈ U) ∧
      Set.InjOn (fun i => A.eval x (w.take i)) ↑(range w.length) := by
  let L : Set ℕ := {n | ∃ w : List α, w.length = n ∧ A.eval x w ∉ U}
  obtain ⟨v,hv⟩ := R.exit x hx
  obtain ⟨w,hw,he⟩ := Nat.sInf_mem (show L.Nonempty from ⟨_,v,rfl,hv⟩)
  have short (v : List α) (h : A.eval x v ∉ U) : w.length ≤ v.length :=
    hw.le.trans (Nat.sInf_le (show v.length ∈ L from ⟨v,rfl,h⟩))
  refine ⟨w,he,?_,?_⟩
  · intro i hi
    by_contra hn
    have hu := short _ hn
    rw [List.length_take] at hu
    omega
  have wrong (i j : ℕ) (h : i < j) (hj : j < w.length)
      (heq : A.eval x (w.take i) = A.eval x (w.take j)) : False := by
    have hh := short (w.take i ++ w.drop j) (by
      rw [Automaton.eval_append,heq,← Automaton.eval_append,List.take_append_drop]
      exact he)
    rw [List.length_append,List.length_take,List.length_drop] at hh
    omega
  intro i hi j hj hij
  rcases lt_trichotomy i j with hl|hl|hl
  · exact (wrong _ _ hl (mem_range.mp hj) hij).elim
  · exact hl
  exact (wrong _ _ hl (mem_range.mp hi) hij.symm).elim

lemma distance (R : Region A U) (hX : Independent A X) {x : Q} (hx : x ∈ U) :
    ∃ w : List α, w.length ≤ 2*#(U \ X)+1 ∧ A.eval x w ∉ U := by
  obtain ⟨w,he,hu,hi⟩ := walk R hx
  let p (i : ℕ) := A.eval x (w.take i)
  let f (i : ℕ) := if p (2*i) ∈ X then 2*i+1 else 2*i
  have pos (i : ℕ) : 2*i ≤ f i ∧ f i ≤ 2*i+1 := by unfold f; split <;> omega
  have hf (i : ℕ) (h : i ∈ range (w.length/2)) : f i ∈ range w.length := by
    have := pos i
    rw [mem_range] at h ⊢
    omega
  have hs : Set.MapsTo (fun i => p (f i)) ↑(range (w.length/2)) ↑(U \ X) := by
    intro i hi'
    refine mem_sdiff.mpr ⟨hu _ (mem_range.mp (hf _ hi')),?_⟩
    have hit := mem_range.mp hi'
    have hlt : 2*i+1 < w.length := by omega
    change p (f i) ∉ X
    by_cases h : p (2*i) ∈ X
    · rw [show f i = 2*i+1 by simp [f,h]]
      have hp : p (2*i+1) = A.step (p (2*i)) (w.get ⟨2*i,by omega⟩) := by
        unfold p
        rw [List.take_succ_eq_append_getElem (show 2*i < w.length by omega),
          Automaton.eval_append,Automaton.eval_singleton]
        rfl
      intro hh
      have hh' : p (2*i+1) = p (2*i) :=
        hp.trans (hX _ h _ (hp ▸ hh))
      have ht := hi (mem_range.mpr hlt) (mem_range.mpr (show 2*i < w.length by omega)) hh'
      omega
    rwa [show f i = 2*i by simp [f,h]]
  have hin : Set.InjOn (fun i => p (f i)) ↑(range (w.length/2)) := by
    intro i h j k hh
    have ht := hi (hf i h) (hf j k) hh
    have := pos i
    have := pos j
    omega
  have hc := card_le_card_of_injOn _ hs hin
  rw [card_range] at hc
  exact ⟨w,by omega,he⟩

lemma advance (R : Region A U) (hX : Independent A X) (hS : S ⊆ U) (hne : S.Nonempty) :
    ∃ w : List α, w.length ≤ min (#U - #S + 1) (2*#(U \ X)+1) ∧
      #(remain A U S w) < #S := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨v,hv,he⟩ := distance R hX (hS hx)
  obtain ⟨w,hw,y,hy,hy'⟩ := A.exit_path S U hS ⟨x,hx,v,he⟩
  by_cases h : w.length ≤ v.length
  · exact ⟨w,by omega,decrease A U hy (.inl hy')⟩
  exact ⟨v,by omega,decrease A U hx (.inl he)⟩

end TruthMines.Results.AperiodicReset
