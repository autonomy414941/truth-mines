module

public import TruthMines.Results.AperiodicReset.Region

/-!
# Compressing an occupied edge by repeating its label

If a letter moves at most m states in the region, each trajectory
remaining there for m steps has already reached a fixed point. Thus
we can remove all moved positions at once, or merge two endpoints
of an occupied edge at cost at most m.
-/

@[expose] public section


open Finset TruthMines.Core.Automata

namespace TruthMines.Results.AperiodicReset

variable {Q α : Type*} [DecidableEq Q] {A : Automaton Q α} {U X S : Finset Q}

def moved (A : Automaton Q α) (U : Finset Q) (a : α) : Finset Q :=
  U.filter fun x => A.step x a ≠ x

omit [DecidableEq Q] in
private lemma stationary (A : Automaton Q α) (a : α) (x : Q) (hx : A.step x a = x)
    (k : ℕ) : A.eval x (List.replicate k a) = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,Automaton.eval_cons,hx,ih]

lemma fixed_after (R : Region A U) (ha : AcyclicLetters A) (a : α) (x : Q) {m : ℕ}
    (hm : #(moved A U a) ≤ m) (hu : A.eval x (List.replicate m a) ∈ U) :
    A.step (A.eval x (List.replicate m a)) a = A.eval x (List.replicate m a) := by
  let f (i : ℕ) := A.eval x (List.replicate i a)
  have he (i j : ℕ) (h : i ≤ j) : A.eval (f i) (List.replicate (j-i) a) = f j := by
    unfold f
    rw [← Automaton.eval_append,← List.replicate_add,Nat.add_sub_of_le h]
  by_contra hn
  have hf (i : ℕ) (hi : i ≤ m) : A.step (f i) a ≠ f i := by
    intro hi'
    have h := (he i m hi).symm.trans (stationary A a _ hi' (m-i))
    apply hn
    change A.step (f m) a = f m
    rwa [h]
  have hs : Set.MapsTo f ↑(range (m+1)) ↑(moved A U a) := by
    intro i hi
    have him := Nat.le_of_lt_succ (mem_range.mp hi)
    refine mem_filter.mpr ⟨?_,hf i him⟩
    by_contra hnu
    exact R.closed _ hnu _ ((he i m him).symm ▸ (show f m ∈ U from hu))
  have contra (i j : ℕ) (hi : i ≤ m) (h : i < j) (hij : f i = f j) : False :=
    hf i hi (ha a _ (j-i) (by omega) ((he i j h.le).trans hij.symm))
  have ht : Set.InjOn f ↑(range (m+1)) := by
    intro i hi j hj hij
    rcases lt_trichotomy i j with hl|hl|hl
    · exact (contra _ _ (Nat.le_of_lt_succ (mem_range.mp hi)) hl hij).elim
    · exact hl
    exact (contra _ _ (Nat.le_of_lt_succ (mem_range.mp hj)) hl hij.symm).elim
  have hh := card_le_card_of_injOn f hs ht
  rw [card_range] at hh
  omega

lemma seed (R : Region A U) (ha : AcyclicLetters A) :
    ∃ (m : ℕ) (w : List α), w.length = m ∧ #(remain A U U w) + m ≤ #U ∧
      ∀ a, #(moved A U a) ≤ m := by
  classical
  let P (k : ℕ) := k = 0 ∨ ∃ a, #(moved A U a) = k
  let m := Nat.findGreatest P #U
  have h (a : α) : #(moved A U a) ≤ m :=
    Nat.le_findGreatest (show #(moved A U a) ≤ #U from card_filter_le ..)
      (show P _ from .inr ⟨a,rfl⟩)
  have hp : P m := Nat.findGreatest_spec (Nat.zero_le _) (show P 0 from .inl rfl)
  rcases hp with he|⟨a,he⟩
  · exact ⟨m,[],by simpa using he.symm,by simpa [he] using remain_card A U U [],h⟩
  let w := List.replicate m a
  have hsub : remain A U U w ⊆ U \ moved A U a := by
    intro y hy
    obtain ⟨hz,hu⟩ := mem_inter.mp hy
    obtain ⟨x,_,rfl⟩ := A.mem_image.mp hz
    exact mem_sdiff.mpr ⟨hu,fun hf => (mem_filter.mp hf).2 (fixed_after R ha a x (h a) hu)⟩
  have hc := card_sdiff_add_card_eq_card (show moved A U a ⊆ U from filter_subset ..)
  have hl := card_le_card hsub
  exact ⟨m,w,List.length_replicate,by omega,h⟩

lemma occupied_edge (R : Region A U) (ha : AcyclicLetters A) {m : ℕ}
    (hm : ∀ a, #(moved A U a) ≤ m) (hn : ¬Independent A S) :
    ∃ w : List α, w.length = m ∧ #(remain A U S w) < #S := by
  unfold Independent at hn
  push Not at hn
  obtain ⟨x,hx,a,hy,hne⟩ := hn
  let w := List.replicate m a
  refine ⟨w,List.length_replicate,decrease A U hx ?_⟩
  by_cases hu : A.eval x w ∈ U
  · refine .inr ⟨_,hy,hne,?_⟩
    have he := fixed_after R ha a x (hm a) hu
    change A.eval x (a :: w) = A.eval x w
    have hh : a :: w = w ++ [a] := by
      unfold w
      rw [← List.replicate_succ,List.replicate_add]
      rfl
    rw [hh,Automaton.eval_append,Automaton.eval_singleton]
    exact he
  exact .inl hu

end TruthMines.Results.AperiodicReset
