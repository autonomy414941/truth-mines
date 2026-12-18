module

public import TruthMines.EqualPower.NoConsensus
public import TruthMines.EqualPower.Promote

/-!
# The entire set agreement power of both types
-/

@[expose] public section

namespace TruthMines.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

variable {T : Object} {P I K V : Type} {i : I}


/-- Existence of an algorithm for every input alphabet, with at most
`k` distinct decisions in each finite prefix. Ordinary systems use just
registers (with snapshots) and their designated object instances. -/
def Can (T : Object) (P : Type) (k : ℕ) :=
  ∀ D : Type, ∃ (I K V S : Type) (M : System P (kit T I K V) S D),
    M.Ordinary ∧ M.WaitFree ∧ M.Valid ∧
    ∀ u l, ∃ s : Finset D, s.card ≤ k ∧ ∀ p d, M.Decided (M.run u l) p d → d ∈ s

structure Profile (T : Object) : Prop where
  finite : Finite T.State ∧ Finite T.Op ∧ Finite T.Reply
  numbers : ∀ (P : Type) [Fintype P] [Nonempty P] (k : ℕ), 0 < k →
    (Can T P k ↔ Subsingleton P ∨ 2 ≤ k)

theorem one [Subsingleton P] {k : ℕ} (hk : 0 < k) : Can T P k := by
  intro D
  let M : System P (kit T Empty Unit Unit) D D :=
    ⟨⟨fun i => Empty.elim i,fun _ => (),fun _ => []⟩,fun _ d => d,fun _ d => .done d⟩
  have hr (u : P → D) (l : List P) : (M.run u l).pc = u := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l p ih =>
      rw [System.run,List.foldl_append]; exact ih
  have val (u : P → D) (l : List P) (p : P) (d : D)
      (hd : M.Decided (M.run u l) p d) : u p = d :=
    (congrFun (hr u l).symm p).trans (Instruction.done.inj hd)
  refine ⟨_,_,_,_,M,?_,?_,fun u l p d hd => ⟨p,val u l p d hd⟩,?_⟩
  · intro u l p q v f h; cases h
  · intro u s x he ht p hp
    exact ⟨0,u p,by rw [he]; rfl⟩
  · intro u l
    by_cases h : Nonempty P
    · obtain ⟨p⟩ := h
      exact ⟨{u p},by simp; omega,fun q d hd => by
        rw [← val u l q d hd,Subsingleton.elim q p]; simp⟩
    · exact ⟨∅,by simp,fun p => (h ⟨p⟩).elim⟩

theorem two {D S : Type} {k : ℕ} (hk : 2 ≤ k) (M : System P (kit T I K V) S D)
    (h : M.SolvesTwo) : M.Ordinary ∧ M.WaitFree ∧ M.Valid ∧
    ∀ u l, ∃ s : Finset D, s.card ≤ k ∧ ∀ p d, M.Decided (M.run u l) p d → d ∈ s := by
  refine ⟨h.ordinary,h.live,h.valid,?_⟩
  intro u l
  obtain ⟨a,b,ho⟩ := h.agree u l
  refine ⟨{a,b},le_trans (Finset.card_insert_le _ _) (by simpa using hk),?_⟩
  intro p d hd
  simpa only [Finset.mem_insert,Finset.mem_singleton] using ho p d hd

theorem necessary [Nontrivial P] {k : ℕ} (h : Can T P k)
    (hn : ∀ (I K V S : Type) (M : System P (kit T I K V) S Bool),
      M.Ordinary → ¬M.Solves) : 2 ≤ k := by
  by_contra bad
  obtain ⟨I,K,V,S,M,ho,hl,hv,ha⟩ := h Bool
  apply hn I K V S M ho
  refine ⟨hl,hv,?_⟩
  intro u l p q d e hd he
  obtain ⟨s,hk,h⟩ := ha u l
  exact Finset.card_le_one.mp (show s.card ≤ 1 by omega) d (h _ _ hd) e (h _ _ he)

/-- Both objects have profile (1, infinity, infinity, ...). -/
theorem profiles : Profile device ∧ Profile product := by
  refine ⟨⟨SubConsensus.power.1,?_⟩,
    ⟨⟨inferInstanceAs (Finite Cell),inferInstanceAs (Finite Command),
      inferInstanceAs (Finite Letter)⟩,?_⟩⟩
  · intro P _ _ k hk
    constructor
    · intro h
      rcases subsingleton_or_nontrivial P with hs | hn
      · exact .inl hs
      · exact .inr (necessary h (fun I K V S M _ => SubConsensus.power.2.2.1 P I K V S M))
    · rintro (hs | h)
      · exact one hk
      · exact fun D => ⟨_,_,_,_,Reduce.algorithm P D,two h _ Reduce.solves⟩
  · intro P _ _ k hk
    constructor
    · intro h
      rcases subsingleton_or_nontrivial P with hs | hn
      · exact .inl hs
      · obtain ⟨p,q,ne⟩ := exists_pair_ne P
        let j : Bool ↪ P := ⟨fun b => if b then p else q,by
          rintro (_|_) (_|_) <;> simp [ne,ne.symm]⟩
        exact .inr (necessary h (fun _ _ _ _ M ho sol =>
          Joint.noSystem _ (Narrow.reduce j ho sol)))
    · rintro (hs | h)
      · exact one hk
      · exact fun D => ⟨_,_,_,_,Promote.up (Reduce.algorithm P D),
          two h _ (Promote.solves _ Reduce.solves)⟩

end TruthMines.EqualPower
