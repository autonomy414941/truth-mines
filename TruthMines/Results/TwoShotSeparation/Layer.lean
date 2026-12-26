module

public import TruthMines.Results.TwoShotSeparation.Round

/-!
# Separating one global round from the recursive subproblem
-/

@[expose] public section

namespace TruthMines.Results.TwoShotSeparation

open TruthMines.Results.TwoShot

open Function
open scoped Classical

variable {P : Type}

namespace Bank

variable {L : Log P} {c : P} {l : List P} {a b : P → ℕ} {input out : P → Bool}

structure Field (L : Log P) (l : List P) (a b : P → ℕ) (input out : P → Bool) : Prop where
  run : ∀ p ∈ l, L.Did p (run p (input p) l) (a p) (b p) (out p)
  cover : ∀ p k x, L.At p k x → ∀ i, tag x = some i → i ∈ l →
    p ∈ l ∧ a p ≤ k ∧ k < b p

structure Layer (L : Log P) (c : P) (l : List P) (a b : P → ℕ) (v out : P → Bool) where
  side : P → Bool
  g : P → ℕ
  f : P → ℕ
  u : P → P → ℕ
  s : P → ℕ
  e : P → ℕ
  tr : ∀ p ∈ c :: l, Trace L c p l (a p) (b p) (v p) (out p)
    (side p) (g p) (f p) (u p) (s p) (e p)
  covers : ∀ p k x, L.At p k x → tag x = some c →
    p ∈ c :: l ∧ a p ≤ k ∧ k < b p

theorem peel (hc : c ∉ l) (hl : l.Nodup) (h : Field L (c :: l) a b input out) :
    ∃ (v : P → Bool) (m : P → ℕ), v c = input c ∧ Field L l a m input v ∧
      Nonempty (Layer L c l m b v out) := by
  let pre (p : P) := if p = c then (Tree.done (input p) : Code P) else run p (input p) l
  have hh (p : P) : ∃ v m, p ∈ c :: l →
      L.Part p tag (· ∈ l) (pre p) (a p) m v ∧
      L.Part p tag (atLevel c) (round c l p v) m (b p) (out p) := by
    by_cases hp : p ∈ c :: l
    · have h' : L.Part p tag (fun i => i ∈ l ∨ atLevel c i)
          ((pre p).bind (round c l p)) (a p) (b p) (out p) := by
        refine ⟨?_,fun t x ht i he hi =>
          (h.cover p t x ht i he (List.mem_cons.mpr (Or.symm hi))).2⟩
        have h₀ := h.run p hp
        rwa [run] at h₀
      have hu : (pre p).Uses tag (· ∈ l) := by
        unfold pre
        split
        · exact trivial
        · exact (run_cost _ _ hl).uses
      obtain ⟨v,m,hv⟩ := h'.split hu (fun _ => (round_cost _ _ _ hl).uses)
        (by simp [atLevel]; grind)
      exact ⟨v,m,fun _ => hv⟩
    · exact ⟨false,0,fun h => (hp h).elim⟩
  choose v m hm using hh
  have front := (hm c (by simp)).1.did
  simp only [pre,ite_true] at front
  refine ⟨v,m,front.ret.1.symm,⟨?_,?_⟩,?_⟩
  · intro p hp
    have ne : p ≠ c := by rintro rfl; contradiction
    simpa [pre,ne] using (hm p (List.mem_cons_of_mem _ hp)).1.did
  · intro p k x hk i he hi
    have hp := (h.cover p k x hk i he (List.mem_cons_of_mem _ hi)).1
    have hs := (hm p hp).1.own k x hk i he hi
    refine ⟨?_,hs⟩
    rcases List.mem_cons.mp hp with he | hp
    · subst p
      exact (front.ret.2 k hs.1 hs.2 _ hk).elim
    · exact hp
  · have H (p : P) : ∃ side g f u s e, p ∈ c :: l →
        Trace L c p l (m p) (b p) (v p) (out p) side g f u s e := by
      by_cases hp : p ∈ c :: l
      · obtain ⟨side,g,f,u,s,e,ht⟩ := round_spec hl (hm p hp).2.did
        exact ⟨side,g,f,u,s,e,fun _ => ht⟩
      · exact ⟨false,0,0,fun _ => 0,0,0,fun h => (hp h).elim⟩
    choose side g f u s e tr using H
    refine ⟨side,g,f,u,s,e,tr,?_⟩
    intro p k x hk he
    have hp := (h.cover p k x hk c he (by simp)).1
    exact ⟨hp,(hm p hp).2.own k x hk c he rfl⟩

end Bank

end TruthMines.Results.TwoShotSeparation
