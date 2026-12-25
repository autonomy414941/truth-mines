module

public import TruthMines.Results.Nonrobust.Play

/-!
# Agreement and participating validity for every finite schedule
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

namespace Mixed
variable {l w : List Actor} {p q a b : Actor} {u : Actor → Bool} {v : Bool → Bool} {d : Bool}

theorem replay (h : ∀ w : List Actor, w <+: l → Firsts w u v a b) :
    protocol.run u l = model u v a b l := by
  induction l using List.reverseRecOn with
  | nil => exact (empty ..).symm
  | append_singleton l p ih =>
    have h' : ∀ w : List Actor, w <+: l → Firsts w u v a b :=
      fun w hw => h w (hw.trans (List.prefix_append ..))
    unfold System.run
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,← System.run,ih h']
    exact same_pc (h' _ (List.prefix_refl _)) (h _ (List.prefix_refl _))

theorem final_code (k : ℕ) :
    next p (code u v a b p k) = .done d ↔ 9 ≤ k ∧ d = v a.win := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => simp [code,next]
  | k+9 => simp [code,next,eq_comm]

theorem outcome (h : ∀ w : List Actor, w <+: l → Firsts w u v a b) :
    protocol.Decided (protocol.run u l) p d ↔ 9 ≤ l.count p ∧ d = v a.win := by
  rw [replay h]
  exact final_code _

theorem participated (hp : protocol.Decided (protocol.run u l) p d) :
    ∃ q ∈ l, u q = d := by
  obtain ⟨v,a,b,h⟩ := predict l u
  obtain ⟨hc,rfl⟩ := (outcome h).mp hp
  have hs := h l (List.prefix_refl _)
  have ha := winner (p := p) (by omega) hs
  obtain ⟨j,hj,he⟩ := hs.vote a.win ⟨a.rest,show 0 < l.count a by omega⟩
  exact ⟨_,List.count_pos_iff.mp hj,he⟩

theorem solves : protocol.Solves := by
  refine ⟨live,?_,?_⟩
  · intro u l p d hp
    obtain ⟨q,_,hq⟩ := participated hp
    exact ⟨q,hq⟩
  · intro u l p q d e hp hq
    obtain ⟨v,a,b,h⟩ := predict l u
    exact ((outcome h).mp hp).2.trans ((outcome h).mp hq).2.symm

end Mixed

end TruthMines.Results.Nonrobust
