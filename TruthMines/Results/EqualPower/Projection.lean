module

public import TruthMines.Results.EqualPower.Statement
public import TruthMines.Results.SubConsensus.Power

/-!
# Restricting ordinary systems to two processes
-/

@[expose] public section

namespace TruthMines.Results.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

variable {T : Object} {P I K V : Type} {i : I}


variable {S D : Type} {L : Kit}

def history (s : ℕ → P) : ℕ → List P
  | 0 => []
  | n+1 => history s n ++ [s n]

theorem live_iff (M : System P L S D) :
    M.WaitFree ↔ ∀ (u : P → D) (s : ℕ → P) (p : P),
      (∀ n, ∃ t ≥ n, s t = p) → ∃ t d, M.Decided (M.run u (history s t)) p d := by
  constructor
  · intro h u s p hp
    apply h u s (fun t => M.run u (history s t)) rfl _ p hp
    intro t; simp only [history,System.run,List.foldl_append,List.foldl_cons,List.foldl_nil]
  · intro h u s x he ht p hp
    obtain ⟨t,d,hd⟩ := h u s p hp
    have e : x t = M.run u (history s t) := by
      clear hd
      induction t with
      | zero => exact he
      | succ k ih => rw [ht,ih,history]; simp only [System.run,List.foldl_append]; rfl
    exact ⟨t,d,by rwa [e]⟩

namespace Narrow

variable (j : Bool ↪ P)

def translate : Instruction P L S Bool → Instruction Bool L S Bool
  | .done d => .done d
  | .ask .read f => .ask .read f
  | .ask (.write k v) f => .ask (.write k v) f
  | .ask (.use i a) f => .ask (.use i a) f
  | .ask (.post ..) _ => .done false

def mem (x : Memory P L) : Memory Bool L := ⟨x.cells,x.regs,fun _ => []⟩

def narrow (M : System P L S Bool) : System Bool L S Bool :=
  ⟨mem M.mem,M.start ∘ j,fun p a => translate (M.next (j p) a)⟩

def world (x : World P L S) : World Bool L S := ⟨mem x.mem,x.pc ∘ j⟩

noncomputable def extend (u : Bool → Bool) (p : P) := if p = j true then u true else u false

theorem at_j (u : Bool → Bool) (p : Bool) : extend j u (j p) = u p := by
  cases p <;> simp [extend]

theorem inputs (u : Bool → Bool) (p : P) : ∃ q, u q = extend j u p := by
  unfold extend; split <;> exact ⟨_,rfl⟩

variable {M : System P L S Bool}

theorem changed (x : P → S) (p : Bool) (v : S) :
    @update Bool (fun _ => S) (Classical.typeDecidableEq Bool) (x ∘ j) p v =
      (@update P (fun _ => S) (Classical.typeDecidableEq P) x (j p) v) ∘ j := by
  funext q
  by_cases e : q = p
  · subst q; simp only [comp_apply,update_self]
  · simp only [comp_apply]
    exact (@update_of_ne Bool _ (Classical.typeDecidableEq Bool) _ _ e _ _).trans
      (@update_of_ne P _ (Classical.typeDecidableEq P) _ _ (j.injective.ne e) _ _).symm

theorem next (ho : M.Ordinary) (u : P → Bool) (l : List P) (p : Bool) :
    (narrow j M).step (world j (M.run u l)) p = world j (M.step (M.run u l) (j p)) := by
  cases e : M.next (j p) ((M.run u l).pc (j p)) with
  | done b => simp only [narrow,world,System.step,comp_apply,e,translate]
  | ask c f =>
    cases c with
    | post q v => exact (ho _ _ _ _ _ _ e).elim
    | read | write | use =>
      simp only [narrow,world,System.step,comp_apply,e,translate,Call.eval,mem]
      congr 1
      exact changed j _ _ _

theorem link (ho : M.Ordinary) (u : Bool → Bool) (l : List Bool) :
    (narrow j M).run u l = world j (M.run (extend j u) (l.map j)) := by
  induction l using List.reverseRecOn with
  | nil =>
    simp only [System.run,List.map_nil,List.foldl_nil,System.init,narrow,world,comp_apply]
    congr 1; funext p; simp [at_j]
  | append_singleton l p ih =>
    rw [List.map_append,List.map_singleton]
    have h := next j ho (extend j u) (l.map j) p
    rw [← ih] at h
    simpa only [System.run,List.foldl_append,List.foldl_cons,List.foldl_nil] using h

theorem decide_iff (ho : M.Ordinary) (u : Bool → Bool) (l : List Bool) (p d : Bool) :
    (narrow j M).Decided ((narrow j M).run u l) p d ↔
    M.Decided (M.run (extend j u) (l.map j)) (j p) d := by
  rw [link j ho]
  simp only [System.Decided,narrow,world,comp_apply]
  cases e : M.next (j p) ((M.run (extend j u) (l.map j)).pc (j p)) with
  | done b => simp [translate]
  | ask c f =>
    cases c with
    | post => exact (ho _ _ _ _ _ _ e).elim
    | read | write | use => simp [translate]

theorem reduce (ho : M.Ordinary) (h : M.Solves) : (narrow j M).Solves := by
  refine ⟨(live_iff _).mpr ?_,?_,?_⟩
  · intro u s p hp
    have often : ∀ n, ∃ t ≥ n, (j ∘ s) t = j p := by
      intro n
      obtain ⟨t,ht,he⟩ := hp n
      exact ⟨t,ht,congrArg j he⟩
    obtain ⟨t,d,hd⟩ := (live_iff M).mp h.live (extend j u) _ _ often
    have he : (history s t).map j = history (j ∘ s) t := by
      clear hd
      induction t with
      | zero => rfl
      | succ k ih => simp [history,ih]
    exact ⟨t,d,(decide_iff j ho u _ _ _).mpr (by rwa [he])⟩
  · intro u l p d hd
    obtain ⟨i,hi⟩ := h.valid _ _ _ _ ((decide_iff j ho u l p d).mp hd)
    obtain ⟨q,hq⟩ := inputs j u i
    exact ⟨q,hq.trans hi⟩
  · intro u l p q d e hd he
    exact h.agree _ _ _ _ _ _ ((decide_iff j ho u l p d).mp hd) ((decide_iff j ho u l q e).mp he)

end Narrow

end TruthMines.Results.EqualPower
