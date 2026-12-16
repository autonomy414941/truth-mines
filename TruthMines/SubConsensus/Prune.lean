module

public import TruthMines.SubConsensus.Depth
public import TruthMines.SubConsensus.Critical

/-!
# Compiling the reachable part of an arbitrary binary protocol
-/

@[expose] public section

namespace TruthMines.SubConsensus

open Function
open scoped Classical
open TwoShot

namespace System

variable {P S : Type} {K : Kit}
  {M : System P K S Bool} {x : World P K S} {y : Config P K Bool}
  {n : ℕ} {p : P} {d : Bool}

/-- The extra false leaf can only occur off the execution tree. -/
def cut (M : System P K S Bool) (p : P) (s : S) : ℕ → Tree P K Bool
  | 0 => match M.next p s with
    | .done d => .done d
    | .ask .. => .done false
  | n+1 => match M.next p s with
    | .done d => .done d
    | .ask c f => .ask c fun r => M.cut p (f r) n

theorem short (M : System P K S Bool) (p : P) (s : S) (n : ℕ) :
    (M.cut p s n).Short n := by
  induction n generalizing s with
  | zero => rw [cut]; split <;> exact trivial
  | succ n ih =>
    rw [cut]
    split
    · exact trivial
    · exact ⟨n,by omega,fun _ => ih _⟩

def compiled (M : System P K S Bool) (n : ℕ) : Protocol P K :=
  ⟨M.mem,fun i d => M.cut i (M.start i d) n⟩

structure Matches (M : System P K S Bool) (x : World P K S) (y : Config P K Bool) : Prop where
  mem : x.mem = y.mem
  code : ∃ n, M.Depth x n ∧ ∀ p, ∃ k ≥ n, y.pc p = M.cut p (x.pc p) k

theorem Matches.view (h : Matches M x y) (e : y.pc p = .done d) : M.Decided x p d := by
  obtain ⟨n,hn,hs⟩ := h.code
  obtain ⟨k,hk,hp⟩ := hs p
  cases hw : M.next p (x.pc p) with
  | done b =>
    have hd : y.pc p = .done b := by rw [hp]; cases k <;> simp [cut,hw]
    unfold Decided; rw [hw,Tree.done.inj (hd.symm.trans e)]
  | ask c f =>
    obtain ⟨j,hj,_⟩ := hn.next (p := p) (by intro a; simp [Decided,hw])
    cases k with
    | zero => omega
    | succ k => simp [hp,cut,hw] at e

theorem Matches.step (h : Matches M x y) (p : P) : Matches M (M.step x p) (y.move p) := by
  have hm := h.mem
  obtain ⟨n,hn,hs⟩ := h.code
  obtain ⟨k,hk,hp⟩ := hs p
  cases hw : M.next p (x.pc p) with
  | done b =>
    have hd : y.pc p = .done b := by rw [hp]; cases k <;> simp [cut,hw]
    rwa [stopped (show M.Decided x p b from hw),Config.frozen hd]
  | ask c f =>
    obtain ⟨j,hj,hj'⟩ := hn.next (p := p) (by intro a; simp [Decided,hw])
    cases k with
    | zero => omega
    | succ k =>
      have hd : y.pc p = .ask c (fun r => M.cut p (f r) k) := by simp [hp,cut,hw]
      refine ⟨?_,j,hj',?_⟩
      · rw [Config.moved hd]; simp only [System.step,hw,hm]
      intro q
      by_cases e : q = p
      · subst q
        refine ⟨k,by omega,?_⟩
        rw [Config.moved hd]
        simp only [System.step,hw,hm,update_self]
      · rw [M.other _ e,Config.other e]
        obtain ⟨v,hv,he⟩ := hs q
        exact ⟨v,hj.le.trans hv,he⟩

/-- A common cutoff suffices for all binary inputs. -/
theorem Solves.compile [Fintype P] (h : M.Solves) : ∃ n, Consensus (M.compiled n) := by
  choose r hr using h.live.depth
  let n := ∑ u, r u
  have cap (u : P → Bool) : r u ≤ n :=
    Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have link (u : P → Bool) (l : List P) :
      Matches M (M.run u l) (((M.compiled n).start u).run l) := by
    induction l using List.reverseRecOn with
    | nil => exact ⟨rfl,r u,hr u,fun _ => ⟨n,cap u,rfl⟩⟩
    | append_singleton l p ih =>
      rw [run,List.foldl_append,Config.run_append]
      exact ih.step p
  refine ⟨n,⟨n,fun u p => M.short p (M.start p (u p)) n⟩,?_,?_⟩
  · intro u l p q d e hd he
    exact h.agree u l p q d e ((link u l).view hd) ((link u l).view he)
  · rintro u d ⟨l,p,hd⟩
    exact h.valid u l p d ((link u l).view hd)

end System

end TruthMines.SubConsensus
