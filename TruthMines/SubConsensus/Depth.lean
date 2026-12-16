module

public import TruthMines.SubConsensus.System

/-!
# An actual execution bound from finite branching
-/

@[expose] public section

namespace TruthMines.SubConsensus

open Function
open scoped Classical
open TwoShot

variable {P S D : Type} {K : Kit}

namespace System

variable {M : System P K S D} {x : World P K S} {n : ℕ}

/-- A bound on active steps starting here. Inactive actors may stutter. -/
inductive Depth (M : System P K S D) : World P K S → ℕ → Prop
  | mk {x : World P K S} {n : ℕ} (r : P → ℕ)
      (dec : ∀ p, M.Active x p → r p < n)
      (h : ∀ p, M.Active x p → Depth M (M.step x p) (r p)) : Depth M x n

theorem Depth.next (h : M.Depth x n) {p : P} (ha : M.Active x p) :
    ∃ k < n, M.Depth (M.step x p) k := by
  cases h with | mk r dec he => exact ⟨r p,dec p ha,he p ha⟩

variable [Fintype P]

private theorem unbounded (h : ¬∃ n, M.Depth x n) :
    ∃ p, M.Active x p ∧ ¬∃ n, M.Depth (M.step x p) n := by
  by_contra e
  have aux (p : P) : ∃ n, M.Active x p → M.Depth (M.step x p) n := by
    by_cases hp : M.Active x p
    · have h' : ∃ n, M.Depth (M.step x p) n := by_contra fun hn => e ⟨p,hp,hn⟩
      obtain ⟨n,hn⟩ := h'
      exact ⟨n,fun _ => hn⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose r hr using aux
  apply h
  refine ⟨(∑ p, r p) + 1,.mk r (fun p _ => ?_) hr⟩
  exact Nat.lt_succ_of_le (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ _))

private theorem often (s : ℕ → P) : ∃ p, ∀ n, ∃ t ≥ n, s t = p := by
  by_contra! h
  choose r hr using h
  exact hr _ _ (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (s (∑ p, r p)))) rfl

theorem WaitFree.depth (h : M.WaitFree) (u : P → D) : ∃ n, M.Depth (M.init u) n := by
  by_contra bad
  let T := {x : World P K S // ¬∃ n, M.Depth x n}
  choose s hs using fun x : T => unbounded x.property
  let f (x : T) : T := ⟨M.step x.val (s x),(hs x).2⟩
  let r (n : ℕ) := f^[n] (⟨M.init u,bad⟩ : T)
  have he (n : ℕ) : (r (n+1)).val = M.step (r n).val (s (r n)) := by
    unfold r
    rw [iterate_succ_apply']
  obtain ⟨p,hp⟩ := often (fun n => s (r n))
  obtain ⟨n,d,hd⟩ := h u _ (fun n => (r n).val) rfl he p hp
  obtain ⟨t,ht,eq⟩ := hp n
  have ended : M.Decided (r t).val p d := by
    clear eq
    induction t,ht using Nat.le_induction with
    | base => exact hd
    | succ k _ ih =>
      rw [he]
      exact keep ih _
  exact (hs (r t)).1 d (by rw [eq]; exact ended)

end System

end TruthMines.SubConsensus
