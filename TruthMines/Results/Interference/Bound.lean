module

public import TruthMines.Results.Interference.Protocol
public import Mathlib.Data.Fintype.Pi

/-!
# From wait-freedom to a uniform bound

A finitely branching tree of active steps with paths of unbounded
length has an infinite branch. One of the finitely many processes
steps infinitely often on this branch.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function

namespace Protocol

variable {P D S U V : Type} [Fintype P] [DecidableEq P]
  {M : Protocol P D S U V} {x : State P D S V}

private theorem cap {I : Type} [Fintype I] (f : I → ℕ) (i : I) :
    f i ≤ ∑ j, f j := by
  classical
  rw [← sum_erase_add _ _ (mem_univ i)]
  exact Nat.le_add_left _ _

private def Short (M : Protocol P D S U V) (x : State P D S V) : Prop :=
  ∃ N, ∀ y, M.Exec x y → y.time ≤ N

omit [Fintype P] in
private theorem first_step {y : State P D S V} (h : M.Exec x y) :
    y = x ∨ ∃ i, (∀ d, M.next i (x.pc i) ≠ .done d) ∧ M.Exec (M.step i x) y := by
  induction h with
  | refl => exact .inl rfl
  | @cons x y i h ih =>
    cases e : M.next i (x.pc i) with
    | done d => rwa [M.stopped e] at ih
    | act a f => exact .inr ⟨i,by simp [e],h⟩

private theorem next_long (h : ¬Short M x) :
    ∃ i, (∀ d, M.next i (x.pc i) ≠ .done d) ∧ ¬Short M (M.step i x) := by
  classical
  by_contra e
  have aux (i : P) : ∃ N, (∀ d, M.next i (x.pc i) ≠ .done d) →
      ∀ y, M.Exec (M.step i x) y → y.time ≤ N := by
    by_cases g : ∀ d, M.next i (x.pc i) ≠ .done d
    · have h' : Short M (M.step i x) := by_contra fun hc => e ⟨i,g,hc⟩
      obtain ⟨N,hN⟩ := h'
      exact ⟨N,fun _ => hN⟩
    exact ⟨0,fun h => (g h).elim⟩
  choose f hf using aux
  apply h
  refine ⟨x.time + ∑ i, f i,fun y hy => ?_⟩
  rcases first_step hy with rfl | ⟨i,hi,he⟩
  · exact Nat.le_add_right _ _
  exact le_trans (hf i hi y he) (le_trans (cap f i) (Nat.le_add_left _ _))

omit [DecidableEq P] in
private theorem often (s : ℕ → P) : ∃ i, ∀ n, ∃ t ≥ n, s t = i := by
  classical
  by_contra! h
  choose N hN using h
  exact hN _ _ (cap N (s (∑ i, N i))) rfl

private theorem short_run (h : M.WaitFree) (u : P → D) : Short M (M.init u) := by
  by_contra g
  let T := { x // ¬ Short M x }
  have advance (x : T) := next_long x.property
  choose p hp using advance
  let f (x : T) : T := ⟨M.step (p x) x.val,(hp x).2⟩
  let run (n : ℕ) := f^[n] (⟨M.init u,g⟩ : T)
  have he (n : ℕ) : (run (n+1)).val = M.step (p (run n)) (run n).val := by
    unfold run
    rw [iterate_succ_apply']
  obtain ⟨i,hi⟩ := often (fun n => p (run n))
  obtain ⟨n,d,hd⟩ := h u _ (fun n => (run n).val) rfl he i hi
  obtain ⟨t,ht,eq⟩ := hi n
  have done : M.next i ((run t).val.pc i) = .done d := by
    clear eq
    induction t,ht using Nat.le_induction with
    | base => exact hd
    | succ n _ ih =>
      rw [he]
      exact M.preserves ih _
  exact (hp (run t)).1 d (by rw [eq]; exact done)

theorem WaitFree.bounded [Fintype D] (h : M.WaitFree) : M.Bounded := by
  classical
  have hu (u : P → D) : ∃ N, ∀ y, M.Exec (M.init u) y → y.time ≤ N := short_run h u
  choose f hf using hu
  refine ⟨∑ u, f u,?_⟩
  rintro y ⟨u,h⟩
  exact le_trans (hf u y h) (cap f u)

end Protocol

end TruthMines.Results.Interference
