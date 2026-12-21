import TruthMines.ParityPolicy.Frontier
import TruthMines.ParityPolicy.Kernel

/-!
Test the last frontier. Success returns a bounded polynomial lift of
a nonvanishing word. With no success, the full top tensor vanishes on
the computed binary subspace.
-/

open Matrix Polynomial Module TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy.Tables

noncomputable section

variable {ι J τ : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
variable (T : Tables ι J τ) (A : Matrix ι ι Poly) (L d : ℕ)

def witness : Option (Word ι) :=
  (T.frontier (solutions A (L+1)) d).find? fun l => decide (out (T.state l) ≠ 0)

theorem witness_some {us : Word ι} (h : T.witness A L d = some us) :
    us.length = d ∧ Small L us ∧ (∀ u ∈ us, A *ᵥ u = 0) ∧ active T.value us := by
  obtain ⟨hl,hu⟩ := T.frontier_spec _ (List.mem_of_find?_eq_some h)
  have hsig := List.find?_some h
  exact ⟨hl,fun u h => mem_window_succ.mp (hu u h).1,
    fun u h => (hu u h).2,T.state_active _ (of_decide_eq_true hsig)⟩

omit [DecidableEq ι] in
private theorem residue_lift (us : List (Bits ι)) (h : ∀ u ∈ us, u ∈ binarySpace A (L+1)) :
    ∃ vs : Word ι, vs.map (residue ι) = us ∧ ∀ v ∈ vs, v ∈ solutions A (L+1) := by
  induction us with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons u us ih =>
    obtain ⟨v,hv,he⟩ := h u List.mem_cons_self
    obtain ⟨vs,hvs,hk⟩ := ih (fun w hw => h _ (List.mem_cons_of_mem u hw))
    refine ⟨v::vs,by rw [List.map_cons,hvs,he],?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hm
    · exact hv
    · exact hk _ hm

theorem witness_none (h : T.witness A L d = none)
    (us : List (Bits ι)) (hl : us.length = d) (hu : ∀ u ∈ us, u ∈ binarySpace A (L+1)) :
    applyList us T.value 0 = 0 := by
  obtain ⟨vs,rfl,hv⟩ := residue_lift A L us hu
  rw [List.length_map] at hl
  have hw : generated T.state (T.frontier (solutions A (L+1)) d) ≤ LinearMap.ker out := by
    refine gen_le fun w hw => ?_
    have hn := List.find?_eq_none.mp h w hw
    exact by_contra fun hp => hn (decide_eq_true hp)
  have he := T.frontier_span _ hv
  rw [hl] at he
  rw [← T.state_read]
  exact hw he

end

end TruthMines.ParityPolicy.Tables
