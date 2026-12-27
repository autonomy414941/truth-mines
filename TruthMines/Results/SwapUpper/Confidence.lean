module

public import TruthMines.Results.SwapUpper.Limits

/-!
# Input evidence and permanence

Either the marks and all pending raises together total at most
2n, or there is a participating owner for a nearby word. At a
decision there are enough marks to keep this same word nearby,
even after paying for all clears still in flight.
-/

@[expose] public section

namespace TruthMines.Results.SwapUpper

open Finset Function
open CodedConsensus
  (Bits gap errors gap_self gap_comm gap_triangle gap_change gap_correct mem_errors)

variable {n q l : ℕ} {i j : Fin n} {v d : Fin q}

noncomputable section

variable {B : Book n q l} {a : Input n q} {c c' : Config n q l}
  {u w : Bank n l} {x y : Addr n l} {s : Phase n q l}

variable {p : List (Fin n)}

def Evidence (B : Book n q l) (a : Input n q) (p : List (Fin n)) (c : Config n q l) :=
  level c + pending c .add ≤ 2*n ∨ ∃ j ∈ p, radius B (a j) c ≤ 2*n

theorem Evidence.next (good : Evidence B a p c) (h : Effect B (a i) c c') :
    Evidence B a (p ++ [i]) c' := by
  by_cases low : level c ≤ n
  · rcases h.authority with le|high|near
    · have := pending_le c .add
      exact .inl (by omega)
    · omega
    exact .inr ⟨i,by simp,near⟩
  rcases good with budget | ⟨j,hj,hv⟩
  · rcases h.authority with le|high|near
    · exact .inl (le.trans budget)
    · omega
    exact .inr ⟨i,by simp,near⟩
  exact .inr ⟨j,List.mem_append_left _ hj,(h.protect (lt_of_not_ge low) _).trans hv⟩

theorem evidence (B : Book n q l) (a : Input n q) (p : List (Fin n)) :
    Evidence B a p (B.machine.run a p) := by
  induction p using List.reverseRecOn with
  | nil =>
    left
    have low : level (B.machine.run a []) = 0 := by
      apply count_empty
      intro y
      simp [marks,logical,Protocol.run,Book.machine,fresh,Phase.held]
    have := pending_le (B.machine.run a []) .add
    omega
  | append_singleton p i ih =>
    rw [Protocol.run,List.foldl_append]
    exact ih.next ((event B a _ i).effect (accurate B a p))

def Locked (B : Book n q l) (v : Fin q) (c : Config n q l) :=
  4*n + pending c .clear < level c ∧ radius B v c ≤ 2*n

theorem Locked.step (lock : Locked B v c) (h : Effect B d c c') :
    Locked B v c' := by
  obtain ⟨high,near⟩ := lock
  have := h.no_clear (by omega)
  exact ⟨by omega,(h.protect (by omega) _).trans near⟩

theorem Locked.unique (h : Locked B v c) (g : Locked B d c) : d = v := by
  by_contra ne
  have hd := g.2
  have hv := h.2
  unfold radius at hd hv
  have := B.far _ _ ne
  have le := gap_triangle (B.word d) (data (logical c)) (B.word v)
  rw [gap_comm (B.word d) (data (logical c))] at le
  omega

theorem Evidence.returned (good : Evidence B a p c) (full : count u = 6*n+1)
    (close : gap u (logical c) ≤ n) (d : Fin q) :
    Locked B (B.decode d u) c ∧ ∃ j ∈ p, a j = B.decode d u := by
  have low : 5*n < level c := by
    have := close_count close
    unfold level
    omega
  rcases good with budget|⟨j,hj,hv⟩
  · omega
  have dec : B.decode d u = a j := by
    apply B.decoded
    have := gap_triangle (data u) (data (logical c)) (B.word (a j))
    have := close_data close
    unfold radius at hv
    omega
  rw [dec]
  have := pending_le c .clear
  exact ⟨⟨by omega,hv⟩,j,hj,rfl⟩

end

end TruthMines.Results.SwapUpper
