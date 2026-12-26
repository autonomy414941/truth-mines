module

public import TruthMines.Results.CycleAgreement.Propagation

/-!
# Acyclic orientation of the cycle of first calls
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CycleAgreement

open scoped Classical
open Finset Function

namespace Schedule

open Relation

variable {k : ℕ} (s : Schedule k) (a : Port k → Port k)

def Edge (i j : Port k) := (s.Own a i ∧ succ i = j) ∨ (¬s.Own a j ∧ succ j = i)
abbrev Before := TransGen (s.Edge a)
abbrev Reach := ReflTransGen (s.Edge a)

variable {s a} {i j : Port k}

theorem arcs (p : s.Before a i j) :
    Arc (s.Own a) i j ∨ Arc (fun i => ¬s.Own a i) j i := by
  induction p with
  | single e =>
    rcases e with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact .inl (.one h)
    · exact .inr (.one h)
  | @tail x y p e ih =>
    rcases ih with arc|arc
    · rcases e with ⟨h,rfl⟩|⟨h,e⟩
      · exact .inl (arc.snoc h)
      · obtain ⟨r,hr,hx,hm⟩ := arc
        cases r with
        | zero => omega
        | succ r =>
          rw [turn_succ] at hx
          have inj : Injective (succ (k := k)) := by
            intro a b eq
            have he := congrArg (fun c => turn c k) eq
            simp only [succ_turn] at he
            apply Fin.ext
            have hn := congrArg Fin.val he
            simpa [turn,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using hn
          exact (h (inj (e.trans hx.symm) ▸ hm r (by omega))).elim
    · rcases e with ⟨h,rfl⟩|⟨h,e⟩
      · exact (arc.first h).elim
      · subst x
        exact .inr (arc.cons h)

theorem acyclic (h : s.Legal a) (p : s.Before a i j) : i ≠ j := by
  rcases arcs p with e|e
  · exact e.ne h.mixed.2
  · obtain ⟨p,hp⟩ := h.mixed.1
    exact (e.ne ⟨p,not_not.mpr hp⟩).symm

theorem reach_cases (p : s.Reach a i j) : i = j ∨ s.Before a i j := by
  induction p with
  | refl => exact .inl rfl
  | tail _ e ih =>
    right
    rcases ih with rfl|u
    · exact .single e
    · exact .tail u e

theorem interval (h : s.Legal a) (p : s.Reach a i j) :
    s.post i < s.judge j := by
  rcases reach_cases p with rfl|e
  · exact s.posted _
  exact (arcs e).elim forward (backward h)

end Schedule

end TruthMines.Results.CycleAgreement
