module

public import TruthMines.Results.Interference.Statement.Protocol
public import TruthMines.Results.Interference.Order

/-!
# Deterministic shared-state protocol lemmas and interference plans
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function

namespace Protocol

variable {P D S U V : Type} [DecidableEq P] (M : Protocol P D S U V)

def Bounded : Prop := ∃ N, ∀ x, M.Reach x → x.time ≤ N

/-- An event names the caller and the update chosen by that caller. -/
def effect (e : P × U) : V → V := M.change e.2

def Poised (x : State P D S V) (e : P × U) : Prop :=
  ∃ a f, M.next e.1 (x.pc e.1) = .act a f ∧ a x.mem = e.2

theorem other (i j : P) (x : State P D S V) (ne : j ≠ i) :
    (M.step i x).pc j = x.pc j := by unfold step; split <;> simp [ne]

theorem input (i : P) (x : State P D S V) : (M.step i x).input = x.input := by
  unfold step; split <;> rfl

theorem stopped {x : State P D S V} {i : P} {d : D} (h : M.next i (x.pc i) = .done d) :
    M.step i x = x := by simp [step,h]

theorem preserves {x : State P D S V} {i : P} {d : D} (h : M.next i (x.pc i) = .done d)
    (j : P) : M.next i ((M.step j x).pc i) = .done d := by
  by_cases e : i = j
  · subst j; rwa [stopped M h]
  rwa [other _ _ _ _ e]

variable {M} {x y z : State P D S V} {e : P × U}

omit [DecidableEq P] in
theorem Poised.unique {b : P × U} (h : M.Poised x e) (g : M.Poised x b) (eq : e.1 = b.1) :
    e = b := by
  obtain ⟨a,f,h,h'⟩ := h
  obtain ⟨c,d,g,g'⟩ := g
  rw [eq,g] at h
  exact Prod.ext eq (by rw [← h',← g',(Action.act.inj h).1])

theorem Poised.perform (h : M.Poised x e) :
    (M.step e.1 x).mem = M.effect e x.mem ∧ (M.step e.1 x).time = x.time + 1 := by
  obtain ⟨a,f,h,he⟩ := h
  simp [step,h,effect,he]

theorem Exec.trans (h : M.Exec x y) (g : M.Exec y z) : M.Exec x z := by
  induction h with
  | refl => exact g
  | cons i _ ih => exact .cons i (ih g)

theorem Reach.step (h : M.Reach x) (i : P) : M.Reach (M.step i x) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,hu.trans (.cons i (.refl _))⟩

end Protocol

/-- A plan can label an operation by what it would do in the present
memory. The label of a later event in a batch must survive each
permitted predecessor. -/
structure Plan {P D S U V : Type} (M : Protocol P D S U V) extends Rule M.effect where
  retains : ∀ {m i j}, compat m i j → ¬prior j i →
    ∀ q a f, M.next j.1 q = .act a f → a m = j.2 → a (M.effect i m) = j.2

end TruthMines.Results.Interference
