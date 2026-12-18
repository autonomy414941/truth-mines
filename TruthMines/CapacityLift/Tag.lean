module

public import TruthMines.CapacityLift.Protection
public import TruthMines.MycielskiHaemers.Basic

/-! Lifting one entry per column preserves the code across all rows.
All rows are independent messages, even when their label patterns
or their local partitions differ. -/

@[expose] public noncomputable section

open scoped Classical
open Finset SimpleGraph TruthMines.MycielskiHaemers
namespace TruthMines.CapacityLift

variable {A J V I R : Type} {d : ℕ} {G : SimpleGraph V}

abbrev Letter (V : Type) := Option (Fin 2 × V)

def M (G : SimpleGraph V) := mycielski G 1

structure Tagged (G : SimpleGraph V) (w : I → J → R → Letter V) : Prop where
  code : ∀ a b, a ≠ b → ∃ j r, (M G).Adj (w a j r) (w b j r)
  tag : ∀ a j, ∃ r, (M G).Adj none (w a j r)

def enter (x : V) (r m : R) : Letter V := some (if m = r then 0 else 1, x)

theorem lost_edge {x y : V} {r a b : R} (e : G.Adj x y)
    (h : ¬ (M G).Adj (enter x r a) (enter y r b)) : a = r ∧ b = r := by
  by_cases ha : a = r <;> by_cases hb : b = r <;>
    simp [enter, M, mycielski, e, ha, hb] at h ⊢

variable [Fintype A] [Nonempty A] [Fintype V] [Nonempty V]
    {label : V → A} {w : I → J → V}

theorem protect (sep : Separates G label) (c : IsCode G w) (P : Plan A J d)
    (loc : Local G label w P)
    (routes : ∀ s : Row V A d → J → A, Route P s)
    (a b : Row V A d → I)
    (lost : Lost G (w ∘ a) (w ∘ b)
      ((routes (pattern label (w ∘ a))).mark (w ∘ a))
      ((routes (pattern label (w ∘ b))).mark (w ∘ b))) : a = b := by
  have he := Route.same_pattern sep lost
  let marking (s : Row V A d → J → A) := (routes s).mark
  have h : Lost G (w ∘ a) (w ∘ b)
      (marking (pattern label (w ∘ a)) (w ∘ a)) (marking (pattern label (w ∘ b)) (w ∘ b)) :=
    lost
  rw [← he] at h
  have none := (routes _).no_edge h (fun r => loc (a r) (b r) (congrFun he r))
  funext r
  by_contra n
  obtain ⟨i,e⟩ := c (a r) (b r) n
  exact none r i e

theorem tagged [Finite J] [NeZero d] (sep : Separates G label) (c : IsCode G w) (P : Plan A J d)
    (loc : Local G label w P) :
    ∃ z : (Row V A d → I) → J → Row V A d → Letter V, Tagged G z := by
  let routes (s : Row V A d → J → A) := Classical.choice (route_exists P s)
  let m (a : Row V A d → I) := (routes (pattern label (w ∘ a))).mark (w ∘ a)
  refine ⟨fun a j r => enter (w (a r) j) r (m a j), ?_, ?_⟩
  · intro a b ne
    by_contra! h
    exact ne (protect sep c P loc routes a b fun r j e => lost_edge e (h j r))
  · intro a j
    exact ⟨m a j, by simp [enter, M, mycielski]⟩

end TruthMines.CapacityLift
