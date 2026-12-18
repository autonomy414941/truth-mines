module

public import TruthMines.CapacityLift.Selection
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-! Locality concerns a single label pattern at a time. The block of a
position can depend on the entire pattern. Distinct blocks may use
different codes and the messages need not vary independently. -/

@[expose] public noncomputable section

open scoped Classical
open Finset SimpleGraph
namespace TruthMines.CapacityLift

variable {A J V I : Type} {d : ℕ}

def Separates (G : SimpleGraph V) (label : V → A) : Prop :=
  ∀ x y, label x ≠ label y → G.Adj x y

def IsCode (G : SimpleGraph V) (w : I → J → V) : Prop :=
  ∀ a b, a ≠ b → ∃ j, G.Adj (w a j) (w b j)

/-- In each pattern, (part, slot) identifies a position. -/
structure Plan (A J : Type) (d : ℕ) where
  B : Type
  part : (J → A) → J → B
  slot : (J → A) → J → Fin d
  distinct : ∀ s, Function.Injective fun i => (part s i, slot s i)

/-- Within a fixed label pattern, different projections on any one
block have a distinguishing pair somewhere in that same block. -/
def Local (G : SimpleGraph V) (label : V → A) (w : I → J → V)
    (P : Plan A J d) : Prop :=
  ∀ a b, label ∘ w a = label ∘ w b → ∀ i, w a i ≠ w b i →
    ∃ j, P.part (label ∘ w a) i = P.part (label ∘ w a) j ∧ G.Adj (w a j) (w b j)

abbrev Row (V A : Type) (d : ℕ) := V × Fin d × A

variable [Fintype A] [Nonempty A]

/-- Every column gets one candidate in each of |V| groups of rows.
No two columns use a candidate in the same row and local block. -/
structure Route (P : Plan A J d) (s : Row V A d → J → A) where
  pick : J → V → Row V A d
  group : ∀ i k, (pick i k).1 = k
  test : ∀ i k, (pick i k).2.2 = check (fun a => s (k,(pick i k).2.1,a) i)
  unique : ∀ i j k, pick i k = pick j k →
    P.part (s (pick i k)) i = P.part (s (pick i k)) j → i = j

variable [Finite J] [NeZero d]

theorem route_exists (P : Plan A J d) (s : Row V A d → J → A) : Nonempty (Route P s) := by
  let r (k : V) (i : J) (t : Fin d) : Row V A d :=
    (k,t,check (fun a => s (k,t,a) i))
  let option (k : V) (i : J) (t : Fin d) :=
    (r k i t, P.part (s (r k i t)) i)
  let seat (k : V) (i : J) (t : Fin d) := P.slot (s (r k i t)) i
  have inj (k : V) :
      Function.Injective fun p : J × Fin d => (option k p.1 p.2, seat k p.1 p.2) := by
    rintro ⟨i,t⟩ ⟨j,u⟩ he
    change ((r k i t, P.part (s (r k i t)) i), P.slot (s (r k i t)) i) =
      ((r k j u, P.part (s (r k j u)) j), P.slot (s (r k j u)) j) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨hr, hp⟩, hs⟩ := he
    rw [hr] at hp hs
    exact Prod.ext (P.distinct _ (Prod.ext hp hs)) (congrArg (fun x => x.2.1) hr)
  choose g hg using fun k => allocate (option k) (seat k) (inj k)
  refine ⟨⟨fun i k => r k i (g k i), fun _ _ => rfl, fun _ _ => rfl, ?_⟩⟩
  intro i j k he hp
  apply hg k
  exact Prod.ext he (hp.trans (congrArg (fun v => P.part (s v) j) he))

end TruthMines.CapacityLift
