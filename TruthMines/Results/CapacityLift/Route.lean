module

public import TruthMines.Results.CapacityLift.Statement
public import TruthMines.Results.CapacityLift.Selection

/-! Locality concerns a single label pattern at a time. The block of a
position can depend on the entire pattern. Distinct blocks may use
different codes and the messages need not vary independently. -/

@[expose] public noncomputable section

open scoped Classical
open Finset SimpleGraph
namespace TruthMines.Results.CapacityLift

variable {A J V I : Type} {d : ℕ}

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

end TruthMines.Results.CapacityLift
