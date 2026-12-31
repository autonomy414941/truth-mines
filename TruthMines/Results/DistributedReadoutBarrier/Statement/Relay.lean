module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Distance

/-!
# Correlated faults at the relay incidence

Two rows per pair receive m copies from each of two endpoint hosts,
send m different code shares to a cyclic interval of relay hosts, then
receive them back before reporting. A row can lose either majority
or incur half the promised code distance of faulty seats.
-/

@[expose] public section

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace ParityCycle

variable {n m : ℕ} [NeZero n]

structure FaultSet (n m : ℕ) where
  hosts : Finset (Fin n)
  rows : Finset (Site n)
  copies : Site n → Bool → Finset (Fin m)
  relays : Site n → Finset (Fin m)

def relayHost (i : Fin n) (j : Fin m) : Fin n := i + ((j.val + 1 : ℕ) : Fin n)

def FaultSet.seats (F : FaultSet n m) (p : Site n) : ℕ :=
  ∑ j : Fin m, if relayHost p.1 j ∈ F.hosts then 1 else 0

def FaultSet.direct (F : FaultSet n m) (p : Site n) : ℕ :=
  (F.copies p false).card + (F.copies p true).card + (F.relays p).card

def FaultSet.links (F : FaultSet n m) : ℕ := ∑ p, F.direct p

def FaultSet.weak (F : FaultSet n m) (D : ℕ) : Finset (Site n) :=
  univ.filter fun p =>
    m ≤ 2 * (F.copies p false).card ∨ m ≤ 2 * (F.copies p true).card ∨
      D ≤ 2 * ((F.relays p).card + F.seats p)

def FaultSet.affected (F : FaultSet n m) (l D : ℕ) : Finset (Fin n) :=
  damaged l F.hosts (F.rows ∪ F.weak D) ∅

end ParityCycle

end
end TruthMines.Results.DistributedReadoutBarrier
