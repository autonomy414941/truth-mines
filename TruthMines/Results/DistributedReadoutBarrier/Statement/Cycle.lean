module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Transmission

/-!
# Complementary paths amplify the ideal gap but lose spectral separation

On a cycle of length n = 2d+1 take the two paths between i and i+d.
After cancellation, each path tests two endpoint bits and one sign.
Odd sign parity implies exactly one rejection per pair on every input.
Any physical realization with the two-port identities at each sign row
has at most 2^(-k) spectral separation for 2^(2k+3) packet translates.
-/

@[expose] public section

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

namespace ParityCycle

variable {n : ℕ} [NeZero n]

abbrev Bits (n : ℕ) := Fin n → Fin 2
abbrev Site (n : ℕ) := Fin n × Bool
abbrev Word (n : ℕ) := Site n → Fin 2

def oneSign (n : ℕ) [NeZero n] : Bits n := fun i => if i = 0 then 1 else 0

def residual (r x : Bits n) (i : Fin n) : Fin 2 := r i + (x (i+1) - x i)

def arc (n d : ℕ) (b : Bool) : Finset ℕ :=
  if b then Ico d n else range d

def paths (d : ℕ) (r : Bits n) : Word n :=
  fun p => ∑ j ∈ arc n d p.2, r (p.1 + (j : Fin n))

def reports (d : ℕ) (y : Word n) (x : Bits n) : Word n :=
  fun p => y p + (x (p.1 + (d : Fin n)) - x p.1)

def rejects (z : Word n) : ℕ := ∑ p, (z p).val

def inputCost (r x : Bits n) : ℝ := (∑ i, (residual r x i).val : ℕ) / (n : ℝ)

def input (r : Bits n) : Op (Bits n) :=
  Matrix.diagonal fun x => (inputCost r x : ℂ)

def ideal (d : ℕ) (r : Bits n) : Op (Bits n) :=
  Matrix.diagonal fun x => ((rejects (reports d (paths d r) x) / (2 * n : ℝ) : ℝ) : ℂ)

/-- Only corrupt locations may alter the respective pair of reports.
There are two rows per pair and two links per row. -/
def damaged (d : ℕ) (hosts : Finset (Fin n)) (rows : Finset (Site n))
    (links : Finset (Site n × Bool)) : Finset (Fin n) :=
  hosts ∪ hosts.image (fun h => h - (d : Fin n)) ∪ rows.image Prod.fst ∪
    links.image (fun p => p.1.1)

def robust (n d : ℕ) [NeZero n] : Prop :=
  ∀ (r x : Bits n), (∑ i, r i) = 1 →
    ∀ (hosts : Finset (Fin n)) (rows : Finset (Site n)) (links : Finset (Site n × Bool))
      (z : Word n),
      (∀ i ∉ damaged d hosts rows links, ∀ b,
        z (i,b) = reports d (paths d r) x (i,b)) →
      n ≤ rejects z + 2 * hosts.card + rows.card + links.card

/-- Locality of sign programming. Every single changed sign admits
a two-port representation and a common assignment of tests to pairs. -/
def localSigns {m : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (F : Word n → Fin m → Op α) (k : ℕ) (owner : Fin m → ℕ) : Prop :=
  ∀ (y z : Word n) (i : Fin n) (b : Bool),
    y (i,b) = 0 → z (i,b) = 1 → (∀ p, p ≠ (i,b) → y p = z p) →
    signStep (F y) (F z) k i.val owner

end ParityCycle

end
end TruthMines.Results.DistributedReadoutBarrier
