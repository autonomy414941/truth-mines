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

open ParityCycle

/-- Input minima 0 and 1/n. The ideal powered NO check equals I/2 even
on arbitrary entangled inputs. After compilation, one unitary matches
all vectors on all terms. -/
def Claim.cycle_barrier : Prop :=
  ∀ (n d : ℕ) [NeZero n], 0 < d → n = 2*d+1 →
    (∀ (r x : Bits n), reports d (paths d r) x = paths d (residual r x)) ∧
    (∃ u, vectorNormSq u = 1 ∧ energy (input (0 : Bits n)) u = 0 ∧
      energy (input (oneSign n)) u = 1/(n:ℝ) ∧ energy (ideal d (0 : Bits n)) u = 0) ∧
    (∀ v, 0 ≤ energy (input (0 : Bits n)) v ∧ 0 ≤ energy (ideal d (0 : Bits n)) v ∧
      (1/(n:ℝ))*vectorNormSq v ≤ energy (input (oneSign n)) v ∧
      energy (ideal d (oneSign n)) v = vectorNormSq v / 2) ∧
    robust n d ∧
    ∀ (α : Type) [Fintype α] [DecidableEq α] (k m : ℕ)
      (F : Word n → Fin m → Op α) (owner : Fin m → ℕ),
      localSigns F k owner →
      ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        (∀ i v, |energy (F (paths d (oneSign n)) i) (U *ᵥ v) -
          energy (F (paths d (0 : Bits n)) i) v| ≤ (1/(2:ℝ)^k) * vectorNormSq v) ∧
        ∀ (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
          ∀ v, |energy (program (F (paths d (oneSign n))) p) (U *ᵥ v) -
            energy (program (F (paths d (0 : Bits n))) p) v| ≤ (1/(2:ℝ)^k) * vectorNormSq v

end
end TruthMines.Results.DistributedReadoutBarrier
