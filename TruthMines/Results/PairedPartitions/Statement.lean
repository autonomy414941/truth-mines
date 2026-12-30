module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Pairwise expansion of partitions into blocks of size fifteen

Each tag acts on fifteen copies of the nonzero triples by permutations.
Partition the slots according to the resulting triple. The statement uses
all triples, with test functions extended by zero at the origin.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PairedPartitions

open Finset
open scoped BigOperators Classical

abbrev P := ZMod 5

scoped instance pPrime : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev Triple (K : Type) := K × K × K

variable {K : Type} [Field K]

def shear (i : Fin 3) (a : K) (v : Triple K) : Triple K :=
  if i = 0 then (v.1 + a * v.2.1, v.2.1, v.2.2)
  else if i = 1 then (v.1, v.2.1 + a * v.2.2, v.2.2)
  else (v.1, v.2.1, v.2.2 + a * v.1)

variable [Algebra P K]

/-- The fibre label of slot (i,c,v) in the partition indexed by l. -/
def label (l : K) (i : Fin 3) (c : P) (v : Triple K) : Triple K :=
  shear i (algebraMap P K c * l) v

variable [Fintype K]

def centered (f : Triple K → ℝ) : Prop := f 0 = 0 ∧ ∑ v, f v = 0

/-- Twice the absolute normalized inner product is at most 29/30 times
the sum of the two normalized squared norms. -/
def gap (l r : K) : Prop :=
  ∀ f g : Triple K → ℝ, centered f → centered g →
    4 * |∑ i : Fin 3, ∑ c : P, ∑ v, f (label l i c v) * g (label r i c v)| ≤
      29 * ((∑ v, f v ^ 2) + ∑ v, g v ^ 2)

/-- An exact field criterion for the uniform gap. -/
def Claim.criterion : Prop :=
  ∀ (F : Type) [Field F] [Algebra P F] [Fintype F] (l r : F),
    gap l r ↔ r ≠ l ∧ Algebra.adjoin P ({(r - l) ^ 3} : Set F) = ⊤

def compatible (T : Finset K) : Prop :=
  ∀ l ∈ T, ∀ r ∈ T, l ≠ r → gap l r

/-- Sharp packing for these shear tags, including extension degree two. -/
def Claim.family : Prop :=
  ∀ (F : Type) [Field F] [Algebra P F] [Fintype F],
    Nat.Prime (Module.finrank P F) →
      (∃ T : Finset F, 5 * #T = Fintype.card F ∧ compatible T) ∧
        (∀ T : Finset F, compatible T → 5 * #T ≤ Fintype.card F)

abbrev Slot (F : Type) := Fin 3 × P × Triple F

def slots (F : Type) [Field F] [Fintype F] : Finset (Slot F) :=
  univ.filter fun s => s.2.2 ≠ 0

def block (l : K) (s : Slot K) : Triple K := label l s.1 s.2.1 s.2.2

def fibre (l : K) (U : Finset (Slot K)) (v : Triple K) : Finset (Slot K) :=
  U.filter fun s => block l s = v

/-- Count once each unordered pair separated by the cut inside a block. -/
def cut (l : K) (U : Finset (Slot K)) : ℕ :=
  ∑ v, #(fibre l U v) * (15 - #(fibre l U v))

/-- Every pair passing the field criterion gives a pair of partitions
into fifteens whose superposed cliques expand. Count parallel edges. -/
def Claim.expansion : Prop :=
  ∀ (F : Type) [Field F] [Algebra P F] [Fintype F] (l r : F),
    (∀ v : Triple F, v ≠ 0 → #(fibre l (slots F) v) = 15) ∧
      (gap l r → ∀ U : Finset (Slot F), U ⊆ slots F → 2 * #U ≤ #(slots F) →
        #U ≤ 4 * (cut l U + cut r U))

end TruthMines.Results.PairedPartitions
