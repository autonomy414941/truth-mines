module

public import Mathlib.Data.Nat.Bits

/-! Finite cyclic indices for the independence-four, six-step neutral-layer reduction. -/

@[expose] public section

namespace TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Heptagon

def bit (mask i : Nat) : Bool := mask.testBit (i%7)
def seven : List Nat := List.range 7

/-- Exactly the seven maximum stable triples of a chordless heptagon. -/
def hitsStable (t : Nat) : Bool := seven.all fun i =>
  bit t i || bit t (i+2) || bit t (i+4)

/-- All second-level targets are possible, and all in-layer origins satisfy the five-step bound. -/
def admissible (t j : Nat) : Bool :=
  (seven.all fun i => !bit j i || (!bit t i && !bit t (i+6))) &&
  (seven.all fun i => !bit t i || !bit j (i+6) || bit t (i+6) || bit t (i+1) || hitsStable t)

/-- An F-origin into S can reach a permissible anchor child or a consecutive target pair. -/
def outOrigin (t j i : Nat) : Bool :=
  (bit t (i+2) && !bit j (i+1)) || (bit t (i+3) && !bit j (i+2)) ||
  (bit t (i+1) && bit t (i+2)) || (bit t (i+2) && bit t (i+3))

def clean (t j i : Nat) : Bool := !bit j i && !outOrigin t j i

def threeClean (t j : Nat) : Bool :=
  seven.any fun i => clean t j i && clean t j (i+1) && clean t j (i+2)

/-- Relabel one I-origin as 0: T is contained in {1,…,5} and J has bit 0. -/
def heptagonCheck : Bool := (List.range 32).all fun t =>
  (List.range 64).all fun j => t==0 || j==0 ||
    !admissible (2*t) (2*j+1) || threeClean (2*t) (2*j+1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem heptagonCheck_verified : heptagonCheck = true := by decide

/-- The checked table actually returns a cyclic run of three clean positions
for every nonempty, correctly anchored admissible pair. -/
theorem exists_three_clean {t j : Nat} (ht : t<32) (hj : j<64) (ht0 : t≠0) (hj0 : j≠0)
    (ha : admissible (2*t) (2*j+1)=true) :
    ∃ i < 7, clean (2*t) (2*j+1) i=true ∧ clean (2*t) (2*j+1) (i+1)=true ∧
      clean (2*t) (2*j+1) (i+2)=true := by
  have H := heptagonCheck_verified
  unfold heptagonCheck at H
  have Ht := List.all_eq_true.mp H t (List.mem_range.mpr ht)
  have Htj := List.all_eq_true.mp Ht j (List.mem_range.mpr hj)
  have hclean : threeClean (2*t) (2*j+1)=true := by simpa [ht0,hj0,ha] using Htj
  obtain ⟨i,hi,h⟩ := List.any_eq_true.mp hclean
  exact ⟨i,List.mem_range.mp hi,by simpa [Bool.and_eq_true,and_assoc] using h⟩

end TruthMines.Results.CaccettaHaggkvistGirth.Digraph.SixStep.Heptagon
