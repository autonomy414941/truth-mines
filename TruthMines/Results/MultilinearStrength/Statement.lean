module

public import TruthMines.Core.Algebra.PolynomialStrength
public import TruthMines.Core.Algebra.PartitionRank
public import Mathlib.Basic.Complex.Basic

/-!
# Statements for Multilinear Polynomial Strength vs Partition Rank

Declares the explicit 8-dimensional four-tensor direct sum `table` and the two
separation claims `Claim.separation` and `Claim.complex_example`.
-/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Finset TruthMines.Core.Algebra TruthMines.Core.Algebra.PolynomialStrength
open TruthMines.Core.Algebra.PolynomialStrength.Quartic
open TruthMines.Core.Algebra.PartitionRank (Tensor multilinear)
noncomputable section

abbrev Four (R : Type) := Fin 4 → R
abbrev V (R : Type) := Hyper (Fin 4) R
abbrev W (R : Type) := Hyper (Fin 3) R
abbrev Double (R : Type) := W R × W R

def pol {R : Type} [CommRing R] (u v : W R) := ∑ i, (u.1 i * v.2 i + u.2 i * v.1 i)

def blade {R : Type} [CommRing R] (x y : Four R) : W R :=
  (![x 0 * y 1 - x 1 * y 0, x 0 * y 2 - x 2 * y 0, x 0 * y 3 - x 3 * y 0],
   ![x 2 * y 3 - x 3 * y 2, x 3 * y 1 - x 1 * y 3, x 1 * y 2 - x 2 * y 1])

def blades {R : Type} [CommRing R] (x y : V R) : Double R := (blade x.1 y.1, blade x.2 y.2)

def mix {R : Type} [CommRing R] (p : Double R) : Double R := (p.1 + p.2.swap, p.1.swap - p.2)

def both {R : Type} [CommRing R] (u v : Double R) := pol u.1 v.1 + pol u.2 v.2

def block {R : Type} [CommRing R] (x y z w : V R) := both (mix (blades x y)) (blades z w)

abbrev Space (I K : Type) := I → V K

def tensor {I R : Type} [Fintype I] [CommRing R] (x y z w : Space I R) :=
  ∑ i, block (x i) (y i) (z i) (w i)

abbrev Idx (I : Type) := I × (Fin 4 ⊕ Fin 4)
abbrev Array4 (I K : Type) := Tensor 3 (Idx I) (Idx I) K

def coord {K I : Type} [Field K] : Space I K ≃ₗ[K] (Idx I → K) where
  toFun x p := Sum.elim (x p.1).1 (x p.1).2 p.2
  invFun v i := (fun j => v (i, .inl j), fun j => v (i, .inr j))
  left_inv := fun _ => rfl
  right_inv v := by funext p; rcases p with ⟨i, j | j⟩ <;> rfl
  map_add' x y := by funext p; rcases p with ⟨i, j | j⟩ <;> rfl
  map_smul' c x := by funext p; rcases p with ⟨i, j | j⟩ <;> rfl

open scoped Classical in
def unit {K I : Type} [Field K] (i : Idx I) : Space I K := coord.symm (Pi.single i 1)

def table (I K : Type) [Fintype I] [Field K] : Array4 I K :=
  fun f l => tensor (unit (f 0)) (unit (f 1)) (unit (f 2)) (unit l)

def Claim.separation : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] [NeZero (2 : K)] (t : ℕ),
    let T := table (Fin t) K
    Fintype.card (Idx (Fin t)) = 8 * t ∧
    (multilinear T).IsHomogeneous 4 ∧
    Splits (multilinear T) (6 * t) ∧
    strength (multilinear T) ≤ 6 * t ∧
    25 * t ≤ 4 * PartitionRank.rank T ∧
    4 * strength (multilinear T) + t ≤ 4 * PartitionRank.rank T

def Claim.complex_example : Prop :=
  let T := table (Fin 1) ℂ
  Fintype.card (Idx (Fin 1)) = 8 ∧
  (multilinear T).IsHomogeneous 4 ∧
  strength (multilinear T) ≤ 6 ∧ 7 ≤ PartitionRank.rank T ∧
  strength (multilinear T) < PartitionRank.rank T

end
end TruthMines.Results.MultilinearStrength
