module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Differences

/-!
# The distinguished four-dimensional eigenspace of the integral pencil

The first and twisted Gram matrices give proportional forms here.
All equalities hold over both real embeddings as well as over ℂ.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


abbrev Four (K : Type*) := Fin 4 → K

variable {K : Type} [Field K] [CharZero K] {u : K}

def place (u : K) (x : Four K) : Fin 8 → K :=
  ![x 0,u*x 0,x 1,u*x 1,x 2,u*x 2,x 3,u*x 3]

def matrix (u : K) : Matrix (Fin 4) (Fin 4) K :=
  !![6 + 4*u, 2 + 5*u, 4 + 10*u, 2 + 5*u;
    2 + 5*u, 2, 3 + 2*u, 3 + 2*u;
    4 + 10*u, 3 + 2*u, 6 + 4*u, 5 + 7*u;
    2 + 5*u, 3 + 2*u, 5 + 7*u, 6 + 4*u]

def pair (u : K) (x y : Four K) : K := x ⬝ᵥ matrix u *ᵥ y

theorem eigen (hu : u^2 = u+1) (x : Four K) :
    scalar K squareRoot *ᵥ place u x = (2*u-1) • place u x := by
  funext i
  fin_cases i <;>
    simp [squareRoot,scalar_apply,Entries.read,place,mulVec,dotProduct,Fin.sum_univ_succ] <;>
    grind

set_option maxHeartbeats 650000 in
theorem place_eight (hu : u^2 = u+1) (x : Four K) :
    scalar K eight *ᵥ place u x = -place u (matrix u *ᵥ x) := by
  funext i
  fin_cases i <;>
    simp [eight,scalar_apply,Entries.read,place,matrix,mulVec,dotProduct,Fin.sum_univ_succ] <;>
    grind

set_option maxHeartbeats 750000 in
theorem place_scaled (hu : u^2 = u+1) (x : Four K) :
    scalar K scaled *ᵥ place u x = -(3+2*u) • place u (matrix u *ᵥ x) := by
  funext i
  fin_cases i <;>
    simp [scaled,scalar_apply,Entries.read,place,matrix,mulVec,dotProduct,Fin.sum_univ_succ] <;>
    grind

theorem place_dot (hu : u^2 = u+1) (x y : Four K) :
    place u x ⬝ᵥ place u y = (2+u) * (x ⬝ᵥ y) := by
  simp [place,dotProduct,Fin.sum_univ_succ]
  grind

theorem place_pair (hu : u^2 = u+1) (x y : Four K) :
    place u x ⬝ᵥ scalar K eight *ᵥ place u y = -(2+u)*pair u x y := by
  rw [place_eight hu, dotProduct_neg, place_dot hu, neg_mul]
  rfl

theorem place_pair_scaled (hu : u^2 = u+1) (x y : Four K) :
    place u x ⬝ᵥ scalar K scaled *ᵥ place u y = -(3+2*u)*((2+u)*pair u x y) := by
  rw [place_scaled hu, dotProduct_smul, place_dot hu, smul_eq_mul]
  rfl

end Bend

end

end TruthMines.ElevenTwist
