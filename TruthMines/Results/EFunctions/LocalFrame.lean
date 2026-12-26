module

public import TruthMines.Results.EFunctions.Products

/-!
# Polynomial coordinates of a finite differential module at 1

The basis belongs to the local variable. Its coordinates are transported
back to the original variable before taking any arithmetic estimates.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Module Finset PowerSeries

structure LocalFrame (g : Poly) (J : Type) where
  space : Submodule Poly Series
  basis : Basis J Poly space
  diff : ∀ {y}, y ∈ space → localDiff g y ∈ space

variable {α J : Type} [Fintype α] {g : Poly} {A : Matrix α α Poly}

def Transport.frame (H : Transport g A) (D : ℕ) :
    LocalFrame g (Fin (finrank Poly (H.space D))) :=
  ⟨H.space D, Module.finBasis Poly _, fun h => H.diff_mem h⟩

namespace LocalFrame

variable (b : LocalFrame g J)

def vec (i : J) : Series := b.basis i

def init (i : J) : ℚ := constantCoeff (b.vec i)

lemma mem (i : J) : b.vec i ∈ b.space := (b.basis i).property

def coords (y : b.space) (i : J) : Poly :=
  Polynomial.taylor (-1) (b.basis.repr y i)

variable [Fintype J]

def realize : (J → Poly) →+ Series where
  toFun p := ∑ i, shift (p i) * b.vec i
  map_zero' := by simp
  map_add' p q := by simp [add_mul,sum_add_distrib]

lemma realize_apply (p : J → Poly) : b.realize p = ∑ i, shift (p i) * b.vec i := rfl

lemma realize_mem (p : J → Poly) : b.realize p ∈ b.space :=
  b.space.sum_mem fun i _ => shift_mul_mem (b.mem i) _

lemma realize_smul (q : Poly) (p : J → Poly) :
    b.realize (q • p) = shift q * b.realize p := by
  simp [realize_apply, mul_sum, mul_assoc]

lemma realize_coords (y : b.space) : b.realize (b.coords y) = (y : Series) := by
  rw [realize_apply]
  simp only [coords,shift_eq,Polynomial.taylor_taylor,add_neg_cancel,Polynomial.taylor_zero]
  have h := congrArg Subtype.val (b.basis.sum_repr y)
  rw [Submodule.coe_sum] at h
  exact h

lemma injective : Function.Injective b.realize := by
  intro p q hpq
  apply sub_eq_zero.mp
  let x := p - q
  have hx : b.realize x = 0 := by rw [show x = p - q from rfl, map_sub, hpq, sub_self]
  change x = 0
  funext i
  have he : ∑ j, Polynomial.taylor 1 (x j) • b.basis j = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hx
  apply Polynomial.taylor_injective 1
  rw [Pi.zero_apply, map_zero]
  exact Fintype.linearIndependent_iff.mp b.basis.linearIndependent _ he i

lemma at_zero (p : J → Poly) :
    constantCoeff (b.realize p) = atOne p ⬝ᵥ b.init := by
  simp only [realize_apply, map_sum, map_mul, shift_at_zero, dotProduct, atOne, init]

/-- Matrix columns are the derivatives of the basis vectors. -/
def mat : Matrix J J Poly :=
  Matrix.of fun i j => b.coords ⟨localDiff g (b.vec j), b.diff (b.mem j)⟩ i

lemma diff_vec (j : J) :
    localDiff g (b.vec j) = ∑ i, shift (b.mat i j) * b.vec i :=
  (b.realize_coords ⟨_,b.diff (b.mem j)⟩).symm

lemma realize_op (p : J → Poly) :
    b.realize ((Connection.coordinates g b.mat).op p) = localDiff g (b.realize p) := by
  simp only [realize_apply, map_sum, localDiff_mul, localDiff_shift, b.diff_vec,
    coordinates_op, map_add, map_mul, add_mul, sum_add_distrib, sum_mul, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end LocalFrame
end TruthMines.EFunctions
