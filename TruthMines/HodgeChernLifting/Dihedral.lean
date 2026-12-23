module

public import TruthMines.HodgeChernLifting.Cup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A dihedral action on the square of a complex torus

The base involutions reflect the second factor and exchange the factors.
On the fibres use conjugation by the two matrices Z and S. Their product
squared represents J projectively. Hence the central involution acts by
conjugation by J. We express equivariance on the unique invariant
representatives, for a lattice preserved by the two base involutions.

The trace-free degree-two classes correspond to the mixed block of
a symmetric bilinear form on the conjugate tangent space.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting.Torus

open TruthMines.Core.Geometry.Hodge
open TorusHodge TorusHodge.Spectral TorusHodgeRiemann

abbrev Mat (A : Type*) := Matrix (Fin 2) (Fin 2) A

def Z : Mat ℂ := !![1,0;0,-1]
def S : Mat ℂ := !![1,1;1,-1]
def J : Mat ℂ := !![0,1;-1,0]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]

def reflect (v : V × V) : V × V := (v.1, -v.2)

abbrev left (v : V) : V × V := (v,0)
abbrev right (v : V) : V × V := (0,v)

omit [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
/-- On the product lattice both generators descend. -/
theorem preserves_product (Λ : Submodule ℤ V) {v : V × V} (hv : v ∈ Λ.prod Λ) :
    reflect v ∈ Λ.prod Λ ∧ v.swap ∈ Λ.prod Λ :=
  ⟨⟨hv.1,Λ.neg_mem hv.2⟩,⟨hv.2,hv.1⟩⟩

variable {L : Submodule ℤ (V × V)} [DiscreteTopology L] [FiniteDimensional ℝ V]
  [IsZLattice ℝ L] {k l : ℕ}

/-- Evaluate a matrix of genuine smooth Dolbeault classes on the covering space. -/
def ev (a : Mat (H L k)) (v : Fin k → V × V) : Mat ℂ :=
  fun i j => rep (a i j) v

/-- Matrix composition using the exterior product. -/
def compose (a : Mat (H L k)) (b : Mat (H L l)) : Mat (H L (k+l)) :=
  fun i j => ∑ p, cup (a i p) (b p j)

/-- Fixed under both reflections and their central product. -/
def Fixed (a : Mat (H L k)) : Prop :=
  ∀ v, ev a (reflect ∘ v) * Z = Z * ev a v ∧
    ev a (Prod.swap ∘ v) * S = S * ev a v ∧
    ((-1:ℂ)^k • ev a v) * J = J * ev a v

/-- The off-diagonal coefficient function on the two factors. -/
def block (a : Mat (H L 2)) (x y : V) := rep (a 0 1) ![left x,right y]

variable {a : Mat (H L 2)}

private theorem central (h : Fixed a) (v w : V × V) :
    rep (a 0 0) ![v,w] = rep (a 1 1) ![v,w] ∧
    rep (a 1 0) ![v,w] = -rep (a 0 1) ![v,w] := by
  have he := (h ![v,w]).2.2
  have e₁ := congrArg (fun m : Mat ℂ => m 0 1) he
  have e₂ := congrArg (fun m : Mat ℂ => m 0 0) he
  simp [J, ev, Matrix.mul_apply, Fin.sum_univ_two] at e₁ e₂
  exact ⟨e₁,e₂.symm⟩

theorem skew_of_trace (h : Fixed a) (ht : a.trace = 0) :
    a = !![0,a 0 1; -a 0 1,0] := by
  have h₁ : a 0 0 = a 1 1 := rep_ext_two fun v w => (central h v w).1
  have h₂ : a 1 0 = -a 0 1 := by
    apply rep_ext_two
    intro x y
    rw [map_neg]
    exact (central h x y).2
  have h₀ : a 1 1 = 0 := by
    have e : a 0 0 + a 1 1 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using ht
    rw [h₁] at e
    apply rep_ext_two
    intro x y
    have q := congrArg (fun z : H L 2 => rep z ![x,y]) e
    simp at q ⊢
    exact q
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₀, h₁, h₂]

private theorem reflection (h : Fixed a) (v w : V × V) :
    rep (a 0 1) ![reflect v,reflect w] = -rep (a 0 1) ![v,w] := by
  have e := congrArg (fun m : Mat ℂ => m 0 1) (h ![v,w]).1
  have he : reflect ∘ ![v,w] = ![reflect v,reflect w] := by
    funext i; fin_cases i <;> rfl
  rw [he] at e
  simp [ev, Z, Matrix.mul_apply, Fin.sum_univ_two] at e
  linear_combination -e

private theorem exchange (h : Fixed a) (ht : a.trace = 0) (v w : V × V) :
    rep (a 0 1) ![v.swap,w.swap] = -rep (a 0 1) ![v,w] := by
  have e := congrArg (fun m : Mat ℂ => m 0 0) (h ![v,w]).2.1
  have he : Prod.swap ∘ ![v,w] = ![v.swap,w.swap] := by
    funext i; fin_cases i <;> rfl
  rw [he, skew_of_trace h ht] at e
  simpa [ev, S, Matrix.mul_apply, Fin.sum_univ_two] using e

theorem block_symm (h : Fixed a) (ht : a.trace = 0) (x y : V) :
    block a x y = block a y x := by
  have e := exchange h ht (left x) (right y)
  change rep (a 0 1) ![right x,left y] = -block a x y at e
  rw [eval_two_swap] at e
  exact (neg_inj.mp e).symm

theorem block_formula (h : Fixed a) (x y z w : V) :
    rep (a 0 1) ![(x,y),(z,w)] = block a x w - block a z y := by
  have hz (v : ℂ) (hv : v = -v) : v = 0 := by linear_combination (1/2:ℂ)*hv
  have hl : rep (a 0 1) ![left x,left z] = 0 :=
    hz _ (by simpa [reflect, left] using reflection h (left x) (left z))
  have hr : rep (a 0 1) ![right y,right w] = 0 := by
    apply hz
    have e := reflection h (right y) (right w)
    rw [show reflect (right y) = -right y by simp [reflect,right],
      show reflect (right w) = -right w by simp [reflect,right],
      eval_two_neg_left, eval_two_neg_right, neg_neg] at e
    exact e
  rw [show (x,y) = left x + right y by simp [left,right],
    show (z,w) = left z + right w by simp [left,right],
    eval_two_left, eval_two_right, eval_two_right, hl, hr, zero_add, add_zero,
    eval_two_swap _ (right y)]
  rfl

theorem fixed_ext {b : Mat (H L 2)}
    (ha : Fixed a) (ha' : a.trace = 0) (hb : Fixed b) (hb' : b.trace = 0)
    (e : ∀ x y, block a x y = block b x y) : a = b := by
  have h : a 0 1 = b 0 1 := by
    apply rep_ext_two
    rintro ⟨x,y⟩ ⟨z,w⟩
    rw [block_formula ha, block_formula hb, e, e]
  rw [skew_of_trace ha ha', skew_of_trace hb hb', h]

end TruthMines.HodgeChernLifting.Torus
