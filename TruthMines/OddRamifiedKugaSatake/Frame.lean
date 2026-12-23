module

public import TruthMines.OddRamifiedKugaSatake.Realization
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

/-!
# Oriented planes and the weight-one complex structure

An ordered positive orthonormal frame determines an even Clifford
element squaring to -1. The complex structure is left multiplication
by this element. Intertwiners are checked on the actual even algebras.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra

variable {U Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
  {q : QuadraticForm ℝ U} {r : QuadraticForm ℝ Z}

/-- Ordered orthonormal basis of an oriented positive plane. -/
structure Frame (q : QuadraticForm ℝ U) where
  x : U
  y : U
  first : q x = 1
  second : q y = 1
  perp : QuadraticMap.polar q x y = 0

namespace Frame

/-- Transport both basis vectors by a real isometry. -/
def push (P : Frame q) (g : q.IsometryEquiv r) : Frame r where
  x := g P.x
  y := g P.y
  first := (g.map_app _).trans P.first
  second := (g.map_app _).trans P.second
  perp := by
    rw [QuadraticMap.polar, ← map_add, g.map_app, g.map_app, g.map_app]
    exact P.perp

/-- The even element giving the weight-one complex structure. -/
def volume (P : Frame q) : even q := (even.ι q).bilin P.x P.y

theorem anticommuting (P : Frame q) : (even.ι q).bilin P.y P.x = -P.volume := by
  have h := (even.ι q).contract (P.x + P.y)
  rw [map_add (even.ι q).bilin, LinearMap.add_apply, map_add, map_add,
    EvenHom.contract, EvenHom.contract, QuadraticMap.map_add q, P.perp,
    add_zero, map_add] at h
  unfold volume
  exact eq_neg_of_add_eq_zero_left (by linear_combination (norm := abel) h)

theorem volume_square (P : Frame q) : P.volume * P.volume = -1 := by
  have h := (even.ι q).contract_mid P.x P.y P.x
  rw [P.anticommuting, mul_neg, P.second, one_smul, EvenHom.contract, P.first, map_one] at h
  exact neg_eq_iff_eq_neg.mp h

/-- The Kuga–Satake complex structure. -/
def J (P : Frame q) : Module.End ℝ (even q) := LinearMap.mulLeft ℝ P.volume

@[simp] theorem J_apply (P : Frame q) (c : even q) : P.J c = P.volume * c := rfl

theorem J_square (P : Frame q) (c : even q) : P.J (P.J c) = -c := by
  rw [J_apply, J_apply, ← mul_assoc, volume_square, neg_one_mul]

theorem J_right (P : Frame q) (c d : even q) : P.J (c * d) = P.J c * d := by
  rw [J_apply, J_apply, mul_assoc]

theorem volume_push (P : Frame q) (g : q.IsometryEquiv r) :
    Spin.evenEquiv g P.volume = (P.push g).volume :=
  Spin.evenEquiv_ι g P.x P.y

theorem J_push (P : Frame q) (g : q.IsometryEquiv r) (c : even q) :
    Spin.evenEquiv g (P.J c) = (P.push g).J (Spin.evenEquiv g c) := by
  rw [J_apply, J_apply, map_mul, volume_push]

theorem J_match (P : Frame q) (D : Frame r) (g : q.IsometryEquiv r)
    (hx : g P.x = D.x) (hy : g P.y = D.y) (c : even q) :
    Spin.evenEquiv g (P.J c) = D.J (Spin.evenEquiv g c) := by
  rw [J_apply, J_apply, map_mul, volume, volume, Spin.evenEquiv_ι, hx, hy]

end Frame

end KS

end TruthMines.OddRamifiedKugaSatake
