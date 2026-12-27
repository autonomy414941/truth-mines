module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FrobeniusTrace
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.QuadraticBaseChange.QuadraticFiniteFieldEuler

/-! # The actual finite-field good Euler polynomial under arbitrary base change -/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

open Polynomial WeierstrassCurve
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

variable {k L : Type} [Field k] [Finite k] [Field L] [Finite L] [Algebra k L]

/-- Over any coefficient ring, the inverse good Euler polynomial over
a finite extension factors as (1-α^n X)(1-β^n X) for the two
characteristic roots of the base curve and the extension degree n.
Over the complex numbers these powers are the reciprocal roots of
the Euler polynomial. Every residue degree is included, in particular
characteristics two and three and repeated roots. The universe of
the fields matches the existing goodFiniteFieldEuler definition. -/
theorem goodFiniteFieldEuler_baseChange_eq_powerRoots
    (W : WeierstrassCurve k) [W.IsElliptic]
    {R : Type*} [CommRing R] (α β : R)
    (hs : α+β=((Nat.card k : ℤ)+1-Nat.card W.toAffine.Point : ℤ))
    (hp : α*β=(Nat.card k : ℤ)) :
    (goodFiniteFieldEuler (W.baseChange L)).map (Int.castRingHom R) =
      (1-C (α^(Module.finrank k L))*X)*(1-C (β^(Module.finrank k L))*X) := by
  let n := Module.finrank k L
  letI : Fintype k := Fintype.ofFinite k
  letI : Fintype L := Fintype.ofFinite L
  have hcard : Nat.card L=(Nat.card k)^n := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank (K:=k) (V:=L)
  have ht := finiteField_pointCount_eq_rootSum W L α β hs hp
  change (Nat.card (W.baseChange L).toAffine.Point : R)=
    (Nat.card L : R)+1-α^n-β^n at ht
  have htr : (Nat.card L : R)+1-Nat.card (W.baseChange L).toAffine.Point = α^n+β^n := by
    linear_combination -ht
  have hprod : (Nat.card L : R)=α^n*β^n := by
    rw [hcard,Nat.cast_pow,← mul_pow]
    exact congrArg (fun z:R => z^n) (by exact_mod_cast hp.symm)
  unfold goodFiniteFieldEuler
  simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_one,Polynomial.map_X,Polynomial.map_C,Int.coe_castRingHom,
    Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_one]
  rw [htr,hprod,map_add,map_mul]
  ring

end TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction

