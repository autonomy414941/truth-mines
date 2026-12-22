/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.CosetClassification
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Euler
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Operator
import TruthMines.Core.NumberTheory.Arith.Place.Residue
import Mathlib.Data.Fintype.BigOperators

/-!
# The minuscule spherical eigenvalue at the identity

At an actual finite place of a number field, with the integer subgroup
of volume one, the double coset of `diag(π,…,π,1,…,1)` with `r`
uniformizers has eigenvalue `q^(r(n-r)/2) e_r(α)` in normalized
unramified principal series. Here `e_r` is the signed coefficient of
the native inverse Euler polynomial. No coset decomposition,
spherical vector, or residue-field cardinality is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open Minuscule
open TruthMines.Core.NumberTheory.Arith
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

local notation "ResidueAt" => (fun v : FinPlace K => Local.res (Place.Completion (Place.fin v)))

private theorem residueCardSqrt_sq (v : FinPlace K) :
    (residueCardSqrt v : ℂ)^2 = (v.asIdeal.absNorm : ℂ) := by
  change (↑(Real.sqrt (v.asIdeal.absNorm : ℝ)) : ℂ)^2 = _
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]

private theorem residueAt_finite (v : FinPlace K) : Finite (ResidueAt v) := by
  apply Nat.finite_of_card_ne_zero
  change Nat.card (Local.res v.place.Completion) ≠ 0
  rw [v.card_res,v.absNorm_eq]
  exact (pow_pos v.resPrime.property.pos _).ne'

private theorem sphericalValueAt_sameCoset (v : FinPlace K) (α : Fin n → ℂˣ)
    (f : UnramifiedSphericalSpace v α) {x y : FinitePlaceGL n v}
    (h : QuotientGroup.mk (s := finitePlaceIntegralSubgroup n v) x = QuotientGroup.mk y) :
    f.valueAt v α x = f.valueAt v α y := by
  have hAct := sphericalAction_eq_of_coset_eq (n := n) (V := UnramifiedPrincipalSeriesSpace v α)
    v (unramifiedPrincipalSeries v α) f (x := x) (y := y) h
  have hVal := congrArg (fun z : UnramifiedPrincipalSeriesSpace v α => z.val.val 1) hAct
  change f.valueAt v α (1*x) = f.valueAt v α (1*y) at hVal
  simpa only [one_mul] using hVal

private theorem minuscule_cell_character_sum (v : FinPlace K) (α : Fin n → ℂˣ)
    (J : Finset (Fin n)) [Fintype (ResidueAt v)] :
    (∑ c : minusculeFreePositions J → ResidueAt v,
      (normalizedUnramifiedCharacter v α (schubertRepresentative v J c) : ℂ)) =
      (residueCardSqrt v : ℂ)^(J.card*(n-J.card)) * ∏ i ∈ J, (α i : ℂ) := by
  classical
  let z : minusculeFreePositions J → ResidueAt v := fun _ => 0
  let C := (residueCardSqrt v : ℂ)
  let h (c : minusculeFreePositions J → ResidueAt v) :=
    normalizedUnramifiedCharacter v α (schubertRepresentative v J c)
  have hconst (c : minusculeFreePositions J → ResidueAt v) : h c = h z := by
    apply mul_left_cancel (a := (residueCardSqrt v)^(2*(minusculeFreePositions J).card))
    exact (minuscule_normalizedCharacter_compensation v α J _
      (schubertRepresentative_diagonal_order v J c)).trans
      (minuscule_normalizedCharacter_compensation v α J _
        (schubertRepresentative_diagonal_order v J z)).symm
  have hq : Fintype.card (ResidueAt v) = v.asIdeal.absNorm := by
    exact Nat.card_eq_fintype_card.symm.trans v.card_res
  change (∑ c, (h c : ℂ)) = C^_ * _
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_coe,hq,Nat.cast_pow]
  change (v.asIdeal.absNorm : ℂ)^_ * _ = _
  rw [← residueCardSqrt_sq v,← pow_mul]
  simpa only [map_mul,map_pow,map_prod,Units.coeHom_apply] using
    congrArg (Units.coeHom ℂ) (minuscule_normalizedCharacter_compensation v α J _
      (schubertRepresentative_diagonal_order v J z))

/-- The native spherical sum on the normalized vector, evaluated at the identity. -/
theorem minusculeSphericalEigenvalue_identity (v : FinPlace K) (α : Fin n → ℂˣ)
    (I : Finset (Fin n)) :
    sphericalDoubleCosetValue v (minusculeDiagonal v I) α (normalizedSphericalVector v α) 1 =
      (residueCardSqrt v : ℂ)^(I.card*(n-I.card)) * minusculeEulerCoefficient α I.card := by
  classical
  let S := sphericalCosetSupport v (minusculeDiagonal v I)
  let hS := sphericalCosetSupport_finite v (minusculeDiagonal v I)
  let : Fintype S := hS.fintype
  let : Finite (ResidueAt v) := residueAt_finite v
  let : Fintype (ResidueAt v) := Fintype.ofFinite _
  let JType := {J : Finset (Fin n) // J.card = I.card}
  let CellData := Σ J : JType, minusculeFreePositions J.val → ResidueAt v
  let f := normalizedSphericalVector v α
  let e : CellData ≃ S := minusculeSchubertClassEquiv v I
  let value (t : CellData) : ℂ :=
    normalizedUnramifiedCharacter v α (schubertRepresentative v t.1.val t.2)
  let C := (residueCardSqrt v : ℂ)
  have he (t : CellData) :
      f.valueAt v α (Quotient.out (e t).val) = value t := by
    let b := schubertRepresentative v t.1.val t.2
    have hq : QuotientGroup.mk (s := finitePlaceIntegralSubgroup n v) b.val = (e t).val := rfl
    have ho : QuotientGroup.mk (s := finitePlaceIntegralSubgroup n v)
        (Quotient.out (e t).val) = (e t).val := Quotient.out_eq _
    calc
      _ = f.valueAt v α b.val := sphericalValueAt_sameCoset v α f (ho.trans hq.symm)
      _ = _ := by
        simpa only [Subgroup.coe_one,mul_one] using
          normalizedSphericalVector_apply v α b (1 : finitePlaceIntegralSubgroup n v)
  change (∑ c ∈ hS.toFinset, f.valueAt v α (1 * Quotient.out c)) = C^_ * _
  simp only [one_mul]
  calc
    _ = ∑ c : S, f.valueAt v α (Quotient.out c.val) :=
      Finset.sum_subtype _ (by intro c; simp [S]) _
    _ = ∑ t : CellData, value t := by
      rw [← e.sum_comp (fun c : S => f.valueAt v α (Quotient.out c.val))]
      exact Finset.sum_congr rfl (fun t _ => he t)
    _ = ∑ J : JType, ∑ c : minusculeFreePositions J.val → ResidueAt v,
        (normalizedUnramifiedCharacter v α (schubertRepresentative v J.val c) : ℂ) :=
      Fintype.sum_sigma' (ι := JType)
        (α := fun J => minusculeFreePositions J.val → ResidueAt v)
        (fun J c => (normalizedUnramifiedCharacter v α (schubertRepresentative v J.val c) : ℂ))
    _ = ∑ J : JType, C^(I.card*(n-I.card)) * ∏ i ∈ J.val, (α i : ℂ) := by
      apply Finset.sum_congr rfl
      intro J _
      simpa only [J.property] using minuscule_cell_character_sum v α J.val
    _ = _ := by
      rw [← Finset.mul_sum,minusculeEulerCoefficient_eq_sum]
      congr 1
      symm
      exact Finset.sum_subtype _ (by intro J; simp [Finset.mem_powersetCard])
        (fun J => ∏ i ∈ J, (α i : ℂ))

end

end TruthMines.Core.NumberTheory.Automorphic
