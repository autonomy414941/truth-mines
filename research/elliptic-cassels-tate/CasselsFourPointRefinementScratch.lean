import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Hom.Instances

set_option autoImplicit false
noncomputable section

namespace CasselsFourPointRefinementScratch

variable {A C : Type} [CommGroup A] [CommGroup C] [DecidableEq A]

/-- The Galois-invariant sign used for the four geometric 2-torsion
points of an elliptic curve: positive at the origin, negative elsewhere. -/
def originSign (neg : C) (a : A) : C := if a = 1 then 1 else neg

omit [DecidableEq A] in
theorem product_ne_one_of_distinct (sq : ∀ a : A, a*a = 1)
    {a b : A} (hab : a ≠ b) : a*b ≠ 1 := by
  intro h
  exact hab (mul_left_cancel (h.trans (sq a).symm)).symm

variable [Fintype A] (card : Fintype.card A = 4)
variable (sq : ∀ a : A, a*a = 1)

include card sq in
theorem enumerate_from_two {a b : A} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    (x : A) : x = 1 ∨ x = a ∨ x = b ∨ x = a*b := by
  have hab₁ : a*b ≠ 1 := product_ne_one_of_distinct sq hab
  have hab₂ : a*b ≠ a := fun h => hb (mul_left_cancel (h.trans (mul_one a).symm))
  have hab₃ : a*b ≠ b := fun h => ha (mul_right_cancel (h.trans (one_mul b).symm))
  let S : Finset A := {1,a,b,a*b}
  have hs : S.card = 4 := by
    simp [S,hab,Ne.symm ha,Ne.symm hb,Ne.symm hab₁,Ne.symm hab₂,Ne.symm hab₃]
  have hS : S = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by rw [Finset.card_univ,hs,card])
  have hx : x ∈ S := by rw [hS]; exact Finset.mem_univ x
  simpa only [S,Finset.mem_insert,Finset.mem_singleton] using hx

variable (neg : C) (hneg : neg*neg = 1) (e : A →* A →* C)
variable (hDiag : ∀ a, e a a = 1)
variable (hNondeg : ∀ a, (∀ b, e a b = 1) → a = 1)
variable (hValues : ∀ a b, e a b = 1 ∨ e a b = neg)

include card sq hDiag hNondeg hValues in
theorem value_of_distinct {a b : A} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b) :
    e a b = neg := by
  rcases hValues a b with h | h
  · apply (ha (hNondeg a ?_)).elim
    intro x
    rcases enumerate_from_two card sq ha hb hab x with hx | hx | hx | hx
    · rw [hx,map_one]
    · rw [hx,hDiag]
    · exact hx ▸ h
    · rw [hx,map_mul,hDiag,h,mul_one]
  · exact h

include card sq hneg hDiag hNondeg hValues in
theorem originSign_refines (a b : A) :
    originSign neg (a*b) = originSign neg a * originSign neg b * e a b := by
  by_cases ha : a = 1
  · subst a
    simp [originSign]
  by_cases hb : b = 1
  · subst b
    simp [originSign]
  by_cases hab : a = b
  · subst b
    rw [sq a,hDiag a]
    simp [originSign,ha,hneg]
  · have hp := product_ne_one_of_distinct sq hab
    simp [originSign,ha,hb,hp,hneg,value_of_distinct card sq neg e hDiag hNondeg hValues ha hb hab]

variable {G : Type} [Group G] [MulDistribMulAction G A] [MulDistribMulAction G C]

theorem originSign_equivariant (h : ∀ g : G, g • neg = neg) (g : G) (a : A) :
    originSign neg (g • a) = g • originSign neg a := by
  by_cases ha : a = 1
  · subst a
    simp only [originSign,smul_one,ite_true]
  · have hg : g • a ≠ 1 := by
      intro h'
      apply ha
      simpa only [smul_smul,inv_mul_cancel,one_smul,smul_one] using congrArg (g⁻¹ • ·) h'
    simp [originSign,ha,hg,h]

#print axioms enumerate_from_two
#print axioms originSign_refines
#print axioms originSign_equivariant

end CasselsFourPointRefinementScratch
