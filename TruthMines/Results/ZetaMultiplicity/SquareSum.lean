module

public import TruthMines.Results.ZetaMultiplicity.OddOrder
public import Mathlib.Basic.Real.Basic
import all TruthMines.Results.ZetaMultiplicity.StronglyReal
import all TruthMines.Results.ZetaMultiplicity.SplitTorus

/-!
# The square map on SL₂ in even characteristic

After excluding the solutions of g² = 1, the square map is a permutation.
On its exceptional fiber the two off-diagonal entries are free and the
common diagonal entry is uniquely determined.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical
open Matrix Finset

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]

theorem card_square_one (F : Type) [Field F] [Fintype F] [CharP F 2] :
    Fintype.card {g : SL(2,F) // g*g = 1} = Fintype.card F * Fintype.card F := by
  let f : {g : SL(2,F) // g*g = 1} → F × F := fun g => (g.val 0 1, g.val 1 0)
  have hs : Function.Injective (fun t : F => t^2) := fun a b he =>
    (eq_or_eq_neg_of_sq_eq_sq a b he).elim id (fun e => e.trans (CharTwo.neg_eq _))
  rw [← Fintype.card_prod]
  apply Fintype.card_congr (Equiv.ofBijective f ?_)
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    obtain ⟨hb,hc⟩ := Prod.mk.inj (show (x 0 1, x 1 0) = (y 0 1, y 1 0) from h)
    have h₁ := (involution_iff x).mp hx
    have h₂ := (involution_iff y).mp hy
    have ha := x.property.trans y.property.symm
    rw [det_fin_two, det_fin_two, ← h₁, ← h₂, hb, hc] at ha
    have he : x 0 0 = y 0 0 := hs (by simpa only [sq] using sub_left_inj.mp ha)
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact he
    · exact hb
    · exact hc
    · exact h₁.symm.trans (he.trans h₂)
  · rintro ⟨b,c⟩
    obtain ⟨a,ha⟩ := Finite.surjective_of_injective hs (1+b*c)
    change a^2 = 1+b*c at ha
    let x : SL(2,F) := ⟨!![a,b;c,a], by simp [← sq, ha]⟩
    exact ⟨⟨x, (involution_iff _).mpr rfl⟩, rfl⟩

private def squarePerm (g : SL(2,F)) : SL(2,F) :=
  if g*g = 1 then g else g*g

private theorem bijective_squarePerm : Function.Bijective (squarePerm (F := F)) := by
  apply Finite.surjective_iff_bijective.mp
  intro g
  by_cases hg : g*g = 1
  · exact ⟨g, ite_eq_left hg⟩
  obtain ⟨k,hk⟩ := odd_order (mt (involution_iff _).mpr hg)
  have he : g^(k+1) * g^(k+1) = g := by
    rw [← pow_add, show k+1+(k+1) = orderOf g + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]
  have hn : g^(k+1) * g^(k+1) ≠ 1 := fun h => hg (by rw [← he, h, one_mul])
  exact ⟨_, (ite_eq_right hn).trans he⟩

theorem square_sum (f : SL(2,F) → ℝ) (hf : ∀ ⦃x y⦄, IsConj x y → f x = f y) :
    ∑ g, f (g*g) - ∑ g, f g =
      (Fintype.card F + 1 : ℝ) *
        (Fintype.card F * f 1 - ∑ x : Odd.translations F, f x.val) := by
  let d := f 1 - f (upper 1 1)
  have ha (g : SL(2,F)) :
      f (g*g) - f (squarePerm g) =
        (if g*g = 1 then d else 0) - (if g = 1 then d else 0) := by
    by_cases he : g = 1
    · simp [he, squarePerm]
    by_cases hg : g*g = 1
    · simp [squarePerm, hg, he, d, hf (single he hg)]
    simp [squarePerm, hg, he]
  have hu (x : Odd.translations F) :
      f 1 - f x.val = d - (if x = 1 then d else 0) := by
    by_cases he : x = 1
    · simp [he]
    have hn : x.val ≠ 1 := fun h => he (Subtype.ext h)
    rw [ite_eq_right he, sub_zero, ← hf (single hn (involutions.square x.val x.property))]
  have hh := congrArg (fun y : Odd.translations F → ℝ => ∑ i, y i) (funext hu)
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq',
    mem_univ, ite_true, Fintype.card_eq_nat_card, Odd.card_translations] at hh
  rw [Nat.card_eq_fintype_card] at hh
  have he := Equiv.sum_comp (Equiv.ofBijective _ bijective_squarePerm) f
  change ∑ g, f (squarePerm g) = _ at he
  rw [← he, ← sum_sub_distrib]
  simp only [ha, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  rw [← sum_filter, sum_const, ← Fintype.card_subtype, card_square_one, nsmul_eq_mul,
    Nat.cast_mul, hh]
  ring

end TruthMines.ZetaMultiplicity.Split
