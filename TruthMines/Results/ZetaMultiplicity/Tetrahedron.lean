module

public import TruthMines.Results.ZetaMultiplicity.Statement
public import TruthMines.Results.ZetaMultiplicity.Klein
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# A tetrahedral subgroup from two involutions and a rotation

The rotation cycles the three nonidentity elements of the four group.
Each of the other two cosets is a conjugacy class inside the subgroup.
This gives the class sum without an appeal to a character table.
-/

@[expose] public noncomputable section

open Finset Subgroup
open scoped Classical Pointwise

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity.Odd

variable {G : Type*} [Group G]

namespace Frame

variable {x y r : G} (h : Frame x y r)

include h

theorem order : orderOf r = 3 := by
  apply orderOf_eq_prime h.cube
  intro hr
  have he := h.second
  rw [hr, one_mul, mul_one] at he
  exact h.nontrivial (mul_right_cancel (he.symm.trans (one_mul y).symm))

theorem rotate :
    y * y = 1 ∧ y * x = x * y ∧ r * (x*y) = x * r := by
  have hy : IsConj x y := ⟨toUnits r, h.first⟩
  have hz : IsConj x (x*y) := hy.trans ⟨toUnits r, h.second⟩
  have inv {a : G} (he : IsConj x a) : a⁻¹ = a := by
    have hh := IsConj.pow 2 he
    rw [sq, sq, h.square, isConj_one_right] at hh
    exact inv_eq_of_mul_eq_one_right hh
  have hh : y*x = x*y := by
    simpa only [mul_inv_rev, inv (IsConj.refl x), inv hy] using inv hz
  have hy' : y*y = 1 := by simpa only [inv hy] using inv_mul_cancel y
  refine ⟨hy', hh, ?_⟩
  rw [← mul_assoc, h.first, mul_assoc, h.second, ← mul_assoc, ← mul_assoc, hh,
    mul_assoc x y y, hy', mul_one]

theorem conj (v : G) (hv : v = 1 ∨ v = x ∨ v = y ∨ v = x*y) :
    IsConj r (v*r) ∧ IsConj (r^2) (v*r^2) := by
  obtain ⟨hy, hc, hz⟩ := h.rotate
  have h₁ : r^2*x = x*y*r^2 := by rw [sq, mul_assoc, h.first, ← mul_assoc, h.second, mul_assoc]
  have h₂ : r^2*y = x*r^2 := by rw [sq, mul_assoc, h.second, ← mul_assoc r (x*y), hz, mul_assoc]
  have h₃ : r^2*(x*y) = y*r^2 := by rw [sq, mul_assoc, hz, ← mul_assoc, h.first, mul_assoc]
  have hxy : x*(x*y) = y := by rw [← mul_assoc, h.square, one_mul]
  have hzy : x*y*y = x := by rw [mul_assoc, hy, mul_one]
  have hzx : x*y*x = y := by rw [mul_assoc, hc, hxy]
  have hyz : y*(x*y) = x := by rw [← mul_assoc, hc, hzy]
  have conj' (a b c d : G) (he : a*b = c*a) (hm : d*c = b) : IsConj a (d*a) := by
    refine ⟨toUnits b, ?_⟩
    change b*a = d*a*b
    rw [mul_assoc, he, ← mul_assoc, hm]
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨by rw [one_mul], by rw [one_mul]⟩
  · exact ⟨conj' _ _ _ _ h.second hxy, conj' _ _ _ _ h₃ rfl⟩
  · exact ⟨conj' _ _ _ _ hz hc, conj' _ _ _ _ h₁ hyz⟩
  · exact ⟨conj' _ _ _ _ h.first hzy, conj' _ _ _ _ h₂ hzx⟩

omit h in
private def joinEquiv (V C : Subgroup G) (hd : Disjoint V C)
    (hn : C ≤ normalizer V) : V × C ≃ ↥(V ⊔ C) :=
  Equiv.ofBijective (fun p => ⟨p.1.val * p.2.val, Subgroup.mul_mem _
    (le_sup_left (a := V) (b := C) p.1.property)
    (le_sup_right (a := V) (b := C) p.2.property)⟩) (by
      constructor
      · rintro ⟨a, b⟩ ⟨c, d⟩ he
        replace he : a.val * b.val = c.val * d.val := congrArg Subtype.val he
        have h₁ : c.val⁻¹ * a.val = d.val * b.val⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← he, mul_inv_cancel_right]
        have hv : c.val⁻¹ * a.val ∈ V ⊓ C := ⟨V.mul_mem (V.inv_mem c.property) a.property,
          h₁.symm ▸ C.mul_mem d.property (C.inv_mem b.property)⟩
        have he' : c.val⁻¹ * a.val = 1 := by rw [disjoint_iff.mp hd] at hv; exact hv
        obtain rfl : c = a := Subtype.ext (inv_mul_eq_one.mp he')
        exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
      · rintro ⟨z, hz⟩
        change z ∈ (↑(V ⊔ C) : Set G) at hz
        rw [coe_mul_of_right_le_normalizer_left V C hn] at hz
        obtain ⟨v, hv, c, hc, he⟩ := hz
        exact ⟨(⟨v, hv⟩, ⟨c, hc⟩), Subtype.ext he⟩)

omit h in
theorem cyclic_sum {R : Type*} [AddCommMonoid R] [Fintype G] {a : G} {n : ℕ} (ha : orderOf a = n) (f : G → R) :
    ∑ c : zpowers a, f c = ∑ i : Fin n, f (a ^ (i : ℕ)) := by
  subst n
  exact (Equiv.sum_comp (finEquivZPowers (isOfFinOrder_of_finite a)) (fun c => f c.val)).symm

theorem klein_kernel [Finite G] :
    ∃ V : Subgroup G, zpowers x ⊔ zpowers y = V ∧
      (∀ a, a ∈ V ↔ a = 1 ∨ a = x ∨ a = y ∨ a = x*y) ∧ Nat.card V = 4 ∧
      zpowers r ≤ normalizer V ∧
      ∀ g : G, transporters g 1 + 3 * transporters g x = 4 * fixed g V := by
  have hy : IsConj x y := ⟨toUnits r, h.first⟩
  have hz : IsConj x (x*y) := hy.trans ⟨toUnits r, h.second⟩
  obtain ⟨V, hv, hv4, hvsum⟩ := four_group h.nontrivial h.square hy hz
  have hV : zpowers x ⊔ zpowers y = V := by
    refine le_antisymm (sup_le (zpowers_le.mpr ((hv _).mpr (by simp)))
      (zpowers_le.mpr ((hv _).mpr (by simp)))) ?_
    have hx : x ∈ zpowers x ⊔ zpowers y := zpowers_le.mp le_sup_left
    have hy' : y ∈ zpowers x ⊔ zpowers y := zpowers_le.mp le_sup_right
    intro a ha
    rcases (hv a).mp ha with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact hx
    · exact hy'
    · exact mul_mem hx hy'
  have hn : zpowers r ≤ normalizer V := by
    rw [zpowers_le, mem_normalizer_iff]
    intro a
    rw [hv, hv, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul,
      mul_inv_eq_iff_eq_mul, one_mul, ← h.first, ← h.second, ← h.rotate.2.2]
    simp only [mul_right_inj, mul_eq_left]
    tauto
  exact ⟨V,hV,hv,hv4,hn,hvsum⟩

theorem class_sum [Fintype G] : Nat.card (tetra x y r) = 12 ∧ ∀ g : G,
    12 * fixed g (tetra x y r) = transporters g 1 + 3 * transporters g y +
      4 * (transporters g r + transporters g (r^2)) := by
  have hy : IsConj x y := ⟨toUnits r, h.first⟩
  obtain ⟨V,hV,hv,hv4,hn,hvsum⟩ := h.klein_kernel
  have hc : Nat.card (zpowers r) = 3 := (Nat.card_zpowers _).trans h.order
  have hd : Disjoint V (zpowers r) :=
    disjoint_of_coprime_natCard (by rw [hv4, hc]; decide)
  let e := joinEquiv V (zpowers r) hd hn
  rw [tetra, hV]
  have h12 : Nat.card ↥(V ⊔ zpowers r) = 12 := by
    rw [← Nat.card_congr e, Nat.card_prod, hv4, hc]
  refine ⟨h12, fun g => ?_⟩
  have he := sum_transporters g (V ⊔ zpowers r)
  rw [h12, ← Equiv.sum_comp e, Fintype.sum_prod_type] at he
  change (∑ v : V, ∑ c : zpowers r, transporters g (v.val * c.val)) = _ at he
  have hs (v : V) : (∑ c : zpowers r, transporters g (v.val * c.val)) =
      transporters g v.val + (transporters g r + transporters g (r^2)) := by
    obtain ⟨h₁, h₂⟩ := h.conj v.val ((hv _).mp v.property)
    rw [cyclic_sum h.order (fun a => transporters g (v.val * a)), Fin.sum_univ_three]
    change transporters g (v.val * r^0) + transporters g (v.val * r^1) +
      transporters g (v.val * r^2) = _
    rw [pow_zero, mul_one, pow_one, ← transporters_conj g h₁, ← transporters_conj g h₂, add_assoc]
  simp_rw [hs] at he
  rw [sum_add_distrib, sum_transporters, sum_const, card_univ, ← Nat.card_eq_fintype_card,
    hv4, smul_eq_mul, ← hvsum, transporters_conj g hy] at he
  exact he.symm

end Frame
end TruthMines.ZetaMultiplicity.Odd
