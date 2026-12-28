module

public import TruthMines.Results.ZetaMultiplicity.ReflectionCoset
public import TruthMines.Results.ZetaMultiplicity.Cosets
import Mathlib.Algebra.Group.Semiconj.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Propagating equality from one class of involutions

Suppose G is strongly real and has a single class of involutions.
Fix a nontrivial elementary abelian 2-subgroup U. Every element is
in a subgroup D with a subgroup C of index two whose outside coset
consists of involutions. The permutation characters on U, C, and D
are therefore related without reference to a character table.
-/

@[expose] public noncomputable section

open Finset Subgroup
open scoped Classical

open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {G : Type*} [Group G] {U : Subgroup G}

structure Involutions (U : Subgroup G) : Prop where
  nontrivial : 1 < Nat.card U
  square : ∀ u ∈ U, u*u = 1
  single : ∀ {i j : G}, i ≠ 1 → i*i = 1 → j ≠ 1 → j*j = 1 → IsConj i j
  reverse : ∀ g : G, g*g ≠ 1 → ∃ j : G, j*j = 1 ∧ j*g = g⁻¹*j

namespace Involutions

variable [Fintype G] (h : Involutions U)

include h

theorem transporter {j : G} (hj : j*j = 1) (hn : j ≠ 1) (x : G) :
    Nat.card U * fixed x U =
      fixed x ⊥ + (Nat.card U - 1) * transporters x j := by
  rw [← sum_transporters, ← add_sum_erase _ _ (mem_univ (1 : U)), Subgroup.coe_one,
    transporters_one]
  congr 1
  apply Eq.trans (sum_congr rfl (g := fun _ => transporters x j) ?_)
  · rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
      Nat.card_eq_fintype_card]
  intro u hu
  exact transporters_conj x (h.single (fun he => (mem_erase.mp hu).1 (Subtype.ext he))
    (h.square _ u.property) hn hj)

private theorem dihedral {j : G} (hj : j*j = 1) (C : Subgroup G) (hn : j ∉ C)
    (hi : ∀ c ∈ C, j*c = c⁻¹*j) :
    ∃ D : Subgroup G, j ∈ D ∧ C ≤ D ∧ 2 * Nat.card C = Nat.card D ∧ ∀ x : G,
      (2*(Nat.card U-1)) * fixed x D + 1 * fixed x ⊥ =
        (Nat.card U-1) * fixed x C + Nat.card U * fixed x U := by
  have hn' : j ≠ 1 := fun e => hn (e.symm ▸ C.one_mem)
  have hc : ∀ c ∈ C, IsConj (c*j) j := by
    intro c hC
    refine h.single (fun e => hn ((eq_inv_of_mul_eq_one_right e).symm ▸ C.inv_mem hC)) ?_ hn' hj
    rw [mul_assoc, ← mul_assoc j c, hi c hC, mul_assoc, hj, mul_one, mul_inv_cancel]
  obtain ⟨D, hD, hle, hcard, he⟩ := reflection_extension hj C hn hi hc
  refine ⟨D, hD, hle, hcard, fun x => ?_⟩
  rw [mul_comm 2, mul_assoc, he, mul_add, h.transporter hj hn', one_mul]
  omega

theorem cover {g : G} (hg : g ≠ 1) :
    ∃ C D : Subgroup G, g ∈ D ∧ C ≤ D ∧ 2 * Nat.card C = Nat.card D ∧ ∀ x : G,
      (2*(Nat.card U-1)) * fixed x D + 1 * fixed x ⊥ =
        (Nat.card U-1) * fixed x C + Nat.card U * fixed x U := by
  by_cases hh : g*g = 1
  · exact ⟨⊥, h.dihedral hh ⊥ (by simpa) (by simp)⟩
  obtain ⟨j, hj, hr⟩ := h.reverse g hh
  have hn : j ∉ zpowers g := by
    intro he
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp he
    have hc : g^n * g = g * g^n := (Commute.refl g).zpow_left n
    have hx : g = g⁻¹ := mul_right_cancel (hc.symm.trans hr)
    exact hh (mul_eq_one_iff_eq_inv.mpr hx)
  have hi : ∀ c ∈ zpowers g, j*c = c⁻¹*j := by
    rintro c hc
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp hc
    rw [← inv_zpow]
    exact (show SemiconjBy j g g⁻¹ from hr).zpow_right n
  obtain ⟨D, _, hD, hc, he⟩ := h.dihedral hj _ hn hi
  exact ⟨_, D, hD (mem_zpowers g), hD, hc, he⟩

end Involutions

end TruthMines.ZetaMultiplicity
