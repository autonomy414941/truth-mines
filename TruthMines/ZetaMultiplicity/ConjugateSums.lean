module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Summing over conjugate subgroups with trivial intersections

We sum a class function over the union of the conjugates of a subgroup,
excluding the identity. Double counting gives a factor of the relative
normalizer order, without choosing representatives of its cosets.
-/

@[expose] public noncomputable section

open scoped Classical
open Finset Subgroup

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] {H C : Subgroup G}

def reducer (H C : Subgroup G) : Subgroup G := H ⊓ normalizer (C : Set G)

def DisjointConjugates (H C : Subgroup G) : Prop :=
  ∀ x ∈ C, x ≠ 1 → ∀ g ∈ H, MulAut.conj g x ∈ C → g ∈ normalizer (C : Set G)

variable [Fintype G]

def bundle (H C : Subgroup G) : Finset H :=
  univ.filter fun y : H => y.val ≠ 1 ∧ ∃ g : H, MulAut.conj g.val y.val ∈ C

theorem mem_bundle {y : H} :
    y ∈ bundle H C ↔ y.val ≠ 1 ∧ ∃ g : H, MulAut.conj g.val y.val ∈ C := by
  simp [bundle]

private theorem column (f : G → ℝ)
    (hf : ∀ ⦃x y⦄, IsConj x y → f x = f y) (hc : C ≤ H) (g : H) :
    ∑ y : H, (if y.val ≠ 1 ∧ MulAut.conj g.val y.val ∈ C then f y.val else 0) =
      ∑ x : C, f x.val - f 1 := by
  rw [← sum_filter, ← Subgroup.coe_one C, ← sum_erase_eq_sub (f := fun x : C => f x.val) (a := (1 : C)) (h := mem_univ _)]
  simp only [Subgroup.coe_one]
  symm
  let i : C → H := fun x => g⁻¹ * ⟨x.val, hc x.property⟩ * g
  have hi (x : C) : MulAut.conj g.val (i x).val = x.val := by
    simp [i, MulAut.conj_apply, mul_assoc]
  refine sum_bij (fun x _ => i x) ?_ ?_ ?_ ?_
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_, by rw [hi]; exact x.property⟩
    intro he
    exact (mem_erase.mp hx).1 (Subtype.ext ((hi x).symm.trans (by simp [he])))
  · intro x _ y _ e
    exact Subtype.ext (by rw [← hi, ← hi y, e])
  · intro y hy
    obtain ⟨_, hn, h⟩ := mem_filter.mp hy
    refine ⟨⟨_, h⟩, mem_erase.mpr ⟨?_, mem_univ _⟩, ?_⟩
    · intro he
      apply hn
      apply (MulAut.conj g.val).injective
      rw [map_one]
      exact congrArg Subtype.val he
    · exact Subtype.ext ((MulAut.conj g.val).injective (hi _))
  · intro x _
    exact hf (isConj_iff.mpr ⟨g.val⁻¹, by simp [i]⟩)

private theorem row (f : G → ℝ) (hu : DisjointConjugates H C) (y : H) :
    ∑ g : H, (if y.val ≠ 1 ∧ MulAut.conj g.val y.val ∈ C then f y.val else 0) =
      if y ∈ bundle H C then (Nat.card (reducer H C) : ℝ) * f y.val else 0 := by
  split_ifs with h
  · obtain ⟨hn, w, hw⟩ := mem_bundle.mp h
    have hu' (g : H) (hg : MulAut.conj g.val y.val ∈ C) :
        g.val * w.val⁻¹ ∈ reducer H C := by
      refine ⟨H.mul_mem g.property (H.inv_mem w.property), hu _ hw ?_ _
        (H.mul_mem g.property (H.inv_mem w.property)) ?_⟩
      · exact fun he => hn ((MulAut.conj w.val).injective (he.trans (map_one _).symm))
      · simpa [MulAut.conj_apply, mul_assoc] using hg
    rw [← sum_filter, Nat.card_eq_fintype_card, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    symm
    refine sum_bij (fun l _ => (⟨l.val, l.property.1⟩ : H) * w) ?_ ?_ ?_ (by intros; rfl)
    · intro l _
      refine mem_filter.mpr ⟨mem_univ _, hn, ?_⟩
      rw [Subgroup.coe_mul, map_mul, MulAut.mul_apply]
      exact (mem_normalizer_iff.mp l.property.2 _).mp hw
    · intro l _ m _ e
      exact Subtype.ext (congrArg (fun x : H => x.val) (mul_right_cancel e))
    · intro g hg
      exact ⟨⟨_, hu' g (mem_filter.mp hg).2.2⟩, mem_univ _,
        Subtype.ext (by simp)⟩
  · exact sum_eq_zero fun g _ => ite_eq_right fun e => h (mem_bundle.mpr ⟨e.1, g, e.2⟩)

theorem bundle_sum (f : G → ℝ) (hf : ∀ ⦃x y⦄, IsConj x y → f x = f y)
    (hc : C ≤ H) (hu : DisjointConjugates H C) :
    (Nat.card (reducer H C) : ℝ) * ∑ y ∈ bundle H C, f y.val =
      (Nat.card H : ℝ) * (∑ x : C, f x.val - f 1) := by
  have e := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun y _ => row f hu y)
  rw [sum_comm] at e
  simp_rw [column f hf hc] at e
  rw [← sum_filter, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at e
  rw [Nat.card_eq_fintype_card (α := H)]
  simpa using e.symm

end TruthMines.ZetaMultiplicity
