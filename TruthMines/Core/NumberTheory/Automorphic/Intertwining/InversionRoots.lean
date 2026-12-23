/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.SimpleRoots
import Mathlib.Order.Hom.Set

/-!
# The inversion roots at a length-increasing simple reflection

We index the genuine subgroup `U ∩ w U⁻ w⁻¹` by target roots. The source root
for the character factor is obtained by applying the inverse permutation and
reversing the two coordinates.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining

open TruthMines.Core.LinearAlgebra.GeneralLinear

noncomputable section

variable {n : ℕ} {i j : Fin n}

/-- The intersection of the strict upper order with the order reversed by the
inverse Weyl permutation. The existing `Pattern.grp` realizes it as a matrix subgroup. -/
def inversionRootPattern (w : Equiv.Perm (Fin n)) : Pattern n where
  lt a b := a < b ∧ w.symm b < w.symm a
  irrefl a ha := lt_irrefl a ha.1
  trans ha hb := ⟨ha.1.trans hb.1,hb.2.trans ha.2⟩

/-- The positive target roots which become negative under the inverse Weyl permutation. -/
def WeylInversion (w : Equiv.Perm (Fin n)) :=
  { p : Fin n × Fin n // (inversionRootPattern w).lt p.1 p.2 }

instance (w : Equiv.Perm (Fin n)) : Fintype (WeylInversion w) :=
  inferInstanceAs (Fintype { p : Fin n × Fin n // p.1 < p.2 ∧ w.symm p.2 < w.symm p.1 })

theorem swap_swap_apply (a : Fin n) : Equiv.swap i j (Equiv.swap i j a) = a := by
  simpa only [Equiv.symm_swap] using (Equiv.swap i j).symm_apply_apply a

theorem simpleMul_inversion_iff {w : Equiv.Perm (Fin n)} (h : IsSimpleRoot i j)
    (ha : w.symm i < w.symm j) (a b : Fin n) :
    (a < b ∧ (Equiv.swap i j * w).symm b < (Equiv.swap i j * w).symm a) ↔
      (a,b) = (i,j) ∨
        (Equiv.swap i j a < Equiv.swap i j b ∧
          w.symm (Equiv.swap i j b) < w.symm (Equiv.swap i j a)) := by
  let s := Equiv.swap i j
  change (a < b ∧ w.symm (s b) < w.symm (s a)) ↔ _
  constructor
  · rintro ⟨hab, hw⟩
    by_cases he : (a,b) = (i,j)
    · exact Or.inl he
    · exact Or.inr ⟨(swap_lt_iff h a b).mpr (Or.inl ⟨hab,he⟩),hw⟩
  · rintro (he | ⟨hab, hw⟩)
    · rcases Prod.mk.inj he with ⟨he₁,he₂⟩
      subst a
      subst b
      exact ⟨h.lt, by simpa only [s, Equiv.swap_apply_left, Equiv.swap_apply_right]⟩
    · refine ⟨?_,hw⟩
      rcases (swap_lt_iff h a b).mp hab with he | he
      · exact he.1
      · rcases Prod.mk.inj he with ⟨he₁,he₂⟩
        subst a
        subst b
        have he' : w.symm j < w.symm i := by
          simpa only [s, Equiv.swap_apply_left, Equiv.swap_apply_right] using hw
        exact (ha.asymm he').elim

/-- In a length-increasing left simple step, conjugate the old root set and adjoin
the single simple root. -/
def simpleMulInversionEquiv (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j)
    (ha : w.symm i < w.symm j) :
    WeylInversion w ⊕ Unit ≃ WeylInversion (Equiv.swap i j * w) := by
  let s := Equiv.swap i j
  let f : WeylInversion w ⊕ Unit → WeylInversion (s * w) := fun p =>
    match p with
    | .inl p =>
      ⟨(s p.val.1,s p.val.2), (simpleMul_inversion_iff h ha _ _).mpr (Or.inr (by
        simp only [s, swap_swap_apply]
        exact p.property))⟩
    | .inr _ => ⟨(i,j), (simpleMul_inversion_iff h ha _ _).mpr (Or.inl rfl)⟩
  have hnot (p : WeylInversion w) : (s p.val.1,s p.val.2) ≠ (i,j) := by
    intro he
    have h₁ := congrArg (s ∘ Prod.fst) he
    have h₂ := congrArg (s ∘ Prod.snd) he
    simp only [Function.comp_apply, s, swap_swap_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at h₁ h₂
    have hp := p.property.1
    rw [h₁,h₂] at hp
    exact h.lt.asymm hp
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b hab
    have he := congrArg Subtype.val hab
    rcases a with a | a <;> rcases b with b | b
    · apply congrArg Sum.inl
      apply Subtype.ext
      exact Prod.ext (s.injective (congrArg Prod.fst he)) (s.injective (congrArg Prod.snd he))
    · exact (hnot a he).elim
    · exact (hnot b he.symm).elim
    · cases a
      cases b
      rfl
  · rintro ⟨⟨a,b⟩,hp⟩
    rcases (simpleMul_inversion_iff h ha a b).mp hp with he | hu
    · exact ⟨Sum.inr (), Subtype.ext he.symm⟩
    · exact ⟨Sum.inl ⟨(s a,s b),hu⟩, Subtype.ext (by
        change (s (s a),s (s b)) = (a,b)
        simp only [s, swap_swap_apply])⟩

theorem simpleMul_inversionCard (w : Equiv.Perm (Fin n)) (h : IsSimpleRoot i j)
    (ha : w.symm i < w.symm j) :
    Fintype.card (WeylInversion (Equiv.swap i j * w)) =
      Fintype.card (WeylInversion w) + 1 := by
  rw [← Fintype.card_congr (simpleMulInversionEquiv w h ha), Fintype.card_sum, Fintype.card_unit]

theorem exists_simple_descent (w : Equiv.Perm (Fin n)) (hw : w ≠ 1) :
    ∃ i j : Fin n, IsSimpleRoot i j ∧ w.symm j < w.symm i := by
  cases n with
  | zero => exact (hw (Subsingleton.elim _ _)).elim
  | succ n =>
    by_contra hn
    have hm : StrictMono w.symm := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro k
      have hh : IsSimpleRoot k.castSucc k.succ := rfl
      exact lt_of_le_of_ne (le_of_not_gt (fun h₁ => hn ⟨_,_,hh,h₁⟩))
        (fun he => hh.lt.ne (w.symm.injective he))
    let e := hm.orderIsoOfSurjective w.symm w.symm.surjective
    have he : e = OrderIso.refl _ := Subsingleton.elim _ _
    apply hw
    apply Equiv.ext
    intro x
    have hpoint : w.symm (w x) = (OrderIso.refl (Fin (n+1))) (w x) :=
      congrArg (fun u : Fin (n+1) ≃o Fin (n+1) => u (w x)) he
    simpa only [Equiv.symm_apply_apply, OrderIso.refl_apply, Equiv.Perm.one_apply] using hpoint.symm

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining
