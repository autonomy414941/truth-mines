import Mathlib.Algebra.Exact.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Finite

set_option autoImplicit false
noncomputable section

namespace CasselsExactFiniteSizeScratch

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

/-- The finite-cardinality step used in the induction on a finite Galois
group, after ordinary degree-two inflation–restriction. -/
theorem finite_card_le_of_exact [Finite X] [Finite Z] (f : X →+ Y) (g : Y →+ Z)
    (h : Function.Exact f g) : Finite Y ∧ Nat.card Y ≤ Nat.card X * Nat.card Z := by
  have hk : g.ker = f.range := SetLike.ext fun y => h y
  let : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  let : Finite g.ker := hk.symm ▸ inferInstanceAs (Finite f.range)
  let : Finite (Y ⧸ g.ker) :=
    Finite.of_equiv g.range (QuotientAddGroup.quotientKerEquivRange g).toEquiv.symm
  let : Finite Y := Finite.of_addSubgroup_quotient g.ker
  refine ⟨inferInstance,?_⟩
  have hf : Nat.card f.range ≤ Nat.card X :=
    Nat.card_le_card_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hg : Nat.card g.range ≤ Nat.card Z :=
    Nat.card_le_card_of_injective g.range.subtype Subtype.val_injective
  calc
    _ = Nat.card g.ker * Nat.card g.range := (AddSubgroup.card_ker_mul_card_range g).symm
    _ ≤ _ := Nat.mul_le_mul (hk.symm ▸ hf) hg

#print axioms finite_card_le_of_exact

end CasselsExactFiniteSizeScratch
