import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.FieldTheory.PrimitiveElement

/-! A common Frobenius power of finitely many algebraic elements is
contained in a simple separable extension. -/

open IntermediateField

namespace TruthMines.SliceBoundary

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem primitive [Algebra.IsAlgebraic K E] (s : Set E) (hs : s.Finite)
    (h : s ⊆ (separableClosure K E : Set E)) : ∃ z : E, s ⊆ (K⟮z⟯ : Set E) := by
  let L := adjoin K s
  let : Finite s := hs
  let : FiniteDimensional K L := finiteDimensional_adjoin
    fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  let : Algebra.IsSeparable K L :=
    (isSeparable_adjoin_iff_isSeparable K E).mpr
      (fun x hx => mem_separableClosure_iff.mp (h hx))
  obtain ⟨z,hz⟩ := Field.exists_primitive_element K L
  refine ⟨z.val, ?_⟩
  intro x hx
  let y : L := ⟨x,subset_adjoin K s hx⟩
  have hy : y ∈ K⟮z⟯ := hz.symm ▸ (show y ∈ (⊤ : IntermediateField K L) from mem_top)
  suffices ∀ w ∈ K⟮z⟯, w.val ∈ K⟮z.val⟯ from this y hy
  intro w hw
  induction hw using IntermediateField.adjoin_induction with
  | mem w hw => obtain rfl : w = z := hw; exact mem_adjoin_simple_self _ _
  | algebraMap a => exact IntermediateField.algebraMap_mem _ _
  | add _ _ _ _ ha hb => exact add_mem ha hb
  | mul _ _ _ _ ha hb => exact mul_mem ha hb
  | inv _ _ ha => exact inv_mem ha

theorem powered (p : ℕ) [Fact p.Prime] [Algebra.IsAlgebraic K E] [CharP K p] [CharP E p] (s : Set E)
    (hs : s.Finite) : ∃ (e : ℕ) (z : E), ∀ x ∈ s, x ^ p ^ e ∈ K⟮z⟯ := by
  let S := separableClosure K E
  have hh (x : E) : ∃ e : ℕ, x ^ p ^ e ∈ S := by
    obtain ⟨e, y, he⟩ := IsPurelyInseparable.pow_mem S p x
    exact ⟨e, he ▸ y.property⟩
  choose d hd using hh
  obtain ⟨e,he⟩ := (hs.image d).bddAbove
  let f (x : E) := x ^ p ^ e
  have hf : f '' s ⊆ (S : Set E) := by
    rintro _ ⟨x,hx,rfl⟩
    have hl := he (show d x ∈ d '' s from ⟨x,hx,rfl⟩)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hl
    unfold f
    rw [hj, pow_add, pow_mul]
    exact pow_mem (hd x) _
  obtain ⟨z,hz⟩ := primitive (f '' s) (hs.image f) hf
  exact ⟨e,z,fun x hx => hz ⟨x,hx,rfl⟩⟩

end TruthMines.SliceBoundary
