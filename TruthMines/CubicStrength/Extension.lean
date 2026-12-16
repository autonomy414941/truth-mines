import TruthMines.CubicStrength.Products
import TruthMines.CubicStrength.Nilpotent
import Mathlib.RingTheory.TensorProduct.Basic

/-! On extension, recenter the p-th roots at their scalar values. The difference
between the left and right copies in the tensor product has p-th power zero. -/

open Module TensorProduct Algebra.TensorProduct TruthMines.InseparableSlice

namespace TruthMines.CubicStrength

noncomputable section

variable {ι : Type} [Fintype ι] {K E : Type} [Field K] [Field E] [Algebra K E]
  {p m n : ℕ}

def extend (D : E →ₗ[K] K) : E ⊗[K] E →ₗ[E] E :=
  (AlgebraTensorModule.rid K E E).toLinearMap.comp (D.baseChange E)

theorem extend_eval (D : E →ₗ[K] K) (x y : E) :
    extend D (x ⊗ₜ[K] y) = algebraMap K E (D y) * x := by
  simp [extend, Algebra.smul_def]

def right (K : Type) [Field K] [Algebra K E] : E →ₐ[K] E ⊗[K] E := includeRight

omit [Fintype ι] in
theorem change_table (D : E →ₗ[K] K) (b : ι → E) :
    (changeField (table D b) : Table ι E) = table (extend D) (right K ∘ b) := by
  funext i j k
  simp only [table, Function.comp_apply, ← map_mul]
  simp [right, extend_eval, changeField, table]

def shift (K : Type) [Field K] [Algebra K E] (t : Fin n → E) (i : Fin n) : E ⊗[K] E :=
  right K (t i) - algebraMap E (E ⊗[K] E) (t i)

theorem shift_nil [Fact p.Prime] [CharP E p] (t : Fin n → E)
    (ht : ∀ i, ∃ a : K, t i ^ p = algebraMap K E a) (i : Fin n) :
    shift K t i ^ p = 0 := by
  obtain ⟨D,hD⟩ := Projective.exists_dual_eq_one K (one_ne_zero : (1 : E) ≠ 0)
  have hi : Function.Injective (algebraMap E (E ⊗[K] E)) := by
    intro x y he
    have := congrArg (extend D) he
    simpa [Algebra.TensorProduct.algebraMap_apply, extend_eval, hD] using this
  have : CharP (E ⊗[K] E) p := charP_of_injective_algebraMap hi p
  obtain ⟨a,ha⟩ := ht i
  rw [shift, sub_pow_char, ← map_pow, ← map_pow, ha, AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply K E (E ⊗[K] E), sub_self]

theorem generated [Algebra.IsAlgebraic K E] (t : Fin n → E) (x : E)
    (hx : x ∈ IntermediateField.adjoin K (Set.range t)) :
    right K x ∈ Algebra.adjoin E (Set.range (shift K t)) := by
  let S := Algebra.adjoin E (Set.range (shift K t))
  change x ∈ (IntermediateField.adjoin K (Set.range t)).toSubalgebra at hx
  rw [IntermediateField.adjoin_toSubalgebra] at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    have hs : shift K t i ∈ S := Algebra.subset_adjoin ⟨i,rfl⟩
    exact sub_add_cancel (right K (t i)) (algebraMap E (E ⊗[K] E) (t i)) ▸
      S.add_mem hs (S.algebraMap_mem (t i))
  | algebraMap a =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K E (E ⊗[K] E)]
    exact S.algebraMap_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
  | mul _ _ _ _ ha hb => rw [map_mul]; exact S.mul_mem ha hb

theorem extension [Algebra.IsAlgebraic K E] [Fact p.Prime] [CharP E p]
    (t : Fin (3*m) → E) (ht : ∀ i, ∃ a : K, t i ^ p = algebraMap K E a)
    (D : E →ₗ[K] K) (b : ι → E) (hb : ∀ j, b j ∈ IntermediateField.adjoin K (Set.range t)) :
    ∃ U : Submodule E (ι → E), codim U ≤ (short m p).card ∧
      Vanishes (changeField (table D b)) U U U := by
  rw [change_table]
  let f := assemble E (right K ∘ b)
  let S := Algebra.adjoin E (Set.range (shift K t))
  have hf (x : ι → E) : f x ∈ S := by
    exact S.sum_mem fun j _ => S.smul_mem (generated t _ (hb j)) (x j)
  obtain ⟨U,hc,hu⟩ := high_space _ (shift_nil t ht) f hf
  refine ⟨U,hc,?_⟩
  intro x hx y hy z hz
  rw [form_table]
  exact (congrArg (extend D) (hu x hx y hy z hz)).trans (map_zero _)

end
end TruthMines.CubicStrength
