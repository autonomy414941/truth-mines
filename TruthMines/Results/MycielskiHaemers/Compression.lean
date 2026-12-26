module

public import TruthMines.Results.MycielskiHaemers.Product

/-! A nonsingular choice at each vertex separately gives a common
choice, by polynomial nonvanishing. Remove the unused apex coordinates
after normalizing the diagonal. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.MycielskiHaemers

open Matrix
namespace Layers

variable {V A B : Type} [Fintype A] [Fintype B] [DecidableEq A] {G : SimpleGraph V}
  {K : Type*} [Field K] {r : ℕ} {c : Fin (r+1) → ℕ}
  (L : Layers G K c) (P : Rep (mycielski G r) K A B)

theorem one_vertex (v : V) :
    ∃ z, (L.rows P z v * L.columns P z v).det ≠ 0 := by
  obtain ⟨z, a, h⟩ := L.aligned v
  have eq : L.rows P z v * L.columns P z v =
      diagonal (fun s : Slot c × A => a s.1.1) := by
    ext ⟨⟨i,x⟩,u⟩ ⟨⟨j,y⟩,t⟩
    rw [show (⟨i,x⟩ : Slot c) = slot c i x from rfl,
      show (⟨j,y⟩ : Slot c) = slot c j y from rfl, entry,
      (h i).2.2, (h j).2.1, Matrix.smul_mul]
    by_cases he : i = j
    · subst j
      rw [pick_self (slot_inj c i), P.self, Matrix.smul_apply, Matrix.one_apply,
        Matrix.one_apply, Matrix.diagonal_apply]
      by_cases hx : x = y <;> by_cases hu : u = t <;> simp [hx, hu, slot]
    · have hne : ∀ b d, slot c i b ≠ slot c j d :=
        fun _ _ e => he (Sigma.mk.inj e).1
      rw [pick_disjoint hne, smul_zero, Matrix.zero_apply, zero_mul,
        Matrix.diagonal_apply_ne _ (fun e => hne x y (congrArg Prod.fst e))]
  refine ⟨z, ?_⟩
  rw [eq, det_diagonal]
  exact prod_ne_zero_iff.mpr fun s _ => (h s.1.1).1

theorem regular_test (v : V) :
    Regular fun z => (L.rows P z v * L.columns P z v).det := by
  have hy : RegularM fun z => L.rows P z v :=
    fun s t => (L.regular_row s.1.1 v s.1.2 t.1).mul (regular_const _)
  have hx : RegularM fun z => L.columns P z v :=
    fun s t => (L.regular_col t.1.1 v s.1 t.1.2).mul (regular_const _)
  exact (hy.mul hx).det

/-- If the layer blocks have total size S and the first has size c₀,
an (n,d)-representation of the Mycielskian gives a representation
of G of size (Sn − c₀d, Sd). -/
theorem compress [Infinite K] [Fintype V] (L : Layers G K c)
    (P : Rep (mycielski G r) K A B) :
    Nonempty (Rep G K (Slot c × A)
      (Fin (Fintype.card (Slot c × B) - Fintype.card (Fin (c 0) × A)))) := by
  obtain ⟨z, hz⟩ := simultaneous _ (L.regular_test P) (L.one_vertex P)
  let R := normalize (L.columns P z) (L.rows P z) hz (L.zero_on_edges P z)
  have hz' (v : V) : R.Y v * apexX c P = 0 := by
    change ((_ : Matrix (Slot c × A) (Slot c × A) K) * L.rows P z v) * apexX c P = 0
    rw [Matrix.mul_assoc, unused, Matrix.mul_zero]
  exact ⟨R.trim _ _ (apex_self P c) hz'⟩

end Layers
end TruthMines.Results.MycielskiHaemers
