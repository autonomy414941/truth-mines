module

public import TruthMines.Results.ExponentialSubspace.Jets
public import Mathlib.LinearAlgebra.Dual.Basis

/-! # Pivot indices of a spanning sequence -/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open Module

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- Every new direction in the sequence gives a functional with a new leading order. -/
lemma distinct_orders (v : ℕ → V) (hv : Submodule.span ℚ (Set.range v) = ⊤) :
    ∃ (d : Fin (finrank ℚ V) → ℕ) (g : Fin (finrank ℚ V) → Dual ℚ V),
      Function.Injective d ∧ (∀ j, g j (v (d j)) ≠ 0) ∧
        ∀ j k, k < d j → g j (v k) = 0 := by
  classical
  let S := {n : ℕ | ∃ f : Dual ℚ V, f (v n) ≠ 0 ∧ ∀ k, k < n → f (v k) = 0}
  let U := Submodule.span ℚ (v '' S)
  have hU : ⊤ ≤ U := by
    rw [← hv]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    change v k ∈ U
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).mp
    intro f hf
    by_contra hk
    have H : ∃ n, f (v n) ≠ 0 := ⟨k, hk⟩
    have hS : Nat.find H ∈ S :=
      ⟨f, Nat.find_spec H, fun _ hj => not_not.mp (Nat.find_min H hj)⟩
    exact Nat.find_spec H ((U.mem_dualAnnihilator f).mp hf _
      (Submodule.subset_span ⟨_, hS, rfl⟩))
  let b := Basis.ofSpan hU
  let e := (finBasis ℚ V).indexEquiv b
  have hb (j) : b (e j) ∈ v '' S := Basis.ofSpan_subset hU ⟨_, rfl⟩
  choose d hd he using hb
  choose g hg hg' using hd
  refine ⟨d, g, fun i j hij => e.injective (b.injective ?_), hg, hg'⟩
  rw [← he, ← he, hij]

lemma dual_basis_through {y : Dual ℚ V} (hy : y ≠ 0) :
    ∃ b : Basis (Fin (finrank ℚ V)) ℚ (Dual ℚ V), ∃ i, b i = y := by
  classical
  have hl : LinearIndependent ℚ (fun _ : Unit => y) :=
    linearIndependent_unique_iff.mpr hy
  let b := Basis.extend hl.linearIndepOn_id
  let e := b.indexEquiv (finBasis ℚ V).dualBasis
  let i : hl.linearIndepOn_id.extend (Set.subset_univ _) :=
    ⟨y, Basis.subset_extend hl.linearIndepOn_id ⟨(), rfl⟩⟩
  refine ⟨b.reindex e, e i, ?_⟩
  rw [Basis.reindex_apply, Equiv.symm_apply_apply]
  exact Basis.extend_apply_self hl.linearIndepOn_id i

end TruthMines.ExponentialSubspace
