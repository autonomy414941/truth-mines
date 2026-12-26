module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TruthMines.Core.Algebra.SliceRank
public import TruthMines.Results.SharpSlice.Orthogonality

/-! On each fiber the unnormalized character sum is nonnegative. It
therefore increases when we enlarge any set of other input spaces, so any
vanishing product of subspaces contributes its full volume as a lower bound
on the unnormalized bias. -/

@[expose] public section

namespace TruthMines.Results.SharpSlice
open Finset Module
open TruthMines.Core.Algebra.SliceRank
open scoped Classical
noncomputable section

variable {F I S : Type} [Field F] [Fintype F] [Fintype I] [Fintype S] [DecidableEq S]

def mass (T : (S → I) → F) (U : Box S I F) : ℤ :=
  ∑ x, if ∀ i, x i ∈ U i then weight (form T x) else 0

def fiber (T : (S → I) → F) (i : S) (y : Rest i I F) (V : Submodule F (I → F)) : ℤ :=
  ∑ z : V, weight (functional T i y z)

theorem fiber_nonneg (T : (S → I) → F) (i : S) (y : Rest i I F) (V : Submodule F (I → F)) :
    0 ≤ fiber T i y V := weight_sum_nonneg ((functional T i y).comp V.subtype)

theorem mass_split (T : (S → I) → F) (U : Box S I F) (i : S) :
    mass T U =
      ∑ y : Rest i I F, if ∀ j, y j ∈ U j.val then fiber T i y (U i) else 0 := by
  rw [mass, ← (Equiv.piSplitAt i (fun _ => I → F)).symm.sum_comp,
    Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro y _
  have he (z : I → F) :
      (∀ j, plug i y z j ∈ U j) ↔ z ∈ U i ∧ ∀ j, y j ∈ U j.val := by
    constructor
    · intro h
      exact ⟨by simpa using h i,fun j => by simpa only [plug_other j.property] using h j.val⟩
    · rintro ⟨hz,hy⟩ j
      by_cases hj : j = i
      · simpa [hj] using hz
      rw [plug_other hj]
      exact hy ⟨j,hj⟩
  change (∑ z, if ∀ j, plug i y z j ∈ U j then weight (form T (plug i y z)) else 0) = _
  by_cases hy : ∀ j, y j ∈ U j.val
  · simp only [he,hy,implies_true,and_true,↓reduceIte,← functional_apply]
    rw [← sum_filter]
    exact sum_subtype (p := fun z => z ∈ U i) _ (fun z => by simp) (fun z => weight (functional T i y z))
  · simp only [he,hy,and_false,↓reduceIte,sum_const_zero]

theorem mass_mono_at (T : (S → I) → F) {U V : Box S I F} (h : U ≤ V)
    (i : S) (hi : U i = V i) : mass T U ≤ mass T V := by
  rw [mass_split T U i,mass_split T V i,hi]
  apply sum_le_sum
  intro y _
  by_cases hu : ∀ j, y j ∈ U j.val
  · have hv : ∀ j, y j ∈ V j.val := fun j => h j.val (hu j)
    rw [ite_eq_left hu,ite_eq_left hv]
  · rw [ite_eq_right hu]
    split
    · exact fiber_nonneg _ _ _ _
    · exact le_rfl

theorem mass_le [Nontrivial S] (T : (S → I) → F) (U : Box S I F) :
    mass T U ≤ ∑ x, weight (form T x) := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne S
  let V : Box S I F := Function.update (⊤ : Box S I F) i (U i)
  have he : mass T ⊤ = ∑ x, weight (form T x) := by simp [mass]
  rw [← he]
  refine (mass_mono_at T (V := V) ?_ i (by simp [V])).trans
    (mass_mono_at T le_top j (by simp [V,hij.symm]))
  intro k
  by_cases hk : k = i <;> simp [V,hk]

def dimension (U : Box S I F) : ℕ := ∑ i, finrank F (U i)

omit [Fintype F] [DecidableEq S] in
theorem dimension_cost (U : Box S I F) :
    dimension U + cost U = Fintype.card S * Fintype.card I := by
  rw [dimension,cost,← sum_add_distrib,← card_univ (α := S)]
  apply sum_const_nat
  intro i _
  exact Nat.add_sub_of_le (by simpa [finrank_pi] using (U i).finrank_le)

theorem volume {T : (S → I) → F} {U : Box S I F} (h : Vanishes T U) :
    mass T U = (Fintype.card F : ℤ)^dimension U * weight (0 : F) := by
  let A (i : S) := (univ : Finset (I → F)).filter (· ∈ U i)
  have he : (univ.filter fun x : S → I → F => ∀ i, x i ∈ U i) = Fintype.piFinset A := by
    ext x
    simp [Fintype.mem_piFinset,A]
  have hc (i : S) : #(A i) = Fintype.card F ^ finrank F (U i) := by
    rw [← Module.card_eq_pow_finrank, Fintype.card_subtype]
  rw [mass,← sum_filter]
  calc
    _ = ∑ _ ∈ Fintype.piFinset A, weight (0 : F) := by
      apply sum_congr he
      intro x hx
      have hx' : ∀ i, x i ∈ U i := by simpa [Fintype.mem_piFinset,A] using hx
      rw [h x hx']
    _ = _ := by
      simp only [sum_const, Fintype.card_piFinset, hc, prod_pow_eq_pow_sum,dimension,
        nsmul_eq_mul, Nat.cast_pow]

end
end TruthMines.Results.SharpSlice
