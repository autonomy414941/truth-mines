import TruthMines.SharpSlice.Slices
import TruthMines.SharpSlice.Orthogonality

/-! On each fiber the unnormalized character sum is nonnegative. It
therefore increases when we enlarge any set of other input spaces. -/

namespace TruthMines.SharpSlice
open Finset
open scoped Classical
noncomputable section

variable {F I S : Type} [Field F] [Fintype I] [Fintype S] [DecidableEq S]

abbrev Rest (i : S) (I F : Type) := {j // j ≠ i} → I → F

def plug (i : S) (y : Rest i I F) (z : I → F) : S → I → F :=
  (Equiv.piSplitAt i (fun _ => I → F)).symm (z,y)

omit [Field F] [Fintype I] [Fintype S] in
@[simp] theorem plug_self (i : S) (y : Rest i I F) (z : I → F) : plug i y z i = z := by
  simp [plug,Equiv.piSplitAt_symm_apply]

omit [Field F] [Fintype I] [Fintype S] in
theorem plug_other {i j : S} (h : j ≠ i) (y : Rest i I F) (z : I → F) :
    plug i y z j = y ⟨j,h⟩ := by simp [plug,Equiv.piSplitAt_symm_apply,h]

def functional (T : (S → I) → F) (i : S) (y : Rest i I F) : (I → F) →ₗ[F] F :=
  ∑ j : S → I, (T j * ∏ k ∈ univ.erase i, plug i y 0 k (j k)) •
    (LinearMap.proj (j i) : (I → F) →ₗ[F] F)

theorem functional_apply (T : (S → I) → F) (i : S) (y : Rest i I F) (z : I → F) :
    functional T i y z = form T (plug i y z) := by
  simp only [functional,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,form]
  apply sum_congr rfl
  intro j _
  rw [← prod_erase_mul _ _ (mem_univ i),plug_self,mul_assoc]
  congr 2
  exact prod_congr rfl fun k hk => by rw [plug_other (mem_erase.mp hk).1,
    plug_other (mem_erase.mp hk).1]

variable [Fintype F]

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

end
end TruthMines.SharpSlice
