module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Choose pivot columns of a linear system. The solution with prescribed
nonpivot entries is unique. We use this twice to test diagonal quadrics.
-/

@[expose] public section

open Finset Module

namespace TruthMines.Results.BorderStrength

noncomputable section

variable {ι K D : Type} [Fintype ι] [Field K] [AddCommGroup D] [Module K D]
  [FiniteDimensional K D]

theorem pivots (L : (ι → K) →ₗ[K] D) :
    ∃ p : Finset ι, p.card ≤ finrank K D ∧
      (∀ w : ι → K, ∃ y : ι → K, L y = 0 ∧ ∀ j ∉ p, y j = w j) ∧
      ∀ y : ι → K, L y = 0 → (∀ j ∉ p, y j = 0) → y = 0 := by
  classical
  let b := Pi.basisFun K ι
  let v (i : ι) := L (b i)
  have he (y : ι → K) : ∑ i, y i • v i = L y := by
    have hh : ∑ i, y i • b i = y := by
      simpa only [b, Pi.basisFun_equivFun, LinearEquiv.refl_symm, LinearEquiv.refl_apply] using
        (b.equivFun_symm_apply y).symm
    simpa only [v,map_sum,map_smul] using congrArg L hh
  obtain ⟨J,f,hf,hs,hi⟩ := exists_linearIndependent' K v
  let : Fintype J := Fintype.ofInjective f hf
  let p := univ.image f
  refine ⟨p,by rw [show p = _ from rfl,card_image_of_injective _ hf,card_univ]
               exact hi.fintype_card_le_finrank,?_,?_⟩
  · intro w
    have hw : L w ∈ Submodule.span K (Set.range (v ∘ f)) := by
      rw [hs,← he]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hw
    refine ⟨w - ∑ i, c i • b (f i),?_,?_⟩
    · rw [map_sub,map_sum,sub_eq_zero]
      simp only [map_smul]
      exact hc.symm
    intro j hj
    have hh (i : J) : f i ≠ j := fun h => hj (mem_image.mpr ⟨i,mem_univ _,h⟩)
    simp [b,Finset.sum_apply,Pi.basisFun_apply,fun i => (hh i).symm]
  intro y hy hz
  have hh : ∑ j, y (f j) • (v ∘ f) j = 0 := by
    calc
      _ = ∑ i ∈ p, y i • v i := (sum_image hf.injOn).symm
      _ = ∑ i, y i • v i := sum_subset (subset_univ _) fun i _ h => by rw [hz i h,zero_smul]
      _ = 0 := (he y).trans hy
  have h := Fintype.linearIndependent_iff.mp hi (fun j => y (f j)) hh
  ext i
  by_cases hip : i ∈ p
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hip
    exact h j
  exact hz _ hip

end
end TruthMines.Results.BorderStrength
