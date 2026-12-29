module

public import TruthMines.Results.SignedTensorDegree.Statement

/-! The missing sign patterns are exactly the even binary relations. -/

@[expose] public section

namespace TruthMines.Results.SignedTensorDegree

open Finset

variable {ι σ H : Type*} [Fintype ι]

variable [AddCommGroup H] [Module (ZMod 2) H]

/-- Adjoin a common change of sign to the tests of the labels. -/
def augmented (A : H →ₗ[ZMod 2] (ι → ZMod 2)) :
    (H × ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun p i := A p.1 i + p.2
  map_add' p q := by
    ext i
    simp [add_add_add_comm]
  map_smul' t p := by
    ext i
    simp [mul_add]

omit [Fintype ι] in
theorem augmented_apply (A : H →ₗ[ZMod 2] (ι → ZMod 2)) (p : H × ZMod 2) (i : ι) :
    augmented A p i = A p.1 i + p.2 := rfl

theorem dual_test (l : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ d : ι → ZMod 2, ∀ x, l x = ∑ i, d i * x i := by
  classical
  refine ⟨fun i => l (Pi.single i 1), fun x => ?_⟩
  have hx : ∑ i, x i • (Pi.single i 1 : ι → ZMod 2) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hx]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem independent_of_surjective (A : H →ₗ[ZMod 2] (ι → ZMod 2))
    (h : Function.Surjective (augmented A)) : Independent A := by
  classical
  intro d hd he
  have hz (x : ι → ZMod 2) : ∑ i, d i * x i = 0 := by
    obtain ⟨⟨u, e⟩, rfl⟩ := h x
    simp only [augmented_apply, mul_add, sum_add_distrib, he, ← sum_mul, hd, zero_mul, zero_add]
  funext i
  simpa [Pi.single_apply] using hz (Pi.single i 1)

theorem surjective_of_independent (A : H →ₗ[ZMod 2] (ι → ZMod 2))
    (h : Independent A) : Function.Surjective (augmented A) := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨l, hl, hker⟩ := (augmented A).range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
  have hv (p : H × ZMod 2) : l (augmented A p) = 0 := hker ⟨p, rfl⟩
  obtain ⟨d, hd⟩ := dual_test l
  have h₀ : ∑ i, d i = 0 := by
    simpa [hd, augmented_apply] using hv (0, 1)
  have h₁ (u : H) : ∑ i, d i * A u i = 0 := by
    simpa [hd, augmented_apply] using hv (u, 0)
  have hzero := h d h₀ h₁
  apply hl
  ext x
  simp [hd, hzero]

end TruthMines.Results.SignedTensorDegree
