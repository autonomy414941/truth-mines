module

public import TruthMines.Results.MultilinearStrength.Dimensions
public import TruthMines.Results.MultilinearStrength.Mix

/-! A contraction by a vector off a split quadric identifies each
projection of the mixed output with the same six-dimensional quotient. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Module LinearMap TruthMines.Core.Algebra.PolynomialStrength
noncomputable section

variable {K : Type} [Field K]

private theorem multiple {u v a : Four K} (ha : dot u a ≠ 0)
    (h : ∀ z, pol (blade u v).swap (blade a z) = 0) :
    v ∈ Submodule.span K {u} := by
  apply Submodule.mem_span_singleton.mpr
  refine ⟨dot v a / dot u a,funext fun i => ?_⟩
  have he := h (Pi.single i 1)
  rw [pol_star,dot_unit,dot_unit,sub_eq_zero] at he
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff ha]
  rw [mul_comm,← he,mul_comm]

theorem blade_kernel {u v : Four K} (hu : u ≠ 0) (h : blade u v = 0) :
    v ∈ Submodule.span K {u} := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  apply multiple (a := Pi.single i 1) (by rwa [dot_unit])
  intro z
  simp [h,pol]

theorem shared {x y : V K} (hx : dot x.1 x.2 ≠ 0)
    (h : first x y = 0 ∨ second x y = 0) :
    y ∈ (Submodule.span K {x.1}).prod (Submodule.span K {x.2}) := by
  have hm : blade x.1 y.1 = (blade x.2 y.2).swap ∨
      blade x.1 y.1 = -(blade x.2 y.2).swap := by
    rcases h with h | h
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    · rw [second_apply,sub_eq_zero] at h
      exact Or.inl (congrArg Prod.swap h)
  have hy : y.2 ∈ Submodule.span K {x.2} := by
    apply multiple (a := x.1) (by rwa [dot_comm])
    intro z
    have hh : pair _ K (blade x.1 y.1) (blade x.1 z) = 0 := pol_repeat _ _ _
    change pair (Fin 3) K (blade x.2 y.2).swap (blade x.1 z) = 0
    rcases hm with he | he
    · rw [← he]
      exact hh
    · rw [he,map_neg,LinearMap.neg_apply,neg_eq_zero] at hh
      exact hh
  refine ⟨blade_kernel (show x.1 ≠ 0 by intro h; simp [h,dot] at hx) ?_,hy⟩
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hy
  have hv : blade x.2 y.2 = 0 := by
    rw [← hr,← exterior_apply,map_smul]
    have hz : blade x.2 x.2 = 0 := by ext i <;> fin_cases i <;> simp [blade,mul_comm]
    rw [exterior_apply,hz,smul_zero]
  simpa [hv] using hm

theorem small_kernel (x : V K) (hx : dot x.1 x.2 ≠ 0) :
    finrank K (ker (first x)) ≤ 2 ∧ finrank K (ker (second x)) ≤ 2 := by
  let L := (Submodule.span K {x.1}).prod (Submodule.span K {x.2})
  have hs : finrank K L = 2 := by
    rw [prod_dim,finrank_span_singleton (show x.1 ≠ 0 by intro h; simp [h,dot] at hx),
      finrank_span_singleton (show x.2 ≠ 0 by intro h; simp [h,dot] at hx)]
  exact ⟨(Submodule.finrank_mono (show ker (first x) ≤ L from fun _ hy =>
    shared hx (.inl hy))).trans hs.le, (Submodule.finrank_mono
      (show ker (second x) ≤ L from fun _ hy => shared hx (.inr hy))).trans hs.le⟩

private theorem kernel_bound (f : V K →ₗ[K] W K) (j : Fin 4 → K)
    (hj : j ≠ 0) (i : Four K →ₗ[K] V K)
    (hi : ∀ a, f (i a) = 0 → blade j a = 0) : finrank K (ker f) ≤ 5 := by
  have hk : ker (f.comp i) ≤ Submodule.span K {j} :=
    fun a ha => blade_kernel hj (hi a ha)
  have he := Submodule.finrank_mono hk
  rw [finrank_span_singleton hj] at he
  have hd := finrank_range_add_finrank_ker (f.comp i)
  have hu := finrank_range_add_finrank_ker f
  have hv := Submodule.finrank_mono (range_comp_le_range i f)
  rw [finrank_pi,Fintype.card_fin] at hd
  rw [block_dim] at hu
  omega

theorem nonzero_kernel (x : V K) (hx : x ≠ 0) :
    finrank K (ker (first x)) ≤ 5 ∧ finrank K (ker (second x)) ≤ 5 := by
  by_cases h : x.1 = 0
  · have hh : x.2 ≠ 0 := fun h₂ => hx (Prod.ext h h₂)
    refine ⟨kernel_bound _ _ hh (LinearMap.inr _ _ _) ?_,
      kernel_bound _ _ hh (LinearMap.inr _ _ _) ?_⟩
    · intro a ha
      rw [first_apply,LinearMap.inr_apply] at ha
      have hz : blade x.1 0 = 0 := (exterior x.1).map_zero
      simpa [hz] using congrArg Prod.swap ha
    intro a ha
    rw [second_apply,LinearMap.inr_apply] at ha
    have hz : blade x.1 0 = 0 := (exterior x.1).map_zero
    simpa [hz] using ha
  refine ⟨kernel_bound _ _ h (LinearMap.inl _ _ _) ?_,
    kernel_bound _ _ h (LinearMap.inl _ _ _) ?_⟩
  · intro a ha
    rw [first_apply,LinearMap.inl_apply] at ha
    have hz : blade x.2 0 = 0 := (exterior x.2).map_zero
    simpa [hz] using ha
  intro a ha
  rw [second_apply,LinearMap.inl_apply] at ha
  have hz : blade x.2 0 = 0 := (exterior x.2).map_zero
  simpa [hz] using congrArg Prod.swap ha

end
end TruthMines.Results.MultilinearStrength
