module

public import TruthMines.Results.MultilinearStrength.Samples

/-! Three independent vectors generate all six Plücker coordinates by
wedging with arbitrary partners. One nonzero vector generates three. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Module LinearMap Finset TruthMines.Core.Algebra.PolynomialStrength
noncomputable section

abbrev Triple (A : Type) := Fin 3 → A
variable {K : Type} [Field K]

def collect (x : Triple (Four K)) : Triple (Four K) →ₗ[K] W K :=
  ∑ j, (exterior (x j)).comp (proj j)

theorem collect_apply (x y : Triple (Four K)) : collect x y = ∑ j, blade (x j) (y j) := by
  simp [collect,LinearMap.sum_apply]

theorem collect_mem (x : Triple (Four K)) (j : Fin 3) (v : Four K) :
    blade (x j) v ∈ range (collect x) := by
  refine ⟨Pi.single j v,?_⟩
  rw [collect_apply,sum_eq_single j]
  · simp
  · intro i _ h
    rw [Pi.single_eq_of_ne h]
    exact (exterior _).map_zero
  · simp

theorem collect_full (x : Triple (Four K)) (h : 3 ≤ finrank K (generated x)) :
    finrank K (range (collect x)) = 6 := by
  let B := pair (Fin 3) K
  let U := range (collect x)
  have he : B.orthogonal U = ⊥ := by
    refine eq_bot_iff.mpr fun v hv => (Submodule.mem_bot K).mpr ?_
    by_contra hn
    have hu : generated x ≤ ker (skew v) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply mem_ker.mpr
      funext i
      rw [← dot_unit (skew v (x j)) i,skew_spec]
      exact (pair_symm v _).trans
        (LinearMap.BilinForm.mem_orthogonal_iff.mp hv _ (collect_mem x j _))
    have hi := Submodule.finrank_mono hu
    have hd := finrank_range_add_finrank_ker (skew v)
    rw [finrank_pi,Fintype.card_fin] at hd
    have := skew_two v hn
    omega
  have hh := LinearMap.BilinForm.finrank_orthogonal (nondegenerate (Fin 3) K) U
  change finrank K (B.orthogonal U) = _ at hh
  rw [he,finrank_bot,dimension,Fintype.card_fin] at hh
  have hd := U.finrank_le
  rw [dimension,Fintype.card_fin] at hd
  change finrank K U = 6
  exact Nat.le_antisymm hd (Nat.sub_eq_zero_iff_le.mp hh.symm)

theorem collect_three (x : Triple (Four K)) (h : 0 < finrank K (generated x)) :
    3 ≤ finrank K (range (collect x)) := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hz
    have he : generated x = ⊥ := by
      apply eq_bot_iff.mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (Submodule.mem_bot K).mpr (hz i)
    rw [he,finrank_bot] at h
    omega
  have he := Submodule.finrank_mono (show ker (exterior (x i)) ≤ Submodule.span K {x i}
    from fun _ hv => blade_kernel hi hv)
  rw [finrank_span_singleton hi] at he
  have hr := finrank_range_add_finrank_ker (exterior (x i))
  rw [finrank_pi,Fintype.card_fin] at hr
  have hu : range (exterior (x i)) ≤ range (collect x) := by
    rintro _ ⟨v,rfl⟩
    exact collect_mem x i v
  exact le_trans (by omega) (Submodule.finrank_mono hu)

theorem collect_estimate (x : Triple (Four K)) {m : ℕ} (hm : m ≤ 4)
    (h : min 3 m ≤ finrank K (generated x)) :
    3 * m ≤ 2 * finrank K (range (collect x)) := by
  by_cases hh : 3 ≤ m
  · rw [collect_full _ (by omega)]
    omega
  by_cases hp : 0 < m
  · have := collect_three x (by omega)
    omega
  omega

end
end TruthMines.Results.MultilinearStrength
