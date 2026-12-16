import TruthMines.MultilinearStrength.Pairings

/-! A weighted dimension inequality for a product on which a contraction
of the tensor vanishes. No additivity assumption on partition rank. -/

namespace TruthMines.MultilinearStrength
open Module LinearMap Finset
noncomputable section

variable {K I : Type} [Field K] [Fintype I]

def tensor {R : Type} [CommRing R] (x y z w : Space I R) :=
  ∑ i, block (x i) (y i) (z i) (w i)

theorem tensor_alt (x y z w : Space I K) : tensor y x z w = -tensor x y z w := by
  unfold tensor
  exact (sum_congr rfl fun _ _ => block_alt _ _ _ _).trans (sum_neg_distrib _)

def matrix (x y : Space I K) : Space I K →ₗ[K] Space I K :=
  piMap fun i => action (x i) (y i)

theorem matrix_rank (x y : Space I K) :
    (∑ i, finrank K (range (action (x i) (y i)))) ≤ finrank K (range (matrix x y)) := by
  let f (i) := action (x i) (y i)
  let L : (∀ i, range (f i)) →ₗ[K] range (matrix x y) :=
    { toFun := fun u => ⟨fun i => (u i).val,by
        choose a ha using fun i => (u i).property
        exact ⟨a,funext ha⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective L :=
    fun _ _ he => funext fun i => Subtype.ext (congrFun (congrArg Subtype.val he) i)
  have := finrank_le_finrank_of_injective hi
  rwa [finrank_pi_fintype] at this

theorem matrix_bound (x y : Space I K) (Z U : Submodule K (Space I K))
    (h : ∀ z ∈ Z, ∀ w ∈ U, tensor x y z w = 0) :
    finrank K (range (matrix x y)) + finrank K Z + finrank K U ≤ 16 * Fintype.card I := by
  have he : finrank K (Z.map (matrix x y)) + finrank K U ≤ finrank K (Space I K) := by
    refine orthogonal (direct_nd I (scalar_nd K)) _ _ ?_
    rintro _ ⟨z,hz,rfl⟩ w hw
    rw [direct_apply,← h _ hz _ hw]
    exact sum_congr rfl fun i _ => (block_eval (x i) (y i) (z i) (w i)).symm
  have hh := finrank_range_add_finrank_ker (matrix x y)
  have hd := map_dim (matrix x y) Z
  rw [space_dim] at he hh
  omega

theorem contraction [Infinite K] (X : Submodule K (Space I K)) :
    ∃ x ∈ X, ∀ Y Z U : Submodule K (Space I K),
      (∀ y ∈ Y, ∀ z ∈ Z, ∀ w ∈ U, tensor x y z w = 0) →
      3 * finrank K X + 4 * finrank K Y + 3 * finrank K Z + 3 * finrank K U ≤
        80 * Fintype.card I := by
  obtain ⟨x,hx,hg⟩ := ready_vector X
  refine ⟨x,hx,fun Y Z U he => ?_⟩
  obtain ⟨y,hy,ht⟩ := tested_vector x Y
  have h := sum_le_sum (s := univ) (fun i _ => local_bound (hg i) (ht i))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_const,card_univ,
    smul_eq_mul] at h
  have hr := matrix_rank x y
  have hb := matrix_bound x y Z U (he y hy)
  have h₁ := proj_total X
  have h₂ := proj_total Y
  omega

end
end TruthMines.MultilinearStrength
