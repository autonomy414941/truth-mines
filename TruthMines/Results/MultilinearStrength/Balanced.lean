module

public import TruthMines.Results.MultilinearStrength.Aggregate
public import TruthMines.Results.MultilinearStrength.Concentration

/-! The balanced flattening, tested on three samples on each side.
Its underlying twelve-dimensional pairing is nonsingular away from two. -/

@[expose] public section

namespace TruthMines.Results.MultilinearStrength
open Module LinearMap Finset
noncomputable section

variable {K I : Type} [Field K] [Fintype I]

def test (K : Type) [Field K] : LinearMap.BilinForm K (Double K) :=
  LinearMap.comp (pairing K) mixing

theorem test_apply (u v : Double K) : test K u v = both (mix u) v := rfl

theorem test_symm (u v : Double K) : test K u v = test K v u := by
  simp [test_apply,both,mix,pol,Fin.sum_univ_succ]
  ring

theorem test_nd (K : Type) [Field K] [NeZero (2 : K)] : (test K).Nondegenerate := by
  have hh (u : Double K) (h : ∀ v, test K u v = 0) : u = 0 := by
    have hu : mix u = 0 := (pairing_nd K).1 (mix u) h
    have he := mix_twice u
    rw [hu,show mix (0 : Double K) = 0 from (mixing : Double K →ₗ[K] _).map_zero,
      eq_comm,smul_eq_zero] at he
    exact he.resolve_left (NeZero.ne _)
  exact ⟨hh,fun v hv => hh v fun u => (test_symm v u).trans (hv u)⟩

theorem transpose (x y z w : Space I K) : tensor x y z w = tensor z w x y :=
  sum_congr rfl fun i _ => test_symm (blades (x i) (y i)) (blades (z i) (w i))

theorem test_sum (x y z w : Triple (Space I K)) :
    direct I (test K) (aggregate x y) (aggregate z w) =
      ∑ j, ∑ k, tensor (x j) (y j) (z k) (w k) := by
  rw [direct_apply]
  simp only [aggregate_apply,map_sum,LinearMap.sum_apply]
  rw [sum_comm, sum_comm (f := fun j k => tensor (x j) (y j) (z k) (w k))]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  rfl

def triples (X : Submodule K (Space I K)) : Submodule K (Triple (Space I K)) :=
  Submodule.pi Set.univ (fun _ => X)

theorem triple_dim (X : Submodule K (Space I K)) :
    finrank K (triples X) = 3 * finrank K X := by
  let e : (triples X) ≃ₗ[K] Triple X :=
    { toFun := fun v i => ⟨v.val i, v.property i (Set.mem_univ _)⟩
      invFun := fun v => ⟨fun i => (v i).val,fun i _ => (v i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq,finrank_pi_fintype]
  simp

theorem balanced_bound [NeZero (2 : K)] (x z : Triple (Space I K))
    (Y U : Submodule K (Triple (Space I K)))
    (h : ∀ y ∈ Y, ∀ w ∈ U, (∑ j, ∑ k, tensor (x j) (y j) (z k) (w k)) = 0) :
    finrank K (range (aggregate x)) + finrank K (range (aggregate z)) +
      finrank K Y + finrank K U ≤ 60 * Fintype.card I := by
  have hi : finrank K (Y.map (aggregate x)) + finrank K (U.map (aggregate z)) ≤
      finrank K (I → Double K) := by
    refine orthogonal (direct_nd I (test_nd K)) _ _ ?_
    rintro _ ⟨y,hy,rfl⟩ _ ⟨w,hw,rfl⟩
    rw [test_sum]
    exact h y hy w hw
  have hd : finrank K (I → Double K) = 12 * Fintype.card I := by
    simp [Double,W,finrank_pi_fintype,mul_comm]
  have ht : finrank K (Triple (Space I K)) = 24 * Fintype.card I := by
    rw [finrank_pi_fintype]
    simp only [space_dim,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    omega
  have hx := finrank_range_add_finrank_ker (aggregate x)
  have hz := finrank_range_add_finrank_ker (aggregate z)
  have h₁ := map_dim (aggregate x) Y
  have h₂ := map_dim (aggregate z) U
  omega

end
end TruthMines.Results.MultilinearStrength
