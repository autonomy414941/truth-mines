module

public import TruthMines.Core.Algebra.PartitionRank
public import TruthMines.Core.Algebra.SliceRank
public import TruthMines.Core.Algebra.TensorStrength

/-! Pull back an extension-field subspace along simultaneous interpolation.
The sum of codimensions of all block projections is bounded by the cost
of the pulled-back constraints. -/

@[expose] public section

namespace TruthMines.Results.SliceProduct
open Finset Module Core.Algebra.SliceRank
noncomputable section

variable {K L I J : Type} [Field K] [Field L] [Algebra K L] [Fintype I] [Fintype J]

def combine (K I : Type) [Field K] [Algebra K L] (w : J → L) :
    (J × I → K) →ₗ[K] (I → L) where
  toFun x i := ∑ j, x (j,i) • w j
  map_add' x y := by funext i; simp [add_smul,sum_add_distrib]
  map_smul' c x := by funext i; simp [Finset.smul_sum,mul_smul]

theorem projections (A : Submodule K (J × I → K)) :
    ∃ V : J → Submodule K (I → K),
      (∑ j, (Fintype.card I - finrank K (V j))) + finrank K A ≤
        Fintype.card J * Fintype.card I ∧
      ∀ j, ∀ v ∈ V j, ∃ x ∈ A, ∀ i, x (j,i) = v i := by
  let p (j : J) := LinearMap.funLeft K K (fun i : I => (j,i))
  let V (j) := A.map (p j)
  let f (j : J) : A →ₗ[K] V j := (p j).submoduleMap A
  have hi : Function.Injective (LinearMap.pi f) := by
    intro x y he
    apply Subtype.ext
    funext a
    exact congrFun (congrArg Subtype.val (congrFun he a.1)) a.2
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi_fintype] at hd
  refine ⟨V,(Nat.add_le_add_left hd _).trans ?_,fun j v hv => ?_⟩
  · rw [← sum_add_distrib,← card_univ (α := J)]
    exact le_of_eq (sum_const_nat fun j _ =>
      Nat.sub_add_cancel (by simpa using (V j).finrank_le))
  · obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hv
    exact ⟨x,hx,fun _ => rfl⟩

theorem project_space [FiniteDimensional K L] (w : J → L) (U : Submodule L (I → L)) :
    ∃ V : J → Submodule K (I → K),
      (∑ j, (Fintype.card I - finrank K (V j))) ≤ finrank K L * (Fintype.card I - finrank L U) ∧
      ∀ j, ∀ v ∈ V j, ∃ x, combine K I w x ∈ U ∧ ∀ i, x (j,i) = v i := by
  let f := (U.mkQ.restrictScalars K).comp (combine K I w)
  have he := f.finrank_range_add_finrank_ker
  have hr := f.range.finrank_le
  have hq : finrank L ((I → L) ⧸ U) = Fintype.card I - finrank L U :=
    TruthMines.Core.Algebra.TensorStrength.finrank_quotient_eq_codim U
  rw [← finrank_mul_finrank K L ((I → L) ⧸ U),hq] at hr
  rw [finrank_pi,Fintype.card_prod] at he
  obtain ⟨V,hv,hx⟩ := projections f.ker
  refine ⟨V,by omega,fun j v h => ?_⟩
  obtain ⟨x,hx',hi⟩ := hx j v h
  exact ⟨x,(Submodule.Quotient.mk_eq_zero U).mp (LinearMap.mem_ker.mp hx'),hi⟩

end
end TruthMines.Results.SliceProduct
