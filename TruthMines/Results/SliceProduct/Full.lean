module

public import TruthMines.Results.SliceProduct.Kronecker

/-! The scalar multiplication tensor of an extension has full slice rank,
by applying restriction of scalars to a one-dimensional tensor. -/

@[expose] public section

namespace TruthMines.Results.SliceProduct
open Finset Module Core.Algebra.SliceRank
noncomputable section

variable {K L S I J : Type} [Field K] [Field L] [Algebra K L] [Fintype I] [Fintype J]
  [Fintype S] [DecidableEq S] [Nonempty S]

theorem upper (T : (S → I) → K) : sliceRank T ≤ Fintype.card I := by
  let i := Classical.arbitrary S
  let U : Box S I K := fun k => if k = i then ⊥ else ⊤
  apply sliceRank_le
  refine ⟨U,fun x hx => ?_,?_⟩
  · have hi : x i = 0 := by simpa [U] using hx i
    refine sum_eq_zero fun j _ => ?_
    rw [prod_eq_zero (mem_univ i) (by rw [hi]; rfl),mul_zero]
  · unfold cost
    rw [sum_eq_single i]
    · rw [show U i = ⊥ by simp [U]]
      simp
    · intro k _ h
      rw [show U k = ⊤ by simp [U,h]]
      simp
    · simp

theorem scalar (S K : Type) [Fintype S] [DecidableEq S] [Nonempty S] [Field K] :
    sliceRank (fun _ : S → Unit => (1 : K)) = 1 := by
  let T : (S → Unit) → K := fun _ => 1
  refine le_antisymm (by simpa using upper T) ?_
  by_contra! h
  obtain ⟨U,hu,hc⟩ := optimal T
  have he (k) : U k = ⊤ := by
    have hh := single_le_sum (f := fun i => Fintype.card Unit - finrank K (U i))
      (fun i _ => Nat.zero_le _) (mem_univ k)
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,finrank_pi]
    change cost U ≤ sliceRank (fun _ : S → Unit => (1 : K)) at hc
    exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero ((hh.trans hc).trans
      (Nat.lt_one_iff.mp h).le))
  have hz := hu (fun _ _ => 1) (fun i => by rw [he]; trivial)
  simp [form,T] at hz

omit [Nonempty S] in
theorem eval_mult (D : L →ₗ[K] K) (b : Basis J K L) (x : S → J → K) :
    form (mult S D b) x = D (∏ i, b.equivFun.symm (x i)) := by
  simp only [Basis.equivFun_symm_apply,Fintype.prod_sum,map_sum,form,mult]
  refine sum_congr rfl fun f _ => ?_
  have hp : ∏ i, x i (f i) • b (f i) = (∏ i, x i (f i)) • (∏ i, b (f i)) := by
    simp [Algebra.smul_def,prod_mul_distrib]
  rw [hp,map_smul,smul_eq_mul,mul_comm]

theorem full_aux [FiniteDimensional K L] (S : Type) [Fintype S] [DecidableEq S] [Nontrivial S]
    (D : L →ₗ[K] K) (hD : D ≠ 0) (b : Basis J K L) :
    sliceRank (mult S D b) = finrank K L := by
  let e : (J → K) ≃ₗ[K] (Unit → L) := {
    toFun := fun x _ => b.equivFun.symm x
    invFun := fun y => b.equivFun (y ())
    left_inv := fun _ => b.equivFun.apply_symm_apply _
    right_inv := fun y => by funext u; exact b.equivFun.symm_apply_apply _
    map_add' := fun x y => funext fun _ => map_add _ _ _
    map_smul' := fun a x => funext fun _ => map_smul _ _ _ }
  rw [restriction_aux D hD e (fun _ : S → Unit => 1),scalar,mul_one]
  intro x
  rw [eval_mult]
  simp [form,e]

end
end TruthMines.Results.SliceProduct
