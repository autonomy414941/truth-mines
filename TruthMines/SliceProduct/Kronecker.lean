import TruthMines.SliceProduct.Restriction

/-! A multiplication tensor turns restriction of scalars into an
ordinary Kronecker product. The output functional need not be trace. -/

namespace TruthMines.SliceProduct
open Finset Module Core.Algebra.SliceRank
noncomputable section

variable {K L S I J : Type} [Field K] [Field L] [Algebra K L] [Fintype I] [Fintype J]
  [Fintype S] [DecidableEq S]

def kron (T : (S → I) → K) (U : (S → J) → K) (f : S → I × J) :=
  T (fun i => (f i).1) * U (fun i => (f i).2)

def mult (S : Type) [Fintype S] (D : L →ₗ[K] K) (b : Basis J K L) (f : S → J) :=
  D (∏ i, b (f i))

def pack (I : Type) (b : Basis J K L) : (I × J → K) ≃ₗ[K] (I → L) where
  toFun x i := b.equivFun.symm fun j => x (i,j)
  invFun x p := b.equivFun (x p.1) p.2
  left_inv x := by
    funext p
    exact congrFun (b.equivFun.apply_symm_apply (fun j => x (p.1,j))) p.2
  right_inv x := by funext i; simp
  map_add' x y := by
    funext i
    exact map_add b.equivFun.symm (fun j => x (i,j)) (fun j => y (i,j))
  map_smul' a x := by
    funext i
    exact map_smul b.equivFun.symm a (fun j => x (i,j))

theorem eval_kron (T : (S → I) → K) (U : (S → J) → K) (x : S → I × J → K) :
    form (kron T U) x =
      ∑ f : S → I, ∑ g : S → J, T f * U g * ∏ i, x i (f i,g i) := by
  let e := Equiv.arrowProdEquivProdArrow S (fun _ => I) (fun _ => J)
  unfold form
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  rfl

theorem packed (T : (S → I) → K) (D : L →ₗ[K] K) (b : Basis J K L) (x : S → I × J → K) :
    form (kron T (mult S D b)) x = D (form (change L T) (pack I b ∘ x)) := by
  have he (v : I × J → K) (i : I) : pack I b v i = ∑ j, v (i,j) • b j :=
    b.equivFun_symm_apply _
  rw [eval_kron,form,map_sum]
  refine sum_congr rfl fun f _ => ?_
  simp only [Function.comp_apply,he,Fintype.prod_sum,mul_sum,map_sum]
  refine sum_congr rfl fun g _ => ?_
  have hp : ∏ i, x i (f i,g i) • b (g i) = (∏ i, x i (f i,g i)) • (∏ i, b (g i)) := by
    simp [Algebra.smul_def,prod_mul_distrib]
  rw [hp,change,← Algebra.smul_def,map_smul,map_smul]
  simp only [smul_eq_mul,mult]
  ac_rfl

theorem kronecker [FiniteDimensional K L] [Nontrivial S]
    (T : (S → I) → K) (D : L →ₗ[K] K) (hD : D ≠ 0) (b : Basis J K L) :
    sliceRank (kron T (mult S D b)) = finrank K L * sliceRank (change L T) :=
  restriction D hD (pack I b) _ _ (packed T D b)

end
end TruthMines.SliceProduct
