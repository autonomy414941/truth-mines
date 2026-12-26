module

public import TruthMines.Results.PartitionSubrank.Isotropic
public import TruthMines.Results.PartitionSubrank.Complete
public import Mathlib.LinearAlgebra.Alternating.Basic

/-! A Ramsey theorem for increasing tuples and its consequence for
ordinary alternating multilinear maps, including in characteristic two. -/

@[expose] public section

open Finset
open TruthMines.Core.Algebra.PartitionRank

namespace TruthMines.Results.PartitionSubrank
noncomputable section

variable {n s t : ℕ} {ι ο K : Type} [Field K] [Fintype ι]

theorem ordered_ramsey_proof [Infinite K] [Fintype ο] (hn : 0 < n) (T : Tensor n ι ο K)
    (hd : threshold n s t ≤ Fintype.card ι) :
    OrderedZero T s ∨ OrderedComplete T t := by
  obtain ⟨ht,hs⟩ := max_le_iff.mp hd
  by_cases h : OrderedComplete T t
  · exact Or.inr h
  have hh := ordered_bound_proof hn ht T h
  exact Or.inl (isotropic hn T
    ((Nat.add_le_add_right (Nat.mul_le_mul_right _ (show rank T ≤ (t+n).choose n - 2^n
      by omega)) _).trans hs))

theorem table (F : MultilinearMap K (fun _ : Fin n => ι → K) (ο → K)) :
    ∃ T : Tensor n ι ο K, ∀ x, F x = contract T x := by
  let b := Pi.basisFun K ι
  refine ⟨fun f => F (fun i => b (f i)),fun x => ?_⟩
  have he (i) : ∑ j, x i j • b j = x i := by
    simpa [b] using (Pi.basisFun K ι).sum_repr (x i)
  have hh := F.map_sum (α := fun _ => ι) (fun i j => x i j • b j)
  simp only [he] at hh
  rw [hh]
  funext o
  rw [Finset.sum_apply,contract]
  refine sum_congr rfl fun f _ => ?_
  rw [F.map_smul_univ (fun i => x i (f i)) (fun i => b (f i))]
  simp [mul_comm]

omit [Fintype ι] in
private theorem all_words (F : (ι → K) [⋀^Fin n]→ₗ[K] (ο → K)) (v : Fin s → ι → K)
    (h : ∀ f : Fin n → Fin s, StrictMono f → F (v ∘ f) = 0) (f : Fin n → Fin s) :
    F (v ∘ f) = 0 := by
  by_cases hf : Function.Injective f
  · let U := univ.image f
    have hc : U.card = n := by simp [U,card_image_of_injective _ hf]
    let g := U.orderEmbOfFin hc
    have hg (i) : ∃ j, g j = f i := by
      change f i ∈ Set.range (U.orderEmbOfFin hc)
      rw [range_orderEmbOfFin]
      exact mem_image_of_mem _ (mem_univ i)
    choose σ hσ using hg
    have hi : Function.Injective σ := fun i j he => hf
      ((hσ i).symm.trans ((congrArg g he).trans (hσ j)))
    let e := Equiv.ofBijective σ hi.bijective_of_finite
    have he : v ∘ f = (v ∘ g) ∘ e := funext fun i => congrArg v (hσ i).symm
    rw [he,F.map_perm,h _ g.strictMono,smul_zero]
  · obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp hf
    exact F.map_eq_zero_of_eq _ (congrArg v hij) hne

omit [Fintype ι] in
theorem on_span (F : MultilinearMap K (fun _ : Fin n => ι → K) (ο → K))
    (v : Fin n → Fin s → ι → K)
    (hv : ∀ f : Fin n → Fin s, F (fun i => v i (f i)) = 0)
    (x : Fin n → ι → K) (hx : ∀ i, x i ∈ Submodule.span K (Set.range (v i))) :
    F x = 0 := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (hx i)
  have he := F.map_sum (α := fun _ => Fin s) (fun i j => c i j • v i j)
  simp only [hc] at he
  rw [he]
  refine sum_eq_zero fun f _ => ?_
  rw [F.map_smul_univ (fun i => c i (f i)) (fun i => v i (f i)),hv,smul_zero]

/-- Every alternating multilinear map has an s-dimensional totally
isotropic subspace or a t-dimensional complete subspace once the input
dimension reaches the threshold. Completeness is expressed on the
standard increasing-tuple basis of the exterior power. -/
theorem alternating_ramsey_proof [Infinite K] [Fintype ο] (hn : 0 < n)
    (F : (ι → K) [⋀^Fin n]→ₗ[K] (ο → K)) (hd : threshold n s t ≤ Fintype.card ι) :
    (∃ v : Fin s → ι → K, LinearIndependent K v ∧
      ∀ x : Fin n → ι → K, (∀ i, x i ∈ Submodule.span K (Set.range v)) → F x = 0) ∨
    (∃ y : Fin t → ι → K, LinearIndependent K y ∧
      LinearIndependent K (fun j : Words n t => F (y ∘ j.val.orderEmbOfFin j.property))) := by
  obtain ⟨T,hT⟩ := table F.toMultilinearMap
  change ∀ x, F x = contract T x at hT
  rcases ordered_ramsey_proof hn T hd with ⟨v,hv,hz⟩ | ⟨y,hy,hi⟩
  · refine Or.inl ⟨v,hv,on_span F.toMultilinearMap (fun _ => v) ?_⟩
    exact all_words F v (fun f hf => by rw [hT]; exact funext (hz f hf))
  · exact Or.inr ⟨y,hy,by simp only [hT]; exact hi⟩

end
end TruthMines.Results.PartitionSubrank
