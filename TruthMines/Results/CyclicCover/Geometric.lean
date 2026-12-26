module

public import TruthMines.Results.CyclicCover.SplitCount
public import TruthMines.Results.SharpBias.Geometry

/-! A generic point of the split subspace. Its free coordinates can all
be recovered as linear combinations over the splitting field. -/

@[expose] public section

namespace TruthMines.Results.CyclicCover
open Module AlgebraicIndependent Set
noncomputable section

variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
  {s n L r : ℕ}

omit [Fintype F] [Fintype K] in
private theorem restrict_rank {E : Type} [Field E] [Algebra F E] [Algebra K E]
    [IsScalarTower F K E] (S : Set E) :
    (matroid K E).eRk S ≤ (matroid F E).eRk S := by
  obtain ⟨B,hB⟩ := (matroid K E).exists_isBasis S (by simp)
  have hi : (matroid F E).Indep B :=
    matroid_indep_iff.mpr (AlgebraicIndependent.restrictScalars
      (algebraMap F K).injective (matroid_indep_iff.mp hB.indep))
  rw [hB.eRk_eq_encard, ← hi.eRk_eq_encard]
  exact (matroid F E).eRk_mono hB.subset

theorem geometric (hL : finrank F K = L) (b : Basis (Fin L) F K) (hp : L = s*n) (hs : 2 ≤ s)
    (h : GeomAtLeast (tensor s n b) r) :
    r ≤ L*(2*n+1) := by
  let A := initial n (s := s) (L := L)
  obtain ⟨E,_,_,_,g,hg⟩ := SharpBias.free_points K (Free A)
  let : Algebra F E := Algebra.compHom E (algebraMap F K)
  let : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq' rfl
  let φ := IsScalarTower.toAlgHom F K E
  let u := (restrictFree A).symm g
  obtain ⟨x,hx,he⟩ := realize hL b φ u
  let S := range (Function.uncurry x)
  let R := Algebra.adjoin K S
  have hc : range g ⊆ (matroid K E).closure S := by
    rw [range_subset_iff]
    intro a
    have hu : u.val a.1 (a.2.1,a.2.2.val) = g a :=
      congrFun ((restrictFree A).apply_symm_apply g) a
    rw [← hu, ← he]
    have hm : orbit b φ (fun j => x a.1 (a.2.1,j)) a.2.2.val.val ∈ R := by
      apply sum_mem
      intro j _
      exact R.mul_mem (R.algebraMap_mem _) (Algebra.subset_adjoin
        (show x a.1 (a.2.1,j) ∈ S from ⟨(a.1,a.2.1,j),rfl⟩))
    rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact isAlgebraic_algebraMap (A := E) (⟨_,hm⟩ : R)
  have hd := (matroid K E).eRk_mono hc
  rw [SharpBias.free_rank hg, Matroid.eRk_closure_eq] at hd
  have hh := (add_le_add_left (hd.trans (restrict_rank (F := F) S)) (↑r : ℕ∞)).trans (h E x hx)
  simp only [Input, Fintype.card_prod, Fintype.card_fin, ← sq] at hh
  norm_cast at hh
  have ht := free_cost A
  rw [show cost A = L*(2*n+1) from initial_cost hp hs] at ht
  omega

end
end TruthMines.Results.CyclicCover
