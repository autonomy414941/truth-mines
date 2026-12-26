module

public import TruthMines.Results.ParityPolicy.Window

/-!
The binary space from a finite linear system loses at most the rational
rank. Take nH+1 coefficients when the entries of the matrix have degree
at most H. Only r independent rows can impose constraints, at most
r(nH+1+H) scalar equations in all.
-/

@[expose] public section

open Matrix Polynomial Module TruthMines.AlternatingRank

namespace TruthMines.ParityPolicy

noncomputable section

variable {ι : Type} [Fintype ι]

private theorem sufficient_rows (M : Matrix ι ι Frac) :
    ∃ p : Fin M.rank → ι, ∀ v, M *ᵥ v = 0 ↔ (M.submatrix p id) *ᵥ v = 0 := by
  obtain ⟨p,hp⟩ := M.exists_independent_rows
    (show Fintype.card (Fin M.rank) ≤ M.rank by rw [Fintype.card_fin])
  let N := M.submatrix p id
  have he : N.rank = M.rank := N.rank_eq_finrank_span_row.trans
    ((linearIndependent_iff_card_eq_finrank_span.mp hp).symm.trans (Fintype.card_fin _))
  have hk : LinearMap.ker M.mulVecLin = LinearMap.ker N.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro v hv
      change M *ᵥ v = 0 at hv
      change N *ᵥ v = 0
      funext i
      exact congrFun hv (p i)
    · have h₁ := M.mulVecLin.finrank_range_add_finrank_ker
      have h₂ := N.mulVecLin.finrank_range_add_finrank_ker
      change finrank Frac N.mulVecLin.range = finrank Frac M.mulVecLin.range at he
      omega
  exact ⟨p,fun v => show v ∈ LinearMap.ker M.mulVecLin ↔ v ∈ LinearMap.ker N.mulVecLin
    by rw [hk]⟩

private theorem solution_equations (A : Matrix ι ι Poly) (L : ℕ) :
    ∃ p : Fin (A.map up).rank → ι, solutions A (L+1) =
      window ι (L+1) ⊓ LinearMap.ker ((A.submatrix p id).mulVecLin.restrictScalars Bit) := by
  obtain ⟨p,hp⟩ := sufficient_rows (A.map up)
  refine ⟨p,?_⟩
  ext v
  rw [mem_solutions]
  refine and_congr_right fun _ => ?_
  change A *ᵥ v = 0 ↔ (A.submatrix p id) *ᵥ v = 0
  constructor
  · intro h
    funext i
    exact congrFun h (p i)
  · intro h
    have hz : (A.map up).submatrix p id *ᵥ (up ∘ v) = 0 := by
      funext i
      have h₁ := congrArg up (congrFun h i)
      rw [up.map_mulVec] at h₁
      exact h₁.trans up.map_zero
    have hv := (hp (up ∘ v)).mpr hz
    rw [← up_mul] at hv
    funext i
    exact up_injective ((congrFun hv i).trans up.map_zero.symm)

theorem solutions_lower (A : Matrix ι ι Poly) {H : ℕ} (h : ∀ i j, (A i j).natDegree ≤ H)
    (L : ℕ) :
    Fintype.card ι * (L+1) ≤ (A.map up).rank * (H + L + 1) + finrank Bit (solutions A (L+1)) := by
  obtain ⟨p,hp⟩ := solution_equations A L
  let B := A.submatrix p id
  let T := B.mulVecLin.restrictScalars Bit
  have hmap : (window ι (L+1)).map T ≤ window (Fin (A.map up).rank) (H+L+1) := by
    rintro _ ⟨v,hv,rfl⟩
    refine mem_window_succ.mpr fun i => ?_
    change (∑ j, A (p i) j * v j).natDegree ≤ H+L
    exact natDegree_sum_le_of_forall_le _ _ (fun j _ =>
      natDegree_mul_le.trans (Nat.add_le_add (h _ _) (mem_window_succ.mp hv _)))
  have ht := T.finrank_map_add_finrank_inf_ker (window ι (L+1))
  have hs := Submodule.finrank_mono hmap
  rw [window_dim,Fintype.card_fin] at hs
  rw [window_dim] at ht
  rw [← ht,hp]
  exact Nat.add_le_add_right hs _

theorem binary_dimension (A : Matrix ι ι Poly) {H : ℕ} (h : ∀ i j, (A i j).natDegree ≤ H) :
    Fintype.card ι ≤ finrank Bit (binarySpace A (Fintype.card ι * H + 1)) + (A.map up).rank := by
  let L := Fintype.card ι * H
  let r := (A.map up).rank
  let w := finrank Bit (binarySpace A (L+1))
  have he := (solutions_lower A h L).trans (Nat.add_le_add_left (solutions_upper A (L+1)) _)
  have hr : r * H ≤ L := Nat.mul_le_mul_right _ (Matrix.rank_le_card_height _)
  change Fintype.card ι ≤ w + r
  by_contra! hbad
  have hc := (Nat.mul_le_mul_right (L+1) hbad).trans he
  change (w+r+1)*(L+1) ≤ r*(H+L+1) + (L+1)*w at hc
  nlinarith only [hc,hr]

end

end TruthMines.ParityPolicy
