module

public import TruthMines.Results.SharpSlice.Projection
public import TruthMines.Results.CyclicCover.SplitCount

/-! The selected split coordinates give a common slice cover for all
scalar projections. -/

@[expose] public section

namespace TruthMines.Results.SharpSlice
open Finset Module TruthMines.Core.Algebra.SliceRank
open scoped Classical
noncomputable section

variable {F K E : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
  [Field E] [Algebra F E] {d n L : ℕ}

open CyclicCover in
abbrev Selected (n : ℕ) (i : Fin d) (L : ℕ) := Σ v : Fin L, ↥(initial n i v)

def equations (b : Basis (Fin L) F K) (φ : K →ₐ[F] E) (n : ℕ) (i : Fin d) :
    (CyclicCover.Input L → E) →ₗ[E] (Selected n i L → E) where
  toFun x a := CyclicCover.orbit b φ (fun j => x (a.1,j)) a.2.val.val
  map_add' := by
    intro x y
    funext a
    simp [CyclicCover.orbit,mul_add,sum_add_distrib]
  map_smul' := by
    intro c u
    funext a
    simp [CyclicCover.orbit,mul_left_comm,mul_sum]

omit [Fintype K] in
theorem cover_cost (b : Basis (Fin L) F K) (φ : K →ₐ[F] E) (hp : L = d*n) (hd : 2 ≤ d) :
    cost (fun i : Fin d => LinearMap.ker (equations b φ n i)) ≤ L*(2*n+1) := by
  rw [← CyclicCover.initial_cost hp hd]
  apply sum_le_sum
  intro i _
  let f := equations b φ n i
  have hh := f.finrank_range_add_finrank_ker
  have hc := (LinearMap.range f).finrank_le
  rw [finrank_pi] at hh hc
  change Fintype.card (CyclicCover.Input L) - finrank E (LinearMap.ker f) ≤ _
  rw [← hh,Nat.add_sub_cancel]
  simpa only [Selected,Fintype.card_sigma,Fintype.card_coe] using hc

theorem upper [NeZero d] (hL : finrank F K = L) (b : Basis (Fin L) F K)
    (φ : K →ₐ[F] E) (hp : L = d*n) (hd : 2 ≤ d) (c : CyclicCover.Output d n L → F) :
    sliceRank (change E (project (CyclicCover.tensor d n b) c)) ≤ L*(2*n+1) := by
  refine sliceRank_le ⟨_,?_,cover_cost b φ hp hd⟩
  intro x hx
  have he (i v) (t : Fin L) (ht : t.val < CyclicCover.weight n v) :
      CyclicCover.orbit b φ (fun j => x i (v,j)) t.val = 0 := by
    have hh := LinearMap.mem_ker.mp (hx i)
    exact congrFun hh ⟨v,t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  have hz := CyclicCover.zero_of_prefix hL b φ x he
  rw [project_change,evaluate,test_apply]
  simp [hz]

end
end TruthMines.Results.SharpSlice
