module

public import TruthMines.Results.SliceProduct.Specialize
public import TruthMines.Results.SliceProduct.Copies

/-! A field of finite imperfection degree has uniform slice-rank descent
in arbitrary order. Interpolate through the tower before projecting. -/

@[expose] public section

namespace TruthMines.Results.SliceProduct
open Core.Algebra.SliceRank Core.FieldTheory.InseparableGeneration Core.Algebra.TensorStrength
noncomputable section

variable {K E I : Type} [Field K] [Field E] [Algebra K E] [Fintype I] {d p : ℕ}
  [NeZero d] [Infinite K] [Fact p.Prime] [CharP K p]

theorem closure_bound [IsAlgClosed E] [CharP E p] [Algebra.IsAlgebraic K E]
    (b : List K) (hb : Generates p b) (T : (Fin d → I) → K) :
    sliceRank T ≤ d^(b.length+1) * sliceRank (change E T) := by
  obtain ⟨U,hu,hc⟩ := optimal (change E T)
  let s := ⋃ i, entries (U i)
  have hs : s.Finite := Set.finite_iUnion fun i => Set.finite_range _
  obtain ⟨l,hl,hg⟩ := generators b hb s hs
  obtain ⟨L,hL,hA,hD,g,J,hJ,hj,w,hf,hw,hd⟩ := Core.Algebra.PartitionRank.tower
    (NeZero.pos d) _ _ hg
  have he := descend_table T U hu g (fun i => (Set.subset_iUnion (fun j => entries (U j)) i).trans hf)
  exact (copy_bound T w hw hd).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (NeZero.pos d) hl) (he.trans hc))

theorem descent_aux (L : Type) [Field L] [Algebra K L]
    (b : List K) (hb : Generates p b) (T : (Fin d → I) → K) :
    sliceRank T ≤ d^(b.length+1) * sliceRank (change L T) := by
  exact (closure_bound (E := AlgebraicClosure K) b hb T).trans
    (Nat.mul_le_mul_left _ (closed_le (AlgebraicClosure K) L T))

end
end TruthMines.Results.SliceProduct
