module

public import TruthMines.Core.Algebra.PartitionRank
public import TruthMines.Core.FieldTheory.InseparableGeneration
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-! The positive half of the partition rank classification. -/

open Module TruthMines.Core.Algebra.PartitionRank TruthMines.Core.FieldTheory.InseparableGeneration

namespace TruthMines.Results.PartitionStability

noncomputable section

variable {ι ο K : Type} [Field K] [Fintype ι] [Fintype ο] {n p : ℕ}

theorem comparison [Infinite K] [Fact p.Prime] [CharP K p] (hn : 0 < n)
    (b : List K) (hb : Generates p b) (T : Tensor n ι ο K) :
    rank T ≤ (2^n * n^(b.length+1)) * rank (change (AlgebraicClosure K) T) := by
  obtain ⟨A,hA,P,hc,hP⟩ := attained hn (change (AlgebraicClosure K) T)
  obtain ⟨l,hl,hs⟩ := generators b hb (entries P) (entries_finite P)
  obtain ⟨M,iM,iA,iD,g,I,iI,hI,w,hg,hw,hd⟩ := tower hn _ _ hs
  obtain ⟨Q,hQ⟩ := restrict hP g hg
  obtain ⟨e,y,q,t,he,hq,ht,hy,hz⟩ := block T Q hQ w hw _ hd
  calc
    _ ≤ t.card * 2^n := extract (Fact.out : p.Prime).pos hn T e he y q t hq hy hz
    _ ≤ (Fintype.card A * n ^ l.length) * 2^n := Nat.mul_le_mul_right _ ht
    _ = (2^n * n ^ l.length) * Fintype.card A := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hl)) hc

end
end TruthMines.Results.PartitionStability
