module

public import TruthMines.Results.ShortLaw.Cycles

/-!
# Budget for long powers and a free set of remaining vertices
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.Results.ShortLaw

variable {P n K Q : ℕ} {w : Tape} {A : Finset Span}

def core (P : ℕ) (I : Span) := Icc I.lo (I.hi-P)

theorem run_total (h : ∀ I ∈ A, Run w n P I) :
    ∑ I ∈ A, (core P I).card ≤ n+1 := by
  have hd : (A : Set Span).PairwiseDisjoint (core P) := by
    intro I hi J hj hn
    apply disjoint_left.mpr
    intro t ht hs
    obtain ⟨hl,hr⟩ := mem_Icc.mp ht
    obtain ⟨ha,hb⟩ := mem_Icc.mp hs
    have hu := (h I hi).2.1
    have hv := (h J hj).2.1
    exact hn ((h I hi).overlap (h J hj) (by omega) (by omega))
  rw [← card_biUnion hd]
  refine (card_le_card (show A.biUnion (core P) ⊆ range (n+1) from ?_)).trans_eq (card_range _)
  intro x hx
  obtain ⟨I,hi,hx⟩ := mem_biUnion.mp hx
  have := (mem_Icc.mp hx).2
  have := (h I hi).1
  apply mem_range.mpr; omega

theorem prepare (hw : Reduced w n) (hn : 0 < n) (hp : 0 < P)
    (hk : 4 ≤ K) (hq : cutoff P K ≤ Q) :
    ∃ (v : ℕ → Pin) (C : Finset Pin), Valid w n v ∧ v 0 ≠ v n ∧ K*C.card ≤ 2*(n+1) ∧
      (∀ i ∈ bulk (runs w n P Q), v i ∈ C) ∧
      ∀ i ∉ bulk (runs w n P Q), ∀ j, v j = v i → j = i := by
  let A := runs w n P Q
  have hs (I : Span) (hi : I ∈ A) := choose_wheel hp hk (hq.trans (in_runs.mp hi).2)
  choose! q h using hs
  let D : Wheels w n P A := ⟨q,fun _ hi => (in_runs.mp hi).1,fun I hi => (h I hi).1⟩
  let F (I : Span) := (range (q I)).image (paint w P I (q I))
  refine ⟨D.v,A.biUnion F,D.valid hw,D.ends hn,?_,?_,fun i hi j => D.plain hi⟩
  · apply (Nat.mul_le_mul_left K card_biUnion_le).trans
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (run_total (A := A) (w := w) (P := P)
      (fun I hi => D.good hi)))
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro I hi
    have hg := (h I hi).1.long
    refine (Nat.mul_le_mul_left K (card_image_le.trans_eq (card_range (q I)))).trans ?_
    apply (h I hi).2.trans
    rw [core,Nat.card_Icc,Span.len]; omega
  · intro i hi
    obtain ⟨I,hI,hi⟩ := mem_biUnion.mp hi
    rw [D.agree hI hi]
    exact mem_biUnion.mpr ⟨I,hI,mem_image.mpr
      ⟨_,mem_range.mpr (Nat.mod_lt _ (D.fits hI).qpos),rfl⟩⟩

end TruthMines.Results.ShortLaw
