module

public import TruthMines.Core.Complexity.SubexponentialSAT.RegisterFlowerChosen
public import TruthMines.Core.Complexity.SubexponentialSAT.SparseReplay

/-! Canonically tie-broken reduction trees, so an actual replay of a
fixed branch word agrees with the same mathematical tree regardless
of auxiliary machine state. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open Finset Sparsification RegisterFlower

variable {m k : ℕ} {threshold : ℕ→ℕ}

noncomputable def canonicalTree {F : ClauseFamily (Fin m)} : Tree threshold F → Prop
  | .leaf _ _ => True
  | .branch w _ h p =>
      (∃ z, EncodedChosen k F threshold w.j w.i z ∧ w.heart=decodeClause m k z) ∧
      canonicalTree h ∧ canonicalTree p

theorem exists_canonical_tree (k : ℕ) (threshold : ℕ→ℕ) (hpos : ∀ i, 0<threshold i)
    (F : ClauseFamily (Fin m)) (hF : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin m))))
    (hw : ∀ c∈F, c.card≤k) : ∃ T : Tree threshold F, canonicalTree (k := k) T := by
  generalize hN : 2^m-(finiteUpperClosure F).card=N
  induction N using Nat.strong_induction_on generalizing F with
  | h N ih =>
    by_cases hex : Nonempty (Flower F threshold)
    · obtain ⟨j,p,z,hc⟩ := exists_encodedChosen F threshold hw hpos hex
      let w := flowerOfCode k F threshold j p z hc.pair hc.valid
      have hchosen : w.IsChosen := hc.isChosen hw hpos
      have child (b : FlowerBranch) : ∃ T : Tree threshold (w.child b), canonicalTree (k := k) T := by
        have hu := card_lt_card (w.finiteUpperClosure_ssubset hF (hpos _) b)
        have hc : (finiteUpperClosure (w.child b)).card≤2^m := by
          calc
            _ ≤ ((univ : Finset (Fin m)).powerset).card :=
              card_le_card (fun p hp => mem_powerset.mpr (subset_univ p))
            _ = _ := by simp
        have hd : 2^m-(finiteUpperClosure (w.child b)).card<N := by omega
        have hwidth (c : Finset (Fin m)) (hc : c∈w.child b) : c.card≤k := by
          rcases mem_union.mp (prune_subset _ hc) with hc|hc
          · exact hw c hc
          · obtain ⟨d,hd,hcd⟩ := w.added_proper_source (hpos _) b hc
            exact (card_le_card hcd.le).trans (hw d hd)
        exact ih _ hd _ (prune_antichain _) hwidth rfl
      obtain ⟨H,hH⟩ := child .heart
      obtain ⟨P,hP⟩ := child .petals
      exact ⟨.branch w hchosen H P,⟨z,hc,rfl⟩,hH,hP⟩
    · exact ⟨.leaf F hex,True.intro⟩

/-- Every actual chosen code matches the abstract canonical flower
in all its fields. The child families therefore agree exactly. -/
theorem encodedFlower_matches {F : ClauseFamily (Fin m)} {w : Flower F threshold}
    {j p z z' : ℕ} (h : EncodedChosen k F threshold j p z)
    (h' : EncodedChosen k F threshold w.j w.i z') (hh : w.heart=decodeClause m k z') :
    flowerOfCode k F threshold j p z h.pair h.valid=w := by
  obtain ⟨hj,hp,hz⟩ := h.unique h'
  subst j; subst p; subst z
  cases w
  simp only at hh
  subst_vars
  rfl

end TruthMines.Core.Complexity.SubexponentialSAT
