module

public import TruthMines.QuinticMass.Frame

/-!
# The six complementary shuffles supported on pairs of axes
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

open TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann
open Set



namespace Selection
abbrev Subset := powersetCard (Fin 8) 4

def s0 : Subset := ⟨{0,1,2,3},by
  change ({0,1,2,3} : Finset (Fin 8)).card = 4
  decide⟩
def s1 : Subset := ⟨{0,1,4,5},by
  change ({0,1,4,5} : Finset (Fin 8)).card = 4
  decide⟩
def s2 : Subset := ⟨{0,1,6,7},by
  change ({0,1,6,7} : Finset (Fin 8)).card = 4
  decide⟩
def s3 : Subset := ⟨{2,3,4,5},by
  change ({2,3,4,5} : Finset (Fin 8)).card = 4
  decide⟩
def s4 : Subset := ⟨{2,3,6,7},by
  change ({2,3,6,7} : Finset (Fin 8)).card = 4
  decide⟩
def s5 : Subset := ⟨{4,5,6,7},by
  change ({4,5,6,7} : Finset (Fin 8)).card = 4
  decide⟩

def six : Finset Subset := {s0,s1,s2,s3,s4,s5}

theorem sorted_inj : Function.Injective (fun s : Subset => takeSorted s) := by
  intro s t h
  apply Subtype.ext
  apply Finset.coe_injective
  rw [← Finset.range_orderEmbOfFin _ s.property, ← Finset.range_orderEmbOfFin _ t.property]
  exact congrArg Set.range h

theorem sort0 : takeSorted s0 = ![0,1,2,3] := by
  symm
  unfold takeSorted
  apply Finset.orderEmbOfFin_unique
  · decide
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide)

theorem comp0 : takeComplement (show 4+4=8 from rfl) s0 = ![4,5,6,7] := by
  symm
  unfold takeComplement
  apply Finset.orderEmbOfFin_unique
  · decide
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide)

theorem sort1 : takeSorted s1 = ![0,1,4,5] := by
  symm
  unfold takeSorted
  apply Finset.orderEmbOfFin_unique
  · decide
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide)

theorem comp1 : takeComplement (show 4+4=8 from rfl) s1 = ![2,3,6,7] := by
  symm
  unfold takeComplement
  apply Finset.orderEmbOfFin_unique
  · decide
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide)

theorem sort2 : takeSorted s2 = ![0,1,6,7] := by
  symm
  unfold takeSorted
  apply Finset.orderEmbOfFin_unique
  · decide
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide)

theorem comp2 : takeComplement (show 4+4=8 from rfl) s2 = ![2,3,4,5] := by
  symm
  unfold takeComplement
  apply Finset.orderEmbOfFin_unique
  · decide
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide)

theorem sort3 : takeSorted s3 = ![2,3,4,5] := by
  symm
  unfold takeSorted
  apply Finset.orderEmbOfFin_unique
  · decide
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide)

theorem comp3 : takeComplement (show 4+4=8 from rfl) s3 = ![0,1,6,7] := by
  symm
  unfold takeComplement
  apply Finset.orderEmbOfFin_unique
  · decide
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide)

theorem sort4 : takeSorted s4 = ![2,3,6,7] := by
  symm
  unfold takeSorted
  apply Finset.orderEmbOfFin_unique
  · decide
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide)

theorem comp4 : takeComplement (show 4+4=8 from rfl) s4 = ![0,1,4,5] := by
  symm
  unfold takeComplement
  apply Finset.orderEmbOfFin_unique
  · decide
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide)

theorem sort5 : takeSorted s5 = ![4,5,6,7] := by
  symm
  unfold takeSorted
  apply Finset.orderEmbOfFin_unique
  · decide
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide)

theorem comp5 : takeComplement (show 4+4=8 from rfl) s5 = ![0,1,2,3] := by
  symm
  unfold takeComplement
  apply Finset.orderEmbOfFin_unique
  · decide
  · exact Fin.strictMono_iff_lt_succ.mpr (by decide)

theorem mono (s : Subset) : StrictMono (takeSorted s) :=
  (s.val.orderEmbOfFin s.property).strictMono

theorem vector_of (r : Fin 4 → Fin 8) :
    r = ![r 0, r 1, r 2, r 3] := by
  funext i
  fin_cases i <;> rfl

theorem classify (s : Subset)
    (p : Axis (takeSorted s 0) (takeSorted s 1))
    (q : Axis (takeSorted s 2) (takeSorted s 3)) : s ∈ six := by
  let r := takeSorted s
  have h01 : r 0 < r 1 := mono s (by decide)
  have h12 : r 1 < r 2 := mono s (by decide)
  have h23 : r 2 < r 3 := mono s (by decide)
  have h : (r 0 = 0 ∧ r 1 = 1 ∧ r 2 = 2 ∧ r 3 = 3) ∨
      (r 0 = 0 ∧ r 1 = 1 ∧ r 2 = 4 ∧ r 3 = 5) ∨
      (r 0 = 0 ∧ r 1 = 1 ∧ r 2 = 6 ∧ r 3 = 7) ∨
      (r 0 = 2 ∧ r 1 = 3 ∧ r 2 = 4 ∧ r 3 = 5) ∨
      (r 0 = 2 ∧ r 1 = 3 ∧ r 2 = 6 ∧ r 3 = 7) ∨
      (r 0 = 4 ∧ r 1 = 5 ∧ r 2 = 6 ∧ r 3 = 7) := by
    change Axis (r 0) (r 1) at p
    change Axis (r 2) (r 3) at q
    unfold Axis at p q
    have h0 : r 0 = 0 ∨ r 0 = 2 ∨ r 0 = 4 := by omega
    have h2 : r 2 = 2 ∨ r 2 = 4 ∨ r 2 = 6 := by omega
    rcases h0 with ha|ha|ha <;> rcases h2 with hb|hb|hb
    · left; exact ⟨ha,by omega,hb,by omega⟩
    · right; left; exact ⟨ha,by omega,hb,by omega⟩
    · right; right; left; exact ⟨ha,by omega,hb,by omega⟩
    · omega
    · right; right; right; left; exact ⟨ha,by omega,hb,by omega⟩
    · right; right; right; right; left; exact ⟨ha,by omega,hb,by omega⟩
    · omega
    · omega
    · right; right; right; right; right; exact ⟨ha,by omega,hb,by omega⟩
  have er : takeSorted s = ![r 0, r 1, r 2, r 3] := vector_of r
  rcases h with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · rw [a,b,c,d,← sort0] at er
    rw [sorted_inj er]
    decide
  · rw [a,b,c,d,← sort1] at er
    rw [sorted_inj er]
    decide
  · rw [a,b,c,d,← sort2] at er
    rw [sorted_inj er]
    decide
  · rw [a,b,c,d,← sort3] at er
    rw [sorted_inj er]
    decide
  · rw [a,b,c,d,← sort4] at er
    rw [sorted_inj er]
    decide
  · rw [a,b,c,d,← sort5] at er
    rw [sorted_inj er]
    decide

theorem sum_six (F : Subset → ℂ)
    (e : ∀ s, s ∉ six → F s = 0) : ∑ s, F s =
      F s0 + (F s1 + (F s2 + (F s3 + (F s4 + F s5)))) := by
  rw [← Finset.sum_subset (Finset.subset_univ six) (fun s _ => e s)]
  unfold six
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

end Selection

end

end TruthMines.QuinticMass
