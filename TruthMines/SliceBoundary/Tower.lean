import TruthMines.SliceBoundary.Witness
import TruthMines.Core.FieldTheory.InseparableGeneration

/-! Iterate simple descent over a finite list containing enough generators
for a chosen cover. -/

open Module IntermediateField TruthMines.InseparableSlice

namespace TruthMines.SliceBoundary

noncomputable section

variable {ι : Type} [Fintype ι] {K E : Type} [Field K] [Field E] [Algebra K E]

theorem tower [Algebra.IsAlgebraic K E] (T : Table ι K) (U V W : Submodule E (ι → E))
    (h : Vanishes (changeField T) U V W) (l : List E)
    (hs : entries U ∪ entries V ∪ entries W ⊆ (adjoin K {x | x ∈ l} : Set E)) :
    sliceRank T ≤ 3 ^ l.length * (codim U + codim V + codim W) := by
  induction l generalizing K with
  | nil =>
    have hh : adjoin K {x : E | x ∈ ([] : List E)} = ⊥ := by simp
    rw [hh] at hs
    simpa using define_cover T U V W h hs
  | cons a l ih =>
    let L := K⟮a⟯
    have ha : IsIntegral K a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
    let : FiniteDimensional K L := adjoin.finiteDimensional ha
    let : Algebra.IsAlgebraic L E :=
      ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).tower_top L⟩
    have he : (changeField (changeField T : Table ι L) : Table ι E) = changeField T := by
      funext i j k
      exact (IsScalarTower.algebraMap_apply K L E _).symm
    rw [← he] at h
    have hb : adjoin K {x | x ∈ a :: l} ≤ (adjoin L {x | x ∈ l}).restrictScalars K :=
      TruthMines.Core.FieldTheory.InseparableGeneration.adjoin_cons_le_restrictScalars K a l
    have hg := ih (changeField T : Table ι L) h (fun x hx => hb (hs hx))
    refine (simple (adjoin.powerBasis ha) T).trans ?_
    rw [List.length_cons, pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left 3 hg

theorem bounded_generators [Algebra.IsAlgebraic K E] (k : ℕ)
    (hg : ∀ s : Set E, s.Finite → ∃ l : List E, l.length ≤ k ∧
      s ⊆ (adjoin K {x | x ∈ l} : Set E)) (T : Table ι K) :
    sliceRank T ≤ 3 ^ k * sliceRank (changeField T : Table ι E) := by
  classical
  let S : Table ι E := changeField T
  have hc : HasCover S (sliceRank S) := Nat.find_spec (cover_exists S)
  obtain ⟨U, V, W, hv, hs⟩ := hc
  have hf (A : Submodule E (ι → E)) : (entries A).Finite := Set.finite_range _
  obtain ⟨l,hl,he⟩ := hg _ (((hf U).union (hf V)).union (hf W))
  exact (tower T U V W hv l he).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hl) hs)

end
end TruthMines.SliceBoundary
