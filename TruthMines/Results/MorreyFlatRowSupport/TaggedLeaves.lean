module

public import TruthMines.Results.MorreyFlatRowSupport.TaggedForget
import TruthMines.Results.MorreyFlatRowSupport.TreeMoments
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! Extract nonnegativity, provenance, and the support bound from actual
tagged leaves (not from a measure that has forgotten cancellations). -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport

namespace CompletedTree
variable {S : Set Mat₂} {b : Row} {w : ℝ} {A : Mat₂}
  {μ ν : AtomicMass} {n k : ℕ}

theorem correcting_nonneg (T : CompletedTree S b w A μ ν n k) : ∀ a, 0 ≤ ν a := by
  induction T with
  | original => simp
  | correcting A _ _ w hw =>
    intro a
    by_cases h : A = a
    · subst a; simpa using hw.le
    · simp [Finsupp.single_eq_of_ne' h]
  | join _ _ _ _ _ ih jh =>
    intro a
    exact add_nonneg (ih a) (jh a)

theorem correcting_support (T : CompletedTree S b w A μ ν n k) :
    ∀ a ∈ ν.support, a ∈ S ∧ a 0 = b := by
  classical
  induction T with
  | original => simp
  | correcting A hA hr w hw =>
    simpa [Finsupp.support_single _ (ne_of_gt hw)] using And.intro hA hr
  | join _ _ _ _ _ ih jh =>
    intro a ha
    rcases Finset.mem_union.mp (Finsupp.support_add ha) with e | e
    · exact ih a e
    · exact jh a e

theorem correcting_count (T : CompletedTree S b w A μ ν n k) : ν.support.card ≤ k := by
  classical
  induction T with
  | original => simp
  | correcting A _ _ w hw => simp [Finsupp.support_single _ (ne_of_gt hw)]
  | join _ _ _ _ _ ih jh =>
    exact (Finset.card_le_card Finsupp.support_add).trans
      ((Finset.card_union_le ..).trans (add_le_add ih jh))

theorem corrected_mean {A₀ : Mat₂} (T : CompletedTree S (A₀ 0) w A₀ μ ν n k)
    (hm : μ.moment = μ.mass • A₀) :
    ν.moment = ν.mass • A₀ ∧ w = μ.mass + ν.mass := by
  obtain ⟨h₁,h₂,_⟩ := T.forget.moments
  rw [AtomicMass.mass_add] at h₁
  rw [AtomicMass.moment_add,← h₁,add_smul,hm] at h₂
  exact ⟨add_left_cancel h₂,h₁.symm⟩

end CompletedTree
end TruthMines.Results.MorreyFlatRowSupport
end
