module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Lean.Elab.Tactic.Omega

/-! Finite-tree elimination with an explicit correction-leaf budget.
This uses multisets of *nodes*, not supports, so equal roots keep both
subtrees and their original atoms. -/
@[expose] public section
namespace TruthMines.Results.MorreyFlatRowSupport

/-- Abstract elimination of two nodes at a time. `V` stores signed affine
functions, `D` stores the original positive measure and its leaf count, and
`cost` is the genuine number of correcting leaves. -/
theorem reduce_balanced_forest {X V D : Type*} [AddCommMonoid V] [AddCommMonoid D]
    (value : X → V) (data : X → D) (cost : X → ℕ) (flat : X → Prop)
    (single : ∀ x, value x = 0 → flat x)
    (pair : ∀ (l : Multiset X), 2 ≤ l.card → (l.map value).sum = 0 →
      ∃ x y m : X, ∃ r : Multiset X, l = x ::ₘ y ::ₘ r ∧
        value m = value x + value y ∧ data m = data x + data y ∧
        cost m ≤ cost x + cost y + 2) :
    ∀ l : Multiset X, l ≠ 0 → (l.map value).sum = 0 →
      ∃ z : X, flat z ∧ data z = (l.map data).sum ∧
        cost z ≤ (l.map cost).sum + 2 * (l.card-1) := by
  intro l
  induction hn : l.card using Nat.strong_induction_on generalizing l with
  | h n ih =>
    intro hne hbal
    by_cases htwo : 2 ≤ l.card
    · obtain ⟨x,y,m,r,rfl,hmv,hmd,hmc⟩ := pair l htwo hbal
      have hn' : r.card + 1 + 1 = n := by simpa only [Multiset.card_cons] using hn
      have small : (m ::ₘ r).card < n := by
        rw [Multiset.card_cons]; omega
      have balanced : ((m ::ₘ r).map value).sum = 0 := by
        simpa [hmv,add_assoc] using hbal
      obtain ⟨z,zflat,zd,zc⟩ := ih _ small (m ::ₘ r) rfl (by simp) balanced
      refine ⟨z,zflat,?_,?_⟩
      · simpa [hmd,add_assoc] using zd
      · simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons] at zc ⊢
        omega
    · have hc : l.card = 1 := by
        have hnz : l.card ≠ 0 := by simpa using hne
        omega
      obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp hc
      exact ⟨x,single x (by simpa using hbal),by simp,by simp⟩

end TruthMines.Results.MorreyFlatRowSupport
end
