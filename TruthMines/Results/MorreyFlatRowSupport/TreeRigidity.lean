module

public import TruthMines.Results.MorreyFlatRowSupport.TreeMoments
import Mathlib.Tactic.Linarith

/-! A positive finite prelaminate supported on a set without a nontrivial
rank-one pair has only one distinct leaf location. This works with arbitrarily
many repeated or coincident leaves. -/
@[expose] public noncomputable section
namespace TruthMines.Results.MorreyFlatRowSupport.FiniteLaminate

variable {S : Set Mat₂} {m : ℝ} {A : Mat₂} {μ : AtomicMass}

private theorem leaf_nonneg (T : FiniteLaminate S m A μ) : ∀ X, 0 ≤ μ X := by
  classical
  induction T with
  | leaf A _ w hw =>
    intro X
    by_cases e : A = X
    · subst X; simpa using hw.le
    · simp [Finsupp.single_eq_of_ne' e]
  | join _ _ _ _ _ ih jh => exact fun X => add_nonneg (ih X) (jh X)

/-- Even if the presentation uses repetitions, a positive finite splitting
tree cannot create a nonconstant measure with pairwise rank-two differences. -/
theorem single_of_rigid_support (T : FiniteLaminate S m A μ) (E : Set Mat₂)
    (rigid : ∀ X ∈ E, ∀ Y ∈ E, (X-Y).det = 0 → X = Y)
    (supp : ∀ X ∈ μ.support, X ∈ E) : A ∈ E ∧ μ = Finsupp.single A m := by
  classical
  induction T with
  | leaf A _ w hw =>
    exact ⟨supp A (by simp [Finsupp.support_single _ (ne_of_gt hw)]),rfl⟩
  | @join A B C u v μ ν l r hs _ hbar ih jh =>
    have incL (X : Mat₂) (hx : X ∈ μ.support) : X ∈ (μ+ν).support := by
      apply Finsupp.mem_support_iff.mpr
      have hp : 0 < μ X := lt_of_le_of_ne (l.leaf_nonneg X)
        (Ne.symm (Finsupp.mem_support_iff.mp hx))
      exact ne_of_gt (add_pos_of_pos_of_nonneg hp (r.leaf_nonneg X))
    have incR (X : Mat₂) (hx : X ∈ ν.support) : X ∈ (μ+ν).support := by
      apply Finsupp.mem_support_iff.mpr
      have hp : 0 < ν X := lt_of_le_of_ne (r.leaf_nonneg X)
        (Ne.symm (Finsupp.mem_support_iff.mp hx))
      exact ne_of_gt (add_pos_of_nonneg_of_pos (l.leaf_nonneg X) hp)
    obtain ⟨ea,em⟩ := ih fun X hx => supp X (incL X hx)
    obtain ⟨eb,en⟩ := jh fun X hx => supp X (incR X hx)
    obtain rfl := rigid A ea B eb hs
    have z : C = A :=
      smul_right_injective (M := Mat₂) (ne_of_gt (add_pos l.weight_pos r.weight_pos))
        (hbar.trans (add_smul u v A).symm)
    subst C
    exact ⟨ea,by rw [em,en,Finsupp.single_add]⟩

end TruthMines.Results.MorreyFlatRowSupport.FiniteLaminate
end
