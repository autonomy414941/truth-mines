module

public import TruthMines.SevenMonodromy.Stabilizer
public import Mathlib.Analysis.Real.Cardinality

/-!
# Very general periods of real multiplication type

Along the upper half-plane all but countably many parameters have
no rational hyperplane through the period, and have the expected
rational endomorphisms. In particular these conditions are attained
away from any prescribed countable set.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

namespace Period

def General (z : ℂ) : Prop :=
  (∀ v : Six, complexify v ⬝ᵥ line z = 0 → v = 0) ∧
    (∀ M : RatMat, Preserves M z ↔ Multiplication M)

theorem countable_bad : {z : ℂ | ¬General z}.Countable := by
  let A (x : Six) := {z : ℂ | x ≠ 0 ∧ complexify x ⬝ᵥ line z = 0}
  have hx (x : Six) : (A x).Countable := by
    by_cases h : x = 0
    · simp [A,h]
    exact (exceptional x h).countable.mono (fun _ hz => hz.2)
  apply ((Set.countable_iUnion hx).union generic_stabilizer).mono
  intro z hz
  by_contra hh
  apply hz
  refine ⟨fun v h => ?_, ?_⟩
  · by_contra hv
    exact hh (Or.inl (Set.mem_iUnion.mpr ⟨v,hv,h⟩))
  · by_contra hm
    exact hh (Or.inr hm)

theorem exists_general {A : Set ℂ} (hA : A.Countable) :
    ∃ z : ℂ, 0 < z.im ∧ z ∉ A ∧ General z := by
  let f : ℝ → ℂ := fun x => (x : ℂ) + Complex.I
  have hf : Function.Injective f := by
    intro x y h
    exact Complex.ofReal_injective (add_right_cancel h)
  have h := (hA.union countable_bad).preimage hf
  obtain ⟨x,hx⟩ : ∃ x : ℝ, f x ∉ A ∪ {z | ¬General z} := by
    by_contra! h'
    have he : f ⁻¹' (A ∪ {z | ¬General z}) = Set.univ := Set.eq_univ_of_forall h'
    rw [he] at h
    exact Set.not_countable_univ h
  exact ⟨f x, by simp [f], fun e => hx (Or.inl e), Classical.byContradiction fun e => hx (Or.inr e)⟩

end Period

end

end TruthMines.SevenMonodromy
