module

public import TruthMines.SevenMonodromy.Witt
public import TruthMines.SevenMonodromy.Multipliers
public import TruthMines.SevenMonodromy.FirstTwist
public import TruthMines.SevenMonodromy.SecondTwist
public import TruthMines.SevenMonodromy.Untwisted

/-!
# Integral lifts across the local embedding obstruction at seven

All three Gram matrices are for the same five generators. The twists
have division factors above seven and fail the rational embedding
condition, even for similarities.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


/-- A similarity into three hyperbolic planes and a negative line. -/
def InSmall (K : Type) [Field K] (q : Sq 6) : Prop :=
  ∃ (f : (Fin 6 → K) →ₗ[K] (Fin 7 → K)) (c : K), c ≠ 0 ∧
    ∀ x, form K small (f x) = c * form K q x

/-- Local and global obstruction for either twisted form. -/
theorem obstructed (q : Sq 6) (hq : q = atSeven ∨ q = otherSeven) :
    AdmitsLift q ∧ Spin.Ramified q ∧ ¬ InSmall ℚ_[7] q ∧ ¬ InSmall ℚ q := by
  rcases hq with rfl | rfl
  · exact ⟨FirstTwist.exists_lift, Spin.both_ramified.1,
      Witt.obstruction (RingHom.id _) (atSeven_normal _),
      Witt.obstruction (algebraMap ℚ ℚ_[7]) (atSeven_normal _)⟩
  · exact ⟨SecondTwist.exists_lift, Spin.both_ramified.2,
      Witt.obstruction (RingHom.id _) (otherSeven_normal _),
      Witt.obstruction (algebraMap ℚ ℚ_[7]) (otherSeven_normal _)⟩

theorem integral_comparison :
    AdmitsLift untwisted ∧ InSmall ℚ untwisted ∧
      ∀ q, (q = untwisted * (1 + unit) ∨ q = untwisted * (1 + unit) * unit) →
        AdmitsLift q ∧ Spin.Ramified q ∧ ¬ InSmall ℚ_[7] q ∧ ¬ InSmall ℚ q := by
  obtain ⟨f,_,hf⟩ := partner_embedding
  refine ⟨Untwisted.exists_lift, ⟨f, 1, one_ne_zero, fun x => by rw [hf, one_mul]⟩, ?_⟩
  rw [← first_multiplier, ← second_multiplier]
  exact obstructed

end TruthMines.SevenMonodromy
