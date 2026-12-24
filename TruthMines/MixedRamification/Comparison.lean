module

public import TruthMines.MixedRamification.Exclusion
public import TruthMines.MixedRamification.First
public import TruthMines.MixedRamification.Double
public import TruthMines.MixedRamification.Sextuple
public import TruthMines.MixedRamification.Eleven

/-!
# Simultaneous arithmetic comparison on the mixed curve

The original space and its norm-five twist each have a split centre
with division factors at an odd prime. Neither admits an embedding in
the eight-dimensional locus, even up to scale. The norm-eleven partner
embeds isometrically. The first and last systems share all three local
generators and have integral lifts with Weyl actions over the finite
cone points.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open Witt

theorem mixed_lifts {m : ℤ} (hm : m = 1 ∨ m = 2 ∨ m = 6) :
    AdmitsLift (m • source) ∧ AdmitsLift partner ∧
    Spin.Ramified 3 6 (m • source) ∧ Spin.Ramified 5 5 (m • twist) ∧
    ¬Fits ℚ (m • source) ∧ ¬Fits ℚ (m • twist) ∧
    ¬Fits ℚ_[3] (m • source) ∧ ¬Fits ℚ_[5] (m • twist) ∧
    ∃ f : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 8 → ℚ), Function.Injective f ∧
      ∀ x, form ℚ ambient (f x) = form ℚ partner x := by
  have h : m ≠ 0 := by omega
  refine ⟨?_, Eleven.exists_lift, Spin.ramified_source.scale h, Spin.ramified_twist.scale h,
    fun he => outside_source.1 (he.unscale h), fun he => outside_twist.1 (he.unscale h),
    fun he => outside_source.2 (he.unscale h), fun he => outside_twist.2 (he.unscale h),
    partner_embedding⟩
  rcases hm with rfl | rfl | rfl
  · rw [one_smul]
    exact First.exists_lift
  · exact Double.exists_lift
  · exact Sextuple.exists_lift

end

end TruthMines.MixedRamification
