module

public import TruthMines.Results.FiveBody.Flight

/-!
# Outer relative spin during a backward trace

Only the noncentral acceleration enters the torque. Thus a much larger
mutual force between the two singles is compatible with the bound.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace Motion

variable {X : Motion} {A B R U H t T δ : ℝ}

lemma torque_change (ht : 0 ≤ t) (hR : 0 ≤ R) (_hB : 0 ≤ B)
    (hq : ∀ s ∈ Icc 0 t, ‖X.q s‖ ≤ R)
    (hm : ∀ s ∈ Icc 0 t, X.Moves s)
    (hf : ∀ s ∈ Icc 0 t, ∃ (k : ℝ) (a : Space),
      X.Accel s (k • grav (X.q s) + a) ∧ ‖a‖ ≤ B) :
    ‖X.orbitSpin t - X.orbitSpin 0‖ ≤ t * (R*B) := by
  have h : ‖X.orbitSpin t - X.orbitSpin 0‖ ≤ (t-0)*(R*B) := by
    refine change_le_const ht ?_
    intro s hs
    obtain ⟨k,a,ha,he⟩ := hf s hs
    exact ⟨_,torque_deriv (hm s hs) ha,(norm_spin_le _ _).trans
      (mul_le_mul (hq s hs) he (norm_nonneg _) hR)⟩
  simpa only [sub_zero] using h

/-- At the end of the trace, either the original data bound the spin,
or the two exterior particles are within δ of one another. -/
lemma outer_spin_bound (ht : t ∈ Icc 0 T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hU : 0 ≤ U) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hq : ‖X.q 0‖ ≤ R) (hu : ‖X.u 0‖ ≤ U)
    (hm : ∀ s ∈ Icc 0 t, X.Controlled s A)
    (hf : ∀ s ∈ Icc 0 t, ∃ (k : ℝ) (a : Space),
      X.Accel s (k • grav (X.q s) + a) ∧ ‖a‖ ≤ B)
    (hend : ‖X.orbitSpin t‖ ≤ H ∨ ‖X.q t‖ ≤ δ) :
    ‖X.orbitSpin 0‖ ≤ max H (δ*(U+T*A)) + T*((R+T*(U+T*A))*B) := by
  have hT := ht.1.trans ht.2
  have hr : ∀ s ∈ Icc 0 t, ‖X.q s‖ ≤ R+T*(U+T*A) := fun s hs =>
    reach hA hu hq ⟨hs.1,hs.2.trans ht.2⟩ fun z hz => hm z (Icc_subset_Icc_right hs.2 hz)
  have he : ‖X.orbitSpin t‖ ≤ max H (δ*(U+T*A)) := by
    rcases hend with h|h
    · exact h.trans (le_max_left _ _)
    · exact le_max_of_le_right ((norm_spin_le _ _).trans
        (mul_le_mul h (speed hA hu ht hm) (norm_nonneg _) hδ))
  have hc := torque_change ht.1 (by positivity) hB hr (fun s hs => (hm s hs).1) hf
  rw [norm_sub_rev] at hc
  have hh := (norm_sub_norm_le _ _).trans (hc.trans (mul_le_mul_of_nonneg_right ht.2
    (by positivity)))
  linarith

end Motion
end TruthMines.FiveBody
