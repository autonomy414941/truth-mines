module

public import TruthMines.ThermalPressure.Doubling
public import TruthMines.ThermalPressure.Weak

/-!
# An extensive thermal pressure bound with vanishing rate
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.YangMills4DPlaquetteCorrelationLength
open Filter Topology

/-- On all sufficiently large spatial cubes and at all sufficiently long
periods, independently, the logarithm of the Wilson partition function
ratio Z(t)²/Z(2t) is at least c L³ exp(-t E(β)). The exponent can be taken
to vanish at weak coupling. The prefactor and the two size thresholds
can depend on β. This bounds the bulk activation energy from above. -/
theorem thermal_pressure :
    ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 0) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ᶠ β : ℝ in atTop, E β = K * Mesoscopic.inverseScale β) ∧
      ∀ β : ℝ, 0 < β → Extensive β (E β) := by
  obtain ⟨K,hK,h⟩ := weak_band
  obtain ⟨B,hB⟩ := eventually_atTop.1 h
  let E (β : ℝ) := if hβ : 0 < β then
    if B ≤ β then 2*K * Mesoscopic.inverseScale β else (extensive_exists hβ).choose
    else 1
  have he : ∀ᶠ β : ℝ in atTop, E β = 2*K * Mesoscopic.inverseScale β := by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop B] with β hβ h'
    simp only [E,dif_pos hβ,ite_eq_left h']
  refine ⟨E,?_,⟨2*K,by positivity,he⟩,?_⟩
  · have ht := Mesoscopic.inverseScale_zero.const_mul (2*K)
    rw [mul_zero] at ht
    exact ht.congr' (EventuallyEq.symm he)
  intro β hβ
  simp only [E,dif_pos hβ]
  split
  next hb =>
    obtain ⟨ha,hw⟩ := hB β hb hβ
    rw [mul_assoc]
    exact extensive_of_band hβ ha hw
  exact (extensive_exists hβ).choose_spec

end TruthMines.ThermalPressure
