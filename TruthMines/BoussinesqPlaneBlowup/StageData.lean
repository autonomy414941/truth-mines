import TruthMines.BoussinesqPlaneBlowup.WaveForm

/-!
# Exact flows of one stage

A stage of the cascade is an exact flow in labels on a time interval `[0, τ]`. It is driven by a temperature
that does not depend on time, and the particles start at their labels.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ : ℝ}

/-- A field that does not depend on time. -/
noncomputable def still (τ : ℝ) : WaveField →L[ℝ] TF τ :=
  show WaveField →L[ℝ] C(Time τ, WaveField) from constTime τ

theorem atTime_still (ϑ : WaveField) (t : Time τ) : atTime t (still τ ϑ) = ϑ := rfl

theorem ev_still (ϑ : WaveField) (t : Time τ) (x : Lab) : ev (still τ ϑ) t x = WaveField.bc ϑ x := rfl

theorem still_shift (v : Shifts) (ϑ : WaveField) : still τ (shift v ϑ) = shift v (still τ ϑ) := rfl

/-- The buoyancy force `(0, ϑ)`. -/
noncomputable def buoy (τ : ℝ) (ϑ : WaveField) (i : Fin 2) : TF τ := if i = 1 then still τ ϑ else 0

/-- The product of a function of time and a field. -/
noncomputable def tens (g : C(Time τ, ℝ)) (e : WaveField) : TF τ :=
  show C(Time τ, WaveField) from ⟨fun t => g t • e, g.continuous.smul continuous_const⟩

theorem atTime_tens (g : C(Time τ, ℝ)) (e : WaveField) (t : Time τ) : atTime t (tens g e) = g t • e := rfl

theorem ev_tens (g : C(Time τ, ℝ)) (e : WaveField) (t : Time τ) (x : Lab) :
    ev (tens g e) t x = g t * WaveField.bc e x := by
  rw [ev, atTime_tens, bc_smul_apply]

theorem tens_shift (g : C(Time τ, ℝ)) (v : Shifts) (e : WaveField) :
    tens g (shift v e) = shift v (tens g e) := TF.ext_time fun t => by
  rw [atTime_tens, atTime_shift, atTime_tens, map_smul]

/-- The velocity at the initial time. -/
noncomputable def vel (hτ : 0 < τ) : Jet τ →L[ℝ] WaveField := (atTime (initialTime hτ)).comp d1

theorem vel_apply (hτ : 0 < τ) (a : Jet τ) : vel hτ a = atTime (initialTime hτ) (d1 a) := rfl

/-- An exact flow `a ↦ a + ξ(t, a)` in labels, driven by the temperature `ϑ`. The fields do not depend on
the phase. -/
structure ExactFlow (hτ : 0 < τ) (ϑ : WaveField) (ξ : Fin 2 → Jet τ) : Prop where
  smooth_ϑ : IsSmooth ϑ
  flat_ϑ : Flat ϑ
  smooth : ∀ i, IsSmooth (ξ i)
  flat : ∀ i, Flat (ξ i)
  real : ∀ i, ξ i ∈ realJets hτ
  init : ∀ i, atTime (initialTime hτ) (d0 (ξ i)) = 0
  jac : jacE lab ξ = 0
  curl : curlT lab (presE lab (buoy τ ϑ) ξ 0) = 0

end TruthMines.BoussinesqPlaneBlowup
