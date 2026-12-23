module

public import TruthMines.Core.NumberTheory.Arith.Place.Approx
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.ShellVolumes
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.LocalCoefficient.RootHaar

/-! # Root Shell -/

@[expose] public section

open Metric Set MeasureTheory MeasureTheory.Measure

set_option autoImplicit false
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

open Arith Intertwining

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "μ" => unitAdditiveHaar v

def rootCutoff (m : ℕ) : AddSubgroup Fv where
  carrier := {x | ‖x‖ ≤ v.step^m}
  zero_mem' := by simpa using pow_nonneg v.step_pos.le m
  neg_mem' := fun {x} hx => by simpa only [Set.mem_ofPred_eq,norm_neg] using hx
  add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem rootCutoff_eq_ball (m : ℕ) :
    (rootCutoff v m : Set Fv) = closedBall 0 (v.step^m) := by
  ext x
  simp only [mem_closedBall,dist_zero_right]
  rfl

theorem rootCutoff_measurable (m : ℕ) : MeasurableSet (rootCutoff v m : Set Fv) := by
  rw [rootCutoff_eq_ball]
  exact measurableSet_closedBall

theorem rootCutoff_compact (m : ℕ) : IsCompact (rootCutoff v m : Set Fv) := by
  rw [rootCutoff_eq_ball]
  exact isCompact_closedBall _ _

private theorem rootCutoff_mono : Monotone (rootCutoff v) := by
  intro i j hij x hx
  change ‖x‖ ≤ v.step^i at hx
  exact hx.trans ((pow_right_strictMono₀ v.one_lt_step).monotone hij)

theorem rootCutoff_sdiff_eq_cell (m : ℕ) :
    (rootCutoff v (m+1) : Set Fv) \ (rootCutoff v m : Set Fv) = simpleRootCell v (m+1) := by
  have H : StrictMono (fun i : ℕ => v.step^i) := pow_right_strictMono₀ v.one_lt_step
  ext x
  change (‖x‖ ≤ v.step^(m+1) ∧ ¬ ‖x‖ ≤ v.step^m) ↔ _
  rw [simpleRootCell,mem_sphere,dist_zero_right]
  refine ⟨?_,fun h => ⟨h.le,h ▸ (H (Nat.lt_succ_self m)).not_ge⟩⟩
  rintro ⟨hx,hx'⟩
  have hxU : x ∈ ⋃ k, simpleRootCell v k := by rw [simpleRootCell_iUnion]; trivial
  obtain ⟨k,hk⟩ := mem_iUnion.mp hxU
  cases k with
  | zero =>
    have h0 : ‖x‖ ≤ 1 := by simpa only [simpleRootCell,mem_closedBall,dist_zero_right] using hk
    exact (hx' (h0.trans (by simpa only [pow_zero] using H.monotone (Nat.zero_le m)))).elim
  | succ k =>
    simp only [simpleRootCell,mem_sphere,dist_zero_right] at hk
    have hge : m < k+1 := H.lt_iff_lt.mp (by simpa only [hk] using lt_of_not_ge hx')
    have hle : k+1 ≤ m+1 := H.le_iff_le.mp (by simpa only [hk] using hx)
    rw [hk,show k+1=m+1 by omega]

def charVal (χ : Multiplicative Fv →* ℂˣ) (x : Fv) : ℂ := (χ (Multiplicative.ofAdd x) : ℂ)

private theorem integral_rootCutoff_zero (χ : Multiplicative (Place.Completion (Place.fin v)) →* ℂˣ)
    (hO : ∀ x : Fv, ‖x‖ ≤ 1 → χ (Multiplicative.ofAdd x) = 1) :
    (∫ x in (rootCutoff v 0 : Set Fv), charVal v χ x ∂μ) = 1 := by
  have hmeas : MeasurableSet ((rootCutoff v 0 : AddSubgroup Fv) : Set Fv) := by
    rw [rootCutoff_eq_ball]
    exact measurableSet_closedBall
  calc
    _ = (∫ _x : Fv in (rootCutoff v 0 : Set Fv), (1 : ℂ) ∂unitAdditiveHaar v) := by
      apply setIntegral_congr_fun hmeas
      intro x hx
      change ‖x‖ ≤ v.step^0 at hx
      rw [pow_zero] at hx
      simp [charVal,hO x hx]
    _ = 1 := by
      rw [rootCutoff_eq_ball,pow_zero]
      simp [integral_const,measureReal_def]

private theorem integral_rootCutoff_positive (χ : Multiplicative (Place.Completion (Place.fin v)) →* ℂˣ) {a : Fv} (ha : ‖a‖ ≤ v.step)
    (hχ : χ (Multiplicative.ofAdd a) ≠ 1) (m : ℕ) (hm : 1 ≤ m) :
    (∫ x in (rootCutoff v m : Set Fv), charVal v χ x ∂μ) = 0 := by
  have ham : a ∈ rootCutoff v m := rootCutoff_mono v hm (by change ‖a‖≤v.step^1; simpa using ha)
  refine additiveHaar_character_integral_eq_zero v χ (rootCutoff v m) ?_ ham hχ
  rw [rootCutoff_eq_ball]
  exact measurableSet_closedBall

/-- Conductor-zero character mass on the nonintegral shells. -/
theorem integral_simpleRootCell_character (χ : Multiplicative (Place.Completion (Place.fin v)) →* ℂˣ) (hc : Continuous (charVal v χ))
    (hO : ∀ x : Fv, ‖x‖ ≤ 1 → χ (Multiplicative.ofAdd x) = 1)
    {a : Fv} (ha : ‖a‖ ≤ v.step) (hχ : χ (Multiplicative.ofAdd a) ≠ 1) (m : ℕ) :
    (∫ x in simpleRootCell v (m+1), charVal v χ x ∂μ) = if m = 0 then -1 else 0 := by
  have hmeas : MeasurableSet ((rootCutoff v m : AddSubgroup Fv) : Set Fv) := by
    rw [rootCutoff_eq_ball]
    exact measurableSet_closedBall
  have him : IntegrableOn (charVal v χ) (rootCutoff v (m+1) : Set Fv) μ := by
    rw [rootCutoff_eq_ball]
    exact hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hsub : (rootCutoff v m : Set Fv) ⊆ (rootCutoff v (m+1) : Set Fv) :=
    rootCutoff_mono v (Nat.le_succ m)
  rw [← rootCutoff_sdiff_eq_cell v m,setIntegral_sdiff hmeas him hsub,
    integral_rootCutoff_positive v χ ha hχ (m+1) (by omega)]
  by_cases h : m = 0
  · subst m
    rw [integral_rootCutoff_zero v χ hO]
    simp
  · rw [integral_rootCutoff_positive v χ ha hχ m (by omega)]
    simp [h]

end Spherical
