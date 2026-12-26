/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.CompactPatch
public import TruthMines.Results.TripleProductFiberObstruction.WindowContraction

/-!
# The compact test produces the same nonzero input on every sheet
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction.Chart

open MeasureTheory Matrix Filter
open TruthMines.Results.SelfDualConverseSharpness
open scoped NNReal Classical

variable {D : InducingData} (W : Probes D) (T : Test)

private def Good (z : Lift) : Prop :=
  ‖(GeneralLinearGroup.det z.2 : K)‖ = 1 ∧
    ∀ p x t, kernel D W T.R T.R p z.1 z.2 x t =
      if x ∈ window T.R ∧ t ∈ window T.R then 1 else 0

private lemma integrand {z : Lift} (hz : Good W T z) (p : Label) (L : ℤ) (x t : Kˣ) :
    (if ordInt ground (detY z.2 x) = L then
      weight z.2 x t * kernel D W T.R T.R p z.1 z.2 x t else 0) =
    if x ∈ window T.R then (if L = 0 ∧ t ∈ window T.R then 1 else 0) else 0 := by
  rw [hz.2]
  by_cases hx : x ∈ window T.R
  · have hx' := window_unit T.radius hx
    have hd : ‖(detY z.2 x : K)‖ = 1 := by
      rw [detY,Units.val_mul,norm_mul,hx',hz.1,one_mul]
    have he := (ordInt_eq_zero_iff ground (detY z.2 x)).mpr hd
    by_cases ht : t ∈ window T.R
    · have hw : weight z.2 x t = 1 := by
        simp [weight,hx',hd,window_unit T.radius ht]
      simp [hx,ht,he,hw,eq_comm]
    · simp [hx,ht]
  · simp [hx]

private lemma over_lift (h : ∀ z ∈ T.patch, Good W T z)
    (p : Label) (L : ℤ) (x t : Kˣ) :
    (∫ z in T.patch,
      if ordInt ground (detY z.2 x) = L then
        weight z.2 x t * kernel D W T.R T.R p z.1 z.2 x t else 0 ∂Measure.haar) =
    (window T.R).indicator
      (fun _ => (Measure.haar.real T.patch : ℂ) * if L = 0 ∧ t ∈ window T.R then 1 else 0) x := by
  rw [setIntegral_congr_fun T.openSet.measurableSet
    (fun z hz => integrand W T (h z hz) p L x t),setIntegral_const]
  by_cases hx : x ∈ window T.R <;> simp [hx,Complex.real_smul]

private lemma over_window (h : ∀ z ∈ T.patch, Good W T z)
    (p : Label) (L : ℤ) (t : Kˣ) :
    forward D W T p L t = if L = 0 ∧ t ∈ window T.R then 1 else 0 := by
  unfold forward
  simp_rw [over_lift W T h p L _ t]
  rw [integral_indicator (window_open T.R).measurableSet,setIntegral_const,Complex.real_smul]
  have hv : Measure.haar.real T.patch ≠ 0 :=
    volume_ne_zero T.openSet T.compact ⟨_,T.origin⟩
  have hu : Measure.haar.real (window T.R) ≠ 0 :=
    volume_ne_zero (window_open T.R) (window_compact T.radius) ⟨_,one_mem_window _⟩
  rw [← mul_assoc (Measure.haar.real (window T.R) : ℂ),mul_comm
    (Measure.haar.real (window T.R) : ℂ),← Complex.ofReal_mul,inv_mul_cancel_left₀
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero hv hu))]

public theorem compact_test :
    ∃ T : Test, ∀ p L t, forward D W T p L t = if L = 0 ∧ t ∈ window T.R then 1 else 0 := by
  obtain ⟨R,hr,h⟩ := kernel_localization W
  obtain ⟨V,hc,ho,h1,hV⟩ := compact_open_inside h
  exact ⟨⟨R,hr,V,hc,ho,h1⟩,over_window W _ (fun _ h => hV h)⟩

end TruthMines.Results.TripleProductFiberObstruction.Chart
