module
public import TruthMines.Results.VacuumApparentHorizonPenrose.GraphFixedPoint

/-!
# A first-order equation across the two poles

The fixed point has a continuous velocity. Its weighted velocity has the desired
derivative everywhere on the extended interval, including -1 and 1.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces

namespace Pole

def flux (v : ℝ → ℝ) (u : ℝ) : ℝ := weight u * v u

def forcing (f v : ℝ → ℝ) (u : ℝ) : ℝ := axGraphRhs (f u) u (v u)

lemma weight_deriv (u : ℝ) : HasDerivAt weight (-2 * u) u := by
  unfold weight
  convert (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).pow 2) using 1
  simp

lemma graph_reflection (ρ u v : ℝ) : axGraphRhs ρ (-u) (-v) = axGraphRhs ρ u v := by
  simp [axGraphRhs,axGraphTrace,axTilt]

lemma forcing_even (h : Corr) (u : ℝ) :
    forcing (profile h) (velocity h) (-u) = forcing (profile h) (velocity h) u := by
  unfold forcing
  rw [profile_even,velocity_odd,graph_reflection]

def centered (h : Corr) (u : ℝ) : ℝ := liftH h |u| - meanH h

lemma centered_cont (h : Corr) : Continuous (centered h) :=
  ((liftH_cont h).comp continuous_abs).sub continuous_const

lemma slopeH_flux_nonneg (h : Corr) {u : ℝ} (hu : 0 ≤ u) :
    flux (slopeH h) u = ∫ t in (0 : ℝ)..u, centered h t := by
  have he : (∫ t in (0 : ℝ)..u, centered h t) =
      ∫ t in (0 : ℝ)..u, liftH h t - meanH h := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hu] at ht
    simp [centered,abs_of_nonneg ht.1]
  rw [he,intervalIntegral.integral_sub ((liftH_cont h).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,
    smul_eq_mul,sub_zero,flux,slopeH_nonneg_arg h hu,weight]
  have hsum : (∫ t in (0 : ℝ)..u, liftH h t) =
      meanH h + (u - 1) * avg (liftH h) u := by linarith [meanH_split h u]
  rw [hsum]
  field_simp
  ring

lemma slopeH_flux (h : Corr) (u : ℝ) :
    flux (slopeH h) u = ∫ t in (0 : ℝ)..u, centered h t := by
  rcases le_total 0 u with hp|hn
  · exact slopeH_flux_nonneg h hp
  have he := intervalIntegral.integral_comp_neg (a := 0) (b := u) (centered h)
  have hev : ∀ t, centered h (-t) = centered h t := by intro t; simp [centered]
  simp only [hev,neg_zero] at he
  rw [he, intervalIntegral.integral_symm, ← slopeH_flux_nonneg h (neg_nonneg.mpr hn)]
  simp [flux,weight,slopeH_odd]

lemma slopeH_flux_deriv (h : Corr) (u : ℝ) :
    HasDerivAt (flux (slopeH h)) (centered h u) u := by
  rw [show flux (slopeH h) = fun x => ∫ t in (0 : ℝ)..x, centered h t from funext (slopeH_flux h)]
  exact intervalIntegral.integral_hasDerivAt_right ((centered_cont h).intervalIntegrable _ _)
    ((centered_cont h).stronglyMeasurableAtFilter _ _) (centered_cont h).continuousAt

lemma seed_flux_deriv (u : ℝ) : HasDerivAt (flux seedV) (seedL u) u := by
  rw [show seedL u = -2 * u * seedV u + weight u * seedA u by unfold seedL weight; ring]
  exact (weight_deriv u).mul (seedV_deriv u)

def window : Set ℝ := Ioo (-9 / 8) (9 / 8)

theorem velocity_flux_deriv {h : Corr}
    (hfix : ∀ u ∈ Icc (0 : ℝ) (9 / 8), liftH h u = update h u)
    {u : ℝ} (hu : u ∈ window) :
    HasDerivAt (flux (velocity h)) (forcing (profile h) (velocity h) u) u := by
  have hid : flux (velocity h) = fun x => flux seedV x + flux (slopeH h) x := by
    funext x
    simp [flux,velocity,mul_add]
  have hmem : |u| ∈ Icc (0 : ℝ) (9 / 8) :=
    ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [hu.1],hu.2.le⟩⟩
  have hev : forcing (profile h) (velocity h) |u| = forcing (profile h) (velocity h) u := by
    rcases le_total 0 u with hp|hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn,forcing_even]
  have hseed : seedL |u| = seedL u := by
    rcases le_total 0 u with hp|hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn]
      simp [seedL,seedA,seedV]
      ring
  have hval : forcing (profile h) (velocity h) u = seedL u + centered h u := by
    unfold centered
    rw [hfix |u| hmem,update,← hseed,← hev]
    unfold forcing
    ring
  rw [hid,hval]
  exact (seed_flux_deriv u).add (slopeH_flux_deriv h u)

end Pole

end TruthMines.VacuumApparentHorizonPenrose
