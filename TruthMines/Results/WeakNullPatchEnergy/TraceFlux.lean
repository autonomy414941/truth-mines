module

public import TruthMines.Results.WeakNullPatchEnergy.Focusing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The angular flux of the localized expansion has no side boundary term -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical Chart

/-- Integrate a time derivative over a compact transverse set. -/
lemma time_FTC {E : Type*} [TopologicalSpace E] [T2Space E] [MeasureSpace E]
    [BorelSpace E] [SecondCountableTopology E] [IsLocallyFiniteMeasure (volume : Measure E)]
    {l q : ℝ} {K : Set E} {f g : ℝ → E → ℝ} (h : l ≤ q) (hk : IsCompact K)
    (hf : ContinuousOn (uncurry f) (Icc l q ×ˢ K))
    (hg : ContinuousOn (uncurry g) (Icc l q ×ˢ K))
    (hd : ∀ v ∈ Icc l q, ∀ x ∈ K, HasDerivAt (fun s => f s x) (g v x) v) :
    (∫ v in Icc l q, ∫ x in K, g v x) =
      (∫ x in K, f q x) - ∫ x in K, f l x := by
  rw [compact_swap isCompact_Icc hk hg, ← integral_sub
    ((fixed_left hf (right_mem_Icc.mpr h)).integrableOn_compact hk)
    ((fixed_left hf (left_mem_Icc.mpr h)).integrableOn_compact hk)]
  apply setIntegral_congr_fun hk.measurableSet
  intro x hx
  exact FTC h (fun v hv => hd v hv x hx) (fixed_right hg hx)

variable {g : Optical} {Y : Chart} {d : Data g Y} {F : Event → ℝ}
  {B l q v u r : ℝ}

lemma integral_angular_advect (hr : 0 < r)
    (hF : ∀ x ∈ disc r, ContDiffAt ℝ ∞ F (v,x,u))
    (hg : ∀ x ∈ disc r, g.RegularAt (v,x,u)) :
    (∫ x in disc r, advect g F (v,x,u)) =
      (∫ x in disc r, dv F (v,x,u)) +
      (∫ y in seg r, bx g F (v,(r,y),u) - bx g F (v,(-r,y),u)) +
      (∫ x in seg r, byFlux g F (v,(x,r),u) - byFlux g F (v,(x,-r),u)) := by
  have h1 (x) (hx : x ∈ disc r) : ContDiffAt ℝ ∞ (bx g F) (v,x,u) :=
    (hg _ hx).shift.fst.mul (hF _ hx)
  have h2 (x) (hx : x ∈ disc r) : ContDiffAt ℝ ∞ (byFlux g F) (v,x,u) :=
    (hg _ hx).shift.snd.mul (hF _ hx)
  have hd : ContinuousOn (fun x => dv F (v,x,u)) (disc r) := by
    intro x hx
    exact ((((hF _ hx).fderiv_right (m := ∞) (by simp)).continuousAt.comp
      (f := fun x => (v,x,u)) (ang_deriv v x u).continuousAt).clm_apply
        continuousAt_const).continuousWithinAt
  have hi := hd.integrableOn_compact (disc_compact _) (μ := volume)
  have hx := (partial_cont h1 ex).integrableOn_compact (disc_compact _) (μ := volume)
  have hy := (partial_cont h2 ey).integrableOn_compact (disc_compact _) (μ := volume)
  have hsum : IntegrableOn (fun x =>
      dv F (v,x,u) + fderiv ℝ (bx g F) (v,x,u) (ang ex)) (disc r) := hi.add hx
  unfold advect
  rw [integral_add hsum hy, integral_add hi hx, integral_dx hr h1, integral_dy hr h2]

namespace Window

variable (W : Window d)

lemma traceMass_cont :
    ContinuousOn (fun z : ℝ × Plane => W.traceMass (z.1,z.2,0)) (cut W.r) :=
  fun _ hz => ((W.traceMass_smooth (central W.hr hz)).continuousAt.comp
    (f := fun y : ℝ × Plane => (y.1,y.2,(0 : ℝ)))
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt).continuousWithinAt

lemma traceDv_cont :
    ContinuousOn (fun z : ℝ × Plane => dv W.traceMass (z.1,z.2,0)) (cut W.r) :=
  fun z hz => ((((W.traceMass_smooth (central W.hr hz)).fderiv_right
    (m := ∞) (by simp)).continuousAt.comp
      (f := fun y : ℝ × Plane => (y.1,y.2,(0 : ℝ)))
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt
    ).clm_apply continuousAt_const).continuousWithinAt

lemma vanish_side (x : Plane) (hx : W.r ≤ ‖x‖) (v : ℝ) : W.traceMass (v,x,0) = 0 := by
  have he := W.η.zero_of_le_dist (x := x) (by simpa [η] using hx)
  simp [traceMass, he]

lemma trace_flux_zero (hv : v ∈ Ico (-W.r) 0) :
    (∫ x in disc W.r, advect g W.traceMass (v,x,0)) =
      ∫ x in disc W.r, dv W.traceMass (v,x,0) := by
  have hp (x) (hx : x ∈ disc W.r) := central W.hr (z := (v,x)) ⟨hv,hx⟩
  rw [integral_angular_advect W.pos (fun x hx => W.traceMass_smooth (hp x hx))
    (fun x hx => d.reg _ (hp x hx))]
  have h1 (y : ℝ) : W.traceMass (v,(W.r,y),0) = 0 :=
    W.vanish_side _ (by simp [abs_of_pos W.pos]) v
  have h2 (y : ℝ) : W.traceMass (v,(-W.r,y),0) = 0 :=
    W.vanish_side _ (by simp [abs_of_pos W.pos]) v
  have h3 (x : ℝ) : W.traceMass (v,(x,W.r),0) = 0 :=
    W.vanish_side _ (by simp [abs_of_pos W.pos]) v
  have h4 (x : ℝ) : W.traceMass (v,(x,-W.r),0) = 0 :=
    W.vanish_side _ (by simp [abs_of_pos W.pos]) v
  simp [bx, byFlux,h1,h2,h3,h4]

lemma traceDv_le (hB : 0 ≤ B)
    (hη : ∀ x, ∀ i : Plane, ‖i‖ = 1 → |D i W.η x| ≤ B) (hv : v ∈ Ico (-W.r) 0) :
    (∫ x in disc W.r, dv W.traceMass (v,x,0)) ≤
      d.C * (∫ x in disc W.r, W.energy (v,x)) +
      (volume.real (disc W.r) * (5*d.C+8*d.C*B))*d.h v := by
  have hp (x) (hx : x ∈ disc W.r) := central W.hr (z := (v,x)) ⟨hv,hx⟩
  have hdx (x) (hx : x ∈ disc W.r) : ContDiffAt ℝ ∞ (bx g W.traceMass) (v,x,0) :=
    (d.reg _ (hp x hx)).shift.fst.mul (W.traceMass_smooth (hp x hx))
  have hdy (x) (hx : x ∈ disc W.r) : ContDiffAt ℝ ∞ (byFlux g W.traceMass) (v,x,0) :=
    (d.reg _ (hp x hx)).shift.snd.mul (W.traceMass_smooth (hp x hx))
  have hi : IntegrableOn (fun x => advect g W.traceMass (v,x,0)) (disc W.r) :=
    (((fixed_left (f := fun v x => dv W.traceMass (v,x,0))
      W.traceDv_cont hv).add (partial_cont hdx ex)).add
      (partial_cont hdy ey)).integrableOn_compact (disc_compact _)
  have he := (fixed_left (f := fun v x => W.energy (v,x))
    W.energy_cont hv).integrableOn_compact (disc_compact _) (μ := volume)
  have hc : IntegrableOn (fun _ => (5*d.C+8*d.C*B)*d.h v) (disc W.r) :=
    integrableOn_const (disc_compact _).measure_lt_top.ne
  have h := setIntegral_mono_on hi ((he.const_mul d.C).add hc) (disc_compact _).measurableSet
    (fun x hx => W.trace_transport hB hη (z := (v,x)) ⟨hv,hx⟩)
  simp only [Pi.add_apply] at h
  rw [W.trace_flux_zero hv, integral_add (he.const_mul _) hc,
    integral_const_mul, setIntegral_const, smul_eq_mul, ← mul_assoc] at h
  exact h

end Window

end TruthMines.Results.WeakNullPatchEnergy
