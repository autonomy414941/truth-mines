module
public import TruthMines.Results.VacuumApparentHorizonPenrose.PoleIntegral
public import TruthMines.Results.VacuumApparentHorizonPenrose.GraphSmoothMap

/-!
# Contraction in the continuous forcing

Correct the polynomial seed by B h - mean h, with (B h)' the regular inverse
slope and B h zero at 9/16. Subtracting the identity from the radial term
gives the contraction bound 9/16 + (3/20)(25/16) + 17/100 < 97/100.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces

namespace Pole

open scoped NNReal

def profile (h : Corr) (u : ℝ) : ℝ := seedF u - meanH h + shiftH h u
def velocity (h : Corr) (u : ℝ) : ℝ := seedV u + slopeH h u
def update (h : Corr) (u : ℝ) : ℝ :=
  axGraphRhs (profile h u) u (velocity h u) - seedL u + meanH h

def ball : Set Corr := Metric.closedBall 0 (1 / 40000)

lemma mem_ball {h : Corr} : h ∈ ball ↔ dist h 0 ≤ 1 / 40000 := Metric.mem_closedBall

lemma zero_in_ball : (0 : Corr) ∈ ball := mem_ball.mpr (by simp)

lemma profile_deriv (h : Corr) (u : ℝ) : HasDerivAt (profile h) (velocity h u) u :=
  ((seedF_deriv u).sub_const (meanH h)).add (shiftH_deriv h u)

lemma velocity_cont (h : Corr) : Continuous (velocity h) :=
  (continuous_iff_continuousAt.mpr fun u => (seedV_deriv u).continuousAt).add (slopeH_cont h)

lemma profile_even (h : Corr) (u : ℝ) : profile h (-u) = profile h u := by
  simp [profile,seedF,shiftH_even]

lemma velocity_odd (h : Corr) (u : ℝ) : velocity h (-u) = -velocity h u := by
  simp [velocity,seedV,slopeH_odd]; ring

lemma profile_diff (h k : Corr) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (9 / 8)) :
    |profile h u - profile k u| ≤ 25 / 16 * dist h k := by
  rw [show profile h u - profile k u =
        (shiftH h u - shiftH k u) - (meanH h - meanH k) by unfold profile; ring]
  exact (abs_sub _ _).trans (by linarith [meanH_diff h k,shiftH_diff h k hu])

lemma velocity_diff (h k : Corr) (u : ℝ) :
    |velocity h u - velocity k u| ≤ dist h k := by
  simpa only [velocity,add_sub_add_left_eq_sub] using slopeH_diff h k u

@[simp] lemma meanH_zero : meanH 0 = 0 := by simp [meanH,liftH]
@[simp] lemma slopeH_zero (u : ℝ) : slopeH 0 u = 0 := by simp [slopeH,north,avg,liftH]
@[simp] lemma profile_zero (u : ℝ) : profile 0 u = seedF u := by simp [profile,shiftH]
@[simp] lemma velocity_zero (u : ℝ) : velocity 0 u = seedV u := by simp [velocity]

lemma in_band_positive (hg : AxisymmetricGraphBounds) {h : Corr} (hh : h ∈ ball)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (9 / 8)) :
    profile h u ∈ graphBand ∧ velocity h u ∈ slopeBand := by
  obtain ⟨⟨hl,hr⟩,hv,_⟩ := hg.seed u hu
  have h1 := profile_diff h 0 hu
  have h2 := velocity_diff h 0 u
  rw [profile_zero, abs_le] at h1
  rw [velocity_zero, abs_le] at h2
  rw [abs_le] at hv
  have h0 := mem_ball.mp hh
  exact ⟨⟨by linarith [h1.1],by linarith [h1.2]⟩,⟨by linarith [h2.1],by linarith [h2.2]⟩⟩

lemma in_band (hg : AxisymmetricGraphBounds) {h : Corr} (hh : h ∈ ball)
    {u : ℝ} (hu : u ∈ Icc (-9 / 8 : ℝ) (9 / 8)) :
    profile h u ∈ graphBand ∧ velocity h u ∈ slopeBand := by
  rcases le_total 0 u with hp|hn
  · exact in_band_positive hg hh ⟨hp,hu.2⟩
  · obtain ⟨hf,hv⟩ := in_band_positive hg hh
      (u := -u) ⟨neg_nonneg.mpr hn,by linarith [hu.1]⟩
    rw [profile_even] at hf
    rw [velocity_odd] at hv
    exact ⟨hf,by constructor <;> linarith [hv.1,hv.2]⟩

lemma update_cont (hc : AxisymmetricCoreBounds) (hg : AxisymmetricGraphBounds)
    {h : Corr} (hh : h ∈ ball) : ContinuousOn (update h) (Icc (0 : ℝ) (9 / 8)) := by
  intro u hu
  obtain ⟨hr,hv⟩ := in_band_positive hg hh hu
  have ht := tilt_regular hc hr (u := u) ⟨by linarith [hu.1],hu.2⟩ hv
  have hf : Continuous (profile h) := continuous_iff_continuousAt.mpr fun x =>
    (profile_deriv h x).continuousAt
  have hw (i : ℕ) : Continuous (weighted (velocity h) i) :=
    (by unfold weighted weight; have := velocity_cont h; fun_prop)
  have hg0 := graph_smooth_of_weighted (n := 0) (f := profile h) (v := velocity h) hc
    (contDiff_zero.mpr hf).contDiffAt (fun i _ => (contDiff_zero.mpr (hw i)).contDiffAt) ht
  have hseed : Continuous seedL := by unfold seedL seedA seedV; fun_prop
  exact ((hg0.continuousAt.sub hseed.continuousAt).add continuousAt_const).continuousWithinAt

lemma update_diff (hg : AxisymmetricGraphBounds) {h k : Corr} (hh : h ∈ ball) (hk : k ∈ ball)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (9 / 8)) :
    |update h u - update k u| ≤ 97 / 100 * dist h k := by
  obtain ⟨ha,hb⟩ := in_band_positive hg hh hu
  obtain ⟨ha',hb'⟩ := in_band_positive hg hk hu
  have hG := hg.estimate hu ha ha' hb hb'
  have he : update h u - update k u =
      ((axGraphRhs (profile h u) u (velocity h u) - profile h u) -
       (axGraphRhs (profile k u) u (velocity k u) - profile k u)) +
        (shiftH h u - shiftH k u) := by
    unfold update profile
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  linarith [profile_diff h k hu,velocity_diff h k u,shiftH_diff h k hu,
    show 0 ≤ dist h k from dist_nonneg]

def applyUpdate (hc : AxisymmetricCoreBounds) (hg : AxisymmetricGraphBounds) (h : ↥ball) :
    ↥ball :=
  ⟨⟨fun u => update h.val u, (update_cont hc hg h.property).domRestrict⟩,by
    apply mem_ball.mpr
    apply (ContinuousMap.dist_le (by norm_num : (0 : ℝ) ≤ 1 / 40000)).mpr
    intro u
    change dist (update h.val u) (0 : ℝ) ≤ _
    rw [Real.dist_eq, sub_zero]
    have hbase : |update 0 u| ≤ 1 / 1500000 := by
      simpa [update] using (hg.seed u u.property).2.2
    have hdiff := update_diff hg h.property zero_in_ball u.property
    calc
      _ = |(update h.val u - update 0 u) + update 0 u| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (by linarith [mem_ball.mp h.property])⟩

theorem exists_fixed (hc : AxisymmetricCoreBounds) (hg : AxisymmetricGraphBounds) :
    ∃ h : Corr, h ∈ ball ∧ ∀ u ∈ Icc (0 : ℝ) (9 / 8), liftH h u = update h u := by
  let : Nonempty (↥ball) := ⟨⟨0,zero_in_ball⟩⟩
  let : CompleteSpace (↥ball) :=
    (show IsClosed ball from Metric.isClosed_closedBall).isComplete.completeSpace_coe
  have ht : ContractingWith (97 / 100 : ℝ≥0) (applyUpdate hc hg) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (applyUpdate hc hg x).val (applyUpdate hc hg y).val ≤
      ↑(97 / 100 : ℝ≥0) * dist x.val y.val
    norm_num only [NNReal.coe_div,NNReal.coe_ofNat]
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro u
    rw [Real.dist_eq]
    exact update_diff hg x.property y.property u.property
  let h := ContractingWith.fixedPoint _ ht
  have hfix : applyUpdate hc hg h = h := ht.fixedPoint_isFixedPt
  refine ⟨h.val, h.property, fun u hu => ?_⟩
  let x : Segment := ⟨u,hu⟩
  have he := congrArg (fun k : ↥ball => k.val x) hfix
  exact (liftH_apply h.val x).trans he.symm

end Pole

end TruthMines.VacuumApparentHorizonPenrose
