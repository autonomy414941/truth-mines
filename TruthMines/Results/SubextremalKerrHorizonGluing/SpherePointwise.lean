module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereConvergence

/-!
# The zero-order estimate for pointwise composition
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Superposition


variable {I : Type} [Fintype I] {ι : Type*} {l : Filter ι}

def values (u : I → SmoothSphereFn) (b : Bool) (p : Pt2) : I → ℝ :=
  fun i => (u i).chart b p

lemma values_smooth (u : I → SmoothSphereFn) (b : Bool) :
    ContDiff ℝ smoothOrder (values u b) :=
  contDiff_pi.mpr fun i => (u i).smooth b

def compose {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ smoothOrder F)
    (u : I → SmoothSphereFn) : SmoothSphereFn where
  chart b p := F (values u b p)
  smooth b := hF.comp (values_smooth u b)
  transition p hp := congrArg F (funext fun i => (u i).transition p hp)

private lemma l2_le {f : SmoothSphereFn} {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ b p, |f.chart b p| ≤ M) :
    ‖smoothToSphereH 0 f‖ ≤ M * ‖smoothToSphereH 0 1‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, norm_sq_smoothToSphereH, norm_sq_smoothToSphereH]
  change sphereIntegral (f*f) ≤ M^2 * sphereIntegral (1*1)
  suffices hh : 0 ≤ sphereIntegral (M^2 • ((1:SmoothSphereFn)*1) - f*f) by
    change 0 ≤ sphereIntegralLM _ at hh
    rw [map_sub, map_smul, smul_eq_mul] at hh
    exact sub_nonneg.mp hh
  unfold sphereIntegral
  refine Finset.sum_nonneg fun b _ => MeasureTheory.integral_nonneg fun p => ?_
  apply mul_nonneg _ (roundAreaWeight2_pos p).le
  apply mul_nonneg (psiStereo2_nonneg p)
  simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart,
    SmoothSphereFn.one_chart, mul_one]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (h b p) 2
  rw [sq_abs, sq (f.chart b p)] at hsq
  exact sub_nonneg.mpr hsq

def level (s : ℕ) (u : I → SmoothSphereFn) := fun i => smoothToSphereH s (u i)

lemma values_norm (u : I → SmoothSphereFn) (b : Bool) (p : Pt2) :
    ‖values u b p‖ ≤ sphereSupConst * ‖level 2 u‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg sphereSupConst_nonneg (norm_nonneg _))).mpr
  intro i
  change ‖(u i).chart b p‖ ≤ _
  rw [Real.norm_eq_abs, ← evalChartH_smooth 2 le_rfl (u i)]
  exact (abs_evalChartH_le_sphereSupConst le_rfl _ b p).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (level 2 u) i) sphereSupConst_nonneg)

lemma values_dist (u v : I → SmoothSphereFn) (b : Bool) (p : Pt2) :
    dist (values u b p) (values v b p) ≤ sphereSupConst * ‖level 2 u - level 2 v‖ := by
  rw [dist_eq_norm]
  have he : level 2 (u-v) = level 2 u - level 2 v :=
    funext fun i => smoothToSphereH_sub 2 (u i) (v i)
  rw [← he]
  exact values_norm (u-v) b p

lemma compose_zero [l.NeBot] {u : ι → I → SmoothSphereFn}
    {F : (I → ℝ) → ℝ} (hF : ContDiff ℝ smoothOrder F)
    (h : ∀ i, Converges 2 l fun a => u a i) :
    Converges 0 l fun a => compose hF (u a) := by
  unfold Converges at h
  choose g hg using h
  have ht : Tendsto (fun a => level 2 (u a)) l (𝓝 g) := tendsto_pi_nhds.mpr hg
  let R := sphereSupConst * ‖g‖ + 1
  have hb : ∀ᶠ a in l, ∀ b p, values (u a) b p ∈ Metric.closedBall 0 R := by
    filter_upwards [(ht.norm.const_mul sphereSupConst).eventually
      (gt_mem_nhds (show sphereSupConst * ‖g‖ < R by dsimp [R]; linarith))] with a ha
    intro b p
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (values_norm _ _ _).trans ha.le
  have hc := (isCompact_closedBall (0 : I → ℝ) R).uniformContinuousOn_of_continuous
    hF.continuous.continuousOn
  have hd : Tendsto (fun p : ι × ι => sphereSupConst * ‖level 2 (u p.1) - level 2 (u p.2)‖)
      (l ×ˢ l) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, norm_zero, mul_zero] using
      ((ht.comp tendsto_fst).sub (ht.comp tendsto_snd)).norm.const_mul sphereSupConst
  apply cauchy_map_iff_exists_tendsto.mp
  rw [cauchy_map_iff', Metric.uniformity_basis_dist.tendsto_right_iff]
  intro ε hε
  let K := ‖smoothToSphereH 0 1‖ + 1
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨δ,hδ,hc'⟩ := Metric.uniformContinuousOn_iff.mp hc (ε/K) (div_pos hε hk)
  filter_upwards [tendsto_fst.eventually hb, tendsto_snd.eventually hb,
    hd.eventually (gt_mem_nhds hδ)] with pair hu hv hdist
  rw [dist_eq_norm, ← smoothToSphereH_sub]
  refine lt_of_le_of_lt (l2_le (div_pos hε hk).le ?_) ?_
  · intro b p
    have lt := hc' _ (hu b p) _ (hv b p) ((values_dist _ _ b p).trans_lt hdist)
    rw [Real.dist_eq] at lt
    exact lt.le
  · calc
      _ < ε/K * K := mul_lt_mul_of_pos_left (by unfold K; linarith) (div_pos hε hk)
      _ = ε := div_mul_cancel₀ ε hk.ne'

end TruthMines.SubextremalKerrHorizonGluing.Superposition
