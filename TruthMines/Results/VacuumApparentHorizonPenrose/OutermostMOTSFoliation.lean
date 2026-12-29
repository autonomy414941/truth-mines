module

public import TruthMines.Results.VacuumApparentHorizonPenrose.GraphSolution
public import TruthMines.Results.VacuumApparentHorizonPenrose.TrappedRegion

/-!
# Two barriers for arbitrary weak outer boundaries

Round spheres exclude points beyond ρ = -2/5. In the remaining collar the
translates of the solution are strictly outer untrapped by radial monotonicity
of the scalar equation. Only the comparison surfaces are axisymmetric.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces


private lemma axFactor_pos (hc : AxisymmetricCoreBounds) :
    ∀ u : ℝ, 0 < u → 0 < axisymmetricConformalFactor axCScale axR u :=
  fun _ hu => axisymmetricConformalFactor_pos (ax_admissible hc) hu

lemma ax_round_confinement (hc : AxisymmetricCoreBounds) {D : Set Vec3}
    (hd : WeakOuterDomain axMetric axTensor D) :
    ∀ x ∈ D, axCoord x ≤ -2 / 5 := by
  let R := isoRadiusOfRho axCScale axR (-2 / 5)
  have hR : 0 < R := isoRadiusOfRho_pos axCScale_pos axR _
  have hr := ax_admissible hc
  have hmono := strictMonoOn_isoRhoOfRadius axCScale_pos hr
  have hR' : isoRhoOfRadius axCScale axR R = -2 / 5 :=
    isoRhoOfRadius_isoRadiusOfRho axCScale_pos hr _
  have hbar : ∀ x ∈ D, roundSphereDefiningFn3 R x ≤ 0 := by
    refine WeakOuterDomain.le_of_barrier hd (axFactor_pos hc)
      (roundBoundingSurfaceP3 R hR).contDiffOn_definingFn hR ?_ ?_ ?_
    · intro x _ hx
      exact sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    · intro x hx _
      change ∑ i : Fin 3, (pderiv3 i (fun y : Vec3 => ‖y‖ ^ 2 - R ^ 2) x) ^ 2 ≠ 0
      simp_rw [pderiv3_norm_sq_sub]
      rw [Fin.sum_univ_three]
      have hn := norm_sq_eq_sum_fin3 x
      have hpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr (hd.subset hx)) 2
      linarith
    · intro x hx ht
      have hx0 := hd.subset hx
      have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      change 0 < ‖x‖ ^ 2 - R ^ 2 at ht
      have hgt : R < ‖x‖ := by
        by_contra! he
        linarith [pow_le_pow_left₀ hu.le he 2]
      have hgt' := hmono (show R ∈ Ioi (0 : ℝ) from hR) hu hgt
      rw [hR'] at hgt'
      exact (ax_round_sphere_expansion_pos hc hgt'.le).trans_le
        (futureOuterExpansion3_axisymmetric_roundSphere_ge axCScale_pos hr
          (ax_satisfiesVacuumODE hc).deriv_r axD axQ0 axB axS R hx0)
  intro x hx
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr (hd.subset hx)
  have hb : ‖x‖ ^ 2 - R ^ 2 ≤ 0 := hbar x hx
  have hle : ‖x‖ ≤ R := by nlinarith
  exact (hmono.monotoneOn hx0 hR hle).trans hR'.le

namespace SolvesAxGraph

variable {f : ℝ → ℝ}

lemma c2 (hf : SolvesAxGraph f) : ContDiffOn ℝ 2 f (Ioo (-9 / 8) (9 / 8)) :=
  hf.smooth.of_le (by norm_num)

lemma bounds (hf : SolvesAxGraph f) :
    ∀ u ∈ Icc (-1 : ℝ) 1, -411 / 1000 ≤ f u ∧ f u ≤ -407 / 1000 :=
  fun u hu => (hf.band u hu).1

lemma in_collar (hf : SolvesAxGraph f) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    f u ∈ graphCollar :=
  ⟨(hf.bounds u hu).1,by linarith [(hf.bounds u hu).2]⟩

def surface (hf : SolvesAxGraph f) (hc : AxisymmetricCoreBounds) : BoundingSurfaceP3 :=
  axisymmetricBoundingSurfaceP3 axCScale_pos (ax_admissible hc) hf.c2 hf.bounds

lemma smooth_level (hf : SolvesAxGraph f) (hc : AxisymmetricCoreBounds) :
    ContDiffOn ℝ ∞ (hf.surface hc).definingFn puncturedSpace3 :=
  contDiffOn_axisymmetricDefiningFn axCScale_pos (ax_admissible hc) hf.smooth

lemma level_iff (hf : SolvesAxGraph f) (hc : AxisymmetricCoreBounds) (x : Vec3) :
    x ∈ (hf.surface hc).carrier ↔ x ≠ 0 ∧ axCoord x = f (polarCos3 x) :=
  axisymmetricBoundingSurfaceP3_carrier_iff axCScale_pos (ax_admissible hc) hf.c2 hf.bounds x

lemma mots (hf : SolvesAxGraph f) (hc : AxisymmetricCoreBounds) :
    IsFutureMOTSP3 axMetric axTensor (hf.surface hc) := by
  intro x hx
  obtain ⟨hx0,he⟩ := (hf.level_iff hc x).mp hx
  have hu := polarCos3_mem_Icc hx0
  apply (ax_expansion_test hc hx0 ((hf.smoothAt hu).of_le (by norm_num))).1.mpr
  rw [he,hf.equation _ hu]

lemma trace_pos (hf : SolvesAxGraph f) (hc : AxisymmetricCoreBounds)
    (hg : AxisymmetricGraphBounds) :
    ∀ x ∈ (hf.surface hc).carrier, 0 < surfaceTrace3 axMetric axTensor (axLevel f) x := by
  intro x hx
  obtain ⟨hx0,he⟩ := (hf.level_iff hc x).mp hx
  have hu := polarCos3_mem_Icc hx0
  rw [ax_trace_formula hc hx0 ((hf.smoothAt hu).of_le (by norm_num)),he]
  exact (hg.collar _ (Ioo_subset_Icc_self (unit_mem_window hu)) _ (hf.band _ hu).2
    _ (hf.in_collar hu)).1

lemma collar_pos (hf : SolvesAxGraph f) (hc : AxisymmetricCoreBounds)
    (hg : AxisymmetricGraphBounds) {x : Vec3} (hx : x ≠ 0)
    (hr : axCoord x ≤ -2 / 5) (hp : 0 < axLevel f x) :
    0 < futureOuterExpansion3 axMetric axTensor (axLevel f) x := by
  have hu := polarCos3_mem_Icc hx
  have hlt : f (polarCos3 x) < axCoord x := by
    unfold axLevel at hp
    rw [axisymmetricDefiningFn_of_ne_zero axCScale axR f hx] at hp
    exact sub_pos.mp hp
  have hf0 := hf.in_collar hu
  have hx' : axCoord x ∈ graphCollar := ⟨hf0.1.trans hlt.le,hr⟩
  apply (ax_expansion_test hc hx ((hf.smoothAt hu).of_le (by norm_num))).2.mpr
  rw [hf.equation _ hu]
  exact hg.increasing (Ioo_subset_Icc_self (unit_mem_window hu)) (hf.band _ hu).2 hf0 hx' hlt

theorem confinement (hf : SolvesAxGraph f) (hc : AxisymmetricCoreBounds)
    (hg : AxisymmetricGraphBounds) (D : Set Vec3) (hd : WeakOuterDomain axMetric axTensor D) :
    D ⊆ closedSide (hf.surface hc) := by
  obtain ⟨r,hr,hlow⟩ := (hf.surface hc).inner_end_neg
  have hbar : ∀ x ∈ D, axLevel f x ≤ 0 := by
    refine WeakOuterDomain.le_of_barrier hd (axFactor_pos hc)
      (hf.surface hc).contDiffOn_definingFn hr
      (fun x hx hle => (hlow x hx hle).le) ?_ ?_
    · intro x hx _
      have hx0 := hd.subset hx
      exact regular_axisymmetricDefiningFn axCScale_pos (ax_admissible hc) hx0
        ((hf.smoothAt (polarCos3_mem_Icc hx0)).differentiableAt (by simp)).hasDerivAt
    · exact fun x hx => hf.collar_pos hc hg (hd.subset hx) (ax_round_confinement hc hd x hx)
  exact fun x hx => ⟨hd.subset hx,hbar x hx⟩

theorem outermost (hf : SolvesAxGraph f) (hc : AxisymmetricCoreBounds)
    (hg : AxisymmetricGraphBounds) :
    IsOutermostFutureMOTSP3 axMetric axTensor (hf.surface hc) ∧
    localTrappedRegion axMetric axTensor = closedSide (hf.surface hc) ∧
    (hf.surface hc).carrier = puncturedSpace3 ∩ frontier (localTrappedRegion axMetric axTensor) :=
  outermost_of_local_confinement (hf.mots hc) (hf.confinement hc hg)

end SolvesAxGraph

end TruthMines.VacuumApparentHorizonPenrose
