module

public import TruthMines.PlaquetteInfrared.Spin
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.SingleLinkGibbs

/-!
# The unweighted one-link identity for the infinite Wilson measure

Single-link DLR is defined on local observables. By tilting out the incident
energy first we obtain invariance under left multiplication. We then pass
to all continuous functions by exhaustion.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.PlaquetteInfrared

open MeasureTheory Filter Topology

open TruthMines.Core.MeasureTheory.GaugeTheory WilsonTransfer
open scoped Matrix
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

abbrev Gauge := LinkField Spin

def rotate (l : LinkZ4) (r : Spin) (ω : Gauge) : Gauge :=
  Function.update ω l (r * ω l)

theorem cont_rotate (l : LinkZ4) (r : Spin) : Continuous (rotate l r) :=
  (continuous_update l).comp (continuous_id.prodMk (continuous_const.mul (continuous_apply l)))

variable {μ : Measure Gauge} {β : ℝ}

/-- The single-site hypotheses used below. -/
def DLR (β : ℝ) (μ : Measure Gauge) : Prop :=
  IsSingleSiteGibbs (sunHaar 2) (linkEnergy β) μ

theorem unweight (l : LinkZ4) (F : Gauge → ℝ) (ω : Gauge) :
    siteAverage (sunHaar 2) (linkEnergy β) l
        (fun u => Real.exp (-linkEnergy β l u) * F u) ω =
      (∫ x, F (Function.update ω l x) ∂sunHaar 2) /
      ∫ x, Real.exp (linkEnergy β l (Function.update ω l x)) ∂sunHaar 2 := by
  rw [siteAverage, integral_tilted, ← integral_div]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [smul_eq_mul, Real.exp_neg]
  have hp := Real.exp_pos (linkEnergy β l (Function.update ω l x))
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

theorem rotate_local (hβ : 0 ≤ β) (hm : DLR β μ) (l : LinkZ4) (r : Spin)
    {F : Gauge → ℝ} (hf : Continuous F) {s : Finset LinkZ4} (hs : DependsOn F s) :
    (∫ ω, Real.exp (-linkEnergy β l ω) * F (rotate l r ω) ∂μ) =
      ∫ ω, Real.exp (-linkEnergy β l ω) * F ω ∂μ := by
  let H := finiteRangeInteraction_linkEnergy (N := 2) hβ
  let A := insert l (Finset.univ.image (linkNeighbour l))
  have ha : DependsOn (linkEnergy (N := 2) β l) A := by
    apply (H.dependsOn l).mono
    simp [A]
  have hG (G : Gauge → ℝ) (hg : Continuous G) {t : Finset LinkZ4} (ht : DependsOn G t) :=
    hm l (fun ω => Real.exp (-linkEnergy β l ω) * G ω)
      ((Real.continuous_exp.comp (H.continuous l).neg).mul hg)
      ⟨A ∪ t, fun ω η he => by
        simp only [ha (x := ω) (y := η) (fun j hj => he j (by simp [Finset.mem_coe.mp hj])),
          ht (x := ω) (y := η) (fun j hj => he j (by simp [Finset.mem_coe.mp hj]))]⟩
  have hR : DependsOn (fun ω => F (rotate l r ω)) s := by
    intro ω η he
    apply hs
    intro j hj
    by_cases hjl : j = l
    · subst j
      simp [rotate, he _ hj]
    · simp [rotate, Function.update_of_ne hjl, he _ hj]
  refine (hG _ (hf.comp (cont_rotate l r)) hR).symm.trans (Eq.trans ?_ (hG F hf hs))
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  change siteAverage _ _ l (fun u => Real.exp (-linkEnergy β l u) * (F ∘ rotate l r) u) ω = _
  rw [unweight, unweight]
  simp only [Function.comp_apply, rotate, Function.update_self, Function.update_idem]
  rw [integral_mul_left_eq_self (fun x => F (Function.update ω l x)) r]

theorem cut_continuous {D : Type} [DecidableEq D] (s : Finset D) :
    Continuous fun x : D → Spin => s.piecewise x 1 := by
  apply continuous_pi
  intro d
  by_cases h : d ∈ s
  · simp only [Finset.piecewise_eq_of_mem _ _ _ h]
    exact continuous_apply d
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ h]
    exact continuous_const

theorem cut_limit {D : Type} [DecidableEq D] (x : D → Spin) :
    Tendsto (fun s : Finset D => s.piecewise x 1) atTop (𝓝 x) := by
  refine tendsto_pi_nhds.mpr fun d => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ({d} : Finset D)] with s hs
  exact (Finset.piecewise_eq_of_mem s x 1 (hs (Finset.mem_singleton_self d))).symm

variable [IsProbabilityMeasure μ]

theorem rotation (hβ : 0 ≤ β) (hm : DLR β μ) (l : LinkZ4) (r : Spin)
    {F : Gauge → ℝ} (hf : Continuous F) :
    (∫ ω, Real.exp (-linkEnergy β l ω) * F (rotate l r ω) ∂μ) =
      ∫ ω, Real.exp (-linkEnergy β l ω) * F ω ∂μ := by
  let W (ω : Gauge) := Real.exp (-linkEnergy β l ω)
  have hw : Continuous W :=
    Real.continuous_exp.comp ((finiteRangeInteraction_linkEnergy (N := 2) hβ).continuous l).neg
  let f : C(Gauge, ℝ) := ⟨F,hf⟩
  let G (s : Finset LinkZ4) (ω : Gauge) := F (s.piecewise ω 1)
  have hc (s : Finset LinkZ4) : Continuous (G s) := hf.comp (cut_continuous s)
  have hh (s : Finset LinkZ4) : DependsOn (G s) s := by
    intro x y hxy
    apply congrArg F
    funext d
    by_cases hd : d ∈ s
    · simp [Finset.piecewise, hd, hxy d hd]
    · simp [Finset.piecewise, hd]
  have ht (R : Gauge → Gauge) (hr : Continuous R) :
      Tendsto (fun s => ∫ ω, W ω * G s (R ω) ∂μ) atTop
        (𝓝 (∫ ω, W ω * F (R ω) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => ‖W ω‖ * ‖f‖)
      (Eventually.of_forall fun s => (hw.mul ((hc s).comp hr)).aestronglyMeasurable)
      (Eventually.of_forall fun s => Eventually.of_forall fun ω => ?_)
      (int_of_cont (hw.norm.mul continuous_const)) (Eventually.of_forall fun ω => ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
    · exact (hf.continuousAt.tendsto.comp (cut_limit (R ω))).const_mul _
  exact tendsto_nhds_unique (ht (rotate l r) (cont_rotate l r))
    ((ht id continuous_id).congr' (Eventually.of_forall fun s =>
      (rotate_local hβ hm l r (hc s) (hh s)).symm))

end TruthMines.PlaquetteInfrared
