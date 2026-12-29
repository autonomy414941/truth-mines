module
public import TruthMines.Results.MyersPerryRigidity.ProductMetric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Translations and the normalized flow preserve the positive metric throughout the signed product. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity

open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier Optics Radial
namespace HorizonTube

variable {g : MetricField} {G : Set E} {V : VecField5} {δ : ℝ}
  (T : HorizonTube (g ∘ coords) V δ) {x : Vec5}

theorem product_patch (h : StationaryVacuum g G) : Patch T.productMetric T.region := by
  refine ⟨T.open_region,fun i j => ?_,fun _ hx => T.symmetric_product h hx,
    fun _ hx => T.det_product h hx⟩
  have hd (v : Vec5) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ T.foot x v) T.region :=
    (T.foot_smooth.fderiv_of_isOpen T.open_region (by simp)).clm_apply contDiffOn_const
  have he (v : Vec5) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ T.param x v) T.region :=
    (T.param_smooth.fderiv_of_isOpen T.open_region (by simp)).clm_apply contDiffOn_const
  have hn : ContDiffOn ℝ ∞ (fun x => T.N (T.foot x)) T.region :=
    T.smooth_N.comp T.foot_smooth (fun _ hx => T.base hx)
  have hp (i j) := (h.toIK.smooth i j).comp T.foot_smooth
    (fun _ hx => h.covers _ (show radius _ = 1 from T.base hx).ge)
  have hb {X Y : VecField5} (hu : ContDiffOn ℝ ∞ X T.region)
      (hv : ContDiffOn ℝ ∞ Y T.region) :
      ContDiffOn ℝ ∞ (fun x => bilinForm5 ((g ∘ coords) (T.foot x)) (X x) (Y x)) T.region :=
    ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      ((hp a b).mul (smoothComponent5 hu a)).mul (smoothComponent5 hv b)
  exact ((he _).mul (he _)).add ((hb (hd _) (hd _)).add ((hb (hd _) hn).mul (hb (hd _) hn)))

theorem symm_of_foot {F : VecField5} (hf : ContDiffOn ℝ ∞ F T.region)
    (hm : MapsTo F T.region T.region) (hs : ∀ x ∈ T.region, T.param (F x) = T.param x)
    (he : ∀ x ∈ T.region, T.foot (F x) = F (T.foot x))
    (hp : ∀ p ∈ horizon, ∀ u v, T.sectionForm (F p) (fderiv ℝ F p u) (fderiv ℝ F p v) =
      T.sectionForm p u v) : Rigid.Preserves T.productMetric T.region F := by
  refine ⟨hf,hm,fun x hx u v => ?_⟩
  have hd (y) (hy : y ∈ T.region) :=
    (hf.contDiffAt (T.open_region.mem_nhds hy)).differentiableAt (by simp)
  have hs' : T.param ∘ F =ᶠ[𝓝 x] T.param := by
    filter_upwards [T.open_region.mem_nhds hx] with y hy
    exact hs y hy
  have he' : T.foot ∘ F =ᶠ[𝓝 x] F ∘ T.foot := by
    filter_upwards [T.open_region.mem_nhds hx] with y hy
    exact he y hy
  have hs'' := hs'.fderiv_eq (𝕜 := ℝ)
  have he'' := he'.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (T.diff_param (hm hx)) (hd x hx)] at hs''
  rw [fderiv_comp _ (T.diff_foot (hm hx)) (hd x hx),
    fderiv_comp _ (hd _ (T.contains (T.base hx))) (T.diff_foot hx)] at he''
  have hd₁ (v) : fderiv ℝ T.param (F x) (fderiv ℝ F x v) = fderiv ℝ T.param x v :=
    DFunLike.congr_fun hs'' v
  have hd₂ (v) : fderiv ℝ T.foot (F x) (fderiv ℝ F x v) =
      fderiv ℝ F (T.foot x) (fderiv ℝ T.foot x v) :=
    DFunLike.congr_fun he'' v
  simp only [T.pair_product,productForm,hd₁,hd₂,he _ hx,hp _ (T.base hx)]

theorem product_flow (t : ℝ) : Rigid.Preserves T.productMetric T.region (T.flow t) :=
  T.symm_of_foot (T.smooth_flow.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hx => ⟨mem_univ t,hx⟩)) (T.stays _) (fun _ hx => T.param_flow _ hx)
      (fun _ hx => T.flow_foot _ hx) (fun _ hp => T.flow_sectionForm t hp)

theorem translate_rate (t : ℝ) (x : Vec5) :
    fderiv ℝ (translate t) x = ContinuousLinearMap.id ℝ Vec5 :=
  ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (t • basisVec5 0)).fderiv

theorem product_time (h : StationaryVacuum g G) (t : ℝ) :
    Rigid.Preserves T.productMetric T.region (translate t) := by
  apply T.symm_of_foot (F := translate t) (contDiffOn_id.add contDiffOn_const) (T.stable _)
    (fun _ hx => T.time_param hx _) (fun _ hx => T.time_foot hx _)
  intro p hp u v
  rw [translate_rate]
  exact T.time_sectionForm h t hp u v

end HorizonTube

end TruthMines.Results.MyersPerryRigidity
