module

public import TruthMines.Results.Zolotarev.Shear

/-!
# The two probability laws on a tilted stack
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

namespace Plates

open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d k : ℕ} [NeZero d] {R h m L : ℝ} {v : Space d}

def tile (v : Space d) (R h : ℝ) (k : ℕ) (b : Bool) :=
  (strata d R h k b).map (shear v R)

instance tile_prob (v : Space d) (R h : ℝ) (k : ℕ) (b : Bool) :
    IsProbabilityMeasure (tile v R h k b) :=
  ⟨by rw [tile,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]⟩

lemma Normal.inside (hv : Normal v) (hh : 0 < h) (hr : h ≤ R) (k : ℕ) (b : Bool) :
    Inside (tile v R h k b) (width d k * R) := by
  have hR := hh.trans_le hr
  rw [Inside,tile,ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))]
  filter_upwards [band_inside d R h k b] with x hx
  rw [abs_of_pos hR,abs_of_pos hh,max_eq_left hr] at hx
  exact hv.size hR hx

lemma Normal.front (hv : Normal v) (hh : 0 < h) (hr : h ≤ R) (k : ℕ)
    {f : Space d → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hu : ∀ x, ‖x‖ ≤ width d k * R → ⟪x,v⟫ = 0 → 1 ≤ f x) :
    1 / (2:ℝ)^k ≤ ∫ x, f x ∂tile v R h k true := by
  rw [tile,integral_map (by fun_prop) hf.aestronglyMeasurable]
  refine face hh hr k (hf.comp (shear_cont ..)) (fun _ => hn _) ?_
  intro x hx hc
  exact hu _ (hv.size (hh.trans_le hr) hx) (by rw [hv.height,hc,sub_self])

lemma Normal.back (hv : Normal v) (R : ℝ) (hh : 0 < h) (k : ℕ) :
    ∀ᵐ x ∂tile v R h k false, h ≤ ⟪x,v⟫ := by
  rw [tile,ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))]
  filter_upwards [band_coords d R hh.le k false] with x hx
  rw [hv.height]
  exact le_sub_iff_add_le'.mpr hx.1

lemma read_tile (v θ : Space d) (R h : ℝ) (k : ℕ) (b : Bool)
    {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    read (tile v R h k b) θ g t =
      read (strata d R h k b) (transpose v θ) g (t - R * coord θ) := by
  rw [read,tile,integral_map (by fun_prop) (by fun_prop),read]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [pairing,sub_add_eq_add_sub,add_sub_assoc]

omit [NeZero d] in
lemma decay_formula (x : Space d) : decay 0 x = ((1+‖x‖)^(d+1))⁻¹ := by
  rw [decay,Real.rpow_neg (by positivity)]
  rw [mul_zero,zero_add,← Nat.cast_add_one,Real.rpow_natCast]

lemma Normal.price (hv : Normal v) (m : ℝ) (hh : 0 < h) (k : ℕ)
    {θ : Space d} (hθ : ‖θ‖ = 1) {g : ℝ → ℝ} (hg : Smooth g (k+1) L) (t : ℝ) :
    |read (tile v (m*h) h (k+(d+1)) true) θ g t -
      read (tile v (m*h) h (k+(d+1)) false) θ g t| ≤
      L * h^(k+1) * (d+2:ℝ)^(d+1) * decay 0 (sight m θ - m • v) := by
  have hu : |coord (transpose v θ)| ≤ 1 := by
    rw [hv.transpose_coord]
    simpa [coord,hθ,norm_e0] using abs_real_inner_le_norm (e0 d) θ
  rw [read_tile _ _ _ _ _ _ hg.regular.continuous,read_tile _ _ _ _ _ _ hg.regular.continuous,
    decay_formula,← div_eq_mul_inv]
  exact aperture _ hh k _ hg hu (hv.separation m h θ) _

end Plates

end TruthMines.Zolotarev
