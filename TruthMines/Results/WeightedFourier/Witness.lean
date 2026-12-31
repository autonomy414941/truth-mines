module

public import TruthMines.Results.WeightedFourier.Assembly

/-!
# A lower test valid against the full target, including the origin
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical TruthMines.SlicingSharpness

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp Finset

variable {d n N : ℕ} [NeZero d] {p : ℝ} {U : ℕ → Pair d} {t : ℕ → ℝ}

def witness (U : ℕ → Pair d) (N : ℕ) (p : ℝ) (x : Space d) :=
  (infDist ((6:ℝ) • x) (targetSet U N) / 6)^p

lemma witness_cont (U : ℕ → Pair d) (N : ℕ) (hp : 0 < p) : Continuous (witness U N p) := by
  have hc : Continuous (fun x : Space d => (6:ℝ) • x) := by fun_prop
  have he : Continuous (fun x : Space d => infDist ((6:ℝ) • x) (targetSet U N) / 6) :=
    ((continuous_infDist_pt (targetSet U N)).comp hc).div_const 6
  exact (Real.continuous_rpow_const hp.le).comp he

lemma witness_zero (U : ℕ → Pair d) (N : ℕ) (hp : 0 < p) : witness U N p 0 = 0 := by
  simp [witness,infDist_zero_of_mem (zero_target U N),Real.zero_rpow hp.ne']

lemma against_target (U : ℕ → Pair d) (N : ℕ) (hp : 0 < p) (t : ℕ → ℝ) :
    ∀ᵐ y ∂law (fun i => (U i).r) p t N, ∀ x, witness U N p x ≤ dist x y ^ p := by
  have he : ∀ᵐ y ∂base (fun i => (U i).r) p t N, y ∈ targetSet U N := by
    refine ae_layers _ (zero_target U N) fun i hi => diracMixture_ae ?_ (zero_target U N)
    filter_upwards [(move i (U i).r).full] with y hy using Or.inr ⟨i,hi,hy⟩
  have hc : IsClosed {y | ∀ x, witness U N p x ≤ dist x y ^ p} := by
    rw [ofPred_forall]
    refine isClosed_iInter fun x => isClosed_le continuous_const ?_
    exact (Real.continuous_rpow_const hp.le).comp
      (show Continuous (fun y : Space d => dist x y) by fun_prop)
  apply (ae_map_iff shrink_cont.measurable.aemeasurable hc.measurableSet).mpr
  filter_upwards [he] with y hy
  intro x
  refine Real.rpow_le_rpow (div_nonneg infDist_nonneg (by norm_num)) ?_ hp.le
  have h : infDist ((6:ℝ) • x) (targetSet U N) ≤ dist ((6:ℝ) • x) ((6:ℝ) • shrink y) := by
    rw [shrink,smul_inv_smul₀ (by norm_num : (6:ℝ) ≠ 0)]
    exact infDist_le_dist_of_mem hy
  rw [dist_smul₀,Real.norm_of_nonneg (by norm_num)] at h
  linarith

lemma layer_bound {r : ℕ → ℝ} {a : ℝ} (h : Pattern U a r N) (hp : 0 < p)
    {i : ℕ} (hi : i < N) :
    (TruthMines.Core.Analysis.FourierTransport.Sharp.spacing d ⌈a⌉₊ / 6)^p * (radius i * r i)^p ≤
      ∫ x, witness U N p (shrink x) ∂(move i (U i).l).μ := by
  have hs := TruthMines.Core.Analysis.FourierTransport.Sharp.spacing_pos d ⌈a⌉₊
  have he := h.physical_pos i
  have hc := (witness_cont U N hp).comp shrink_cont
  rw [← Real.mul_rpow (by positivity) he.le]
  refine le_trans (le_of_eq ?_) (integral_mono_ae
    (integrable_const ((TruthMines.Core.Analysis.FourierTransport.Sharp.spacing d ⌈a⌉₊ / 6 * (radius i * r i))^p))
    ((moved_inside i (h.left i hi)).int hc) ?_)
  · simp
  filter_upwards [(move i (U i).l).full] with x hx
  rw [witness,shrink,smul_inv_smul₀ (by norm_num : (6:ℝ) ≠ 0),
    div_mul_eq_mul_div]
  exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
    (h.away hi hx) (by norm_num)) hp.le

lemma witness_layer {r : ℕ → ℝ} (h : Pattern U p r N) {i : ℕ} (hi : i < N) :
    (TruthMines.Core.Analysis.FourierTransport.Sharp.spacing d ⌈p⌉₊ / 6)^p * (radius i * r i)^p ≤
      ∫ x, witness U N p (shrink x) ∂(move i (U i).l).μ :=
  layer_bound h (zero_lt_one.trans_le h.hp) hi

end TruthMines.WeightedFourier
