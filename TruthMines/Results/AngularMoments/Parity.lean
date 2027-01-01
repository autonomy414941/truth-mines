module

public import TruthMines.Core.Analysis.TransportDual.Fourier.Blocks
public import TruthMines.Results.SlicingSharpness.Directional
public import TruthMines.Results.SlicingSharpness.Angular

/-!
# Alternation on every layer of the finite difference
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open Finset
open scoped ContDiff

namespace Fan

open TruthMines.Core.Analysis.FourierTransport.Sharp TruthMines.SlicingSharpness
open TruthMines.Core.Analysis.RadialDecay
open TruthMines.Core.Probability.ProbabilityMixtures

variable {d n i j k M : ℕ} [NeZero d] {h t s c : ℝ}

def onLayer (h : ℝ) (k : ℕ) (b : Bool) (x : Space d) :=
  ∃ n : ℕ, n ≤ k+1 ∧ n % 2 = (if b then 0 else 1) ∧ coord x = 1+n*h

lemma layer_meas (d : ℕ) [NeZero d] (h : ℝ) (k : ℕ) (b : Bool) :
    MeasurableSet {x : Space d | onLayer h k b x} := by
  simp only [onLayer,ofPred_exists,ofPred_and]
  apply MeasurableSet.iUnion
  intro i
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (measurableSet_eq_fun coord_cont.measurable measurable_const))

lemma band_parity (d : ℕ) [NeZero d] (h : ℝ) (k : ℕ) (b : Bool) :
    ∀ᵐ x ∂band d 1 h k b, onLayer h k b x := by
  induction k generalizing b with
  | zero =>
    simp only [band,ae_dirac_eq,Filter.eventually_pure]
    cases b
    · exact ⟨1,by decide,by decide,by simp [start]⟩
    exact ⟨0,by decide,by decide,by simp [start]⟩
  | succ k ih =>
    rw [band]
    apply ae_half
    · apply ae_cloud (layer_meas d h (k+1) b)
      filter_upwards [ih b] with x hx z _
      obtain ⟨i,hi,hb,he⟩ := hx
      exact ⟨i,by omega,hb,by simp [coord_add,he]⟩
    apply ae_cloud (layer_meas d h (k+1) b)
    filter_upwards [ih (!b)] with x hx z _
    obtain ⟨i,hi,hb,he⟩ := hx
    refine ⟨i+1,by omega,?_,?_⟩
    · cases b <;> simp at hb ⊢ <;> omega
    simp [coord_add,he]; ring

lemma steps (hh : 0 < h) {i j : ℕ} (hne : i ≠ j) :
    h ≤ |(i:ℝ)*h-j*h| := by
  rcases lt_or_gt_of_ne hne with hl|hl
  · have hs : (i:ℝ)+1 ≤ j := by exact_mod_cast hl
    linarith [neg_le_abs ((i:ℝ)*h-j*h),mul_le_mul_of_nonneg_right hs hh.le]
  have hs : (j:ℝ)+1 ≤ i := by exact_mod_cast hl
  linarith [le_abs_self ((i:ℝ)*h-j*h),mul_le_mul_of_nonneg_right hs hh.le]

lemma opposite (hh : 0 < h) {x y : Space d} (hx : onLayer h k true x)
    (hy : onLayer h k false y) : h ≤ dist x y := by
  obtain ⟨i,_,hi,he⟩ := hx
  obtain ⟨j,_,hj,hf⟩ := hy
  refine le_trans ?_ (coord_lip x y)
  rw [he,hf,add_sub_add_left_eq_sub]
  exact steps hh (by simp at hi hj; omega)

end Fan

end TruthMines.AngularMoments
