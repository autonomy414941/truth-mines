module

public import TruthMines.Results.SobolevTransport.Sum
public import TruthMines.Results.WeightedFourier.Moments
public import TruthMines.Results.WeightedFourier.Pitch

/-!
# Apportion the moment in proportion to the squared weights
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical
open TruthMines.SlicingSharpness
open TruthMines.WeightedFourier

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp Finset

namespace Examples

variable {d n i : ℕ} {p s b u D L : ℝ} {W : WeightedFourier.Profile}

def takePart (W : WeightedFourier.Profile) (b u L : ℝ) (n i : ℕ) :=
  if i < n+1 then L * weight W b u i ^ 2 / (squares W b u (n+1) * W.atLevel i) else 0

lemma takePart_mem (W : WeightedFourier.Profile) (b u : ℝ) (hL : L ∈ Icc (0:ℝ) 1) (n i : ℕ) :
    takePart W b u L n i ∈ Icc (0:ℝ) 1 := by
  by_cases hi : i < n+1
  · have hs := prefix_pos W b u n
    have hw := W.level_pos i
    rw [takePart,ite_eq_left hi]
    refine ⟨div_nonneg (mul_nonneg hL.1 (sq_nonneg _)) (by positivity),
      (div_le_one (by positivity)).mpr ?_⟩
    have h := single_le_sum (f := fun j => weight W b u j ^ 2)
      (fun _ _ => sq_nonneg _) (mem_range.mpr hi)
    exact (mul_le_of_le_one_left (sq_nonneg _) hL.2).trans
      (h.trans (le_mul_of_one_le_right hs.le (W.level_ge _)))
  simp [takePart,hi]

lemma allocation (W : WeightedFourier.Profile) (p b u L : ℝ) (hi : i < n+1) :
    mass p i * takePart W b u L n i * (radius i ^ p * W.atLevel i) =
      share p * L / squares W b u (n+1) * weight W b u i ^ 2 := by
  have hw := W.level_pos i
  have hr := radius_pos' i
  have hs := prefix_pos W b u n
  rw [mass,residue,Real.rpow_neg hr.le,takePart,ite_eq_left hi]
  field_simp

lemma allocate_total (W : WeightedFourier.Profile) (p b u L : ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), mass p i * takePart W b u L n i * (radius i ^ p * W.atLevel i) =
      share p * L := by
  have hs := prefix_pos W b u n
  refine (sum_congr rfl fun i hi => allocation W p b u L (mem_range.mp hi)).trans ?_
  rw [← mul_sum,← squares,div_mul_cancel₀ _ hs.ne']

lemma takePart_fits [NeZero d] {M : ℕ → Law d} (W : WeightedFourier.Profile)
    (b u : ℝ) (hp : 0 < p) (hL : L ∈ Icc (0:ℝ) 1) (h : Bounded M (n+1)) :
    W.Fits p (law M p (takePart W b u L n) (n+1)) := by
  refine W.fits_of_total hp (takePart_mem W b u hL n) h ?_
  rw [allocate_total]
  exact (mul_le_of_le_one_right (share_pos_of_pos hp).le hL.2).trans
    (sub_le_self _ (by positivity))

end Examples

end TruthMines.SobolevTransport
