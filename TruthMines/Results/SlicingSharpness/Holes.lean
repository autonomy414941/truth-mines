module

public import TruthMines.Results.SlicingSharpness.PileBounds

/-!
# A simultaneous lower bound against all target layers
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

variable {d m N i j : ℕ} [NeZero d] {q : ℝ}

/-- The target avoids all open intervals with these centers and radii. -/
def allowed (m : ℕ) (q : ℝ) (N : ℕ) :=
  {u : ℝ | ∀ i < N, spacing m q N i ≤ dist (radius i) u}

lemma allowed_zero (m : ℕ) (hq : 1 < q) (N : ℕ) : 0 ∈ allowed m q N := by
  intro i hi
  rw [Real.dist_eq,sub_zero,abs_of_pos (radius_pos' _)]
  linarith [spacing_small m hq hi,radius_pos' i]

lemma allowed_interval (m : ℕ) (hq : 1 < q) (hj : j < N) {u : ℝ}
    (hu : u ∈ Icc (radius j + spacing m q N j)
      (radius j + ((2*m:ℕ)+1:ℝ) * spacing m q N j)) :
    u ∈ allowed m q N := by
  intro i hi
  rw [Real.dist_eq]
  rcases lt_trichotomy i j with hij | hij | hij
  · apply le_trans _ (neg_le_abs _)
    linarith [hu.1,spacing_small m hq hi,radius_sep hij,
      radius_pos' i,spacing_pos m q N j]
  · subst i
    exact le_trans (by linarith [hu.1] : spacing m q N j ≤ -(radius j - u)) (neg_le_abs _)
  apply le_trans _ (le_abs_self _)
  linarith [hu.2,spacing_le m hq hj,spacing_small m hq hi,
    radius_sep hij,radius_pos' j]

lemma avoids (d m : ℕ) [NeZero d] (hq : 1 < q) (N : ℕ) :
    ∀ᵐ y ∂pile d m q N false, coord y ∈ allowed m q N := by
  apply ae_pile (by rw [coord_zero]; exact allowed_zero m hq N)
  intro j hj
  filter_upwards [band_coords d (radius j) (spacing_pos m q N j).le (2*m) false] with x hx
  exact allowed_interval m hq hj hx

def witness (m : ℕ) (q : ℝ) (N : ℕ) (u : ℝ) :=
  infDist u (allowed m q N) ^ critical m q

lemma witness_cont (hm : 0 < m) (hq : 1 < q) (N : ℕ) : Continuous (witness m q N) :=
  (Real.continuous_rpow_const (by linarith [critical_gt hm hq])).comp
    (continuous_infDist_pt _)

lemma witness_nn (m : ℕ) (q : ℝ) (N : ℕ) (u : ℝ) : 0 ≤ witness m q N u :=
  Real.rpow_nonneg infDist_nonneg _

def costRate (m : ℕ) (q : ℝ) := share q / (2:ℝ)^(2*m)

lemma costRate_pos (m : ℕ) (hq : 1 < q) : 0 < costRate m q :=
  div_pos (share_pos_of_pos (zero_lt_one.trans hq)) (by positivity)

lemma source_lower (d : ℕ) [NeZero d] (hm : 0 < m) (hq : 1 < q) (N : ℕ) :
    costRate m q * (N:ℝ) * level m q N ^ mix m q ≤
      ∫ x, witness m q N (coord x) ∂pile d m q N true := by
  have hc := witness_cont hm hq N
  rw [pile_integral m N hq true (f := fun x : Space d => witness m q N (coord x)) (hc.comp coord_cont)]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (residue_pos ..).le (witness_nn ..))
  calc
    _ = ∑ _i ∈ Finset.range N, share q * level m q N ^ mix m q / (2:ℝ)^(2*m) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,costRate]
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have he : spacing m q N i ≤ infDist (radius i) (allowed m q N) :=
        (le_infDist ⟨0,allowed_zero m hq N⟩).mpr fun _ hu => hu i (Finset.mem_range.mp hi)
      rw [← balance_cost m hq N i,mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans ?_
        (band_atom d (radius i) (spacing m q N i) (2*m) hc (witness_nn m q N))) (mass_pos_of_pos (zero_lt_one.trans hq) i).le
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (spacing_pos ..).le he
        (by linarith [critical_gt hm hq])) (by positivity)

end TruthMines.SlicingSharpness
