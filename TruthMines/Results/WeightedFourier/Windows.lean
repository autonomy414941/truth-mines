module

public import TruthMines.Core.Analysis.GeometricBand
public import TruthMines.Results.WeightedFourier.Stopping

/-!
# Choosing a dyadic window at each transport scale
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical

variable {p m F x : ℝ} {k : ℕ} {W : Profile}

def Profile.edge (W : Profile) (p F : ℝ) (i : ℕ) :=
  F * W.atLevel i * radius i ^ p

lemma Profile.edge_pos (W : Profile) (p : ℝ) (hF : 0 < F) (i : ℕ) : 0 < W.edge p F i :=
  mul_pos (mul_pos hF (W.level_pos i)) (Real.rpow_pos_of_pos (radius_pos' _) _)

lemma Stop.window (C : Stop W F k) (hp : 0 < p) (hx : 0 < x)
    (hl : x ≤ radius k) (he : F < x^p) :
    ∃ i < k, W.edge p F i ≤ x^p ∧ x^p ≤ W.edge p F (i+1) ∧ x ≤ radius (i+1) := by
  have ha : ∃ j : ℕ, x^p ≤ W.edge p F j :=
    ⟨k,(Real.rpow_le_rpow hx.le hl hp.le).trans (le_mul_of_one_le_left
      (Real.rpow_nonneg (radius_pos' _).le _) C.last)⟩
  have hb : Nat.find ha ≤ k :=
    Nat.find_min' ha ((Real.rpow_le_rpow hx.le hl hp.le).trans (le_mul_of_one_le_left
      (Real.rpow_nonneg (radius_pos' _).le _) C.last))
  have hc := Nat.find_spec ha
  cases h : Nat.find ha with
  | zero =>
    rw [h] at hc
    simp [Profile.edge,radius,he.not_ge] at hc
  | succ i =>
    have hi : i+1 ≤ k := h ▸ hb
    rw [h] at hc
    refine ⟨i,hi,le_of_not_ge (Nat.find_min ha (show i < Nat.find ha by omega)),hc,?_⟩
    rcases hi.eq_or_lt with rfl|hs
    · exact hl
    apply (Real.rpow_le_rpow_iff hx.le (radius_pos' (i+1)).le hp).mp
    exact hc.trans (mul_le_of_le_one_left (Real.rpow_nonneg (radius_pos' _).le _) (C.earlier _ hs).le)

lemma dimension_pow (hp : 0 < p) (hx : 0 < x) (m : ℝ) : (x^p)^(m/p) = x^m := by
  rw [← Real.rpow_mul hx.le,mul_div_cancel₀ _ hp.ne']

end TruthMines.WeightedFourier
