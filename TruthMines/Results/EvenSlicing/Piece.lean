module

public import TruthMines.Results.EvenSlicing.LocalBounds

/-!
# The product estimate after subtracting the midpoint at the center
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.Analysis.SlicedTransport

namespace Slice

def pieceCost := (2*544) * baseCost

lemma pieceCost_pos : 0 < pieceCost := by
  have := baseCost_pos
  unfold pieceCost
  positivity

private lemma product_bound {m : ℕ} {u v c a b r h : ℝ} (hr : 0 ≤ r) (hh : 0 ≤ h)
    (hu : |u-c| ≤ baseCost^(m+1) * r^m * r)
    (hv : |u-v| ≤ baseCost^(m+1) * r^m * h)
    (ha : |a-b| * r ≤ 544^(m+1) * h) (hb : |b| ≤ 1) :
    |(u-c)*a - (v-c)*b| ≤ r^m * (pieceCost^(m+1) * h) := by
  have hp := baseCost_pos
  have hK : 544^(m+1) + (1:ℝ) ≤ (2*544)^(m+1) := by
    have := twice_pow 544 (by norm_num) m
    linarith [one_le_pow₀ (n := m+1) (by norm_num : (1:ℝ) ≤ 544)]
  rw [show (u-c)*a - (v-c)*b = (u-c)*(a-b) + (u-v)*b by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ baseCost^(m+1) * r^m * r * |a-b| + baseCost^(m+1) * r^m * h * 1 := by gcongr
    _ = baseCost^(m+1)*r^m*(|a-b| * r+h) := by ring
    _ ≤ baseCost^(m+1)*r^m*((2*544)^(m+1)*h) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [mul_le_mul_of_nonneg_right hK hh]
    _ = _ := by rw [pieceCost,mul_pow _ baseCost]; ring

variable {d j : ℕ} [NeZero d] (A : Slice d j) (E : Envelope d (2*j))

def piece (N i : ℕ) : Test d := E.mid * A.weight E N i

def centered (N i : ℕ) (x : Space d) : Test d :=
  A.piece E N i - E.mid x • A.weight E N i

lemma centered_eval (N i : ℕ) (x y : Space d) :
    A.centered E N i x y = (E.mid y - E.mid x) * A.weight E N i y := by
  rw [centered, piece, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, sub_mul]

def localized (w : Test d) (x : Space d) : Test d := E.mid * w - E.mid x • w

omit [NeZero d] in
lemma localized_eval (w : Test d) (x y : Space d) :
    localized E w x y = (E.mid y - E.mid x) * w y := by
  rw [localized, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, sub_mul]

private lemma centered_bound {N i : ℕ} (hi : i ≤ N)
    {w : Test d} (hw : ∀ z, w z ∈ Icc (0:ℝ) (A.weight E N i z))
    (hl : ∀ u v, |w u - w v| * scale (i+1) ≤ 544^(2*j+1) * dist u v) {x u v : Space d}
    (hu : dist x u ≤ scale (i+1)) (h : dist u v ≤ scale (i+1)) :
    |localized E w x u - localized E w x v| ≤
      scale (i+1)^(2*j) * (pieceCost^(2*j+1) * dist u v) := by
  have hs := scale_pos (i+1)
  have hc := pieceCost_pos
  rw [localized_eval, localized_eval]
  by_cases e : A.weight E N i u = 0 ∧ A.weight E N i v = 0
  · have hw0 (z : Space d) (h0 : A.weight E N i z = 0) : w z = 0 :=
      ((hw z).2.trans_eq h0).antisymm (hw z).1
    rw [hw0 u e.1,hw0 v e.2,mul_zero,mul_zero,sub_zero,abs_zero]
    positivity
  have hnear : A.Near E N i x ∧ A.Near E N i u := by
    by_cases h0 : A.weight E N i u = 0
    · have h1 : A.weight E N i v ≠ 0 := fun h1 => e ⟨h0,h1⟩
      exact ⟨⟨v,by linarith [dist_triangle x u v],h1⟩,⟨v,by linarith,h1⟩⟩
    exact ⟨⟨u,by linarith,h0⟩,⟨u,by rw [dist_self]; linarith,h0⟩⟩
  have hb := A.weight_bounds E hi v
  apply product_bound hs.le dist_nonneg _ _ (hl u v)
    ((abs_of_nonneg (hw v).1).trans_le ((hw v).2.trans hb.2))
  · rw [abs_sub_comm]
    have := baseCost_pos
    exact (A.mid_local E hi hnear.1 (y := u) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hu (by positivity))
  · exact A.mid_local E hi hnear.2 (by linarith)

lemma local_difference {N i : ℕ} (hi : i ≤ N)
    {w : Test d} (hw : ∀ z, w z ∈ Icc (0:ℝ) (A.weight E N i z))
    (hl : ∀ u v, |w u - w v| * scale (i+1) ≤ 544^(2*j+1) * dist u v) {x y : Space d}
    (h : dist x y ≤ scale (i+1)) :
    unitVolume A.V * |A.inverse (scale (i+1)) (localized E w x) x -
      A.inverse (scale (i+1)) (localized E w x) y| ≤
      64^(2*j+1) * (pieceCost^(2*j+1) * dist x y) := by
  have := pieceCost_pos
  apply A.inverse_difference (scale_pos _) _ _ _ (by positivity)
  intro z hz
  have he : dist (x+z) (y+z) = dist x y := dist_add_right _ _ _
  rw [← he]
  exact A.centered_bound E hi hw hl ((add_dist _ _).trans_le hz) (he.trans_le h)

lemma piece_difference {N i : ℕ} (hi : i ≤ N) {x y : Space d}
    (h : dist x y ≤ scale (i+1)) :
    unitVolume A.V * |A.inverse (scale (i+1)) (A.centered E N i x) x -
      A.inverse (scale (i+1)) (A.centered E N i x) y| ≤
      64^(2*j+1) * (pieceCost^(2*j+1) * dist x y) :=
  A.local_difference E hi (fun x => ⟨(A.weight_bounds E hi x).1,le_rfl⟩)
    (A.weight_lip E N i) h

end Slice

end TruthMines.EvenSlicing
