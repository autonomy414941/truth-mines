module

public import TruthMines.Results.EvenSlicing.Piece

/-!
# A uniform difference bound for the sum over all scales
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_anti scale_pos scale_unit)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

open TruthMines.Core.Analysis.SlicedTransport

open Finset

open TruthMines.Core.MeasureTheory.OrthogonalHaar

namespace Slice

variable {d j : ℕ} [NeZero d] (A : Slice d j) (E : Envelope d (2*j))

def synthesis (N : ℕ) : Test d :=
  ∑ i ∈ range (N+1), A.inverse (scale (i+1)) (A.piece E N i)

lemma synthesis_centered (N : ℕ) (x : Space d) :
    A.synthesis E N =
    ∑ i ∈ range (N+1), A.inverse (scale (i+1)) (A.centered E N i x) := by
  simp only [synthesis, centered, map_sub, map_smul, sum_sub_distrib, ← Finset.smul_sum,
    A.cancellation, smul_zero, sub_zero]

lemma piece_vanishes (N i : ℕ) : vanishes (A.piece E N i) 3 := by
  intro x hx
  rw [piece, ContinuousMap.mul_apply, E.mid_vanishes _ hx, zero_mul]

lemma inverse_piece_vanishes (N i : ℕ) :
    vanishes (A.inverse (scale (i+1)) (A.piece E N i)) 4 := by
  intro x hx
  exact A.inverse_vanishes (scale_pos _).le (A.piece_vanishes E N i) _ (by
    linarith [scale_unit (i+1)])

theorem synthesis_vanishes (N : ℕ) : vanishes (A.synthesis E N) 4 := by
  intro x hx
  rw [synthesis, ContinuousMap.sum_apply]
  exact sum_eq_zero fun i _ => A.inverse_piece_vanishes E N i _ hx

private lemma inactive {N i : ℕ} {w : Test d}
    (hw : ∀ z, w z ∈ Icc (0:ℝ) (A.weight E N i z)) {x y : Space d} (h : dist x y ≤ scale (i+1))
    (h0 : ¬ A.Near E N i x) :
    unitVolume A.V * |A.inverse (scale (i+1)) (localized E w x) x -
      A.inverse (scale (i+1)) (localized E w x) y| ≤ 0 := by
  have he (u : Space d) (hu : dist x u ≤ 2 * scale (i+1)) : localized E w x u = 0 := by
    have e : A.weight E N i u = 0 := by
      by_contra hn
      exact h0 ⟨u,hu,hn⟩
    rw [localized_eval, ((hw u).2.trans_eq e).antisymm (hw u).1, mul_zero]
  have e := A.inverse_difference (scale_pos (i+1)) (localized E w x) x y
    (le_refl 0) fun z hz => by
      rw [he _ (by linarith [add_dist x z, scale_pos (i+1)]),
        he _ (by linarith [dist_triangle x y (y+z),add_dist y z]), sub_zero, abs_zero, mul_zero]
  rwa [mul_zero] at e

def localCost := 2 * (64 * pieceCost)

lemma localCost_pos : 0 < localCost := by
  have := pieceCost_pos
  unfold localCost
  positivity

theorem sum_difference (N : ℕ) (w : ℕ → Test d)
    (hw : ∀ i, i ≤ N → ∀ u, w i u ∈ Icc (0:ℝ) (A.weight E N i u))
    (hl : ∀ i, ∀ u v, |w i u - w i v| * scale (i+1) ≤ 544^(2*j+1) * dist u v)
    {x y : Space d} (h : dist x y ≤ scale (N+1)) :
    unitVolume A.V * |(∑ i ∈ range (N+1), A.inverse (scale (i+1)) (localized E (w i) x)) x -
      (∑ i ∈ range (N+1), A.inverse (scale (i+1)) (localized E (w i) x)) y| ≤
      localCost^(2*j+1) * dist x y := by
  classical
  let B := 64^(2*j+1) * (pieceCost^(2*j+1) * dist x y)
  have hc := pieceCost_pos
  have hB : 0 ≤ B := by unfold B; positivity
  rw [ContinuousMap.sum_apply, ContinuousMap.sum_apply,
    ← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (unitVolume_pos _).le).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ i ∈ range (N+1), if A.Near E N i x then B else 0)
    (Finset.sum_le_sum fun i hi => ?_) ?_
  · have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have he := h.trans (scale_anti (by omega : i+1 ≤ N+1))
    split
    · exact A.local_difference E hi' (hw i hi') (hl i) he
    · exact A.inactive E (hw i hi') he (by assumption)
  rw [← sum_filter]
  change ∑ _ ∈ A.relevant E N x, B ≤ _
  rw [sum_const, nsmul_eq_mul]
  have a : ((A.relevant E N x).card:ℝ) ≤ 2 := by exact_mod_cast A.overlap E N x
  refine (mul_le_mul_of_nonneg_right a hB).trans ?_
  have e := mul_le_mul_of_nonneg_right (twice_pow (64*pieceCost) (by positivity) (2*j))
    (dist_nonneg (x := x) (y := y))
  rw [mul_pow 64 pieceCost] at e
  unfold localCost B
  exact (by ring : 2 * (64^(2*j+1) * (pieceCost^(2*j+1) * dist x y)) =
    2 * (64^(2*j+1)*pieceCost^(2*j+1)) * dist x y).trans_le e

theorem short_difference (N : ℕ) {x y : Space d} (h : dist x y ≤ scale (N+1)) :
    unitVolume A.V * |A.synthesis E N x - A.synthesis E N y| ≤
      localCost^(2*j+1) * dist x y := by
  rw [A.synthesis_centered E N x]
  exact A.sum_difference E N (A.weight E N)
    (fun _ hi z => ⟨(A.weight_bounds E hi z).1,le_rfl⟩) (A.weight_lip E N) h

omit [NeZero d] in
theorem extend_lip (N : ℕ) (f : Test d) (K : ℝ)
    (hf : ∀ x y, dist x y ≤ scale (N+1) →
      unitVolume A.V * |f x - f y| ≤ K * dist x y) (x y : Space d) :
    unitVolume A.V * |f x - f y| ≤ K * dist x y := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (dist x y / scale (N+1))
    (by norm_num : (1:ℝ) < 2)
  have h := ((div_lt_iff₀ (scale_pos _)).mp hn).le
  clear hn
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, one_mul] at h
    exact hf x y h
  | succ n ih =>
    rw [pow_succ] at h
    have e := dist_left_midpoint (𝕜 := ℝ) x y
    have ef := dist_midpoint_right (𝕜 := ℝ) x y
    rw [show ‖(2:ℝ)‖ = 2 by norm_num] at e ef
    have a := ih x (midpoint ℝ x y) (by linarith)
    have b := ih (midpoint ℝ x y) y (by linarith)
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (f (midpoint ℝ x y)) _)
      (unitVolume_pos _).le).trans ?_
    rw [mul_add]
    refine (add_le_add a b).trans_eq ?_
    rw [e,ef]
    ring

theorem synthesis_lip (N : ℕ) (x y : Space d) :
    unitVolume A.V * |A.synthesis E N x - A.synthesis E N y| ≤
      localCost^(2*j+1) * dist x y := by
  exact A.extend_lip N _ _ (fun _ _ h => A.short_difference E N h) x y

end Slice

end TruthMines.EvenSlicing
