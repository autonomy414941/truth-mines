module

public import TruthMines.Results.SobolevTransport.Modulus

/-!
# Stopping the prefix under a quadratic Fourier budget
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
open TruthMines.WeightedFourier

open Finset

variable {W : WeightedFourier.Profile} {b u D F : ℝ} {n i k : ℕ}

lemma prefix_cap (hu : 0 < u) (hD : 0 < D) (h : modulus W b u D * W.atLevel n < 1) :
    D^2 * squares W b u (n+1) ≤ modulus W b u D ^ (2*(1+u)) := by
  have he := score_le W b u D n
  unfold score at he
  have hw := (lt_div_iff₀ (W.level_pos n)).mpr h
  have hh := (min_le_iff.mp he).resolve_left hw.not_ge
  have ht := mul_pos (sq_pos_of_pos hD) (prefix_pos W b u n)
  have hc := Real.rpow_le_rpow (Real.rpow_nonneg ht.le _) hh (by positivity : 0 ≤ 2*(1+u))
  rwa [Real.rpow_inv_rpow ht.le (by positivity)] at hc

/-- Increase the weight after the nth annulus. This ensures finite stopping
even for bounded weights when the Fourier order exceeds the transport order. -/
def reinforce (W : WeightedFourier.Profile) (F : ℝ) (n : ℕ) : WeightedFourier.Profile where
  w r := W.w r + if radius n < r then |F⁻¹| else 0
  mono := by
    intro x y hxy
    refine add_le_add (W.mono hxy) ?_
    split_ifs with h h' <;> first | exact le_rfl | exact abs_nonneg _ | linarith
  one := by simp [not_lt.mpr (unit_le_radius n), W.one]

lemma far_level (W : WeightedFourier.Profile) (hF : 0 < F) (hn : n < i) :
    1 ≤ F * (reinforce W F n).atLevel i := by
  have hr := lt_of_lt_of_le (by linarith [radius_pos' n] : radius n < 2 * radius n)
    (radius_sep hn)
  change 1 ≤ F * (W.atLevel i + if radius n < radius i then |F⁻¹| else 0)
  rw [ite_eq_left hr,abs_of_pos (by positivity),mul_add,mul_inv_cancel₀ hF.ne']
  exact le_add_of_nonneg_left (mul_nonneg hF.le (W.level_pos i).le)

structure Budget (W : WeightedFourier.Profile) (b u D F : ℝ) (k : ℕ) : Prop
    extends Stop W F k where
  bound : D^2 * squares W b u k ≤ F ^ (2*(1+u))

theorem stop (W : WeightedFourier.Profile) (b : ℝ) (hu : 0 < u) (hD : 0 < D) (n : ℕ) :
    ∃ k, Budget (reinforce W (modulus W b u D) n) b u D (modulus W b u D) k := by
  let F := modulus W b u D
  let V := reinforce W F n
  have hf := modulus_pos W b u hD
  have he : ∃ k, 1 ≤ F * V.atLevel k := ⟨n+1,far_level W hf (by omega)⟩
  let k := Nat.find he
  have hl (i : ℕ) (hi : i < k) : F * V.atLevel i < 1 :=
    lt_of_not_ge (Nat.find_min he hi)
  have heq (i : ℕ) (hi : i < k) : V.atLevel i = W.atLevel i := by
    have hu : i ≤ n := le_of_not_gt fun h => (hl i hi).not_ge (far_level W hf h)
    simp [V,WeightedFourier.Profile.atLevel,reinforce,not_lt.mpr (radius_mono hu)]
  refine ⟨k,⟨hf,Nat.find_spec he,hl⟩,?_⟩
  have hs : squares V b u k = squares W b u k := by
    refine sum_congr rfl fun i hi => ?_
    rw [weight,heq i (mem_range.mp hi),weight]
  rw [hs]
  cases hk : k with
  | zero =>
    simp only [squares,range_zero,sum_empty,mul_zero]
    exact Real.rpow_nonneg hf.le _
  | succ j =>
    have hj : j < k := by omega
    apply prefix_cap hu hD
    rw [← heq j hj]
    exact hl j hj

end TruthMines.SobolevTransport
