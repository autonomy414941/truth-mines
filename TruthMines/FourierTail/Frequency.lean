module

public import TruthMines.FourierTail.Plan
public import TruthMines.FourierTail.Series
public import TruthMines.FourierTail.Shrink

/-!
# Pointwise discrepancy after mixing all cells
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset

open CriticalFourierDisk.Examples FourierTransport.Sharp SlicingSharpness

variable {d : ℕ} {a b k : ℝ} {M : Budget a b}
  {t g : ℕ → ℝ} {c : ℕ → Space d} {L v : ℕ → ℝ}

variable {s : ℕ → ℝ} {w : ℝ} {n : ℕ}

lemma component {u L r x B : ℝ} (V : Match d w) (z : Space d) (ξ : Space d)
    (hu : 0 ≤ u) (hL : 0 < L) (hx : r*L = x)
    (ha : u * r^loss d ≤ B)
    (hf : ∀ η, ‖V.U.diff η‖ ≤ 4 * r^loss d * min 1 ((r*‖η‖)^(n+1))) (hr : 0 < r) :
    u * error (copy z L V.U.l) (copy z L V.U.r) ξ ≤
      4 * (B * min 1 ((x * ‖ξ‖)^(n+1))) := by
  rw [error,copy_error]
  refine (mul_le_mul_of_nonneg_left (hf _) hu).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hL.le,← mul_assoc r,hx]
  have hx' := hx ▸ mul_pos hr hL
  rw [← mul_assoc u,mul_left_comm u, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (by positivity)) (by norm_num)

lemma pointwise (ha : 0 < a) (K : Contraction a k) (A : Admissible M d t g)
    (T : Grid t) (V : ∀ i, Match d (v i))
    (hL : ∀ i, 0 < L i) (hs : ∀ i, 0 < s i)
    (hx : ∀ i, s i * L i = t i * k)
    (ham : ∀ i, increment g i * s i^loss d ≤ M.value (t i)⁻¹)
    (hf : ∀ i ξ, ‖(V i).U.diff ξ‖ ≤ 4 * s i^loss d * min 1 ((s i * ‖ξ‖)^(⌈b⌉₊+1))) :
    M.Pointwise (family c L g (fun i => (V i).U.l)) (family c L g (fun i => (V i).U.r)) := by
  intro ξ
  refine A.mix_error _ _ ξ (fun N => ?_)
  by_cases hz : ξ = 0
  · simp [hz,error,charFun_zero,M.zero]
  refine le_trans (sum_le_sum (fun i _ => ?_)) (K.sum M ha T (norm_pos_iff.mpr hz) N)
  simpa only [mul_assoc (t i)] using
    component (V i) (c i) ξ (A.positive i) (hL i) (hx i) (ham i) (hf i) (hs i)

end TruthMines.FourierTail
