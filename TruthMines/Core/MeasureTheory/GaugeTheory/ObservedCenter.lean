module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedRank
import Mathlib.Tactic

/-!
# The centered triangle as an exact kernel integral

Remove the trial direction on each side. The one-sided
intermediate need not be symmetric.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Observed

open _root_.MeasureTheory SlabPowers DriftKernel

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

def left (K : Form X) := K - rank 1 (act μ K 1)

def center (K : Form X) := left μ K - rank (act μ (left μ K) 1) 1

variable {K : Form X}

theorem left_zero (h : Sym K) (f : C(X, ℝ)) :
    dot μ 1 (act μ (left μ K) f) = 0 := by
  rw [left, act_sub, act_rank, dot_comm, dot_sub, dot_smul, one_one, mul_one,
    dot_comm μ _ 1, transpose μ h, sub_self]

theorem center_apply (K : Form X) (x y : X) :
    center μ K (x,y) = K (x,y) - act μ K 1 y - act μ K 1 x + energy μ K 1 := by
  unfold center left
  rw [act_sub, act_rank, dot_comm, ← evaluate]
  simp only [ContinuousMap.sub_apply, rank_apply, ContinuousMap.one_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  ring

theorem center_sym (h : Sym K) : Sym (center μ K) := by
  intro x y
  rw [center_apply, center_apply, h x y]
  ring

theorem center_energy (K : Form X) (f : C(X, ℝ)) :
    energy μ (center μ K) f =
      energy μ K f - dot μ f 1 * dot μ (act μ K 1) f -
        (dot μ f (act μ K 1) - dot μ f 1 * energy μ K 1) * dot μ 1 f := by
  rw [evaluate, center, act_sub, act_rank, dot_comm, dot_sub, dot_smul,
    left, act_sub, act_rank, dot_sub, dot_smul, act_sub, act_rank, dot_sub, dot_smul,
    dot_comm μ (act μ K f), dot_comm μ (act μ K 1) 1, ← evaluate, ← evaluate, dot_comm μ 1 f,
    dot_comm μ (act μ K 1) f]
  ring

theorem center_cube (h : Sym K) :
    cube μ (center μ K) = cube μ K -
      3 * dot μ (act μ K 1) (act μ K (act μ K 1)) +
      3 * energy μ K 1 * dot μ (act μ K 1) (act μ K 1) -
      (energy μ K 1)^3 := by
  rw [center, peel, left_zero μ h, left_zero μ h]
  simp only [zero_mul, mul_zero, zero_pow (by decide : (3:ℕ) ≠ 0), sub_zero, add_zero]
  rw [left, peel, dot_comm μ (act μ K 1) 1, ← evaluate μ K 1]

theorem offset (h : Sym K) (t : ℝ) :
    dot μ (act μ K 1 + t • (1 : C(X, ℝ))) (act μ K (act μ K 1 + t • (1 : C(X, ℝ)))) =
      dot μ (act μ K 1) (act μ K (act μ K 1)) + 2*t*dot μ (act μ K 1) (act μ K 1) +
        t^2 * energy μ K 1 := by
  rw [act_add, act_smul, dot_comm, dot_add, dot_smul, dot_comm μ _ (_ + _),
    dot_add, dot_smul, transpose μ h 1, dot_comm μ (act μ K 1) (_ + _),
    dot_add, dot_smul, ← evaluate μ K 1]
  ring

theorem offset_square (K : Form X) (t : ℝ) :
    dot μ (act μ K 1 + t • (1 : C(X, ℝ))) (act μ K 1 + t • (1 : C(X, ℝ))) =
      dot μ (act μ K 1) (act μ K 1) + 2*t*energy μ K 1 + t^2 := by
  rw [dot_add, dot_smul, dot_comm μ _ (_ + _), dot_add, dot_smul,
    dot_comm μ 1 (_ + _), dot_add, dot_smul, dot_comm μ (act μ K 1) 1, one_one, ← evaluate]
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.Observed
