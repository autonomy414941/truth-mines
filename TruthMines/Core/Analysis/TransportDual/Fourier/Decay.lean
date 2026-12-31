module

public import TruthMines.Core.Analysis.TransportDual.Fourier.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Radial majorants for squared Schwartz functions
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Core.Analysis.FourierTransport

open TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open scoped InnerProductSpace SchwartzMap

variable {d : ℕ} {p : ℝ}

def decay (p : ℝ) (ξ : Space d) := (1+‖ξ‖)^(-(2*p+(d+1:ℝ)))

lemma decay_nn (p : ℝ) (ξ : Space d) : 0 ≤ decay p ξ := by unfold decay; positivity

lemma decay_int (hp : 0 ≤ p) : Integrable (decay p (d := d)) := by
  refine integrable_one_add_norm ?_
  rw [finrank_euclideanSpace_fin]
  linarith

@[fun_prop] lemma decay_cont (p : ℝ) : Continuous (decay p (d := d)) := by
  unfold decay
  exact Continuous.rpow_const (by fun_prop) fun _ => Or.inl (by positivity)

lemma decay_bound (f : 𝓢(Space d,ℂ)) (p : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ξ, ‖f ξ‖^2 ≤ B * decay p ξ := by
  let k := ⌈2*p+(d+1:ℝ)⌉₊
  let C := (2:ℝ)^k * (Finset.Iic (k,0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f
  let A := SchwartzMap.seminorm ℝ 0 0 f
  have hc (ξ : Space d) : (1+‖ξ‖)^k * ‖f ξ‖ ≤ C := by
    simpa [C] using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (k,0)) (k := k) (n := 0) le_rfl le_rfl f ξ
  have hC := (show 0 ≤ (1+‖(0:Space d)‖)^k * ‖f 0‖ by positivity).trans (hc _)
  have hA : 0 ≤ A := (norm_nonneg _).trans (f.norm_le_seminorm ℝ 0)
  refine ⟨C*A+1,by positivity,fun ξ => ?_⟩
  rw [decay,Real.rpow_neg (by positivity),← div_eq_mul_inv,le_div_iff₀' (by positivity),sq,← mul_assoc]
  have hk : (1+‖ξ‖)^(2*p+(d+1:ℝ)) ≤ (1+‖ξ‖)^k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _)) (Nat.le_ceil _)
  exact (mul_le_mul ((mul_le_mul_of_nonneg_right hk (norm_nonneg _)).trans (hc _))
    (f.norm_le_seminorm ℝ _) (norm_nonneg _) hC).trans (le_add_of_nonneg_right zero_le_one)

lemma decay_absorb (hp : 0 ≤ p) (ξ : Space d) :
    decay p ξ * ((2 * π * ‖ξ‖) ^ p)^2 ≤ ((2*π)^p)^2 * decay 0 ξ := by
  have ha := norm_nonneg ξ
  have he : 0 < 1+‖ξ‖ := by positivity
  rw [Real.mul_rpow (by positivity) ha, mul_pow]
  unfold decay
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow ha (le_add_of_nonneg_left zero_le_one) hp) 2)
    (by positivity)) (by positivity)).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_mul_natCast he.le,← Real.rpow_add he]
  congr 2
  push_cast
  ring

end TruthMines.Core.Analysis.FourierTransport
