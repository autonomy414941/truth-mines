module

public import TruthMines.Results.CriticalFourierDisk.Dual
public import TruthMines.Results.CramerWold.Lines

/-!
# Uniform integrable majorants for frequency rays
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}

def shade (x : ℝ) := ((1 + |x|)^2)⁻¹

@[fun_prop] lemma shade_cont : Continuous shade := by
  unfold shade
  exact Continuous.inv₀ (by fun_prop) fun _ => by positivity

lemma shade_pos (x : ℝ) : 0 < shade x := by unfold shade; positivity

lemma shade_int : Integrable shade := by
  have he (x : ℝ) : (1 + ‖x‖)^(-(2:ℝ)) = shade x := by
    rw [Real.rpow_neg (by positivity),Real.rpow_two,Real.norm_eq_abs,shade]
  simpa only [he] using
    (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp))

lemma shade_lim : Tendsto shade atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => 1 + |x|) atTop atTop :=
    tendsto_atTop_mono (fun x => (le_abs_self x).trans
      (le_add_of_nonneg_left zero_le_one)) tendsto_id
  unfold shade
  simpa only [Pi.inv_apply,inv_pow,zero_pow (by decide : 2 ≠ 0),shade] using
    ht.inv_tendsto_atTop.pow 2

def shadeMass := ∫ x, shade x

lemma shadeMass_nn : 0 ≤ shadeMass := integral_nonneg (fun x => (shade_pos x).le)

structure Damped (a : ℝ → ℂ) (B : ℝ) : Prop where
  cont : Continuous a
  nn : 0 ≤ B
  bound : ∀ x, ‖a x‖ ≤ B * shade x

variable {f g : ℝ → ℂ}

lemma Damped.int (hf : Damped f B) : Integrable f :=
  (shade_int.const_mul B).mono' hf.cont.aestronglyMeasurable (ae_of_all _ hf.bound)

lemma Damped.abs (hf : Damped f B) :
    (∫ x in Set.Ioi (0 : ℝ), ‖f x‖) ≤ B * shadeMass := by
  refine (setIntegral_le_integral hf.int.norm (ae_of_all _ fun _ => norm_nonneg _)).trans ?_
  rw [shadeMass,← integral_const_mul]
  exact integral_mono hf.int.norm (shade_int.const_mul B) hf.bound

lemma Damped.lim (hf : Damped f B) : Tendsto f atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun x => norm_nonneg _)
    hf.bound (by simpa using shade_lim.const_mul B)

lemma Damped.add (hf : Damped f B) (hg : Damped g L) : Damped (fun x => f x + g x) (B+L) := by
  refine ⟨hf.cont.add hg.cont,add_nonneg hf.nn hg.nn,fun x => ?_⟩
  rw [add_mul]
  exact (norm_add_le ..).trans (add_le_add (hf.bound x) (hg.bound x))

lemma Damped.scale (hf : Damped f B) (c : ℂ) : Damped (fun x => c * f x) (‖c‖*B) := by
  refine ⟨continuous_const.mul hf.cont,mul_nonneg (norm_nonneg _) hf.nn,fun x => ?_⟩
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.bound x) (norm_nonneg _)

end TruthMines.MixedSlicing
