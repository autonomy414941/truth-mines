module

public import TruthMines.Results.MixedSlicing.Oscillation

/-!
# Summation with separate height and volume bounds
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos scale_unit)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}
variable [NeZero d] {μ ν : Measure (Disk d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {u v : Orth d → ℝ} {M N H b K : ℝ} {f : Test d}
variable {m i j J : ℕ} {P : Gauge} {w : ℕ → ℝ}
variable (Q : OneScale d K) (G : Growth P (d : ℝ)) (E : Envelope d m P)
  (hb : Eligible (realize μ) (realize ν) K P.cost B)
include Q G hb

lemma contributions (J : ℕ) {j : ℕ → ℕ} (hj : ∀ i, i ≤ j i)
    (F : ℕ → Test d) (hw : ∀ i, 0 ≤ w i) (hs : (∑ i ∈ range (J+1), w i) ≤ allowance d)
    (hf : ∀ i ≤ J, vanishes (F i) 4)
    (ha : ∀ i ≤ J, ∀ x, |F i x| ≤ coefficient P (j i))
    (he : ∀ i ≤ J, (∫ x, F i x ^ 2) ≤ coefficient P (j i) ^ 2 * w i) :
    (∑ i ∈ range (J+1), |delta μ ν ((averaging d).smooth (scale (i+1)) (F i))|) ≤
      CriticalFourierDisk.surcharge d * B := by
  let H (i : ℕ) := CriticalFourierDisk.surcharge d * P.cost (scale (i+1))
  have hh (i : ℕ) : 0 < H i := mul_pos (surcharge_pos _) (P.pos (scale_pos _))
  let Y (i : ℕ) := |delta μ ν ((averaging d).smooth (scale (i+1)) (F i))| / H i
  have hc : Controlled (realize μ) (realize ν) K J w Y := by
    intro i hi u v h
    have hu := coeff_le G (hj i)
    refine (div_le_iff₀ (hh i)).mpr ?_
    have ht := (he i hi).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (coeff_pos ..).le hu 2) (hw i))
    exact (Q.bound h (scale_pos _) (scale_unit _) (hf i hi) (hh i).le (hw i)
      (fun x => (ha i hi x).trans hu) ht).trans_eq (by ring)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hb.sum J w Y hw hs hc)
    (surcharge_pos _).le)
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [← mul_assoc]
    exact (mul_div_cancel₀ _ (hh i).ne').symm

lemma coarse :
    delta μ ν ((averaging d).smooth (scale 1) ((averaging d).smooth (scale 0) E.mid)) ≤
      CriticalFourierDisk.surcharge d * B := by
  obtain ⟨hs,ha,he⟩ := coarse_test E
  have ht := contributions Q G hb 0 (j := id) (fun _ => le_rfl)
    (fun _ => (averaging d).smooth (scale 0) E.mid)
    (w := fun _ => volume.real (region d)) (fun _ => measureReal_nonneg)
    (by simp only [zero_add,Finset.range_one,sum_singleton,allowance]; exact
      le_max_right (CriticalFourierDisk.budget d d) (volume.real (region d)))
    (fun _ _ => hs) (fun i hi => by obtain rfl : i = 0 := (by omega); exact ha)
    (fun i hi => by obtain rfl : i = 0 := (by omega); exact he)
  simp only [zero_add,Finset.range_one,sum_singleton] at ht
  exact (le_abs_self _).trans ht

end TruthMines.MixedSlicing
