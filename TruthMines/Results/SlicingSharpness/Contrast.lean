module

public import TruthMines.Results.SlicingSharpness.Bands

/-!
# Projected Lipschitz tests of the two bands
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

open TruthMines.Core.Probability.ProbabilityMixtures

variable {d : ℕ} (V : Submodule ℝ (Space d)) (p : Probe d) (g : Orth d)
  {P Q : Measure (Space d)} {A B : ℝ}

def readout (P : Measure (Space d)) (x : Space d) :=
  ∫ z, p.f (project V g (z+x)) ∂P

lemma readout_eq {x y : Space d} (he : project V g x = project V g y) :
    readout V p g P x = readout V p g P y := by
  unfold readout
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [project,map_add] at he ⊢
  rw [he]

lemma test_cont (x : Space d) : Continuous (fun z => p.f (project V g (z+x))) := by fun_prop

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma readout_cont (h : Inside P B) : Continuous (readout V p g P) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,readout,
    ← integral_sub (h.int (test_cont V p g x)) (h.int (test_cont V p g y)),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := dist x y) (ae_of_all _ fun z => ?_)).trans
    (by simp)
  rw [Real.norm_eq_abs]
  exact (p.lip ..).trans ((keep_dist V ..).trans_eq (by
    rw [LinearIsometryEquiv.dist_map,dist_add_left]))

lemma readout_half (hP : Inside P A) (hQ : Inside Q B) (x : Space d) :
    readout V p g (half P Q) x = (readout V p g P x + readout V p g Q x)/2 :=
  half_integral_of_integrable (hP.int (test_cont V p g x)) (hQ.int (test_cont V p g x))

variable [NeZero d]

lemma readout_cloud (hP : Inside P A) (R a : ℝ) (x : Space d) :
    readout V p g (cloud R a P) x =
      ∫ z, readout V p g P (x + axis d a + lateral R z) ∂noise d := by
  unfold readout
  rw [cloud_integral hP R a (test_cont V p g x)]
  refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun u => ?_))
  dsimp only
  rw [show u + axis d a + lateral R z + x = u + (x + axis d a + lateral R z) by abel]

def contrast (R h : ℝ) (k : ℕ) (x : Space d) :=
  readout V p g (band d R h k true) x - readout V p g (band d R h k false) x

lemma contrast_cont (R h : ℝ) (k : ℕ) : Continuous (contrast V p g R h k) :=
  (readout_cont V p g (band_inside ..)).sub (readout_cont V p g (band_inside ..))

lemma contrast_eq (R h : ℝ) (k : ℕ) {x y : Space d} (he : project V g x = project V g y) :
    contrast V p g R h k x = contrast V p g R h k y := by
  simp only [contrast,readout_eq V p g he]

lemma contrast_zero (R h : ℝ) (x : Space d) : |contrast V p g R h 0 x| ≤ |h| := by
  simp only [contrast,readout,band,start,integral_dirac,Bool.false_eq_true,↓reduceIte]
  refine (p.lip ..).trans ((keep_dist V ..).trans_eq ?_)
  rw [LinearIsometryEquiv.dist_map,dist_add_right,dist_eq_norm,
    show axis d R - axis d (R+h) = -(axis d h) by unfold axis; module,norm_neg,norm_axis]

lemma contrast_succ (R h : ℝ) (k : ℕ) (x : Space d) :
    contrast V p g R h (k+1) x =
      ((∫ z, contrast V p g R h k (x + lateral R z) ∂noise d) -
      ∫ z, contrast V p g R h k (x + axis d h + lateral R z) ∂noise d)/2 := by
  have ha (b : Bool) := band_inside d R h k b
  have hb (b : Bool) (y : Space d) :
      Integrable (fun z => readout V p g (band d R h k b) (y + lateral R z)) (noise d) :=
    Inside.int (noise_norm d) ((readout_cont V p g (ha b)).comp (by fun_prop))
  have hz : axis d 0 = 0 := by simp [axis]
  simp only [contrast,band,Bool.not_false,Bool.not_true,
    readout_half V p g (inside_cloud (ha _) R 0) (inside_cloud (ha _) R h),readout_cloud V p g (ha _),
    hz,add_zero,integral_sub (hb _ _) (hb _ _)]
  ring

end TruthMines.SlicingSharpness
