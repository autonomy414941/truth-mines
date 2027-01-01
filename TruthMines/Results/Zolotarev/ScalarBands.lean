module

public import TruthMines.Results.Zolotarev.OrderLower
public import TruthMines.Results.SlicingSharpness.Bands

/-!
# One-dimensional tests of the parallel layers
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

namespace Plates

open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d : ℕ} {u : Space d} {g : ℝ → ℝ} {μ ν : Measure (Space d)}
    {A B : ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def read (μ : Measure (Space d)) (u : Space d) (g : ℝ → ℝ) (t : ℝ) :=
  ∫ x, g (⟪x,u⟫ + t) ∂μ

lemma read_cont (hμ : Inside μ A) (u : Space d) (hg : Continuous g) :
    Continuous (read μ u g) := by
  have h : ∀ᵐ x ∂μ, x ∈ closedBall (0:Space d) A := by simpa [Inside] using hμ
  have hc := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun (t:ℝ) x => g (⟪x,u⟫ + t)) (by unfold Function.uncurry; fun_prop)
    (isCompact_closedBall (0:Space d) A)
  rw [Measure.restrict_eq_self_of_ae_mem h] at hc
  exact hc

lemma read_half (hμ : Inside μ A) (hν : Inside ν B) (u : Space d)
    (hg : Continuous g) (t : ℝ) :
    read (half μ ν) u g t = (read μ u g t + read ν u g t)/2 :=
  half_integral_of_integrable (hμ.int (by fun_prop)) (hν.int (by fun_prop))

variable [NeZero d] {R h : ℝ}

lemma read_cloud (hμ : Inside μ A) (R a : ℝ) (u : Space d) (hg : Continuous g) (t : ℝ) :
    read (cloud R a μ) u g t =
      ∫ z, read μ u g (t + ⟪lateral R z,u⟫ + a*coord u) ∂jitter d := by
  unfold read
  rw [cloud_integral hμ R a (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae (ae_of_all _ fun x => ?_))
  dsimp only
  congr 1
  simp only [inner_add_left,along,real_inner_smul_left,coord]
  ring

def signal (R h : ℝ) (k : ℕ) (u : Space d) (g : ℝ → ℝ) (t : ℝ) :=
  read (strata d R h k true) u g t - read (strata d R h k false) u g t

lemma signal_cont (R h : ℝ) (k : ℕ) (u : Space d) (hg : Continuous g) :
    Continuous (signal R h k u g) :=
  (read_cont (band_inside ..) u hg).sub (read_cont (band_inside ..) u hg)

lemma signal_succ (R h : ℝ) (k : ℕ) (u : Space d) (hg : Continuous g) (t : ℝ) :
    signal R h (k+1) u g t =
      ((∫ z, signal R h k u g (t + ⟪lateral R z,u⟫) ∂jitter d) -
       ∫ z, signal R h k u g (t + ⟪lateral R z,u⟫ + h*coord u) ∂jitter d)/2 := by
  have ha (b : Bool) := band_inside d R h k b
  have hb (b : Bool) (a : ℝ) :
      Integrable (fun z => read (strata d R h k b) u g
        (t + ⟪lateral R z,u⟫ + a * coord u)) (jitter d) :=
    Inside.int (noise_norm d) ((read_cont (ha b) u hg).comp (by fun_prop))
  have hz (b : Bool) :
      Integrable (fun z => read (strata d R h k b) u g
        (t + ⟪lateral R z,u⟫)) (jitter d) := by simpa using hb b 0
  simp only [signal,strata,Bool.not_false,Bool.not_true,
    read_half (inside_cloud (ha _) R 0) (inside_cloud (ha _) R h) u hg,read_cloud (ha _) _ _ u hg,
    zero_mul,add_zero,integral_sub (hb _ _) (hb _ _),integral_sub (hz _) (hz _)]
  ring

end Plates

end TruthMines.Zolotarev
