module

public import TruthMines.Core.Analysis.TransportDual.DiracMixture
public import TruthMines.Core.Analysis.TransportDual.DyadicLayers
public import TruthMines.Results.CriticalFourierDisk.Allocation

/-!
# Scale and translate a measure inside each cell
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.SlicingSharpness hiding noise
open TruthMines.WeightedFourier
open Finset

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp
open TruthMines.FourierCritical

namespace Examples

variable {d N : ℕ} {L q t : ℝ} {c : ℕ → Space d} {M : ℕ → Law d}

def place (v : Space d) (L : ℝ) (x : Space d) := L • x + v

@[fun_prop] lemma measurable_place (v : Space d) (L : ℝ) : Measurable (place v L) := by
  unfold place
  fun_prop

lemma embedding (v : Space d) (hL : 0 < L) : MeasurableEmbedding (place v L) := by
  refine (measurable_place v L).measurableEmbedding (fun x y h => ?_)
  have he := add_right_cancel (show L • x + v = L • y + v from h)
  simpa only [inv_smul_smul₀ hL.ne'] using congrArg (fun z => L⁻¹ • z) he

def copy (v : Space d) (L : ℝ) (P : Law d) := P.μ.map (place v L)

instance copy_prob (v : Space d) (L : ℝ) (P : Law d) : IsProbabilityMeasure (copy v L P) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_place v L).aemeasurable).mpr inferInstance

lemma copy_char (v : Space d) (L : ℝ) (P : Law d) (ξ : Space d) :
    charFun (copy v L P) ξ =
      charFun P.μ (L • ξ) * Complex.exp (↑⟪v,ξ⟫ * Complex.I) := by
  rw [← charFun_map_smul,← charFun_map_add_const,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma copy_error (v : Space d) (L : ℝ) (U : Pair d) (ξ : Space d) :
    ‖charFun (copy v L U.l) ξ - charFun (copy v L U.r) ξ‖ = ‖U.diff (L • ξ)‖ := by
  rw [copy_char,copy_char,← sub_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  rfl

lemma place_dist (v : Space d) (hL : 0 < L) {x : Space d} (hx : ‖x‖ ≤ 1) :
    dist (place v L x) v ≤ L := by
  rw [place,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hL.le]
  exact mul_le_of_le_one_right hL.le hx

def mixture (c : ℕ → Space d) (M : ℕ → Law d) (N : ℕ) (q t : ℝ) :=
  diracMixture (layers (fun i => copy (c i) (side d N) (M i)) q N) t

lemma mixture_prob (c : ℕ → Space d) (M : ℕ → Law d) (N : ℕ)
    (hq : 0 < q) (ht : t ∈ Icc (0:ℝ) 1) : IsProbabilityMeasure (mixture c M N q t) := by
  have := layers_prob (fun i => copy (c i) (side d N) (M i)) hq N
  exact diracMixture_prob ht

variable (C : Cells c N) (H : FourierCritical.Examples.Bounded M N)

include C H

lemma copy_inside (i : ℕ) (hi : i < N) : Inside (copy (c i) (side d N) (M i)) 1 := by
  apply (embedding (c i) (side_pos d C.pos)).ae_map_iff.mpr
  filter_upwards [(M i).full] with x hx
  have he := place_dist (c i) (side_pos d C.pos) (H i hi x hx)
  have hu := dist_triangle (place (c i) (side d N) x) (c i) 0
  rw [dist_zero_right,dist_zero_right] at hu
  linarith [C.small i hi,side_le d C.pos]

lemma mixture_inside : Inside (mixture c M N q t) 1 :=
  diracMixture_ae_norm_le (ae_layers _ (by simp) (copy_inside C H)) zero_le_one

end Examples

end TruthMines.CriticalFourierDisk
