module

public import TruthMines.Results.CriticalFourierDisk.Separated
public import TruthMines.Results.CriticalFourierDisk.Distances

/-!
# Minimum mass crossing each of the chosen thresholds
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

variable {d N i : ℕ} {p q b t : ℝ} {U : ℕ → Pair d} {c : ℕ → Space d}
  {γ : Measure (Space d × Space d)} [IsProbabilityMeasure γ]

lemma cell_mass (M : ℕ → Law d) (c : ℕ → Space d) (hi : i < N) (ht : 0 ≤ t) (q : ℝ) :
    ENNReal.ofReal (t * mass q i) ≤ mixture c M N q t (region c N i (M i)) := by
  let A := region c N i (M i)
  let F (j : ℕ) := copy (c j) (side d N) (M j)
  have he : 1 ≤ F i A := by
    rw [← measure_univ (μ := F i)]
    apply measure_mono_ae
    filter_upwards [full c (by omega : 0 < N) i (M i)] with x hx using fun _ => hx
  simp only [mixture,diracMixture,layers,Measure.add_apply,Measure.smul_apply,Measure.finsetSum_apply,
    smul_eq_mul,ENNReal.ofReal_mul ht]
  apply le_add_right
  apply mul_le_mul_right
  apply le_add_right
  refine le_trans ?_ (Finset.single_le_sum (fun j _ =>
    (show 0 ≤ ENNReal.ofReal (mass q j) * F j A from zero_le)) (mem_range.mpr hi))
  exact le_mul_of_one_le_right zero_le he

lemma crosses [NeZero d] (C : Cells c N) (H : Pattern U p (pitch b N) N) (hi : i < N)
    (ht : 0 ≤ t) (hq : 0 < q)
    (hl : γ.fst = mixture c (fun j => (U j).l) N q t)
    (hr : γ.snd = mixture c (fun j => (U j).r) N q t) :
    t * mass q i ≤ γ.real {z | distance d N p b i ≤ dist z.1 z.2} := by
  have he := cell_mass (fun j => (U j).l) c hi ht q
  have hm : MeasurableSet (region c N i (U i).l) :=
    (embedding (c i) (side_pos d C.pos)).measurableSet_image.mpr (U i).l.meas
  rw [← hl,Measure.fst_apply hm] at he
  rw [← ENNReal.toReal_ofReal (mul_nonneg ht (mass_pos_of_pos hq i).le)]
  refine ENNReal.toReal_mono (measure_ne_top γ _) ?_
  refine he.trans (measure_mono_ae ?_)
  have ha := target_full (M := fun j => (U j).r) (q := q) (t := t) c C.pos
  rw [← hr] at ha
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable ha] with z hz
  exact fun hx => away C H hi hx hz

end Examples

end TruthMines.CriticalFourierDisk
