module

public import TruthMines.Results.AngularMoments.Trays
public import TruthMines.Results.AngularMoments.Aperture
public import TruthMines.Results.Zolotarev.Averaging
public import TruthMines.Core.Analysis.TransportDual.Fourier.Mesh

/-!
# Uniform mixtures of translated rotations with specified carriers
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open TruthMines.MixedSlicing
open scoped ContDiff

namespace Fan

open TruthMines.Core.Analysis.FourierTransport.Sharp TruthMines.SlicingSharpness
open TruthMines.Core.Analysis.RadialDecay
open TruthMines.Core.Probability.ProbabilityMixtures

variable {d n i j k M : ℕ} [NeZero d] {h t s c : ℝ}

open TruthMines.Zolotarev.Plates (mix mix_integral)

namespace Frame

variable (f : Frame d)

def place (k : ℕ) (t : ℝ) (x : Space d) := shrink k • f.tray k t x

def revertPlace (k : ℕ) (t : ℝ) (y : Space d) :=
  turn (f.rotation t) ((shrink k)⁻¹ • y - (pitch k*t) • e0 d)

@[fun_prop] lemma place_cont (k : ℕ) (t : ℝ) : Continuous (f.place k t) := by
  unfold place tray
  fun_prop

@[fun_prop] lemma revertPlace_cont (k : ℕ) (t : ℝ) : Continuous (f.revertPlace k t) := by
  unfold revertPlace
  fun_prop

lemma undoPlace (k : ℕ) (t : ℝ) (x : Space d) :
    f.revertPlace k t (f.place k t x) = x := by
  rw [place,revertPlace,inv_smul_smul₀ (shrink_pos k).ne',tray,add_sub_cancel_right,turn_back]

lemma redoPlace (k : ℕ) (t : ℝ) (y : Space d) :
    f.place k t (f.revertPlace k t y) = y := by
  rw [place,tray,revertPlace,back_turn,sub_add_cancel,smul_inv_smul₀ (shrink_pos k).ne']

def sample (k : ℕ) (h t : ℝ) (b : Bool) :=
  (band d 1 h k b).map (f.place k t)

instance sample_prob (k : ℕ) (h t : ℝ) (b : Bool) :
    IsProbabilityMeasure (f.sample k h t b) :=
  ⟨by rw [sample,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ,measure_univ]⟩

def slab (k : ℕ) (h t : ℝ) (b : Bool) :=
  f.revertPlace k t ⁻¹' {x | onLayer h k b x ∧ ‖x‖ ≤ extent k}

lemma slab_meas (k : ℕ) (h t : ℝ) (b : Bool) : MeasurableSet (f.slab k h t b) :=
  ((layer_meas d h k b).inter (measurableSet_le (f := fun x : Space d => ‖x‖) (g := fun _ => extent k) (by fun_prop) measurable_const)).preimage
    (f.revertPlace_cont k t).measurable

lemma slab_full (k : ℕ) (hh : 0 < h) (hu : h ≤ 1) (t : ℝ) (b : Bool) :
    ∀ᵐ y ∂f.sample k h t b, y ∈ f.slab k h t b := by
  apply (ae_map_iff (f.place_cont k t).aemeasurable (f.slab_meas k h t b)).mpr
  filter_upwards [band_parity d h k b,band_inside d 1 h k b] with x hx he
  rw [abs_one,abs_of_pos hh,max_eq_left hu,mul_one] at he
  change f.revertPlace k t (f.place k t x) ∈ {x | onLayer h k b x ∧ ‖x‖ ≤ extent k}
  rw [undoPlace]
  exact ⟨hx,he⟩

def carrier (M k : ℕ) (h : ℝ) (b : Bool) :=
  ⋃ i : Fin M, f.slab k h (i.val*h) b

def array (M : ℕ) [NeZero M] (k : ℕ) (hh : 0 < h) (hu : h ≤ 1) (b : Bool) :
    Law d where
  μ := mix (0 : Fin M → Space d) (fun i => f.sample k h (i.val*h) b)
  prob := by infer_instance
  region := f.carrier M k h b
  meas := MeasurableSet.iUnion fun _ => f.slab_meas ..
  full := by
    apply Measure.ae_smul_measure
    rw [ae_finsetSum_measure_iff]
    intro i _
    simp only [Pi.zero_apply,add_zero,Measure.map_id']
    filter_upwards [f.slab_full k hh hu (i.val*h) b] with y hy
    exact mem_iUnion.mpr ⟨i,hy⟩

lemma array_cases [NeZero M] {hh : 0 < h} {hu : h ≤ 1} {b : Bool} {y : Space d}
    (hy : y ∈ (f.array M k hh hu b).region) :
    ∃ (i : Fin M) (x : Space d), onLayer h k b x ∧ ‖x‖ ≤ extent k ∧
      y = f.place k (i.val*h) x := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show y ∈ f.carrier M k h b from hy)
  exact ⟨i,_,hi.1,hi.2,(f.redoPlace k _ y).symm⟩

end Frame

end Fan

end TruthMines.AngularMoments
