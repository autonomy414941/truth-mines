module

public import TruthMines.Core.Analysis.TransportDual.DyadicLayers
public import TruthMines.Results.SlicingSharpness.Parameters

/-!
# Mixing bands on dyadically separated radii
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

variable {d m N i : ℕ} [NeZero d] {q : ℝ}

def component (d : ℕ) [NeZero d] (m : ℕ) (q : ℝ) (N i : ℕ) (b : Bool) :=
  band d (radius i) (spacing m q N i) (2*m) b

def pile (d : ℕ) [NeZero d] (m : ℕ) (q : ℝ) (N : ℕ) (b : Bool) :=
  layers (fun i => component d m q N i b) q N

instance component_prob (d : ℕ) [NeZero d] (m : ℕ) (q : ℝ) (N i : ℕ) (b : Bool) :
    IsProbabilityMeasure (component d m q N i b) := by unfold component; infer_instance

lemma pile_prob (d : ℕ) [NeZero d] (m : ℕ) (hq : 1 < q) (N : ℕ) (b : Bool) :
    IsProbabilityMeasure (pile d m q N b) := by
  exact layers_prob _ (zero_lt_one.trans hq) N

lemma ae_pile {p : Space d → Prop} {b : Bool} (h0 : p 0)
    (h : ∀ i < N, ∀ᵐ x ∂component d m q N i b, p x) :
    ∀ᵐ x ∂pile d m q N b, p x := by
  exact ae_layers _ h0 h

lemma component_inside (d : ℕ) [NeZero d] (m : ℕ) (hq : 1 < q) (hi : i < N) (b : Bool) :
    Inside (component d m q N i b) (extent (2*m) * radius i) := by
  have he : max |radius i| |spacing m q N i| = radius i := by
    rw [abs_of_pos (radius_pos' _),abs_of_pos (spacing_pos ..)]
    exact max_eq_left (by linarith [spacing_small m hq hi,radius_pos' i])
  simpa only [he,component] using band_inside d (radius i) (spacing m q N i) (2*m) b

lemma pile_inside (d : ℕ) [NeZero d] (m : ℕ) (hq : 1 < q) (N : ℕ) (b : Bool) :
    Inside (pile d m q N b) (extent (2*m) * radius N) := by
  exact layers_inside _ (extent_pos _).le (fun _ hi => component_inside d m hq hi b)

lemma pile_integral (m N : ℕ) (hq : 1 < q) (b : Bool) {f : Space d → ℝ} (hf : Continuous f) :
    (∫ x, f x ∂pile d m q N b) =
      (∑ i ∈ Finset.range N, mass q i * ∫ x, f x ∂component d m q N i b) + residue q N * f 0 := by
  simpa only [smul_eq_mul,pile] using layers_integral (fun i => component d m q N i b)
    (N := N) (zero_lt_one.trans hq) (fun _ hi => (component_inside d m hq hi b).int hf)

lemma pile_real (m N : ℕ) (hq : 1 < q) (b : Bool) (s : Set (Space d)) (h : 0 ∉ s) :
    (pile d m q N b).real s =
      ∑ i ∈ Finset.range N, mass q i * (component d m q N i b).real s := by
  exact layers_real (fun i => component d m q N i b) N (zero_lt_one.trans hq) s h

end TruthMines.SlicingSharpness
