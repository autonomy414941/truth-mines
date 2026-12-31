module

public import TruthMines.Results.AngularMoments.Arrays

/-!
# Separation of the two fan measures at the prescribed spacing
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
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.MixedSlicing
open scoped ContDiff

namespace Fan

open TruthMines.Core.Analysis.FourierTransport.Sharp TruthMines.SlicingSharpness
open TruthMines.Core.Analysis.RadialDecay
open TruthMines.Core.Probability.ProbabilityMixtures

variable {d n i j k M : ℕ} [NeZero d] {h t s c : ℝ}

namespace Frame

variable (f : Frame d) [NeZero M] (hh : 0 < h) (hu : h ≤ 1)
    (hz : ∀ i : Fin M, (i.val:ℝ)*h ≤ 1)

lemma place_size (ht : t ∈ Icc (0:ℝ) 1) {x : Space d} (hx : ‖x‖ ≤ extent k) :
    ‖f.place k t x‖ ≤ 1 := by
  rw [place,norm_smul,Real.norm_of_nonneg (shrink_pos _).le,shrink,
    inv_mul_le_iff₀ (add_pos (pitch_pos _) (extent_pos _)),mul_one]
  exact f.tray_size ht hx

include hh hu hz

omit [NeZero M] in
lemma sample_inside (k : ℕ) (b : Bool) (i : Fin M) :
    Inside (f.sample k h (i.val*h) b) 1 := by
  filter_upwards [f.slab_full k hh hu (i.val*h) b] with y hy
  have he := f.place_size (show (i.val:ℝ)*h ∈ Icc (0:ℝ) 1 from ⟨by positivity,hz i⟩)
    (show ‖f.revertPlace k (i.val*h) y‖ ≤ extent k from hy.2)
  rwa [redoPlace] at he

lemma array_inside (k : ℕ) (b : Bool) :
    ∀ x ∈ (f.array M k hh hu b).region, ‖x‖ ≤ 1 := by
  intro x hx
  obtain ⟨i,y,_,he,rfl⟩ := f.array_cases hx
  exact f.place_size ⟨by positivity,hz i⟩ he

lemma array_apart (k : ℕ) :
    ∀ x ∈ (f.array M k hh hu true).region, ∀ y ∈ (f.array M k hh hu false).region,
      shrink k * h ≤ dist x y := by
  intro x hx0 y hy0
  obtain ⟨i,x,hx,he,rfl⟩ := f.array_cases hx0
  obtain ⟨j,y,hy,hg,rfl⟩ := f.array_cases hy0
  rw [place,place,dist_smul₀,Real.norm_of_nonneg (shrink_pos k).le]
  apply mul_le_mul_of_nonneg_left _ (shrink_pos k).le
  have hr (l : Fin M) : (l.val:ℝ)*h ∈ Icc (0:ℝ) 1 := ⟨by positivity,hz l⟩
  by_cases hn : i = j
  · subst j
    rw [tray,tray,dist_add_right,LinearIsometryEquiv.dist_map]
    exact opposite hh hx hy
  rcases le_abs.mp (steps hh (show i.val ≠ j.val from fun he => hn (Fin.ext he))) with hl|hl
  · exact f.tray_gap (hr j) (hr i) hh hl hx hy hg
  rw [dist_comm]
  exact f.tray_gap (hr i) (hr j) hh (by linarith) hy hx he

def pair (M : ℕ) [NeZero M] (k : ℕ) (hh : 0 < h) (hu : h ≤ 1) : Pair d :=
  ⟨f.array M k hh hu true,f.array M k hh hu false⟩

lemma positioned (k : ℕ) : Placed (f.pair M k hh hu) (shrink k * h) :=
  ⟨f.array_inside hh hu hz k true,f.array_inside hh hu hz k false,
    f.array_apart hh hu hz k⟩

end Frame

end Fan

end TruthMines.AngularMoments
