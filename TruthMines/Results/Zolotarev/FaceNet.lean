module

public import TruthMines.Results.Zolotarev.Plates
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TruthMines.Core.NumberTheory.Transcendence.Packing

/-!
# A separated covering of a bounded set and its local multiplicity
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

open TruthMines.Core.NumberTheory.Transcendence.Packing

variable {d : ℕ} {r : ℝ} {S : Set (Space d)} {Y : Finset (Space d)}

def Spaced (r : ℝ) (Y : Finset (Space d)) :=
  (Y : Set (Space d)).Pairwise (fun x y => r ≤ dist x y)

lemma net {A : ℝ} (hr : 0 < r) (hs : ∀ x ∈ S, ‖x‖ ≤ A) :
    ∃ Y : Finset (Space d), (Y : Set _) ⊆ S ∧ Spaced r Y ∧
      ∀ x ∈ S, ∃ y ∈ Y, dist x y ≤ r := by
  let ε : NNReal := ⟨r,hr.le⟩
  have he (T : Set (Space d)) (ht : Metric.IsSeparated ε T) :
      T.Pairwise (fun x y => r ≤ dist x y) := by
    intro x hx y hy hn
    have hu := ENNReal.toReal_mono (edist_ne_top x y) (ht hx hy hn).le
    rw [ENNReal.coe_toReal,← dist_edist] at hu
    exact hu
  have hb (T : Set (Space d)) (ht : T ⊆ S) (hu : Metric.IsSeparated ε T) :=
    ncard_le hr (le_max_left 0 A) T id 0 (fun x hx => by simpa using (hs x (ht hx)).trans (le_max_right 0 A)) (he T hu)
  have hc : packingNumber ε S ≤
      (↑⌊(1 + 2 * max 0 A / r) ^ Module.finrank ℝ (Space d)⌋₊ : ENat) := by
    simp only [packingNumber,iSup_le_iff]
    intro T ht hu
    obtain ⟨hf,hn⟩ := hb T ht hu
    rw [← hf.cast_ncard_eq]
    exact_mod_cast Nat.le_floor hn
  have htop : packingNumber ε S ≠ ⊤ := (hc.trans_lt (by simp)).ne
  let T := maximalSeparatedSet ε S
  have ht : T ⊆ S := maximalSeparatedSet_subset
  have hu : Metric.IsSeparated ε T := isSeparated_maximalSeparatedSet
  have hf := (hb T ht hu).1
  refine ⟨hf.toFinset,by simpa using ht,?_,fun x hx => ?_⟩
  · simpa [Spaced] using he T hu
  have hm := isCover_iff_subset_iUnion_closedBall.mp (isCover_maximalSeparatedSet htop) hx
  obtain ⟨y,hy,hd⟩ := Set.mem_iUnion₂.mp hm
  exact ⟨y,hf.mem_toFinset.mpr hy,mem_closedBall.mp hd⟩

lemma Spaced.local_count (hs : Spaced r Y) (hr : 0 < r) (x : Space d) :
    ((Y.filter (fun y => dist x y ≤ 2*r)).card:ℝ) ≤ 5^d := by
  let T := Y.filter (fun y => dist x y ≤ 2*r)
  have ht : (T : Set (Space d)) ⊆ (Y : Set (Space d)) :=
    fun _ hy => (mem_filter.mp hy).1
  have hc := card_le hr (by positivity : 0 ≤ 2*r) T id x
    (fun y hy => by rw [id,dist_comm]; exact (mem_filter.mp hy).2) (hs.mono ht)
  rw [finrank_euclideanSpace_fin,show 1 + 2 * (2*r) / r = (5:ℝ) by field_simp; ring] at hc
  exact hc

end Plates

end TruthMines.Zolotarev
