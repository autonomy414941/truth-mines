module

public import TruthMines.Results.Zolotarev.Calibration

/-!
# A finite family with small projection costs and a large full distance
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

variable {d n m : ℕ} [NeZero d] {ι : Type} [Fintype ι] [Nonempty ι]
    {v : ι → Space d} {h H : ℝ}

def crowding (d n : ℕ) := (5:ℝ)^d * (2*(width d n+4))^d

lemma crowding_pos (d n : ℕ) : 0 < crowding d n := by
  have := width_pos d n
  unfold crowding
  positivity

lemma arrange (hv : ∀ i, Normal (v i)) (hh : 0 < h) (hm : 0 < m)
    (hb : width d n * (m*h) ≤ 1/2)
    (hs : crowding d n * (Fintype.card ι * ((m:ℝ)*h)^d / m) ≤ 1 / 2^n / 2)
    {p : ℕ} (hp : 0 < p) (hH : 0 < H) (hbell : Smooth (bell d) p H) :
    ∃ u : ι → Space d, (∀ i, ‖u i‖ ≤ 1/2) ∧ ∃ f, Smooth f p 1 ∧
      gain d n p H * h^p ≤ gap (blend v u (m*h) h n true) (blend v u (m*h) h n false) f := by
  classical
  let R := (m:ℝ)*h
  have hr : h ≤ R := le_mul_of_one_le_left hh.le (by exact_mod_cast hm)
  have ha := width_pos d n
  let B := (2*(width d n+4))^d * R^d / m
  have hB : 0 ≤ B := by unfold B R; positivity
  obtain ⟨u,hu,ho⟩ := placement (fun i => tile (v i) R h n false)
    (fun j => slab (v j) (width d n) R h) (fun _ => slab_meas ..)
    (fun _ => slab_fin _ _ _ _) hB (fun i => (hv i).fraction_le ha hh hm)
  obtain ⟨f,hf⟩ := detector (faces_inside (v := v) hu hb) (mesh_pos d hh) hbell hp
  have ht := mesh_small d hh
  refine ⟨u,hu,normalize hf hH hh (spread hv hh hr (ht.1.trans hr) ht.2 hf ho ?_)⟩
  unfold B R
  convert hs using 1
  unfold crowding
  ring

/-- All scales and direction counts satisfying the volume and width restrictions. -/
lemma family (hv : ∀ i, Normal (v i)) (hh : 0 < h) (hm : 0 < m)
    (he : ∀ i j, i ≠ j → 1 ≤ dist ((m:ℝ) • v i) ((m:ℝ) • v j)) (k : ℕ)
    (hb : width d (k+(d+1)) * (m*h) ≤ 1/2)
    (hs : crowding d (k+(d+1)) * (Fintype.card ι * ((m:ℝ)*h)^d / m) ≤
      1 / 2^(k+(d+1)) / 2)
    (hH : 0 < H) (hbell : Smooth (bell d) (k+1) H) :
    ∃ μ ν : Measure (Space d), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Inside μ 1 ∧ Inside ν 1 ∧ Projected μ ν (k+1)
        (tariff d * h^(k+1) / Fintype.card ι) ∧
        ∃ f, Smooth f (k+1) 1 ∧ gain d (k+(d+1)) (k+1) H * h^(k+1) ≤ gap μ ν f := by
  obtain ⟨u,hu,hf⟩ := arrange hv hh hm hb hs (Nat.succ_pos k) hH hbell
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hi := blend_inside hv hh (le_mul_of_one_le_left hh.le hm') hu hb
  exact ⟨_,_,blend_prob ..,blend_prob ..,hi true,hi false,blend_projected hv hh hm' he u k,hf⟩

end Plates

end TruthMines.Zolotarev
