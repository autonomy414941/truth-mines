module

public import TruthMines.Results.RadialProjections.Projections

/-!
# Testing the projective separation on one dyadic annulus
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.RadialProjections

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
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {n d k p N : ℕ} {S : Set (Space (n+2))} {f : Space (n+2) → ℝ} {a r h t H : ℝ}

def sweep (S : Set (Space (n+2))) :=
  {z | ∃ x ∈ S, ∃ u : ℝ, u ∈ Set.Icc (1:ℝ) 2 ∧ z = u • x}

lemma sweep_bound (hS : ∀ x ∈ S, ‖x‖ ≤ a) :
    ∀ z ∈ sweep S, ‖z‖ ≤ 2 * a := by
  rintro _ ⟨x,hx,u,hu,rfl⟩
  rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans hu.1)]
  exact mul_le_mul hu.2 (hS _ hx) (norm_nonneg _) (by norm_num)

lemma sweep_height (hS : ∀ x ∈ S, level x ∈ Set.Icc (1/2:ℝ) 2) :
    ∀ z ∈ sweep S, level z ∈ Set.Icc (1/2:ℝ) 4 := by
  rintro _ ⟨x,hx,u,hu,rfl⟩
  obtain ⟨hl,hh⟩ := hS x hx
  rw [level_scale]
  exact ⟨hl.trans (le_mul_of_one_le_left (by linarith) hu.1),
    (mul_le_mul hu.2 hh (by linarith) (by norm_num)).trans (by norm_num)⟩

lemma detector_range (hS : ∀ x ∈ S, level x ∈ Set.Icc (1/2:ℝ) 2)
    (hf : Detects (sweep S) r f p H) (hr : 2*r ≤ 1/4) {x : Space (n+2)}
    (hx : f x ≠ 0) : level x ∈ Set.Icc (1/4:ℝ) 5 := by
  obtain ⟨y,hy,hd⟩ := hf.near _ hx
  obtain ⟨ha,hb⟩ := sweep_height hS _ hy
  have he := abs_le.mp ((level_lip ..).trans hd)
  constructor <;> linarith

lemma sweep_away {y : Space (n+2)} (hy : avoids S a y) (ht : 0 ≤ t)
    {z : Space (n+2)} (hz : z ∈ sweep S) : a ≤ dist (t • y) z := by
  obtain ⟨x,hx,u,hu,rfl⟩ := hz
  have hu' := zero_lt_one.trans_le hu.1
  have he := hy x hx (t/u) (div_nonneg ht hu'.le)
  have he' : dist (t • y) (u • x) = u * dist x ((t/u) • y) := by
    have hN := norm_smul u (x - (t/u) • y)
    rw [Real.norm_of_nonneg hu'.le,smul_sub,smul_smul,mul_div_cancel₀ _ hu'.ne'] at hN
    rw [dist_comm,dist_eq_norm,dist_eq_norm]
    exact hN
  rw [he']
  exact he.trans (le_mul_of_one_le_left dist_nonneg hu.1)

lemma detector_miss (hf : Detects (sweep S) r f p H) (hr : 2*r < a)
    {y : Space (n+2)} (hy : avoids S a y) (ht : 0 ≤ t) :
    f =ᶠ[𝓝 (t • y)] fun _ => 0 := by
  filter_upwards [ball_mem_nhds (t • y) (sub_pos.mpr hr)] with z hz
  by_contra hn
  obtain ⟨x,hx,hd⟩ := hf.near _ hn
  have hb := (sweep_away hy ht hx).trans (dist_triangle _ z _)
  rw [dist_comm _ z] at hb
  have := mem_ball.mp hz
  linarith

end TruthMines.RadialProjections
