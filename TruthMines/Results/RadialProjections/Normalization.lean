module

public import TruthMines.Results.RadialProjections.Witness

/-!
# Normalizing the multiscale witness in the full dimension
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

open TruthMines.CramerWold.Sharp

variable {n m k p N : ℕ} {f : Space (n+2) → ℝ} {a r h s t H : ℝ}
variable [NeZero m]

def detectorCost (d p : ℕ) (H : ℝ) :=
  5 * (5:ℝ)^d * H * (16 * (1+√d))^p

def proceeds (d p : ℕ) (H : ℝ) :=
  (1/(2:ℝ)^(steps d p)/2) / ((2:ℝ)^p * 2 * detectorCost d p H)

lemma proceeds_pos (d p : ℕ) (hH : 0 < H) : 0 < proceeds d p H := by
  unfold proceeds detectorCost
  positivity

lemma Spacing.witness (hs : Spacing (steps (n+2) p) m h)
    (ht : 0 < t) (hp : 0 < p) (hps : (p:ℝ) < s)
    (hH : 0 < H) (hb : Smooth (bell (n+2)) p H) :
    ∃ g, Smooth g p 1 ∧ Flat (sample n m p h s t false) g p ∧
      Integrable g (sample n m p h s t true) ∧ proceeds (n+2) p H * h^p * t^p * (s/(s-p)) ≤
      gap (sample n m p h s t true) (sample n m p h s t false) g := by
  let k := steps (n+2) p
  let S := front n m k h
  let r := collar (n+2) h / 4
  have hh := hs.pos
  have hr := collar_pos (n+2) hh
  have hd : 2*r < collar (n+2) h := by unfold r; linarith
  have htiny : 2*r ≤ 1/4 := hd.le.trans ((collar_le _ hh).trans (by linarith [hs.tiny]))
  have hS (x) (hx : x ∈ S) := hs.front_bound hx
  obtain ⟨f,hf⟩ := detector (sweep_bound (fun x hx => (hS x hx).1))
    (show 0 < r by unfold r; positivity) hb hp
  obtain ⟨N,hN⟩ := half_moment hp hps
  have he := ladder_smooth (fun x hx => (hS x hx).2) hf htiny ht hp N
  have hw := hs.read_sample hf hd ht hp hps he.regular.continuous hN
  let b := detectorCost (n+2) p H
  have hb' : 0 < b := by unfold b detectorCost; positivity
  let c := h^p / b
  have hc : 0 < c := by unfold c; positivity
  have hg : Smooth (c • ladder f p t N) p 1 := by
    refine ⟨he.regular.const_smul c,fun x => ?_⟩
    rw [iteratedFDeriv_const_smul_apply (he.regular.of_le (by simp)).contDiffAt,
      norm_smul,Real.norm_of_nonneg hc.le]
    refine (mul_le_mul_of_nonneg_left (he.bound x) hc.le).trans_eq ?_
    have hr' : 2*r = h / (16 * (1+√(n+2:ℕ))) := by
      unfold r collar
      field_simp
      ring
    rw [hr',div_pow]
    unfold c b detectorCost
    field_simp
  have hs' := one_lt_shape hp hps
  have := sample_prob (m := m) n p h t hs' true
  refine ⟨_,hg,hs.right_flat hf hd ht hs' hg,(ladder_integrable hf ht N _).const_mul c,?_⟩
  have hv (μ ν : Measure (Space (n+2))) (u : Space (n+2) → ℝ) :
      gap μ ν (c • u) = c * gap μ ν u := by
    simp only [gap,Pi.smul_apply,smul_eq_mul,integral_const_mul,mul_sub]
  rw [hv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw hc.le)
  unfold proceeds c b
  rw [div_pow]
  exact le_of_eq (by ring)

end TruthMines.RadialProjections
