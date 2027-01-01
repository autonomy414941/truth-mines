module

public import TruthMines.Results.RadialProjections.Spacing

/-!
# The projected support fits the same angular profile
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
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis
open TruthMines.Zolotarev TruthMines.Zolotarev.Plates
open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {n m k p : ℕ} {x y θ : Space (n+2)} {h s L : ℝ} {i j : Index n m}

lemma Spacing.observed (hs : Spacing k m h) (ha : coord θ ≠ 0) (i : Index n m) (x : Space (n+2)) :
    ⟪x,view i h θ⟫ + (center i θ - coord θ) =
    coord θ * ((coord x-1) + h * ⟪x,focus i θ⟫ + 64 * extent k * h * level (focus i θ)) := by
  have he : 64 * extent k * h * m^2 = (1:ℝ) := by linarith [hs.budget]
  rw [focus,real_inner_smul_right,level_scale,angle_level,view,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,
    show ⟪x,e0 (n+2)⟫ = coord x from real_inner_comm ..]
  field_simp
  linear_combination -center i θ * he

lemma Spacing.range (hs : Spacing k m h) (ha : coord θ ≠ 0) (hθ : ‖θ‖ = 1)
    (i : Index n m) (b : Bool) :
    ∀ᵐ x ∂strata (n+2) 1 h k b,
      |⟪x,view i h θ⟫ + (center i θ - coord θ)| ≤
        128 * extent k * h * (1+‖focus i θ‖) := by
  have he := extent_pos k
  have hh := hs.pos
  have ht := (coord_abs θ).trans_eq hθ
  filter_upwards [hs.inside n b,hs.heights n b] with x hx hc
  rw [hs.observed ha,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ht).trans ((abs_add_le ..).trans ?_)
  refine (add_le_add (abs_add_le ..) le_rfl).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hh,abs_of_pos (by positivity : 0 < 64 * extent k * h)]
  have hi := (abs_real_inner_le_norm x (focus i θ)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  refine (add_le_add (add_le_add hc (mul_le_mul_of_nonneg_left hi hh.le))
    (mul_le_mul_of_nonneg_left (level_abs _) (by positivity))).trans ?_
  nlinarith [mul_nonneg (mul_nonneg he.le hh.le) (norm_nonneg (focus i θ))]

def observationGap (i : Index n m) (h : ℝ) (k : ℕ) (θ : Space (n+2)) (g : ℝ → ℝ) :=
  signal 1 h k (view i h θ) g (center i θ - coord θ)

lemma zero_observation (ha : coord θ = 0) (i : Index n m) (h : ℝ)
    (k : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    observationGap i h (k+1) θ g = 0 := by
  rw [observationGap,signal_succ 1 h k _ hg,view_coord,ha]
  simp

lemma Spacing.price (hp : 0 < p) (hs : Spacing (steps (n+2) p) m h)
    (ha : coord θ ≠ 0) (hθ : ‖θ‖ = 1) (i : Index n m)
    {g : ℝ → ℝ} (hg : Growth g p L) (hs' : (p:ℝ) < s) :
    |observationGap i h (steps (n+2) p) θ (parity p (transform s g))| ≤
      L * price (n+2) p * h^p * decay 0 (focus i θ) :=
  projection_price hp hs' hg hs.pos (Or.inr (response_focus ha i h)) (hs.range ha hθ i)

end TruthMines.RadialProjections
