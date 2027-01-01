module

public import TruthMines.Results.RadialProjections.Price

/-!
# Central faces and the rays avoided by the second mixture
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

variable {n m k p : ℕ} {x y θ : Space (n+2)} {h s L : ℝ} {i j : Index n m}

def front (n m k : ℕ) (h : ℝ) : Set (Space (n+2)) :=
  {z | ∃ (i : Index n m) (x : Space (n+2)), ‖x‖ ≤ extent k ∧ coord x = 1 ∧ z = patch i h x}

def avoids {d : ℕ} (S : Set (Space d)) (r : ℝ) (y : Space d) :=
  ∀ x ∈ S, ∀ t : ℝ, 0 ≤ t → r ≤ dist x (t • y)

lemma Spacing.front_bound (hs : Spacing k m h) (hx : x ∈ front n m k h) :
    ‖x‖ ≤ size (n+2) k ∧ level x ∈ Set.Icc (1/2:ℝ) 2 := by
  obtain ⟨i,y,hy,_,rfl⟩ := hx
  exact ⟨hs.bound i hy,hs.sections i hy⟩

lemma Spacing.behind (hs : Spacing k m h) (i : Index n m) (hy : ‖y‖ ≤ extent k) :
    avoids (front n m k h) (collar (n+2) h) (-(patch i h y)) := by
  intro x hx t ht
  have hc := (hs.front_bound hx).2.1
  have hb := (hs.sections i hy).1
  refine (collar_le _ hs.pos).trans (le_trans ?_ (level_lip ..))
  rw [level_scale,show level (-(patch i h y)) = -(level (patch i h y)) by simp [level]]
  exact le_trans (by linarith [hs.tiny,mul_nonneg ht (show 0 ≤ level (patch i h y) by linarith)])
    (le_abs_self _)

lemma Spacing.ahead (hs : Spacing k m h) (j : Index n m) :
    ∀ᵐ y ∂strata (n+2) 1 h k false,
      avoids (front n m k h) (collar (n+2) h) (patch j h y) := by
  filter_upwards [hs.inside n false,hs.heights n false,
    band_coords (n+2) 1 hs.pos.le k false] with y hy hu hl
  rintro _ ⟨i,x,hx,hc,rfl⟩ t ht
  have hh : 1+h ≤ coord y := hl.1
  exact separated hs i j hx hc hy (by linarith) hu ht

variable [NeZero m] {f : Space (n+2) → ℝ}

lemma Spacing.source (hs : Spacing k m h) (p : ℕ) (hc : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hu : ∀ x ∈ front n m k h, 1 ≤ f x) :
    (1 / (2:ℝ)^k) / 2 ≤ ∫ x, f x ∂pair n m k p h true := by
  rw [hs.sym_mean _ _ hc,hs.mean _ hc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine le_add_of_le_of_nonneg ?_ (integral_nonneg (fun _ => hn _))
  rw [le_div_iff₀ (by positivity),mul_comm]
  have hi (i : Index n m) : 1 / (2:ℝ)^k ≤
      ∫ x, f (patch i h x) ∂strata (n+2) 1 h k true := by
    refine face hs.pos hs.unit k (by fun_prop) (fun _ => hn _) ?_
    intro x hx he
    rw [mul_one] at hx
    exact hu _ ⟨i,x,hx,he,rfl⟩
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => hi i)

lemma Spacing.target (hs : Spacing k m h) (p : ℕ) (hc : Continuous f)
    (hz : ∀ y, avoids (front n m k h) (collar (n+2) h) y → f y = 0) :
    (∫ y, f y ∂pair n m k p h false) = 0 := by
  rw [hs.sym_mean _ _ hc,hs.mean _ hc,hs.mean _ (by fun_prop)]
  have he (i : Index n m) : (∫ x, f (patch i h x) ∂strata (n+2) 1 h k false) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hs.ahead i] with y hy using hz _ hy
  have hf (i : Index n m) : (∫ x, f (-patch i h x) ∂strata (n+2) 1 h k (swap p false)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hs.inside n (swap p false)] with y hy using hz _ (hs.behind i hy)
  simp only [he,hf,sum_const_zero,zero_div,add_zero]

end TruthMines.RadialProjections
