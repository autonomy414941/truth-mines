module

public import TruthMines.Results.Zolotarev.Patch
public import TruthMines.Results.Zolotarev.Localization
public import TruthMines.Results.WeightedFourier.Stopping

/-!
# Dyadic localization by differences of cutoffs
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier

variable {d p : ℕ} {R L H : ℝ} {f χ ψ : Space d → ℝ}

def clip (χ f : Space d → ℝ) (x : Space d) := χ x * f x

lemma Cutoff.clip_le (c : Cutoff χ p R) (f : Space d → ℝ) (x : Space d) :
    |clip χ f x| ≤ |f x| := by
  rw [clip,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (c.unit x)

lemma local_one : 1 ≤ localConstant := by
  have he : 1 ≤ Real.exp 32 := Real.one_le_exp (by norm_num)
  unfold localConstant
  linarith

lemma Anchored.clip_size (h : Anchored f p L) (c : Cutoff χ p H) (hR : 0 < R)
    (hu : H ≤ 4*R) (x : Space d) :
    |clip χ f x| ≤ localConstant^p * L * (8*R)^p / p.factorial := by
  have hn := h.nonneg
  have he := local_pos
  by_cases hx : ‖x‖ ≤ 8*R
  · refine (c.clip_le f x).trans ((h.value x).trans ?_)
    have hl := le_mul_of_one_le_left hn (one_le_pow₀ (n := p) local_one)
    gcongr
  rw [clip,c.outer x (by linarith),zero_mul,abs_zero]
  positivity

lemma Anchored.center (h : Anchored f p L) (c : Cutoff χ p (2*R)) (hR : 0 < R) :
    Local (clip χ f) p (2 * localConstant^p * L) 0 R := by
  have hs := h.localize c (by positivity)
  have he := hs.nonneg
  have hL : localConstant^p * L ≤ 2 * localConstant^p * L := by linarith
  refine ⟨⟨hs.regular,fun x => (hs.bound x).trans hL⟩,fun x => ?_,fun x hx => ?_,
    fun x hx => (not_lt.mpr (norm_nonneg x) hx).elim⟩
  · exact (h.clip_size c hR (by linarith) x).trans (by gcongr)
  simp [clip,c.outer x (by linarith)]

lemma Anchored.shell (h : Anchored f p L) (c : Cutoff χ p (2*R))
    (b : Cutoff ψ p (2*(2*R))) (hR : 0 < R) :
    Local (clip ψ f - clip χ f) p (2 * localConstant^p * L) R R := by
  have hs := (h.localize b (by positivity)).sub (h.localize c (by positivity))
  rw [show localConstant^p * L + localConstant^p * L = 2 * localConstant^p * L by ring] at hs
  refine ⟨hs,fun x => ?_,fun x hx => ?_,fun x hx y hy => ?_⟩
  · rw [Pi.sub_apply]
    exact (abs_sub _ _).trans ((add_le_add (h.clip_size b hR (by linarith) x)
      (h.clip_size c hR (by linarith) x)).trans_eq (by ring))
  · simp [clip,c.outer x (by linarith),b.outer x (by linarith)]
  have he := norm_le_norm_sub_add y x
  rw [dist_eq_norm] at hy
  simp [clip,c.inner y (by linarith),b.inner y (by linarith)]

lemma cover (d : ℕ) (hp : 0 < p) :
    ∃ χ : ℕ → Space d → ℝ, ∀ i, Cutoff (χ i) p (2*radius i) := by
  choose χ hχ using fun i => cutoff d hp (mul_pos (by norm_num : (0:ℝ) < 2) (radius_pos' i))
  exact ⟨χ,hχ⟩

end TruthMines.Zolotarev
