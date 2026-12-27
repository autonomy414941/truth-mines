module

public import DirectSCC.Blueshift.Contact
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.Jacobian

/-! # A one-sided slope bound rules out singular growth of a monotone clock -/

@[expose] public noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift

open TruthMines.Results.StrongCosmicCensorship.Direct.Flow
open MeasureTheory
open scoped ENNReal NNReal

variable {A : Set ℝ} {f : ℝ → ℝ} {t : ℝ}

def finiteFromLeft (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ K : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), f t - f (t-h) ≤ K*h

lemma past_slope {C : ℝ} (hb : ∀ x ∈ A, C ≤ f x)
    (h : finiteFromLeft f t) :
    ∃ n : ℕ, ∀ s ∈ A, s ≤ t → f t - f s ≤ n * (t-s) := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp hK
  obtain ⟨n,hn⟩ := exists_nat_gt (max K ((f t - C) / δ))
  obtain ⟨hk,hn'⟩ := max_lt_iff.mp hn
  refine ⟨n,fun s hs hst => ?_⟩
  rcases hst.eq_or_lt with he|he
  · subst s; simp
  have hp := sub_pos.mpr he
  rcases lt_or_ge (t-s) δ with h₁|h₁
  · have hl := hd (show t-s ∈ Metric.ball (0:ℝ) δ ∩ Ioi (0:ℝ) from
      ⟨by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hp] using h₁,hp⟩)
    change f t - f (t-(t-s)) ≤ K*(t-s) at hl
    rw [sub_sub_cancel] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right hk.le hp.le)
  · have hg := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n)
    linarith [(div_lt_iff₀ hδ).mp hn',hb s hs]

lemma nonsingular {C : ℝ} (hf : MonotoneOn f A) (hb : ∀ x ∈ A, C ≤ f x)
    (h : ∀ t ∈ A, finiteFromLeft f t) {Z : Set ℝ} (hz : Z ⊆ A) (hZ : volume Z = 0) :
    volume (f '' Z) = 0 := by
  let S (n : ℕ) := {t ∈ Z | ∀ s ∈ A, s ≤ t → f t - f s ≤ n * (t-s)}
  have hu : f '' Z ⊆ ⋃ n, f '' S n := by
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨n,hn⟩ := past_slope hb (h _ (hz ht))
    exact mem_iUnion.mpr ⟨n,t,⟨ht,hn⟩,rfl⟩
  apply measure_mono_null hu
  apply measure_iUnion_null
  intro n
  have hd {s t : ℝ} (hs : s ∈ S n) (ht : t ∈ S n) (hst : s ≤ t) :
      dist (f t) (f s) ≤ (n:ℝ) * dist t s := by
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hf (hz hs.1) (hz ht.1) hst)),
      abs_of_nonneg (sub_nonneg.mpr hst)]
    exact ht.2 s (hz hs.1) hst
  have hl : LipschitzOnWith (n:ℝ≥0) f (S n) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
    intro t ht s hs
    rw [NNReal.coe_natCast]
    rcases le_total s t with hst|hst
    · exact hd hs ht hst
    · rw [dist_comm,dist_comm t]
      exact hd ht hs hst
  have h0 : volume (S n) = 0 := measure_mono_null (fun _ ht => ht.1) hZ
  simpa [h0] using hl.hausdorffMeasure_image_le zero_le_one

end TruthMines.Results.StrongCosmicCensorship.Direct.Blueshift
