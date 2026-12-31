module

public import TruthMines.Results.MixedSlicing.Split

/-!
# An angular decomposition of a smoothed discrepancy
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}
variable {f g h : ℝ → ℂ} {F G : 𝓢(Space d,ℂ)} {C D : ℝ}
variable {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable [NeZero d] {u v : Orth d → ℝ} {M N H : ℝ}

lemma smooth_difference (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a : ℝ) {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    (∫ x, smooth (bell d) f x ∂dilation μ a) - (∫ x, smooth (bell d) f x ∂dilation ν a) =
      surface d * ∫ g, difference μ ν a (filterRay d) (pack hs hf) (axis g) ∂orthHaar d := by
  rw [reconstruction _ hf hs,reconstruction _ hf hs,← mul_sub]
  rw [← integral_sub (polar_observation _ _ _).1 (polar_observation _ _ _).1]
  rfl

lemma smooth_split (hd : 2 ≤ d) :
    ∃ B C, 0 ≤ B ∧ 0 ≤ C ∧
    ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      First μ → First ν → ∀ {u v : Orth d → ℝ}, Partition μ ν u v →
      ∀ {a R L : ℝ}, 0 ≤ a → 0 < R → 0 ≤ L → ∀ {f : Space d → ℝ},
      ContDiff ℝ ∞ f → vanishes f R → (∀ y, |f y| ≤ L) →
      |(∫ x, smooth (bell d) f x ∂dilation μ a) - (∫ x, smooth (bell d) f x ∂dilation ν a)| ≤
        B * R^(d-1) * L * a * (∫ g, u g ∂orthHaar d) +
        C * a * √(∫ x, f x ^ 2) * √(∫ g, v g^2 ∂orthHaar d) := by
  obtain ⟨B,hB,hb⟩ := uniform_lip hd (filterRay d)
  obtain ⟨C,hC,hc⟩ := square_lip (by omega : 1 ≤ d) (filterRay d)
  have hS := surface_pos d
  refine ⟨surface d * B,√(surface d) * C,by positivity,by positivity,?_⟩
  intro μ ν _ _ hμ hν u v h a R L ha hR hL f hf hs hl
  let G := pack (supp hs) hf
  have hg (x) : ‖G x‖ ≤ L := by simpa only [G,pack_eq,Complex.norm_real,Real.norm_eq_abs] using hl x
  have hz (x) (hx : R < ‖x‖) : G x = 0 := by simp only [G,pack_eq,hs x hx,Complex.ofReal_zero]
  have he := split_difference (G := G) hμ hν ha h (by positivity) hC
    (fun {_} he => hb he hR hL hz hg) (fun {_} he => hc he G)
  have ht := (polar_energy G).2
  simp only [show ∀ x, G x = (f x:ℂ) by intro x; rfl,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ht
  rw [smooth_difference μ ν a hf (supp hs),abs_mul,abs_of_pos hS]
  refine (mul_le_mul_of_nonneg_left he hS.le).trans_eq ?_
  rw [ht,Real.sqrt_mul hS.le]
  have hr := Real.sq_sqrt hS.le
  linear_combination -(C * a * √(∫ g, rayEnergy (d-1) (𝓕 G) (axis g) ∂orthHaar d) *
      √(∫ g, v g^2 ∂orthHaar d)) * hr

end TruthMines.MixedSlicing
