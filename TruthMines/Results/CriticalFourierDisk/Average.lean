module

public import TruthMines.Results.CriticalFourierDisk.Aperture

/-!
# Passing the squared norm bound through compact averages
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.SlicingSharpness hiding band level
open TruthMines.WeightedFourier
open Finset

variable {d : ℕ} {R B : ℝ} {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {ρ : Measure Y} [IsProbabilityMeasure ρ]

lemma square_mean {f : Y → ℝ} (hc : Continuous f) :
    (∫ y, f y ∂ρ)^2 ≤ ∫ y, f y ^ 2 ∂ρ := by
  let c := ∫ y, f y ∂ρ
  have he := integral_mono (μ := ρ) (f := fun y => 2 * c * f y - c^2) (g := fun y => f y ^ 2)
    (compact_int (by fun_prop)) (compact_int (by fun_prop))
    (fun y => by nlinarith [sq_nonneg (f y - c)])
  rw [integral_sub ((compact_int hc).const_mul _) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at he
  unfold c at he
  linarith

lemma average_square [SecondCountableTopology Y] [T2Space Y] {f : Space d → Y → ℝ} (hc : Continuous (Function.uncurry f))
    (hv : ∀ y, vanishes (fun x => f x y) R)
    (h : ∀ y, (∫ x, f x y ^ 2) ≤ B) :
    (∫ x, (∫ y, f x y ∂ρ)^2) ≤ B := by
  have hh (x : Space d) : Continuous (f x) := hc.comp (continuous_const.prodMk continuous_id)
  have ht := average_cont (μ := ρ) hc
  have hs : vanishes (fun x => (∫ y, f x y ∂ρ)^2) R := by
    intro x hx
    simp [show ∀ y, f x y = 0 from fun y => hv y x hx]
  have hi := (ht.pow 2).integrable_of_hasCompactSupport (μ := volume) (supp hs)
  have hg : Integrable (Function.uncurry fun x y => f x y ^ 2) (volume.prod ρ) := by
    refine (hc.pow 2).integrable_of_hasCompactSupport ?_
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : Space d) R).prod (isCompact_univ (X := Y)))
    rintro ⟨x,y⟩ hxy
    refine ⟨mem_closedBall_zero_iff.mpr (le_of_not_gt fun hx => hxy ?_),mem_univ _⟩
    change f x y ^ 2 = 0
    rw [show f x y = 0 from hv y x hx]
    norm_num
  refine (integral_mono hi hg.integral_prod_left (fun x => square_mean (hh x))).trans ?_
  simp only [Function.uncurry_apply_pair]
  rw [integral_integral_swap hg]
  simpa only [integral_const,probReal_univ,one_smul] using!
    (integral_mono hg.integral_prod_right (integrable_const B) h)

end TruthMines.CriticalFourierDisk
