/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.PermuteMeasure
public import TruthMines.Results.TripleProductBasic.Slice

/-!
# Integration of a symmetric section

Use the full product measure to justify linearity under the
iterated integrals, also estimating absolute integrals.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

variable (χ : Scale v) (x : Base) (p : ℤ) (A : Weights)

private def wave (f : Section v) (a : Variables v) :=
  onChart v f x a.2 * oscillator v χ x p a.1 a.2.1 a.2.2.1 a.2.2.2

private lemma wave_integrable {f : Section v} (hs : supported v f) (hm : smooth v f) :
    Integrable (wave χ x p f) (localMeasures v) := by
  have hc : Continuous (onChart v f x) := (hm x).continuous
  have ht := slice_compact x hs
  let j (a : Variables v) := oscillator v χ x p a.1 a.2.1 a.2.2.1 a.2.2.2
  have hj : Continuous j := by
    have hz : Continuous (fun a : Variables v => a.1.val.val) :=
      Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst)
    exact (phase_continuous v χ).comp ((continuous_const.mul hz).mul
      ((joint_continuous v x).comp continuous_snd))
  let : SecondCountableTopology (Angular v) :=
    (Units.isEmbedding_val₀.comp (Topology.IsEmbedding.subtypeVal
      (p := fun u => u ∈ Place.subgroup (Place.fin v)))).secondCountableTopology
  unfold localMeasures volume tensorHaar angularHaar angles
  apply ((hc.comp continuous_snd).mul hj).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro ((isCompact_univ (X := Angular v)).prod ht.isCompact)
  intro a ha
  have hn : a.2 ∉ tsupport (onChart v f x) := fun h => ha ⟨Set.mem_univ _,h⟩
  change onChart v f x a.2 * j a = 0
  rw [image_eq_zero_of_notMem_tsupport hn,zero_mul]

private lemma wave_value {f : Section v} (hi : Integrable (wave χ x p f) (localMeasures v)) :
    (∫ a, wave χ x p f a ∂localMeasures v) = orbital v χ f x p :=
  shift_integral (fun z w y d => f x w y d * oscillator v χ x p z w y d)
    0 hi (fun _ => by rw [add_zero]; rfl)

public lemma average_orbital :
    orbital v χ (average (basic v) A) x p =
      (6 : ℂ)⁻¹ * ∑ s : Perm, orbital v χ (basic v (A.permute s)) (x.permute s) p := by
  let g (s : Perm) := pull s (basic v (A.permute s))
  have hi (s : Perm) : Integrable (wave χ x p (g s)) (localMeasures v) :=
    wave_integrable χ x p (pull_supported s (basic_support v _)) (pull_smooth s (basic_smooth v _))
  have ha := wave_integrable χ x p (average_supported A (basic_support v))
    (average_smooth A (basic_smooth v))
  have he (a : Variables v) : wave χ x p (average (basic v) A) a =
      (6 : ℂ)⁻¹ * ∑ s, wave χ x p (g s) a := by
    simp only [wave,onChart,average,g,mul_assoc,sum_mul]
  rw [← wave_value χ x p ha]
  simp_rw [he]
  rw [integral_const_mul,integral_finsetSum _ (fun s _ => hi s)]
  apply congrArg ((6 : ℂ)⁻¹ * ·)
  exact sum_congr rfl fun s _ => (wave_value χ x p (hi s)).trans (pull_orbital s x p _ χ)

public lemma average_norm :
    fiberNorm v (average (basic v) A) x ≤
      (6 : ℝ)⁻¹ * ∑ s : Perm, fiberNorm v (basic v (A.permute s)) (x.permute s) := by
  let g (s : Perm) := pull s (basic v (A.permute s))
  have hi (s : Perm) : Integrable (fun a => ‖onChart v (g s) x a‖) (volume v) :=
    (slice_integrable x (pull_supported s (basic_support v _))
      (pull_smooth s (basic_smooth v _))).norm
  have ha := (slice_integrable x (average_supported A (basic_support v))
    (average_smooth A (basic_smooth v))).norm
  refine (integral_mono ha ((integrable_finsetSum univ (fun s _ => hi s)).const_mul (6 : ℝ)⁻¹)
    (fun _ => norm_average A (basic v) x _ _ _)).trans ?_
  rw [integral_const_mul,integral_finsetSum _ (fun s _ => hi s)]
  exact le_of_eq (congrArg ((6 : ℝ)⁻¹ * ·) (sum_congr rfl fun s _ => pull_norm s x _))

end TruthMines.Results.TripleProductBasic
