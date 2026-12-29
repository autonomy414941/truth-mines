/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Projected
public import TruthMines.Results.TripleProductBasic.ProjectedZeta

/-!
# The exact full period of the symmetric section
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

/-!
## Integration of a symmetric section

Use the full product measure to justify linearity under the
iterated integrals, also estimating absolute integrals.
-/

section

open MeasureTheory Finset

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
    orbital v χ (average (balanced v) A) x p =
      (6 : ℂ)⁻¹ * ∑ s : Perm, orbital v χ (balanced v (A.permute s)) (x.permute s) p := by
  let g (s : Perm) := pull s (balanced v (A.permute s))
  have hi (s : Perm) : Integrable (wave χ x p (g s)) (localMeasures v) :=
    wave_integrable χ x p (pull_supported s (balanced_support v _)) (pull_smooth s (balanced_smooth v _))
  have ha := wave_integrable χ x p (average_supported A (balanced_support v))
    (average_smooth A (balanced_smooth v))
  have he (a : Variables v) : wave χ x p (average (balanced v) A) a =
      (6 : ℂ)⁻¹ * ∑ s, wave χ x p (g s) a := by
    simp only [wave,onChart,average,g,mul_assoc,sum_mul]
  rw [← wave_value χ x p ha]
  simp_rw [he]
  rw [integral_const_mul,integral_finsetSum _ (fun s _ => hi s)]
  apply congrArg ((6 : ℂ)⁻¹ * ·)
  exact sum_congr rfl fun s _ => (wave_value χ x p (hi s)).trans (pull_orbital s x p _ χ)

public lemma average_norm :
    fiberNorm v (average (balanced v) A) x ≤
      (6 : ℝ)⁻¹ * ∑ s : Perm, fiberNorm v (balanced v (A.permute s)) (x.permute s) := by
  let g (s : Perm) := pull s (balanced v (A.permute s))
  have hi (s : Perm) : Integrable (fun a => ‖onChart v (g s) x a‖) (volume v) :=
    (slice_integrable x (pull_supported s (balanced_support v _))
      (pull_smooth s (balanced_smooth v _))).norm
  have ha := (slice_integrable x (average_supported A (balanced_support v))
    (average_smooth A (balanced_smooth v))).norm
  refine (integral_mono ha ((integrable_finsetSum univ (fun s _ => hi s)).const_mul (6 : ℝ)⁻¹)
    (fun _ => norm_average A (balanced v) x _ _ _)).trans ?_
  rw [integral_const_mul,integral_finsetSum _ (fun s _ => hi s)]
  exact le_of_eq (congrArg ((6 : ℝ)⁻¹ * ·) (sum_congr rfl fun s _ => pull_norm s x _))

end

/-!
## Evaluation and absolute summability after averaging
-/

section

open MeasureTheory Finset

variable {v}

variable {χ : Scale v} {P : Parameters} {α : Satake} {W : Functions v}
  (v) (A : Weights) (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹) (hw : unramified v χ α W)

private lemma term (t : Base × ℤ) :
    zeta v χ (average (balanced v) A) P α W t =
      (6 : ℂ)⁻¹ * ∑ s : Perm, zeta v χ (balanced v (A.permute s))
        (P.permute s) (α ∘ s) (W ∘ s) (permuteShells s t) := by
  simp only [zeta,average_orbital,permuteShells,Equiv.coe_fn_mk,permute_weight]
  rw [mul_left_comm,mul_sum]

include hD hw

public lemma symmetric_sum (hc : P.cone (rootQ v)) :
    HasSum (zeta v χ (average (balanced v) A) P α W) (P.euler (rootQ v) A * ∏ i, W i 1) := by
  let M := P.euler (rootQ v) A * ∏ i, W i 1
  let g (s : Perm) (t : Base × ℤ) := zeta v χ (balanced v (A.permute s))
    (P.permute s) (α ∘ s) (W ∘ s) (permuteShells s t)
  have h (s : Perm) : HasSum (g s) M := by
    have hs := Fourier.Canonical.large_sum (A.permute s)
      (α := α ∘ s) (W := W ∘ s) (ξ := χ) (fun i => hD (s i)) (fun i => hw (s i))
      (Parameters.permute_cone s hc)
    have he : (∏ i, (W ∘ s) i 1) = ∏ i, W i 1 := Equiv.prod_comp s (fun i => W i 1)
    rw [Parameters.permute_euler,he] at hs
    exact (permuteShells s).hasSum_iff.mpr hs
  have ha := (hasSum_sum (s := univ) (f := g) (fun i _ => h i)).mul_left (6 : ℂ)⁻¹
  rw [sum_const,card_univ,perm_card,nsmul_eq_mul,Nat.cast_ofNat,
    inv_mul_cancel_left₀ (by norm_num)] at ha
  exact ha.congr_fun (fun t => term v A t)

public lemma symmetric_absolute (hc : P.integralCone (rootQ v)) :
    absolute v (average (balanced v) A) P α W := by
  let g (s : Perm) (t : Base × ℤ) :=
    ‖weight v P α W t.1 t.2‖ * fiberNorm v (balanced v (A.permute s)) (t.1.permute s)
  have h (s : Perm) : Summable (g s) := by
    have hs := Fourier.Canonical.small_absolute (A.permute s)
      (α := α ∘ s) (W := W ∘ s) (ξ := χ) (fun i => hD (s i)) (fun i => hw (s i))
      (Parameters.permute_integralCone s hc)
    change absolute v (balanced v (A.permute s)) (P.permute s) (α ∘ s) (W ∘ s) at hs
    unfold absolute at hs
    have he := ((permuteShells s).summable_iff.mpr hs)
    refine he.congr fun t => ?_
    rw [Function.comp_apply]
    simp only [permuteShells,Equiv.coe_fn_mk,permute_weight,g]
  have ha := (summable_sum (s := univ) (f := g) (fun i _ => h i)).mul_left (6 : ℝ)⁻¹
  apply Summable.of_nonneg_of_le _ _ ha
  · exact fun t => mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  · intro t
    refine (mul_le_mul_of_nonneg_left (average_norm t.1 A) (norm_nonneg _)).trans ?_
    rw [mul_left_comm,mul_sum]

end

/-!
## The absolutely convergent integral of the matrix coefficient against three Whittaker functions
-/

section

open MeasureTheory Finset
open Geometry
open scoped ENNReal

namespace Fourier

variable {v} {χ : Scale v} {α : Satake} {P : Parameters}
  {W : Functions v} {b : Physical v} {F : Bundle v}

open Level

public lemma group_formula {A : Weights} (hb : Extends F b)
    (hf : Lifts (opposite v χ) (average (balanced v) A) F)
    (hu : supported v (average (balanced v) A)) (hm : smooth v (average (balanced v) A))
    (hs : spherical v (average (balanced v) A))
    (hw : unramified v (opposite v χ) α W) (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹) :
    groupFormula v P W A (period v P W b) := by
  refine ⟨period_stabilizer P hw hb hf,period_compact P hw hb hf,?_⟩
  intro hc
  let f := average (balanced v) A
  have ht : P.cone (rootQ v) := smaller_cone v hc
  have hz (m : Level) (h : m ∉ Set.range levelOf) :
      cellIntegral P χ W f m = 0 ∧ cellNorm P χ W f m = 0 :=
    cell_invalid P χ W m fun a => h ⟨(m.base,-m.w),chart_back a⟩
  have ha : Summable (cellNorm P χ W f) := by
    apply (chart_inj.summable_iff (fun m h => (hz m h).2)).mp
    have he := symmetric_absolute v A hD hw hc
    exact Summable.congr he fun t => (cell_absolute hu hm hs hw ht t.1 t.2).symm
  have ht' : HasSum (cellIntegral P χ W f) (P.euler (rootQ v) A * ∏ i, W i 1) := by
    apply (chart_inj.hasSum_iff (fun m h => (hz m h).1)).mp
    exact (symmetric_sum v A hD hw ht).congr_fun fun t => cell_eval hu hm hs hw ht t.1 t.2
  have hme := period_coordinates P hw hb hf
  have hi := period_integrable hme (period_continuous P hw hb hf) (layer_int P χ W hu hm) ha
  exact ⟨hi,(period_hasSum hme hi).unique ht'⟩

end Fourier

end

end TruthMines.Results.TripleProductBasic
