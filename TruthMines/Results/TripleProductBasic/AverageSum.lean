/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.AverageIntegral
public import TruthMines.Results.TripleProductBasic.ProjectedZeta

/-!
# Evaluation and absolute summability after averaging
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

end TruthMines.Results.TripleProductBasic
