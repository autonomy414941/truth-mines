/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.TurnBack
public import TruthMines.Results.TripleProductBasic.RootTests
public import TruthMines.Results.TripleProductBasic.PieceRelations

/-!
# The compact condition implies the full spherical chart relation
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

variable {v} {b : Physical v} {F : Bundle v} {ξ : Scale v} {f : Section v}

public lemma read_invariance (hc : physicalCompact v b) :
    frameInvariant v (normalized v b) := by
  intro T κ w w' d g ε u s he hs
  obtain ⟨r,ha,hε,hr⟩ := frame_rotation u he (fun i => (hs i).1)
  have ht := restore_coordinates ha hε u hr (fun i => (hs i).2)
    (fun i => T i) (fun i => κ i) d
  have hg : block v r * (fun i => shear v (-s i) * Gn.diag ![1,1,(u i).val] * g i) = g := by
    funext i
    rw [Pi.mul_apply,← (hr i).2.1,← block_shear ha i (hr i).1 (u i) (hr i).2.2.symm,
      mul_inv_cancel_left]
  rw [normalized,normalized,← ht,turn_value hc,hg]

variable (hl : Lifts ξ f F)
include hl

public lemma row_transform (hr : frameInvariant v F) (x : Base)
    (w w' : Angles v) (y : Triple v) (d : LocalField v)
    (ε : LocalField v) (a : Angles v) (s : Triple v) (hε : ‖ε‖ = 1)
    (hs : ∀ i, ‖s i‖ ≤ 1 ∧ (w' i).val.val = ε * (a i).val.val * (w i).val.val) :
    f x w' (fun i => (a i).val.val⁻¹ * y i - s i) (ε*d + ∑ i, fiber v x w' i * s i) =
      f x w y d := by
  let u : Uppers v := fun i => Upper.translate (y i)
  let k : CompactFactors v := 1
  choose u' k' he h₁ h₂ using fun i => scaled_frame (u i) (x.diagonal i) (k i) (a i) (s i)
  have ht := hr x.T x.κ w w' d (matrixTuple u x.diagonal k) ε a s hε hs
  have he' : (fun i => shear v (-s i) * Gn.diag ![1,1,(a i).val] * matrixTuple u x.diagonal k i) =
      matrixTuple u' x.diagonal k' := funext he
  have hu : lastRoot u = y := funext fun _ => Upper.translate_second _
  have hy : lastRoot u' = fun i => (a i).val.val⁻¹ * y i - s i := by
    funext i
    rw [lastRoot,h₂]
    simp only [u,Upper.translate_second]
  rw [he',hl.at_point,hl.at_point,hu,hy] at ht
  simp only [TruthMines.Results.TripleProductBasic.charge,h₁,u,Upper.translate_first,mul_zero,
    sum_const_zero,neg_zero,AddChar.map_zero_eq_one,one_mul] at ht
  exact ht

public lemma read_spherical (hr : frameInvariant v F) : spherical v f := by
  intro x w w' y y' d d' ε u s t hε h hd
  choose a ha using fun i => unit_angle (u i) (h i).1
  have hs (i) : ‖s i‖ ≤ 1 ∧ (w' i).val.val = ε * (a i).val.val * (w i).val.val := by
    refine ⟨(h i).2.1,?_⟩
    apply mul_left_cancel₀ (power_ne v (x.κ i))
    rw [ha,mul_left_comm (power v _)]
    exact (h i).2.2.2.1
  have hy : y' = fun i => ((a i).val.val⁻¹ * y i - s i) +
      power v ((x.a i : ℤ) - x.b i) * t i := by
    funext i
    rw [ha]
    exact (h i).2.2.2.2
  rw [hy,periodic hl _ _ _ _ (fun i => (h i).2.2.1),hd]
  exact row_transform hl hr x w w' y d ε a s hε hs

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
