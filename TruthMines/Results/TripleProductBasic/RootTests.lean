/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.CompactRoots

/-!
# The compact root tests force support and row periodicity

The vanishing at a nonintegral index is forced by the conductor,
including at residue characteristic two.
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

variable {v} {F : Bundle v} {f : Section v} {ξ : Scale v} (hl : Lifts ξ f F)
include hl

public lemma simple_action (x : Base) (w : Angles v) (y : Triple v) (d : LocalField v)
    {s t : Triple v} (hs : ∀ i, ‖s i‖ ≤ 1) (ht : ∀ i, ‖t i‖ ≤ 1) :
    phase v ξ (-(∑ i, power v ((x.T i : ℤ) - 2*x.a i - x.b i) * s i)) *
      f x w (fun i => y i + power v ((x.a i : ℤ) - x.b i) * t i) d = f x w y d := by
  choose a k he h₁ h₂ using fun i => compact_shift (x.diagonal i) (hs i) (ht i)
  let u : Uppers v := fun i => Upper.translate (y i)
  have hm : matrixTuple (u*a) x.diagonal 1 = matrixTuple u x.diagonal k := by
    funext i
    simp only [matrixTuple,Pi.mul_apply,Subgroup.coe_mul,Pi.one_apply,Subgroup.coe_one,
      mul_one,mul_assoc,he]
  have hc : TruthMines.Results.TripleProductBasic.charge v ξ x.T (u*a) =
      phase v ξ (-(∑ i, power v ((x.T i : ℤ) - 2*x.a i - x.b i) * s i)) := by
    simp only [TruthMines.Results.TripleProductBasic.charge,u,Pi.mul_apply,Upper.first,
      Upper.translate_first,zero_add,h₁,← mul_assoc,← power_add]
    have hi (i) : (x.T i : ℤ) + (x.diagonal i 0 - x.diagonal i 1) =
        (x.T i : ℤ) - 2*x.a i - x.b i := by
      simp [Base.diagonal]
      ring
    simp only [hi]
  have hf := hl.at_point x w d (u*a) 1
  rw [hm,hl.at_point,hc] at hf
  have hy : lastRoot u = y := funext fun i => Upper.translate_second _
  have ha : lastRoot (u*a) = fun i => y i + power v ((x.a i : ℤ) - x.b i) * t i := by
    funext i
    rw [lastRoot,Pi.mul_apply,Upper.second,h₂]
    exact congrArg (· + _) (Upper.translate_second _)
  rw [ha,hy] at hf
  simpa only [u,TruthMines.Results.TripleProductBasic.charge,Upper.translate_first,mul_zero,sum_const_zero,
    neg_zero,AddChar.map_zero_eq_one,one_mul] using hf.symm

public lemma periodic (x : Base) (w : Angles v) (y : Triple v) (d : LocalField v)
    {t : Triple v} (ht : ∀ i, ‖t i‖ ≤ 1) :
    f x w (fun i => y i + power v ((x.a i : ℤ) - x.b i) * t i) d = f x w y d := by
  simpa using simple_action hl x w y d (s := 0) (by simp) ht

public lemma forced {x : Base} {w : Angles v} {y : Triple v} {d : LocalField v}
    (h : f x w y d ≠ 0) : x.integral := by
  intro i
  by_contra hh
  let l := power v ((x.T i : ℤ) - 2*x.a i - x.b i)
  have hn : 1 < ‖-l‖ * v.step ^ (0 : ℤ) := by
    rw [norm_neg,zpow_zero,mul_one]
    unfold l
    rw [norm_power,← zpow_zero v.step]
    exact lt_of_not_ge (by rw [step_cmp]; omega)
  obtain ⟨z,hz,hne⟩ := detect_outside v ξ hn
  let s : Triple v := Pi.single i z
  have hs (j : B) : ‖s j‖ ≤ 1 := by
    by_cases he : j = i
    · simpa [s,he] using (mem_lattice_iff v _ _).mp hz
    · simp [s,he]
  have ht := simple_action hl x w y d hs (t := 0) (by simp)
  have he : (∑ j, power v ((x.T j : ℤ) - 2*x.a j - x.b j) * s j) = l*z := by
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [s,l]
    · intro j _ hj
      simp [s,hj]
  apply hne
  apply mul_right_cancel₀ h
  simpa only [he,Pi.zero_apply,mul_zero,add_zero,one_mul,neg_mul] using ht

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
