/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Frames

/-!
# Lifting the chart function to all GL₃ triples

The phase and lower row ambiguities have been checked separately.
Outside the admissible integer orders the extension is zero.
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

variable (χ : Scale v) (f : Section v)

@[expose] public def value (T κ : Orders) (w : Angles v) (d : LocalField v)
    (u : Uppers v) (m : Exponents) : ℂ :=
  if (Base.read T κ m).diagonal = m then
    charge v χ T u * f (Base.read T κ m) w (lastRoot u) d else 0

@[expose] public def Lifts (F : Bundle v) : Prop :=
  ∀ T κ w d u m k, F T κ w d (matrixTuple u m k) = value χ f T κ w d u m

private lemma unique_value (hf : supported v f) (hs : spherical v f)
    (T κ : Orders) (w : Angles v) (d : LocalField v)
    {u u' : Uppers v} {m m' : Exponents} {k k' : CompactFactors v}
    (he : matrixTuple u m k = matrixTuple u' m' k') :
    value χ f T κ w d u m = value χ f T κ w d u' m' := by
  have hm := frame_unique he
  subst m'
  unfold value
  split
  next hm =>
    rw [← hm] at he
    rw [frame_lower hs w d he]
    by_cases hn : f (Base.read T κ m) w (lastRoot u') d = 0
    · rw [hn,mul_zero,mul_zero]
    · have hi := (hf _ _ _ _ hn).1
      have hc : charge v χ T u = charge v χ T u' :=
        frame_charge (x := Base.read T κ m) χ hi he
      rw [hc]
  next => rfl

public lemma extend_section (hf : supported v f) (hs : spherical v f) :
    ∃ F, Lifts χ f F := by
  have hex (T κ : Orders) (w : Angles v) (d : LocalField v) (g : Groups v) :
      ∃ z : ℂ, ∀ u m k, g = matrixTuple u m k → z = value χ f T κ w d u m := by
    obtain ⟨u,m,k,h⟩ := frame_exists g
    exact ⟨_,fun _ _ _ he => unique_value χ f hf hs T κ w d (h.symm.trans he)⟩
  choose F hF using hex
  exact ⟨F,fun T κ w d u m k => hF _ _ _ _ _ u m k rfl⟩

namespace Lifts

variable {χ f} {F : Bundle v} (h : Lifts χ f F)
include h

public lemma at_point (x : Base) (w : Angles v) (d : LocalField v)
    (u : Uppers v) (k : CompactFactors v) :
    F x.T x.κ w d (matrixTuple u x.diagonal k) =
      charge v χ x.T u * f x w (lastRoot u) d := by
  rw [h,value,Base.read_diagonal,ite_eq_left rfl]

public lemma restrict : restriction v F = f := by
  funext x w y d
  let u : Uppers v := fun i => Upper.translate (y i)
  have hg : (fun i => shear v (y i) * iwasawaDiagonal v (x.diagonal i)) =
      matrixTuple u x.diagonal 1 := by
    funext i
    change _ = _ * (1 : FinitePlaceGL 3 v)
    rw [mul_one]
    rfl
  have hu : lastRoot u = y := funext fun i => Upper.translate_second _
  rw [restriction,hg,h.at_point,hu]
  simp [charge,u,Upper.translate_first]

end Lifts

end TruthMines.Results.TripleProductBasic
