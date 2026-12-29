/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ReadFrame

/-!
# Two-sided recovery on the open orbit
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

variable {v} {F G : Bundle v} {b b' : Physical v} {ξ χ : Scale v} {f : Section v}

public lemma read_support (hl : Lifts ξ (restriction v F) F) (hi : integralModel v F) :
    supported v (restriction v F) := by
  intro x w y d hn
  have hb := forced hl hn
  rw [restriction] at hn
  obtain ⟨hd,hg⟩ := hi _ _ _ _ _ hn
  refine ⟨hb,hd,fun i => ?_⟩
  have he := (hg i).2 1 (by decide) 2
  change ‖((Upper.translate (y i)).val.val *
      Matrix.diagonal (fun j => power v (x.diagonal i j))) 1 2‖ ≤ 1 at he
  rw [Matrix.mul_diagonal,Upper.translate_second] at he
  exact he

public lemma PhysicalData.lifts (h : PhysicalData χ b) :
    Lifts (opposite v χ) (restriction v (normalized v b)) (normalized v b) :=
  read_chart (read_right h.compact) (read_radical h.character) (read_model h.support)

public lemma PhysicalData.extension (h : PhysicalData χ b) : Extends (normalized v b) b :=
  read_extension h.support h.compact

public lemma PhysicalData.admissible (h : PhysicalData χ b) :
    Admissible (restriction v (normalized v b)) :=
  ⟨read_support h.lifts (read_model h.support),read_smooth h.regular,
    read_spherical h.lifts (read_invariance h.compact)⟩

public lemma extension_unique (h : Extends F b) (h' : Extends G b')
    (hf : Lifts ξ f F) (hg : Lifts ξ f G) : b = b' := by
  have he : F = G := by
    funext T κ w d g
    obtain ⟨u,m,k,rfl⟩ := frame_exists g
    rw [hf,hg]
  subst G
  funext p g
  by_cases hp : p ∈ openOrbit v
  · obtain ⟨T,κ,w,d,r,rfl⟩ := hp
    rw [h.1,h'.1]
  · rw [h.2 _ _ hp,h'.2 _ _ hp]

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
