/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.KernelL1

/-!
# Removing the choice of the unipotent representative

Apply Fubini on each fiber and translate the last root. Apply the
same translation to the absolute integral before any cancellation.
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

open Whittaker.Spherical Whittaker.StandardCharacter

variable {χ : Scale v} {A : Weights} {F : Bundle v} {α : Satake}
  {W : Functions v} (h : Lifts χ (average (balanced v) A) F) (hw : unramified v χ α W)

include h hw

public lemma Lifts.inner (P : Parameters) (x : Base) (p : ℤ) (u : Uppers v)
    (k : CompactFactors v) :
    (∫ a, kernel v χ F P α W ⟨x.T,x.κ,p⟩ (matrixTuple u x.diagonal k) a ∂localMeasures v) =
      prefactor P α W x p * orbital v χ (average (balanced v) A) x p := by
  rw [shift_integral (fun z w y d => prefactor P α W x p *
    (average (balanced v) A x w y d * oscillator v χ x p z w y d))
    (lastRoot u) (h.integrable hw _ _ _) (h.kernel_value hw P x p u k)]
  simp only [integral_const_mul,orbital]

public lemma Lifts.inner_norm (P : Parameters) (x : Base) (p : ℤ) (u : Uppers v)
    (k : CompactFactors v) :
    (∫ a, ‖kernel v χ F P α W ⟨x.T,x.κ,p⟩ (matrixTuple u x.diagonal k) a‖ ∂localMeasures v) =
      ‖prefactor P α W x p‖ * fiberNorm v (average (balanced v) A) x := by
  let : IsProbabilityMeasure (angles v) := isProbabilityMeasure_iff.mpr (angle_univ v)
  rw [shift_integral (fun _ w y d => ‖prefactor P α W x p‖ * ‖average (balanced v) A x w y d‖)
    (lastRoot u) (h.integrable hw _ _ _).norm (fun a => by
      rw [h.kernel_value hw P x p u k a,oscillator,norm_mul,norm_mul,phase_norm,mul_one])]
  rw [fiberNorm,split_domain (slice_integrable x (average_supported A (balanced_support v))
    (average_smooth A (balanced_smooth v))).norm]
  simp [integral_const_mul,onChart]

end TruthMines.Results.TripleProductBasic
