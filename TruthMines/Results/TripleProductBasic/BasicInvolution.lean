/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Projected
public import TruthMines.Results.TripleProductBasic.BasicSeed
public import TruthMines.Results.TripleProductBasic.DualCosets
public import TruthMines.Results.TripleProductBasic.RealAction

/-!
# The spherical Fourier involution on the unramified representation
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

variable {v} {χ : Scale v} {A : Weights} {b : Physical v} {F : Bundle v}

public theorem basic_involution (hb : Extends F b)
    (hf : Lifts (opposite v χ) (average (balanced v) A) F)
    (hc : physicalCompact v b) (hs : smooth v (average (balanced v) A))
    (hu : supported v (average (balanced v) A)) (ht : standard v (average (balanced v) A))
    (hd : decay v (average (balanced v) A))
    (ha : ∀ i, star (A.standard i) = A.standard i)
    (ha' : ∀ i, star (A.rankin i) = A.rankin i) : unitaryModel χ b := by
  let : CompleteSpace (sphericalPart χ) := complete_part χ
  have hi := generator_seed hb hf hc hs hu ht hd
  obtain ⟨R,hR⟩ := action_exists χ
  refine ⟨hi,generator_ne hb hf hc hs hu ht hd,fun _ h => h.orbit,
    R,hR,hR.continuous,?_⟩
  intro β
  let a : Labels χ := (⟨_,hi⟩,1)
  have hr : partner a = a :=
    Prod.ext (Subtype.ext (generator_real hb hf (average_real v ha ha'))) rfl
  have hj : realMap χ (label χ a) = label χ a := by rw [realMap_label,hr]
  obtain ⟨L,hL,hc',hb'⟩ := spherical_involution hR.real_form hR.generated
    (dual_reverses v β) (dual_twice v β) (hR.fixed a.1) hj
  refine ⟨L,hL,hc',?_⟩
  intro x hx
  have he : x = label χ a := Subtype.ext hx
  rw [he]
  exact hb'

end Fourier

end TruthMines.Results.TripleProductBasic
