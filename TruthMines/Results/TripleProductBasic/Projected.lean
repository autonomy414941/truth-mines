/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.SymmetricRange
public import TruthMines.Results.TripleProductBasic.ProjectedStandard
public import TruthMines.Results.TripleProductBasic.Standard
public import TruthMines.Results.TripleProductBasic.Decay

/-!
# The projected spherical section and its permutation average
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open Fourier.Canonical

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

@[expose] public def balanced (A : Weights) : Section v := project v (basic v A)

public lemma balanced_support (A : Weights) : supported v (balanced v A) :=
  assembled_support v _

public lemma balanced_smooth (A : Weights) : smooth v (balanced v A) :=
  assembled_smooth v _

public lemma balanced_spherical (A : Weights) : spherical v (balanced v A) :=
  assembled_spherical v _

public lemma balanced_standard (A : Weights) : standard v (balanced v A) :=
  projected_standard (basic_standard v A)

public lemma balanced_decay (A : Weights) : decay v (balanced v A) :=
  projected_decay v A

public lemma balanced_range (A : Weights) :
    ∃ C, average (balanced v) A = assemble v C :=
  ⟨_,average_range v (fun a => averageOf v (basic v a)) A⟩

end TruthMines.Results.TripleProductBasic
