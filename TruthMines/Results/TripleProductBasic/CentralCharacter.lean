/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Statement.Original

/-!
# The invariant quasi-character of the simultaneous central quotient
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

namespace Central

variable {v} (a : Scalars v) (ε : Angular v) (x : Gamma v)

public lemma short_order (i : B) :
    v.ord (Gn.det ((representative a ε x).h i)) =
      2 * v.ord (a i) + v.ord (Gn.det (x.2.1 i)) := by
  simp only [representative,map_mul,Gn.det_diag,Fin.prod_univ_two,FinPlace.ord_mul,two_mul]

public lemma sum_order :
    (representative a ε x).total = 2 * (∑ i, v.ord (a i)) + order v x := by
  simp only [Arguments.total,short_order,sum_add_distrib,← mul_sum,order]

public lemma scalar_order :
    v.ord (representative a ε x).τ = (∑ i, v.ord (a i)) + x.2.2.toAdd := by
  have hu : v.ord ε.val = 0 :=
    (v.ord_eq_zero_iff _).mpr ((Place.mem_subgroup_fin v _).mp ε.property)
  simp only [representative,Fin.prod_univ_three,Fin.sum_univ_three,FinPlace.ord_mul,
    FinPlace.ord_zpow,FinPlace.ord_uniformizer,hu,mul_one,add_zero]

public lemma invariant (P : Parameters) :
    (representative a ε x).character P = eta v P x := by
  unfold Arguments.character
  dsimp only
  have he : (representative a ε x).aux = ∑ i, v.ord (a i) := rfl
  rw [scalar_order,sum_order,he,eta,grade]
  simp_rw [short_order]
  congr 2
  · congr 1
    ring
  · apply prod_congr rfl
    intro i _
    rw [show (representative a ε x).a i = a i from rfl]
    congr 1
    ring
  · ring

public lemma multiplier :
    v.ord (representative a ε x).τ + (representative a ε x).total -
      3 * (representative a ε x).aux = x.2.2.toAdd + order v x := by
  rw [scalar_order,sum_order]
  change _ + _ - 3 * (∑ i, v.ord (a i)) = _
  ring

end Central

end Fourier

end TruthMines.Results.TripleProductBasic
