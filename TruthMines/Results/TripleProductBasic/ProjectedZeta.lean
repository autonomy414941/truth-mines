/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.BoundaryTerms
public import TruthMines.Results.TripleProductBasic.Matching

/-!
# The projected section on both convergence domains

In the interior use proportionality. At the boundary one may
discard the oscillation using the reallocated geometric majorant.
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

variable {v} {P : Parameters} {α : Satake} {W : Functions v} {ξ : Scale v}
  (A : Weights) (hD : ∀ i j, P.D i j = (α i j : ℂ)⁻¹) (hw : unramified v ξ α W)
include hD hw

public theorem large_sum (hc : P.cone (rootQ v)) :
    HasSum (zeta v ξ (project v (basic v A)) P α W)
      (P.euler (rootQ v) A * ∏ i, W i 1) := by
  have hf := admissible_basic v A
  have hg : Admissible (project v (basic v A)) := admissible_assemble v _
  have hs := zeta_sum v A hc hD hw
  apply project_hasSum hc hD hw hf _ hs
  apply summable_norm_iff.mp
  obtain ⟨ρ,R,hρ,hr,hb,hx,hy,hz⟩ := hc.2.2
  obtain ⟨t,ht,ht',hb'⟩ := rate_exists hx hy hz
  obtain ⟨C,hC,he⟩ := expense_bound v hD hw hρ hr hb
  let G (j : Indices) := ‖zeta v ξ (basic v A) P α W j‖ +
    (if active j then geometricCost C t j else 0)
  have hp (j : Indices) : 0 ≤ geometricCost C t j := by
    unfold geometricCost
    exact mul_nonneg hC (sum_nonneg fun _ _ => by positivity)
  have hG : Summable G := by
    have ht₀ : Summable (geometricCost C t) := (pooled_series ht ht').mul_left C
    exact hs.summable.norm.add (ht₀.indicator active)
  have hq (j) : 0 ≤ G j := by
    refine add_nonneg (norm_nonneg _) ?_
    split
    · exact hp _
    · exact le_rfl
  have hv (j : Indices) (hj : ¬active j) : G j = 0 := by
    unfold G
    rw [zeta_support hf.support hw hj,ite_eq_right hj,norm_zero,zero_add]
  refine transfer_summable (fun _ => norm_nonneg _) hq
    (fun j hj => by rw [zeta_support hg.support hw hj,norm_zero]) hv hG ?_
  intro s n hn
  by_cases hi : ∀ x ∈ members s, n < upperBound x
  · apply (interior_packet hc hD hw hf hn hi).trans
    apply sum_le_sum
    intro j hj
    unfold G
    rw [ite_eq_left ((mem_packet hn).mp hj).1]
    exact le_add_of_nonneg_right (hp j)
  · push Not at hi
    apply (expense_contraction hc hD hw hf hn).trans
    apply sum_le_sum
    intro j hj
    unfold G
    rw [ite_eq_left ((mem_packet hn).mp hj).1]
    exact (raw_cost A hc (hρ.trans_lt hr) ht ht' hb' hC he hn hi j hj).trans
      (le_add_of_nonneg_left (norm_nonneg _))

public theorem small_absolute (hc : P.integralCone (rootQ v)) :
    absolute v (project v (basic v A)) P α W :=
  project_absolute (smaller_cone v hc) hD hw (admissible_basic v A) (basic_absolute v A hc hD hw)

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
