/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Alternation
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The strictly decreasing chamber

Average first over the simultaneous relabeling of signed tables. A
regular array of exponents has exactly one descending representative.
A singular array contributes zero to the alternant sum.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

open Raw

private lemma sorting (r : Raw) (h : ∀ i, Function.Injective (r.wt i)) :
    ∃! τ : Weyl, (permute τ r).ordered := by
  let σ : Weyl := fun i => Tuple.sort (fun a => OrderDual.toDual (r.wt i a))
  have hs (i : B) : Antitone (r.wt i ∘ σ i) :=
    Tuple.monotone_sort (fun a => OrderDual.toDual (r.wt i a))
  refine ⟨σ,?_,?_⟩
  · intro i
    rw [show (permute σ r).wt i = r.wt i ∘ σ i from funext (permute_wt σ r i)]
    exact (hs i).strictAnti_of_injective ((h i).comp (σ i).injective)
  · intro τ ht
    funext i
    apply Equiv.ext
    intro a
    have hτ := ht i
    rw [show (permute τ r).wt i = r.wt i ∘ τ i from funext (permute_wt τ r i)] at hτ
    exact h i (congrFun (Tuple.unique_antitone hτ.antitone (hs i)) a)

private lemma orbit (r : Raw) (D : Roots) (c : Raw → ℂ)
    (hc : ∀ τ r, c (permute τ r) = c r * parity τ) :
    (∑ τ : Weyl, if (permute τ r).ordered then
      c (permute τ r) * alt D (permute τ r).wt else 0) = c r * alt D r.wt := by
  have he (τ : Weyl) : c (permute τ r) * alt D (permute τ r).wt = c r * alt D r.wt := by
    rw [hc,show (permute τ r).wt = shuffle r.wt τ from
      funext fun i => funext (permute_wt τ r i),alt_shuffle,← mul_assoc,mul_assoc (c r),
      parity_sq,mul_one]
  simp_rw [he]
  by_cases h : ∀ i, Function.Injective (r.wt i)
  · obtain ⟨σ,hσ,hunique⟩ := sorting r h
    rw [Finset.sum_eq_single_of_mem σ (Finset.mem_univ _) (fun τ _ hn =>
      ite_eq_right (fun ht => hn (hunique τ ht))),ite_eq_left hσ]
  · simp [alt_tie D h]

public theorem chamber_sum (D : Roots) (c : Raw → ℂ)
    (hc : ∀ τ r, c (permute τ r) = c r * parity τ) {y : ℂ}
    (hs : HasSum (fun r => c r * powers D r.wt) y) :
    HasSum (fun r => if r.ordered then c r * alt D r.wt else 0) y := by
  let f := fun r : Raw => c r * powers D r.wt
  let g := fun r : Raw => if r.ordered then c r * alt D r.wt else 0
  have ha : HasSum (fun r => c r * alt D r.wt) ((Fintype.card Weyl : ℂ) * y) := by
    have he (r : Raw) : c r * alt D r.wt = ∑ τ, f (permute τ r) := by
      rw [alt_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro τ _
      unfold f
      rw [hc,mul_assoc,show (permute τ r).wt = shuffle r.wt τ from
        funext fun i => funext (permute_wt τ r i)]
    simp_rw [he]
    simpa only [Function.comp_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      using hasSum_sum (s := Finset.univ) (f := fun τ => f ∘ permute τ)
        (a := fun _ => y) (fun τ _ => (permute τ).hasSum_iff.mpr hs)
  have hg : Summable g := ha.summable.indicator {r | r.ordered}
  have hh : HasSum (fun r => c r * alt D r.wt) ((Fintype.card Weyl : ℂ) * ∑' r, g r) := by
    rw [show (fun r => c r * alt D r.wt) = (fun r => ∑ τ, g (permute τ r))
      from funext fun r => (orbit r D c hc).symm]
    simpa only [Function.comp_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      using hasSum_sum (s := Finset.univ) (f := fun τ => g ∘ permute τ)
        (a := fun _ => ∑' r, g r) (fun τ _ => (permute τ).hasSum_iff.mpr hg.hasSum)
  have hcard : (Fintype.card Weyl : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (mul_left_cancel₀ hcard (hh.unique ha)) ▸ hg.hasSum

end TruthMines.Results.TripleProductBasic
