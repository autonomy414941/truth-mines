module

import TruthMines.Core.LinearAlgebra.GreedyBasis.Threshold
public import TruthMines.Results.LowComplexityNumbers.Nullity
public import TruthMines.Results.IndependentBases.Spectrum

/-!
# A relation of bounded width at one place

The bound is independent of the number of shifts and their heights.
It depends on the number of blocks and the sum of their heights.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.LowComplexityNumbers

open Core.NumberTheory Arith IndependentBases PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open Core.LinearAlgebra.ThresholdBasis (width_gain)
open scoped Classical

open Module

variable {K A I J : Type} [Field K] [NumberField K] [Sampling] [Fintype A]
  [Fintype I] [Fintype J] {H d : ℝ} {x : A → ℕ → K}

omit [NumberField K] in
private theorem full_span {y : I → ℕ → K} {f : J → I}
    (hc : Fintype.card J = finrank K (space y))
    (hf : LinearIndependent K ((atScale ∘ y) ∘ f)) : space (y ∘ f) = space y := by
  have : Module.Finite K (space y) := Module.Finite.span_of_finite _ (Set.finite_range _)
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.span_mono (Set.range_comp_subset_range f (atScale ∘ y))
  · rw [← hc]
    exact (finrank_span_eq_card hf).ge

private theorem narrow (w : Place K) (hH : 0 < H) (hh : Budget x H)
    (hd : 0 ≤ d) (hd' : 8 * Fintype.card A * H + 2 < w.weight * d)
    [Nonempty J] (t : J → ℕ → K) (ht : ∀ i, t i ∈ shifts K)
    (hr : 2 * finrank K (space fun b : A × J => x b.1 * t b.2) + Fintype.card J ≤
      2 * Fintype.card (A × J)) :
    ∃ r : ℝ, ¬ LinearIndependent K (fun b :
      {b : A × J // rate w (t b.2) - d ≤ r ∧ r < rate w (t b.2)} =>
        atScale (x b.val.1 * t b.val.2)) := by
  let y (b : A × J) := x b.1 * t b.2
  obtain ⟨T⟩ := can_trim y
  by_contra! h
  obtain ⟨f,g,hf,hg,hc⟩ := width_gain (atScale ∘ y)
    (fun b => rate w (t b.2)) hd T.card h
  have hs : space (y ∘ g) ≤ space (y ∘ f) :=
    ((full_span T.card hg).trans (full_span T.card hf).symm).le
  have hc' := cost w hH hh (y := y ∘ f) (z := y ∘ g)
    (a := fun j => (f j).1) (b := fun j => (g j).1) hf hg
    (fun j => ht (f j).2) (fun j => ht (g j).2) (fun _ => rfl) (fun _ => rfl) hs
  have he := (mul_le_mul_of_nonneg_left hc w.weight_pos.le).trans hc'
  change 2 * finrank K (space y) + Fintype.card J ≤ _ at hr
  rw [← T.card,Fintype.card_prod] at hr
  rw [Fintype.card_prod,Nat.cast_mul] at he
  have hp : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
  have hr' : 2 * (Fintype.card T.I : ℝ) + Fintype.card J ≤
      2 * ((Fintype.card A : ℝ) * Fintype.card J) := by exact_mod_cast hr
  have hd'' := mul_lt_mul_of_pos_left hd' (by linarith : 0 < (Fintype.card J : ℝ))
  have hl := mul_le_mul_of_nonneg_right hr' (mul_nonneg w.weight_pos.le hd)
  have hu := mul_le_mul_of_nonneg_right hr' hH.le
  linarith only [he,hp,hd'',hl,hu,mul_pos (show (0:ℝ) < Fintype.card J by positivity) hH]

theorem short_relation (w v : Place K) (hH : 0 < H) (hh : Budget x H)
    (hd : 0 ≤ d) (hd' : 8 * Fintype.card A * H + 2 < w.weight * d)
    (h : ¬ TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.Free x) :
    ∃ (r : ℝ) (c : A → ℕ → K),
      (∀ a, c a ∈ band v w (fun _ b => r < b ∧ b ≤ r+d)) ∧
        atScale (∑ a, x a * c a) = 0 ∧ ∃ a, atScale (c a) ≠ 0 := by
  obtain ⟨J,hJ,hne,t,ht,hi,hr⟩ := many_relations h
  obtain ⟨r,hf⟩ := narrow w hH hh hd hd' t ht hr
  let L := {j // rate w (t j) - d ≤ r ∧ r < rate w (t j)}
  have hl : ¬ LinearIndependent K (fun b : A × L => atScale (x b.1 * t b.2)) := by
    intro hy
    let F (i : {b : A × J // rate w (t b.2) - d ≤ r ∧ r < rate w (t b.2)}) : A × L :=
      (i.val.1,⟨i.val.2,i.property⟩)
    refine hf (hy.comp F ?_)
    rintro ⟨⟨a,j⟩,_⟩ ⟨⟨b,k⟩,_⟩ hj
    exact Subtype.ext (Prod.ext (congrArg (fun z : A × L => z.1) hj)
      (congrArg (fun z : A × L => z.2.val) hj))
  obtain ⟨f,he,⟨a,j⟩,hne'⟩ := Fintype.not_linearIndependent_iff.mp hl
  let c (a : A) := ∑ j : L, f (a,j) • t j
  refine ⟨r,c,fun i => ?_,?_,a,fun hz => hne' ?_⟩
  · exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨ht _,k.property.2,sub_le_iff_le_add.mp k.property.1⟩)
  · simp only [c, Finset.mul_sum,mul_smul_comm,map_sum,atScale_smul]
    rw [Fintype.sum_prod_type] at he
    exact he
  · have hi' := hi.comp (Subtype.val : L → J) Subtype.val_injective
    refine Fintype.linearIndependent_iff.mp hi' (fun k => f (a,k)) ?_ j
    simpa only [c,map_sum,atScale_smul,Function.comp_apply] using hz

end TruthMines.LowComplexityNumbers
