module

public import TruthMines.Results.DigitIndependence.Mixtures
public import TruthMines.Core.FieldTheory.LinearDisjointOver
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Disjoint

/-!
# Disjointness over the rational functions of one direction

Transverse separation and continuity of block coordinates give linear
disjointness after taking fractions. Differential disjointness then
descends algebraicity to each coefficient of an independent block table.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.DigitIndependence

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue

open Core.NumberTheory Arith Transcendence IndependentBases PadicDynamics Filter Real Topology
open scoped Classical

open IntermediateField

variable {E I : Type} [Field E] [CharZero E] {R : Subalgebra ℚ E}

private theorem scale_iff [Fintype I] {x : I → E} {u : E} (hu : u ≠ 0) :
    IndependentOver R (fun i => u * x i) ↔ IndependentOver R x := by
  have he (b : I → E) : (∑ i, u * x i * b i) = u * ∑ i, x i * b i := by
    simp_rw [mul_assoc, Finset.mul_sum]
  simp only [IndependentOver,he,mul_eq_zero,hu,false_or]

variable [Sampling] {w : Place ℚ} {c d : ℝ} {a : I → Limit}

theorem separate_fields (h : c < d) (ha : ∀ i, a i ∈ LimitField w c)
    (hi : LinearIndependent (RationalField w c) a) :
    LinearIndependent (MixedField w d) a := by
  rw [linearIndependent_iff_finset_linearIndependent] at hi ⊢
  intro s
  obtain ⟨u,hu,hu',hm⟩ := clear_list (R := limits (sums w c))
    (u := a ∘ (Subtype.val : s → I)) (fun i => ha i)
  apply independent_iff.mp
  apply (scale_iff hu').mp
  exact separate_mixed h hm ((scale_iff hu').mpr (independent_iff.mpr (hi s)))

omit [Sampling] in
private theorem disjoint_of_independence {K L Y : IntermediateField ℚ E}
    (hL : K ≤ L) (hY : K ≤ Y)
    (h : ∀ {J : Type} {x : J → E}, (∀ j, x j ∈ L) → LinearIndependent K x →
      LinearIndependent Y x) : LinearDisjointOver K L Y := by
  refine ⟨hL,hY,?_⟩
  let A := extendScalars hL
  let b := Module.Free.chooseBasis K A
  apply IntermediateField.LinearDisjoint.of_basis_left b
  exact h (x := A.val ∘ b) (fun i => (b i).2)
    (b.linearIndependent.map' A.val.toLinearMap (LinearMap.ker_eq_bot.mpr A.val.injective))

theorem disjoint_fields (w : Place ℚ) (h : c < d) :
    LinearDisjointOver (RationalField w c) (LimitField w c) (MixedField w d) :=
  disjoint_of_independence (rational_le_limit _ _) (rational_le_mixed _ _ _)
    (fun hx hi => separate_fields h hx hi)

omit [Sampling] in
private theorem descend_of_disjoint [Fintype I] {K L Y : IntermediateField ℚ E}
    (h : LinearDisjointOver K L Y) {z u : I → E}
    (ha : ∀ i, z i ∈ Y) (hi : LinearIndependent L z) (hu : ∀ i, u i ∈ L)
    (he : IsAlgebraic Y (∑ i, z i * u i)) : ∀ i, IsAlgebraic K (u i) := by
  let A := extendScalars h.le_left
  let B := extendScalars h.le_right
  have hd : B.acl.AlgebraicDisjoint A := by
    rw [algebraicDisjoint_iff,Fields.dSpan_acl,disjoint_comm,← algebraicDisjoint_iff]
    exact fun _ _ hi hx => h.algebraicIndependent_left hi hx
  let b (i : I) : A := ⟨u i,hu i⟩
  have hz : LinearIndependent A z := hi
  have he' : (∑ i, b i • z i) ∈ B.acl := by
    have hex : (∑ i, b i • z i) = ∑ i, z i * u i :=
      Finset.sum_congr rfl fun i _ => mul_comm (u i) (z i)
    rw [hex,mem_acl]
    exact he
  intro i
  have h' := hd.coeff_alg hz
    (fun j => mem_acl.mpr (isAlgebraic_algebraMap (⟨z j,ha j⟩ : B)))
    Finset.univ b he' i (Finset.mem_univ _)
  exact (h'.isIntegral.map A.val).isAlgebraic

theorem descend [Fintype I] (h : c < d) (ha : ∀ i, a i ∈ blocks)
    (hi : IndependentOver (sums w c) a) {u : I → Limit} (hu : ∀ i, u i ∈ limits (sums w c))
    (he : IsAlgebraic (MixedField w d) (∑ i, a i * u i)) :
    ∀ i, IsAlgebraic (RationalField w c) (u i) := by
  exact descend_of_disjoint (disjoint_fields w h) (fun i => blocks_le_field w d (ha i))
    (independent_iff.mp (hi.limits (generated_line w c) ha)) (fun i => in_fractions (hu i)) he

end TruthMines.DigitIndependence
