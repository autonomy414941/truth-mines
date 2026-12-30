module

public import TruthMines.Results.DigitIndependence.Disjoint
public import TruthMines.Results.DigitIndependence.Models

/-!
# Removing an entire direction from a field of coefficients

At each prime we order the finitely many slopes appearing in a
putative relation. A smaller slope can be removed even when the
coefficient field already contains all rational blocks. We use the
modular law on spaces of differentials over the finite sums field.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

namespace TruthMines.DigitIndependence

open Core.NumberTheory Arith Transcendence IndependentBases PadicDynamics Filter Real Topology
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue
open scoped Classical

open IntermediateField Fields KaehlerDifferential

variable {E : Type} [Field E] [CharZero E]

theorem remove_disjoint {F : Type} [Field F] [Algebra F E]
    {A B T : IntermediateField F E} {x : E}
    (h : A.AlgebraicDisjoint B) (ht : T ≤ B) (hx : x ∈ B.acl)
    (ha : x ∈ (T ⊔ A).acl) : x ∈ T.acl := by
  have ht' : dSpan F (T : Set E) ≤ dSpan F (B : Set E) := dSpan_mono ht
  have he := algebraicDisjoint_iff.mp h
  have hm := mem_dSpan_field.mpr ha
  rw [dSpan_sup] at hm
  have hg : KaehlerDifferential.D F E x ∈
      (dSpan F (T : Set E) ⊔ dSpan F (A : Set E)) ⊓ dSpan F (B : Set E) :=
    ⟨hm,mem_dSpan_field.mpr hx⟩
  rw [sup_inf_assoc_of_le _ ht',he.eq_bot,sup_bot_eq] at hg
  exact mem_dSpan_field.mp hg

private theorem remove_field {K L Y D : IntermediateField ℚ E} {x : E}
    (h : LinearDisjointOver K L Y) (hk : K ≤ D) (hd : D ≤ Y) (hx : x ∈ Y.acl)
    (ha : x ∈ (D ⊔ L).acl) : x ∈ D.acl := by
  let A := extendScalars h.le_left
  let B := extendScalars h.le_right
  let T := extendScalars hk
  have he : A.AlgebraicDisjoint B := fun _ _ hi hm => h.algebraicIndependent_left hi hm
  have hm : x ∈ (T ⊔ A).acl := by
    rw [extendScalars_sup]
    exact ha
  have hx' : x ∈ B.acl := hx
  have hd' : T ≤ B := hd
  have hh : x ∈ T.acl := remove_disjoint he hd' hx' hm
  exact hh

variable [Sampling] {w : Place ℚ} {c d : ℝ} {x : Limit}

abbrev LineField (w : Place ℚ) (c : ℝ) := blocks ⊔ LimitField w c

theorem Model.lineField {I : Type} [Fintype I] {y : I → Limit}
    (h : Model w c y x) : x ∈ LineField w c := by
  obtain ⟨J,hJ,z,v,C,hr⟩ := reduction w c h.blocks
  obtain ⟨b,hb,hb'⟩ := hr.expand h
  have hl : TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.SampledResidue.blocks ≤ LineField w c := le_sup_left
  have ht : LimitField w c ≤ LineField w c := le_sup_right
  have hv : v ∈ LineField w c := hl (mem_sums.mp hr.mem).block
  have hvx : v*x ∈ LineField w c := by
    rw [← hb']
    exact (LineField w c).sum_mem fun i _ =>
      (LineField w c).mul_mem (hl (hr.blocks i)) (ht (in_fractions (hb i)))
  simpa only [mul_div_cancel_left₀ _ hr.ne] using (LineField w c).div_mem hvx hv

theorem line_le_half (w : Place ℚ) (h : d ≤ c) : LineField w c ≤ MixedField w d :=
  sup_le (blocks_le_field _ _)
    (adjoin_le_iff.mpr fun _ h' => in_fractions (halfPlane_le_mixed _ _ (limits_le_halfPlane w h h')))

private theorem base_le (w : Place ℚ) (c : ℝ) : RationalField w c ≤ blocks :=
  adjoin_le_iff.mpr fun _ h => all_le_blocks (sums_le_all w c h)

variable {I : Type} {y : I → Limit} {f : I → ℝ}

omit [Sampling] in
private theorem split_slopes {s : Finset I} {k : I} (hk : k ∈ s)
    (hmin : ∀ i ∈ s, f k ≤ f i) (h : f k < c) :
    ∃ (t : Finset I) (e : ℝ), t ⊂ s ∧ f k < e ∧ e ≤ c ∧
      (∀ i ∈ t, e ≤ f i) ∧ ∀ i ∈ s, i ∈ t ∨ f i = f k := by
  let t := s.filter fun i => f k < f i
  let u := insert c (t.image f)
  obtain ⟨e,he,he'⟩ := u.exists_min_image id ⟨c,Finset.mem_insert_self ..⟩
  refine ⟨t,e,⟨Finset.filter_subset _ _,fun h => ?_⟩,?_,he' c (Finset.mem_insert_self ..),
    fun i hi => he' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)),fun i hi => ?_⟩
  · exact lt_irrefl _ (Finset.mem_filter.mp (h hk)).2
  · rcases Finset.mem_insert.mp he with rfl | he
    · exact h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp hi).2
  exact or_iff_not_imp_right.mpr fun hne =>
    Finset.mem_filter.mpr ⟨hi,(hmin i hi).lt_of_ne (Ne.symm hne)⟩

private theorem all_higher {s : Finset I} (hy : ∀ i, y i ∈ LineField w (f i))
    (hf : ∀ i ∈ s, d ≤ f i) :
    blocks.adjoinSet (y '' (s : Set I)) ≤ MixedField w d := by
  refine adjoinSet_le_iff.mpr ⟨blocks_le_field _ _,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact line_le_half _ (hf i hi) (hy i)

private theorem separate_group {s t : Finset I} (hy : ∀ i, y i ∈ LineField w (f i))
    (hf : ∀ i ∈ s, i ∈ t ∨ f i = d) :
    blocks.adjoinSet (y '' (s : Set I)) ≤ blocks.adjoinSet (y '' (t : Set I)) ⊔ LimitField w d := by
  let A := blocks.adjoinSet (y '' (t : Set I))
  have hl : A ≤ A ⊔ LimitField w d := le_sup_left
  have hr : LineField w d ≤ A ⊔ LimitField w d := sup_le_sup_right (le_adjoinSet ..) _
  refine adjoinSet_le_iff.mpr ⟨(le_adjoinSet ..).trans hl,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  rcases hf i hi with h | h
  · exact hl (subset_adjoinSet _ _ ⟨i,h,rfl⟩)
  exact hr (h ▸ hy i)

theorem eliminate (hx : x ∈ LineField w c) (hy : ∀ i, y i ∈ LineField w (f i))
    (hne : ∀ i, f i ≠ c) (ha : x ∈ (blocks.adjoinSet (Set.range y)).acl) : x ∈ blocks.acl := by
  obtain ⟨s,hs⟩ := mem_acl_adjoinSet_range.mp ha
  clear ha
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · simpa using hs
    obtain ⟨k,hk,hmin⟩ := s.exists_min_image f h
    rcases (hne k).lt_or_gt with hl | hl
    · obtain ⟨t,e,ht,he,he',hh,h'⟩ := split_slopes hk hmin hl
      exact ih t ht (remove_field (disjoint_fields w he)
        ((base_le ..).trans (le_adjoinSet ..)) (all_higher hy hh) ((le_acl _) (line_le_half w he' hx))
        (acl_mono (separate_group hy h') hs))
    exact remove_field (disjoint_fields w hl) (base_le w c) (blocks_le_field _ _)
      (acl_mono (all_higher hy hmin) hs) ((le_acl (LineField w c)) hx)

end TruthMines.DigitIndependence
