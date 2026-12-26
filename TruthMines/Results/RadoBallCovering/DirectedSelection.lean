module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Disjoint selection from a directed bound on pairs

Partition a finite union of measurable sets into cells. Count pairs of points
whose assigned sets meet. A bound on the measure of these pairs, valid on
every subfamily, yields a greedy selection weighted by the original set measures.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace TruthMines.Results.RadoBallCovering

open MeasureTheory Set Finset

variable {ι α : Type*} [MeasurableSpace α]

/-- Assign each point of a finite union to one member containing it. -/
private theorem assign_cells (S : Finset ι) (B : ι → Set α) (hB : ∀ i, MeasurableSet (B i)) :
    ∃ P : ι → Set α, (∀ i, MeasurableSet (P i)) ∧ (∀ i, P i ⊆ B i) ∧
      (S : Set ι).PairwiseDisjoint P ∧ (⋃ i ∈ S, P i) = ⋃ i ∈ S, B i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨B, hB, fun _ => Subset.rfl, by simp, rfl⟩
  | @insert a S ha ih =>
    obtain ⟨P, hm, hs, hd, he⟩ := ih
    let Q := fun i => if i = a then B a \ (⋃ j ∈ S, P j) else P i
    have hQ (i) (hi : i ∈ S) : Q i = P i := ite_eq_right (by rintro rfl; contradiction)
    have hQa : Q a = B a \ (⋃ j ∈ S, P j) := ite_eq_left rfl
    refine ⟨Q, ?_, ?_, ?_, ?_⟩
    · intro i
      unfold Q
      split
      · exact (hB a).diff (S.measurableSet_biUnion fun j _ => hm j)
      · exact hm i
    · intro i
      by_cases hi : i = a
      · subst i; rw [hQa]; exact sdiff_subset
      · simpa [Q, hi] using hs i
    · rw [coe_insert]
      refine Set.PairwiseDisjoint.insert (hd.mono_on fun i hi => (hQ i hi).le) ?_
      intro j hj _
      rw [hQa, hQ j hj]
      exact Set.disjoint_left.mpr fun p hp hpj => hp.2 (mem_iUnion₂.mpr ⟨j, hj, hpj⟩)
    · have hU : (⋃ i ∈ S, Q i) = ⋃ i ∈ S, P i :=
        Set.iUnion₂_congr fun i hi => hQ i hi
      rw [set_biUnion_insert, set_biUnion_insert, hQa, hU, sdiff_union_self, he]

variable {μ : Measure α} [SFinite μ]

open scoped Classical in
/-- Indices in the closed neighborhood of `i` in the intersection graph. -/
private def neighbors (B : ι → Set α) (S : Finset ι) (i : ι) : Finset ι :=
  S.filter fun j => ¬Disjoint (B i) (B j)

/-- Count each ordered pair of intersecting cells using one of two orientations. -/
private theorem conflict_bound (B P : ι → Set α) (A : ι → Set (α × α))
    (S : Finset ι) (hm : ∀ i, MeasurableSet (P i)) (hf : ∀ i, μ (P i) ≠ ⊤)
    (hd : (S : Set ι).PairwiseDisjoint P) (hA : ∀ i, MeasurableSet (A i))
    (hAf : ∀ i, (μ.prod μ) (A i) ≠ ⊤)
    (hcover : ∀ i j, ¬Disjoint (B i) (B j) →
      ∀ p ∈ P i, ∀ q ∈ P j, (p, q) ∈ A i ∨ (q, p) ∈ A j) :
    (∑ i ∈ S, μ.real (P i) * ∑ j ∈ neighbors B S i, μ.real (P j)) ≤
      2 * ∑ i ∈ S, (μ.prod μ).real (A i) := by
  classical
  let U := ⋃ i ∈ S, A i
  let D := fun i => ⋃ j ∈ neighbors B S i, P j
  have hUm : MeasurableSet U := S.measurableSet_biUnion fun i _ => hA i
  have hUf : (μ.prod μ) U ≠ ⊤ := measure_biUnion_ne_top S.finite_toSet fun i _ => hAf i
  have hswap : (μ.prod μ) (Prod.swap ⁻¹' U) = (μ.prod μ) U := by
    rw [← Measure.map_apply measurable_swap hUm, Measure.prod_swap]
  have hDm (i) : MeasurableSet (D i) :=
    (neighbors B S i).measurableSet_biUnion fun j _ => hm j
  have hDf (i) : μ (D i) ≠ ⊤ :=
    measure_biUnion_ne_top (neighbors B S i).finite_toSet fun j _ => hf j
  have hd' : (S : Set ι).PairwiseDisjoint (fun i => P i ×ˢ D i) := by
    intro i hi j hj hij
    exact Set.disjoint_left.mpr fun _ hp hq => Set.disjoint_left.mp (hd hi hj hij) hp.1 hq.1
  have hsub : (⋃ i ∈ S, P i ×ˢ D i) ⊆ U ∪ Prod.swap ⁻¹' U := by
    rintro ⟨p, q⟩ hpq
    obtain ⟨i, hi, hpi, hq⟩ := mem_iUnion₂.mp hpq
    obtain ⟨j, hj, hqj⟩ := mem_iUnion₂.mp (show q ∈ ⋃ j ∈ neighbors B S i, P j from hq)
    obtain ⟨hjS, hij⟩ := Finset.mem_filter.mp hj
    rcases hcover i j hij p hpi q hqj with h | h
    · exact Or.inl (mem_iUnion₂.mpr ⟨i, hi, h⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, hjS, h⟩)
  calc
    _ = (μ.prod μ).real (⋃ i ∈ S, P i ×ˢ D i) := by
      rw [measureReal_biUnion_finset hd' (fun i _ => (hm i).prod (hDm i))
        (fun i _ => by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (hf i) (hDf i))]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hn : (↑(neighbors B S i) : Set ι) ⊆ S := fun j hj => (Finset.mem_filter.mp hj).1
      rw [measureReal_prod_prod, show μ.real (D i) = _ from
        measureReal_biUnion_finset (hd.subset hn) (fun j _ => hm j) (fun j _ => hf j)]
    _ ≤ (μ.prod μ).real (U ∪ Prod.swap ⁻¹' U) :=
      measureReal_mono hsub (measure_union_ne_top hUf (hswap ▸ hUf))
    _ ≤ (μ.prod μ).real U + (μ.prod μ).real (Prod.swap ⁻¹' U) := measureReal_union_le _ _
    _ = 2 * (μ.prod μ).real U := by rw [Measure.real_def, Measure.real_def, hswap, two_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le S A) (by norm_num)

omit [MeasurableSpace α] in
/-- If the weighted average cost of deleting a closed neighborhood is small
on every induced subgraph, repeatedly select a set with small deletion cost. -/
private theorem greedy_selection (B : ι → Set α) (w b : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsupp : ∀ i, 0 < w i → (B i).Nonempty)
    (S : Finset ι) (havg : ∀ T ⊆ S,
      (∑ i ∈ T, w i * ∑ j ∈ neighbors B T i, w j) ≤ ∑ i ∈ T, w i * b i) :
    ∃ Y ⊆ S, (Y : Set ι).PairwiseDisjoint B ∧ ∑ i ∈ S, w i ≤ ∑ i ∈ Y, b i := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ i ∈ S, 0 < w i
    · have hsmall : ∃ i ∈ S, 0 < w i ∧ (∑ j ∈ neighbors B S i, w j) ≤ b i := by
        by_contra! hbad
        refine (havg S Finset.Subset.rfl).not_gt (Finset.sum_lt_sum ?_ ?_)
        · intro i hi
          rcases (hw i).eq_or_lt with he | hp
          · simp [← he]
          · exact (mul_lt_mul_of_pos_left (hbad i hi hp) hp).le
        · obtain ⟨i, hi, hp⟩ := h
          exact ⟨i, hi, mul_lt_mul_of_pos_left (hbad i hi hp) hp⟩
      obtain ⟨i, hi, hp, hcost⟩ := hsmall
      have hself : ¬Disjoint (B i) (B i) := by
        obtain ⟨x, hx⟩ := hsupp i hp
        exact Set.not_disjoint_iff.mpr ⟨x, hx, hx⟩
      let T := S.filter fun j => Disjoint (B i) (B j)
      have ht : T ⊂ S := filter_ssubset.mpr ⟨i, hi, hself⟩
      obtain ⟨Y, hY, hd, hsum⟩ := ih T ht fun U hU => havg U (hU.trans ht.1)
      have hn : i ∉ Y := fun hmem => hself (mem_filter.mp (hY hmem)).2
      refine ⟨insert i Y, insert_subset hi (hY.trans ht.1), ?_, ?_⟩
      · rw [coe_insert]
        exact hd.insert fun j hj _ => (mem_filter.mp (hY hj)).2
      · have he : (∑ j ∈ T, w j) + ∑ j ∈ neighbors B S i, w j = ∑ j ∈ S, w j :=
          sum_filter_add_sum_filter_not S (fun j => Disjoint (B i) (B j)) w
        rw [sum_insert hn, ← he, add_comm]
        exact add_le_add hcost hsum
    · push Not at h
      refine ⟨∅, empty_subset _, by simp, ?_⟩
      rw [sum_empty]
      exact sum_nonpos h

/-- A directed covering criterion for selecting disjoint sets.

For every measurable part `P` of `B i`, the allowed pairs `A i P` have product
measure at most `μ P * K * μ (B i)`. Whenever two sets meet, their corresponding
parts have all pairs covered in one orientation or the other. The selected
sets therefore retain a fraction at least `1 / (2 * K)` of the union measure. -/
theorem disjoint_selection_of_directed_pairs (μ : Measure α) [SFinite μ]
    (B : ι → Set α) (hB : ∀ i, MeasurableSet (B i)) (hBf : ∀ i, μ (B i) ≠ ⊤)
    (A : ι → Set α → Set (α × α)) {K : ℝ} (hK : 0 < K)
    (hA : ∀ i P, MeasurableSet P → P ⊆ B i → MeasurableSet (A i P))
    (hbound : ∀ i P, MeasurableSet P → P ⊆ B i →
      (μ.prod μ) (A i P) ≤ μ P * (ENNReal.ofReal K * μ (B i)))
    (hcover : ∀ i j, ¬Disjoint (B i) (B j) →
      ∀ P ⊆ B i, ∀ Q ⊆ B j, ∀ p ∈ P, ∀ q ∈ Q, (p, q) ∈ A i P ∨ (q, p) ∈ A j Q)
    (S : Finset ι) :
    ∃ Y ⊆ S, (Y : Set ι).PairwiseDisjoint B ∧
      ENNReal.ofReal (1 / (2 * K)) * μ (⋃ i ∈ S, B i) ≤ μ (⋃ i ∈ Y, B i) := by
  obtain ⟨P, hm, hs, hd, he⟩ := assign_cells S B hB
  have hf (i) := measure_ne_top_of_subset (hs i) (hBf i)
  have hsupp (i) (hi : 0 < μ.real (P i)) : (B i).Nonempty := by
    by_contra! h
    have hp : P i = ∅ := Set.eq_empty_of_subset_empty (h ▸ hs i)
    simp [hp] at hi
  have hfin (i) := ENNReal.mul_ne_top (hf i) (ENNReal.mul_ne_top
    (ENNReal.ofReal_ne_top (r := K)) (hBf i))
  have havg (T : Finset ι) (hT : T ⊆ S) :
      (∑ i ∈ T, μ.real (P i) * ∑ j ∈ neighbors B T i, μ.real (P j)) ≤
        ∑ i ∈ T, μ.real (P i) * (2 * K * μ.real (B i)) := by
    refine (conflict_bound B P (fun i => A i (P i)) T hm hf (hd.subset (coe_subset.mpr hT))
      (fun i => hA i _ (hm i) (hs i))
      (fun i => ne_top_of_le_ne_top (hfin i) (hbound i _ (hm i) (hs i)))
      (fun i j hij => hcover i j hij _ (hs i) _ (hs j))).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := ENNReal.toReal_mono (hfin i) (hbound i _ (hm i) (hs i))
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le] at h
    simp only [Measure.real_def]
    linarith
  obtain ⟨Y, hY, hdis, hsum⟩ := greedy_selection B (fun i => μ.real (P i))
    (fun i => 2 * K * μ.real (B i)) (fun _ => measureReal_nonneg) hsupp S havg
  refine ⟨Y, hY, hdis, ?_⟩
  have hU (T : Finset ι) : μ (⋃ i ∈ T, B i) ≠ ⊤ :=
    measure_biUnion_ne_top T.finite_toSet fun i _ => hBf i
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hU S)) (hU Y),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  change 1 / (2 * K) * μ.real (⋃ i ∈ S, B i) ≤ μ.real (⋃ i ∈ Y, B i)
  rw [← he, measureReal_biUnion_finset hd (fun i _ => hm i) (fun i _ => hf i),
    measureReal_biUnion_finset hdis (fun i _ => hB i) (fun i _ => hBf i),
    one_div, inv_mul_le_iff₀ (by positivity), Finset.mul_sum]
  exact hsum

end TruthMines.Results.RadoBallCovering
