module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import TruthMines.Core.Probability.StatMech.BernoulliEvents

/-!
# The Harris–FKG and van den Berg–Kesten inequalities

Let `A` and `B` be increasing events of the Bernoulli random set `setBer(u, p)`.

* `harris_fkg`: `P(A) P(B) ≤ P(A ∩ B)` if `A` and `B` are measurable;
* `disjointOccurrence A B`: the event `A □ B` that `A` and `B` are witnessed by disjoint finite sets
  of coordinates;
* `bk_inequality`: `P(A □ B) ≤ P(A) P(B)` if there are countably many coordinates;
* `exists_isUpperSet_local_symmDiff_le`: a measurable increasing event is approximated by
  increasing events which depend on finitely many coordinates.

For events depending on finitely many coordinates, both inequalities are proved by induction on
the number of coordinates, by conditioning on one of them (`measureReal_eq_sections`).

References: T. E. Harris, *Proc. Cambridge Philos. Soc.* 56 (1960) 13–20;
C. M. Fortuin, P. W. Kasteleyn and J. Ginibre, *Comm. Math. Phys.* 22 (1971) 89–103;
J. van den Berg and H. Kesten, *J. Appl. Probab.* 22 (1985) 556–569;
G. Grimmett, *Percolation*, 2nd ed., Sections 2.2 and 2.3.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure ProbabilityTheory unitInterval

variable {ι : Type*} {A B : Set (Set ι)} {u : Set ι}

/-! ## Conditioning on one coordinate -/

/-- The section of `A` in which the coordinate `e` is added. -/
def sectionInsert (e : ι) (A : Set (Set ι)) : Set (Set ι) := {ω | insert e ω ∈ A}

/-- The section of `A` in which the coordinate `e` is removed. -/
def sectionErase (e : ι) (A : Set (Set ι)) : Set (Set ι) := {ω | ω \ {e} ∈ A}

theorem isUpperSet_sectionInsert (hA : IsUpperSet A) (e : ι) : IsUpperSet (sectionInsert e A) :=
  fun _ _ h ↦ hA (Set.insert_subset_insert h)

theorem isUpperSet_sectionErase (hA : IsUpperSet A) (e : ι) : IsUpperSet (sectionErase e A) :=
  fun _ _ h ↦ hA (Set.sdiff_subset_sdiff_left h)

theorem sectionErase_subset_sectionInsert (hA : IsUpperSet A) (e : ι) :
    sectionErase e A ⊆ sectionInsert e A :=
  fun _ h ↦ hA (Set.sdiff_subset.trans (Set.subset_insert _ _)) h

section

variable [DecidableEq ι] {e : ι} {F : Finset ι}

theorem dependsOn_sectionInsert (hA : DependsOn (coordEvent A) (insert e F : Finset ι)) :
    DependsOn (coordEvent (sectionInsert e A)) F :=
  dependsOn_coordEvent_iff.2 fun ω ω' H ↦ dependsOn_coordEvent_iff.1 hA fun i hi ↦ by
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hi) with rfl | hi
    · simp
    · simp [H i hi]

theorem dependsOn_sectionErase (hA : DependsOn (coordEvent A) (insert e F : Finset ι)) :
    DependsOn (coordEvent (sectionErase e A)) F :=
  dependsOn_coordEvent_iff.2 fun ω ω' H ↦ dependsOn_coordEvent_iff.1 hA fun i hi ↦ by
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hi) with rfl | hi
    · simp
    · simp [H i hi]

/-- Conditioning a local event on the coordinate `e`. -/
theorem measureReal_eq_sections (he : e ∉ F)
    (hA : DependsOn (coordEvent A) (insert e F : Finset ι)) (p : I) :
    setBer(u, p).real A =
      setBer(u, p).real {ω | e ∈ ω} * setBer(u, p).real (sectionInsert e A) +
        (1 - setBer(u, p).real {ω | e ∈ ω}) * setBer(u, p).real (sectionErase e A) := by
  have hm : MeasurableSet {ω : Set ι | e ∈ ω} := measurableSet_of_dependsOn (dependsOn_mem e)
  have hd : Disjoint {e} F := by simpa using he
  have h₁ : A ∩ {ω | e ∈ ω} = {ω | e ∈ ω} ∩ sectionInsert e A := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, sectionInsert, and_comm (a := ω ∈ A)]
    exact and_congr_right fun h ↦ by rw [Set.insert_eq_of_mem h]
  have h₀ : A \ {ω | e ∈ ω} = {ω | e ∉ ω} ∩ sectionErase e A := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, sectionErase,
      and_comm (a := ω ∈ A)]
    exact and_congr_right fun h ↦ by rw [Set.sdiff_singleton_eq_self h]
  have hc : setBer(u, p).real {ω | e ∉ ω} = 1 - setBer(u, p).real {ω | e ∈ ω} :=
    probReal_compl_eq_one_sub hm
  rw [← measureReal_inter_add_sdiff (s := A) hm, h₁, h₀,
    measureReal_inter_of_dependsOn (dependsOn_mem e) (dependsOn_sectionInsert hA) hd,
    measureReal_inter_of_dependsOn (dependsOn_notMem e) (dependsOn_sectionErase hA) hd, hc]

end

/-! ## Local events -/

/-- An event which depends on no coordinate has probability `0` or `1`. -/
private theorem eq_empty_or_univ (hA : DependsOn (coordEvent A) (∅ : Finset ι)) :
    A = ∅ ∨ A = Set.univ := by
  have h (ω ω' : Set ι) : ω ∈ A ↔ ω' ∈ A := dependsOn_coordEvent_iff.1 hA (by simp)
  by_cases h0 : ∅ ∈ A
  · exact .inr (Set.eq_univ_of_forall fun ω ↦ (h _ _).1 h0)
  · exact .inl (Set.eq_empty_of_forall_notMem fun ω hω ↦ h0 ((h _ _).1 hω))

/-- **Harris' inequality** for increasing events which depend on finitely many coordinates. -/
theorem harris_of_dependsOn {F : Finset ι} (hA : DependsOn (coordEvent A) F)
    (hB : DependsOn (coordEvent B) F) (hA' : IsUpperSet A) (hB' : IsUpperSet B) (p : I) :
    setBer(u, p).real A * setBer(u, p).real B ≤ setBer(u, p).real (A ∩ B) := by
  classical
  induction F using Finset.induction_on generalizing A B with
  | empty =>
    rcases eq_empty_or_univ hA with rfl | rfl <;> simp
  | insert e F he ih =>
    have hAB : DependsOn (coordEvent (A ∩ B)) (insert e F : Finset ι) := by
      simpa only [Set.union_self] using dependsOn_coordEvent_inter hA hB
    rw [measureReal_eq_sections he hA, measureReal_eq_sections he hB,
      measureReal_eq_sections he hAB]
    have h₁ := ih (dependsOn_sectionInsert hA) (dependsOn_sectionInsert hB)
      (isUpperSet_sectionInsert hA' e) (isUpperSet_sectionInsert hB' e)
    have h₀ := ih (dependsOn_sectionErase hA) (dependsOn_sectionErase hB)
      (isUpperSet_sectionErase hA' e) (isUpperSet_sectionErase hB' e)
    have ha := measureReal_mono (μ := setBer(u, p)) (sectionErase_subset_sectionInsert hA' e)
    have hb := measureReal_mono (μ := setBer(u, p)) (sectionErase_subset_sectionInsert hB' e)
    have hq₀ : 0 ≤ setBer(u, p).real {ω | e ∈ ω} := measureReal_nonneg
    have hq₁ : setBer(u, p).real {ω | e ∈ ω} ≤ 1 := measureReal_le_one
    change _ ≤ _ * setBer(u, p).real (sectionInsert e A ∩ sectionInsert e B) +
      _ * setBer(u, p).real (sectionErase e A ∩ sectionErase e B)
    generalize setBer(u, p).real {ω | e ∈ ω} = q at *
    have e₁ := mul_le_mul_of_nonneg_left h₁ hq₀
    have e₀ := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.2 hq₁)
    have e₂ := mul_nonneg (mul_nonneg hq₀ (sub_nonneg.2 hq₁))
      (mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb))
    nlinarith

/-! ## Approximation by local events -/

/-- The configuration which agrees with `ω` on `F` and with `ω'` off `F`. -/
private def merge (F : Finset ι) (ω ω' : Set ι) : Set ι := {i | (i ∈ F ∧ i ∈ ω) ∨ (i ∉ F ∧ i ∈ ω')}

/-- Resampling the coordinates off `F` preserves the law of a Bernoulli random set. -/
private theorem measurePreserving_merge (F : Finset ι) (p : I) :
    MeasurePreserving (fun x : Set ι × Set ι ↦ merge F x.1 x.2)
      (setBer(u, p).prod setBer(u, p)) setBer(u, p) := by
  classical
  let P := infinitePi fun i : ι ↦ Ber(i ∈ u, False, p)
  let S : (ι → Prop) → Set ι := fun g ↦ {i | g i}
  let m : (ι → Prop) × (ι → Prop) → ι → Prop := fun x i ↦ if i ∈ F then x.1 i else x.2 i
  have hS : Measurable S := MeasurableEquiv.setOfPred.measurable
  have hm : Measurable m := measurable_pi_iff.2 fun i ↦ by
    by_cases hi : i ∈ F <;> simp only [m, hi, ite_true, ite_false] <;> fun_prop
  have hP : (P.prod P).map m = P := by
    refine eq_infinitePi _ fun s t ht ↦ ?_
    have h : m ⁻¹' Set.pi s t =
        Set.pi (s.filter (· ∈ F) : Finset ι) t ×ˢ Set.pi (s.filter (· ∉ F) : Finset ι) t := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter, m]
      constructor
      · exact fun h ↦ ⟨fun i hi ↦ by simpa [hi.2] using h i hi.1,
          fun i hi ↦ by simpa [hi.2] using h i hi.1⟩
      · intro h i hi
        by_cases hF : i ∈ F
        · simpa [hF] using h.1 i ⟨hi, hF⟩
        · simpa [hF] using h.2 i ⟨hi, hF⟩
    rw [map_apply hm (.pi s.countable_toSet fun i _ ↦ ht i), h, prod_prod,
      infinitePi_pi _ (fun i _ ↦ ht i), infinitePi_pi _ (fun i _ ↦ ht i),
      Finset.prod_filter_mul_prod_filter_not]
  have hmerge : Measurable fun x : Set ι × Set ι ↦ merge F x.1 x.2 := by
    refine measurable_set_iff.2 fun i ↦ ?_
    by_cases hi : i ∈ F
    · simp only [merge, hi, Set.mem_ofPred_eq, true_and, not_true_eq_false, false_and, or_false]
      exact (measurable_set_mem i).comp measurable_fst
    · simp only [merge, hi, Set.mem_ofPred_eq, false_and, not_false_eq_true, true_and, false_or]
      exact (measurable_set_mem i).comp measurable_snd
  refine ⟨hmerge, ?_⟩
  have hc : (fun x : Set ι × Set ι ↦ merge F x.1 x.2) ∘ Prod.map S S = S ∘ m := by
    funext x
    ext i
    by_cases hi : i ∈ F <;> simp [merge, S, m, hi]
  rw [setBernoulli_eq_map]
  change ((P.map S).prod (P.map S)).map _ = P.map S
  rw [map_prod_map _ _ hS hS, map_map hmerge (hS.prodMap hS), hc, ← map_map hS hm, hP]

/-- Every measurable event is approximated by local events. -/
private theorem exists_local_symmDiff_lt (hA : MeasurableSet A) (p : I) {ε : ENNReal}
    (hε : 0 < ε) : ∃ (F : Finset ι) (H : Set (Set ι)), DependsOn (coordEvent H) F ∧
      setBer(u, p) (symmDiff H A) < ε := by
  classical
  let C : Set (Set (Set ι)) := {H | ∃ F : Finset ι, DependsOn (coordEvent H) F}
  have hC : IsSetRing C := by
    have hu {E F : Finset ι} {H : Set (Set ι)} (h : DependsOn (coordEvent H) E) (hEF : E ⊆ F) :
        DependsOn (coordEvent H) F := h.mono (Finset.coe_subset.2 hEF)
    refine ⟨⟨∅, fun _ _ _ ↦ rfl⟩, ?_, ?_⟩ <;>
    · rintro H H' ⟨E, hE⟩ ⟨F, hF⟩
      refine ⟨E ∪ F, dependsOn_coordEvent_iff.2 fun ω ω' h ↦ ?_⟩
      have h₁ := dependsOn_coordEvent_iff.1 (hu hE Finset.subset_union_left) h
      have h₂ := dependsOn_coordEvent_iff.1 (hu hF Finset.subset_union_right) h
      simp only [Set.mem_union, Set.mem_sdiff, h₁, h₂]
  have hgen : (Set.instMeasurableSpace : MeasurableSpace (Set ι)) = .generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun H ⟨F, hF⟩ ↦
      measurableSet_of_dependsOn hF)
    have : @Measurable _ _ (.generateFrom C) _ (id : Set ι → Set ι) := by
      refine @measurable_set_iff _ _ (.generateFrom C) _ |>.2 fun i ↦ ?_
      exact @measurableSet_setOfPred _ (.generateFrom C) _ |>.1
        (MeasurableSpace.measurableSet_generateFrom ⟨{i}, dependsOn_mem i⟩)
    exact fun s hs ↦ by simpa using this hs
  obtain ⟨H, ⟨F, hF⟩, hH⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := setBer(u, p)) hC ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.2 ⟨∅, fun _ _ _ ↦ rfl⟩, by simp⟩ hgen hA hε
  exact ⟨F, H, hF, hH⟩

/-- Every measurable increasing event is approximated by increasing local events. -/
theorem exists_isUpperSet_local_symmDiff_le (hA : MeasurableSet A) (hA' : IsUpperSet A) (p : I)
    {ε : ENNReal} (hε : 0 < ε) : ∃ (F : Finset ι) (A' : Set (Set ι)),
      DependsOn (coordEvent A') F ∧ IsUpperSet A' ∧ setBer(u, p) (symmDiff A' A) ≤ 3 * ε := by
  obtain ⟨F, H, hF, hH⟩ := exists_local_symmDiff_lt (u := u) hA p hε
  set P := setBer(u, p)
  have hHm := measurableSet_of_dependsOn hF
  -- `A'` is the event that `A` has conditional probability more than `1 / 2` given the trace on `F`.
  let f (ω : Set ι) : ENNReal := P (merge F ω ⁻¹' A)
  let A' : Set (Set ι) := {ω | 2⁻¹ < f ω}
  have hm (ω : Set ι) : Measurable (merge F ω) :=
    (measurePreserving_merge (u := u) F p).measurable.comp measurable_prodMk_left
  have hHF (ω ω' : Set ι) : merge F ω ω' ∈ H ↔ ω ∈ H :=
    dependsOn_coordEvent_iff.1 hF fun i hi ↦ by simp [merge, Finset.mem_coe.1 hi]
  refine ⟨F, A', dependsOn_coordEvent_iff.2 fun ω ω' h ↦ ?_, fun ω ω' h hω ↦ ?_, ?_⟩
  · have : merge F ω = merge F ω' := by
      funext ω''
      ext i
      by_cases hi : i ∈ F
      · simp [merge, hi, h i hi]
      · simp [merge, hi]
    simp only [A', f, Set.mem_ofPred_eq, this]
  · refine lt_of_lt_of_le (show 2⁻¹ < f ω from hω) (measure_mono fun ω'' h'' ↦ hA' (fun i hi ↦ ?_) h'')
    exact hi.imp (fun hi ↦ ⟨hi.1, h hi.2⟩) id
  -- Off a small set, `A'` agrees with `H`.
  let N : Set (Set ι × Set ι) := (fun x ↦ merge F x.1 x.2) ⁻¹' symmDiff H A
  have hNm : MeasurableSet N :=
    (measurePreserving_merge (u := u) F p).measurable (hHm.symmDiff hA)
  have hN : ∫⁻ ω, P (Prod.mk ω ⁻¹' N) ∂P = P (symmDiff H A) := by
    rw [← prod_apply hNm]
    exact (measurePreserving_merge F p).measure_preimage (hHm.symmDiff hA).nullMeasurableSet
  have hsub : symmDiff A' H ⊆ {ω | 2⁻¹ ≤ P (Prod.mk ω ⁻¹' N)} := by
    rintro ω (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · refine (le_of_lt h₁).trans (measure_mono fun ω' h ↦ .inr ⟨h, fun h' ↦ h₂ ((hHF ω ω').1 h')⟩)
    · have hc : P (merge F ω ⁻¹' A)ᶜ = 1 - f ω := prob_compl_eq_one_sub (hm ω hA)
      refine le_trans ?_ (measure_mono fun ω' (h : ω' ∈ (merge F ω ⁻¹' A)ᶜ) ↦
        .inl ⟨(hHF ω ω').2 h₁, h⟩)
      rw [hc]
      refine ENNReal.le_sub_of_add_le_left (measure_ne_top _ _) ?_
      exact (add_le_add_left (not_lt.1 h₂) _).trans_eq (ENNReal.inv_two_add_inv_two)
  have hMarkov : P (symmDiff A' H) ≤ 2 * P (symmDiff H A) := by
    have h := mul_meas_ge_le_lintegral (μ := P) (measurable_measure_prodMk_left (ν := P) hNm) 2⁻¹
    rw [hN] at h
    calc P (symmDiff A' H) ≤ 2 * (2⁻¹ * P {ω | 2⁻¹ ≤ P (Prod.mk ω ⁻¹' N)}) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
          exact measure_mono hsub
      _ ≤ _ := by gcongr
  calc P (symmDiff A' A) ≤ P (symmDiff A' H) + P (symmDiff H A) := measure_symmDiff_le _ _ _
    _ ≤ 2 * ε + ε := add_le_add (hMarkov.trans (by gcongr)) hH.le
    _ = 3 * ε := by ring

/-- **Harris' inequality** (positive association, the FKG inequality for product measures):
increasing events of a Bernoulli random set are positively correlated. -/
theorem harris_fkg (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hA : IsUpperSet A)
    (hB : IsUpperSet B) (p : I) :
    setBer(u, p).real A * setBer(u, p).real B ≤ setBer(u, p).real (A ∩ B) := by
  classical
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set P := setBer(u, p)
  have hδ : 0 < ENNReal.ofReal (ε / 12) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨E, A', hE, hA'', hAA⟩ := exists_isUpperSet_local_symmDiff_le (u := u) hAm hA p hδ
  obtain ⟨F, B', hF, hB'', hBB⟩ := exists_isUpperSet_local_symmDiff_le (u := u) hBm hB p hδ
  have hreal {S : Set (Set ι)} (h : P S ≤ 3 * ENNReal.ofReal (ε / 12)) : P.real S ≤ ε / 4 := by
    refine (ENNReal.toReal_mono (by finiteness) h).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    norm_num
    ring
  have hAA := hreal hAA
  have hBB := hreal hBB
  have key := harris_of_dependsOn (u := u)
    (hE.mono (Finset.coe_subset.2 (Finset.subset_union_left (s₂ := F))))
    (hF.mono (Finset.coe_subset.2 (Finset.subset_union_right (s₁ := E)))) hA'' hB'' p
  have h₁ : P.real A ≤ P.real A' + ε / 4 := by
    refine ((measureReal_mono fun ω h ↦ ?_).trans (measureReal_union_le A' (symmDiff A' A))).trans
      (by gcongr)
    by_cases h' : ω ∈ A'
    · exact .inl h'
    · exact .inr (.inr ⟨h, h'⟩)
  have h₂ : P.real B ≤ P.real B' + ε / 4 := by
    refine ((measureReal_mono fun ω h ↦ ?_).trans (measureReal_union_le B' (symmDiff B' B))).trans
      (by gcongr)
    by_cases h' : ω ∈ B'
    · exact .inl h'
    · exact .inr (.inr ⟨h, h'⟩)
  have h₃ : P.real (A' ∩ B') ≤ P.real (A ∩ B) + (ε / 4 + ε / 4) := by
    refine ((measureReal_mono fun ω h ↦ ?_).trans (measureReal_union_le (A ∩ B)
      (symmDiff A' A ∪ symmDiff B' B))).trans
        (add_le_add_right ((measureReal_union_le _ _).trans (add_le_add hAA hBB)) _)
    by_cases h' : ω ∈ A
    · by_cases h'' : ω ∈ B
      · exact .inl ⟨h', h''⟩
      · exact .inr (.inr (.inl ⟨h.2, h''⟩))
    · exact .inr (.inl (.inl ⟨h.1, h'⟩))
  have a₁ : P.real A ≤ 1 := measureReal_le_one
  have b₁ : P.real B' ≤ 1 := measureReal_le_one
  have a₀ : 0 ≤ P.real A := measureReal_nonneg
  have b₀ : 0 ≤ P.real B' := measureReal_nonneg
  have e₁ : P.real A * P.real B ≤ P.real A * P.real B' + ε / 4 := by nlinarith
  have e₂ : P.real A * P.real B' ≤ P.real A' * P.real B' + ε / 4 := by nlinarith
  linarith

/-! ## Disjoint occurrence -/

/-- The disjoint occurrence `A □ B`: there are disjoint finite sets `K` and `L` of coordinates
such that the restriction of `ω` to `K` forces `A` and its restriction to `L` forces `B`. -/
def disjointOccurrence (A B : Set (Set ι)) : Set (Set ι) :=
  {ω | ∃ K L : Finset ι, Disjoint K L ∧ (∀ ω' : Set ι, (∀ i ∈ K, i ∈ ω' ↔ i ∈ ω) → ω' ∈ A) ∧
    ∀ ω' : Set ι, (∀ i ∈ L, i ∈ ω' ↔ i ∈ ω) → ω' ∈ B}

/-- Increasing events occur disjointly if they are witnessed by disjoint finite subsets. -/
theorem mem_disjointOccurrence_iff (hA : IsUpperSet A) (hB : IsUpperSet B) {ω : Set ι} :
    ω ∈ disjointOccurrence A B ↔
      ∃ K L : Finset ι, Disjoint K L ∧ ↑K ⊆ ω ∧ ↑L ⊆ ω ∧ ↑K ∈ A ∧ ↑L ∈ B := by
  classical
  constructor
  · rintro ⟨K, L, hKL, hK, hL⟩
    refine ⟨K.filter (· ∈ ω), L.filter (· ∈ ω), Finset.disjoint_filter_filter hKL,
      by simp [Set.subset_def], by simp [Set.subset_def], hK _ fun i hi ↦ by simp [hi],
      hL _ fun i hi ↦ by simp [hi]⟩
  · rintro ⟨K, L, hKL, hKω, hLω, hK, hL⟩
    exact ⟨K, L, hKL, fun ω' h ↦ hA (fun i hi ↦ (h i hi).2 (hKω hi)) hK,
      fun ω' h ↦ hB (fun i hi ↦ (h i hi).2 (hLω hi)) hL⟩

theorem disjointOccurrence_mono {A' B' : Set (Set ι)} (hA : A ⊆ A') (hB : B ⊆ B') :
    disjointOccurrence A B ⊆ disjointOccurrence A' B' :=
  fun _ ⟨K, L, hKL, hK, hL⟩ ↦ ⟨K, L, hKL, fun ω' h ↦ hA (hK ω' h), fun ω' h ↦ hB (hL ω' h)⟩

theorem dependsOn_disjointOccurrence {F : Finset ι} (hA : DependsOn (coordEvent A) F)
    (hB : DependsOn (coordEvent B) F) (hA' : IsUpperSet A) (hB' : IsUpperSet B) :
    DependsOn (coordEvent (disjointOccurrence A B)) F := by
  classical
  refine dependsOn_coordEvent_of_imp fun ω ω' H hω ↦ ?_
  obtain ⟨K, L, hKL, hK, hL, hKA, hLB⟩ := (mem_disjointOccurrence_iff hA' hB').1 hω
  refine (mem_disjointOccurrence_iff hA' hB').2 ⟨K ∩ F, L ∩ F,
    hKL.mono Finset.inter_subset_left Finset.inter_subset_left, fun i hi ↦ ?_, fun i hi ↦ ?_,
    (dependsOn_coordEvent_iff.1 hA fun i hi ↦ ?_).1 hKA,
    (dependsOn_coordEvent_iff.1 hB fun i hi ↦ ?_).1 hLB⟩
  · have hi := Finset.mem_inter.1 (Finset.mem_coe.1 hi)
    exact (H i hi.2).1 (hK hi.1)
  · have hi := Finset.mem_inter.1 (Finset.mem_coe.1 hi)
    exact (H i hi.2).1 (hL hi.1)
  · simp [Finset.mem_coe.1 hi]
  · simp [Finset.mem_coe.1 hi]

/-- The section of `A □ B` without `e` is contained in `A₀ □ B₀`. -/
private theorem sectionErase_disjointOccurrence (hA : IsUpperSet A) (hB : IsUpperSet B) (e : ι) :
    sectionErase e (disjointOccurrence A B) ⊆
      disjointOccurrence (sectionErase e A) (sectionErase e B) := by
  intro ω hω
  obtain ⟨K, L, hKL, hK, hL, hKA, hLB⟩ := (mem_disjointOccurrence_iff hA hB).1 hω
  refine (mem_disjointOccurrence_iff (isUpperSet_sectionErase hA e)
    (isUpperSet_sectionErase hB e)).2 ⟨K, L, hKL, hK.trans Set.sdiff_subset,
      hL.trans Set.sdiff_subset, ?_, ?_⟩
  · change (K : Set ι) \ {e} ∈ A
    rwa [Set.sdiff_singleton_eq_self fun h ↦ (hK h).2 rfl]
  · change (L : Set ι) \ {e} ∈ B
    rwa [Set.sdiff_singleton_eq_self fun h ↦ (hL h).2 rfl]

/-- In the section of `A □ B` with `e`, only one of the two witnesses uses `e`. -/
private theorem sectionInsert_disjointOccurrence (hA : IsUpperSet A) (hB : IsUpperSet B) (e : ι) :
    sectionInsert e (disjointOccurrence A B) ⊆
      disjointOccurrence (sectionErase e A) (sectionInsert e B) ∪
        disjointOccurrence (sectionInsert e A) (sectionErase e B) := by
  classical
  intro ω hω
  obtain ⟨K, L, hKL, hK, hL, hKA, hLB⟩ := (mem_disjointOccurrence_iff hA hB).1 hω
  -- A witness which avoids `e` stays a witness, and `e` can be removed from the other one.
  have h₀ {K : Finset ι} {A : Set (Set ι)} (hK : ↑K ⊆ insert e ω) (hKA : ↑K ∈ A) (he : e ∉ K) :
      ↑K ⊆ ω ∧ ↑K ∈ sectionErase e A := by
    refine ⟨fun i hi ↦ (hK hi).resolve_left fun h ↦ he (h ▸ hi), ?_⟩
    change (K : Set ι) \ {e} ∈ A
    rwa [Set.sdiff_singleton_eq_self (by simpa using he)]
  have h₁ {K : Finset ι} {A : Set (Set ι)} (hA : IsUpperSet A) (hK : ↑K ⊆ insert e ω)
      (hKA : ↑K ∈ A) : ↑(K.erase e) ⊆ ω ∧ ↑(K.erase e) ∈ sectionInsert e A := by
    constructor
    · intro i hi
      have hi := Finset.mem_erase.1 (Finset.mem_coe.1 hi)
      exact (hK hi.2).resolve_left hi.1
    · refine hA (fun i hi ↦ ?_) hKA
      by_cases h : i = e
      · exact .inl h
      · exact .inr (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h, hi⟩))
  by_cases he : e ∈ K
  · have hL' := h₀ hL hLB (Finset.disjoint_left.1 hKL he)
    have hK' := h₁ hA hK hKA
    exact .inr ((mem_disjointOccurrence_iff (isUpperSet_sectionInsert hA e)
      (isUpperSet_sectionErase hB e)).2 ⟨K.erase e, L, hKL.mono_left (Finset.erase_subset _ _),
        hK'.1, hL'.1, hK'.2, hL'.2⟩)
  · have hK' := h₀ hK hKA he
    have hL' := h₁ hB hL hLB
    exact .inl ((mem_disjointOccurrence_iff (isUpperSet_sectionErase hA e)
      (isUpperSet_sectionInsert hB e)).2 ⟨K, L.erase e, hKL.mono_right (Finset.erase_subset _ _),
        hK'.1, hL'.1, hK'.2, hL'.2⟩)

/-- The **van den Berg–Kesten inequality** for increasing events which depend on finitely many
coordinates. -/
theorem bk_of_dependsOn {F : Finset ι} (hA : DependsOn (coordEvent A) F)
    (hB : DependsOn (coordEvent B) F) (hA' : IsUpperSet A) (hB' : IsUpperSet B) (p : I) :
    setBer(u, p).real (disjointOccurrence A B) ≤ setBer(u, p).real A * setBer(u, p).real B := by
  classical
  induction F using Finset.induction_on generalizing A B with
  | empty =>
    have h (A : Set (Set ι)) (ω : Set ι) (hω : ω ∉ A) (K : Finset ι) :
        ¬ ∀ ω' : Set ι, (∀ i ∈ K, i ∈ ω' ↔ i ∈ ω) → ω' ∈ A := fun H ↦ hω (H ω fun _ _ ↦ Iff.rfl)
    rcases eq_empty_or_univ hA with rfl | rfl
    · have : disjointOccurrence ∅ B = ∅ := Set.eq_empty_of_forall_notMem
        fun ω ⟨K, L, _, hK, _⟩ ↦ h ∅ ω (Set.notMem_empty _) K hK
      simp [this]
    · rcases eq_empty_or_univ hB with rfl | rfl
      · have : disjointOccurrence (Set.univ : Set (Set ι)) ∅ = ∅ := Set.eq_empty_of_forall_notMem
          fun ω ⟨K, L, _, _, hL⟩ ↦ h ∅ ω (Set.notMem_empty _) L hL
        simp [this]
      · simp
  | insert e F he ih =>
    set P := setBer(u, p)
    have a₀ := dependsOn_sectionErase hA
    have a₁ := dependsOn_sectionInsert hA
    have b₀ := dependsOn_sectionErase hB
    have b₁ := dependsOn_sectionInsert hB
    have a₀' := isUpperSet_sectionErase hA' e
    have a₁' := isUpperSet_sectionInsert hA' e
    have b₀' := isUpperSet_sectionErase hB' e
    have b₁' := isUpperSet_sectionInsert hB' e
    have hAs := sectionErase_subset_sectionInsert hA' e
    have hBs := sectionErase_subset_sectionInsert hB' e
    have c₀ := sectionErase_disjointOccurrence hA' hB' e
    have c₁ := sectionInsert_disjointOccurrence hA' hB' e
    have h₀₀ := (measureReal_mono (μ := P) c₀).trans (ih a₀ b₀ a₀' b₀')
    have h₁₁ : P.real (sectionInsert e (disjointOccurrence A B)) ≤ _ :=
      (measureReal_mono (c₁.trans (Set.union_subset (disjointOccurrence_mono hAs subset_rfl)
        (disjointOccurrence_mono subset_rfl hBs)))).trans (ih a₁ b₁ a₁' b₁')
    have h₀₁ : P.real (sectionInsert e (disjointOccurrence A B)) +
        P.real (sectionErase e (disjointOccurrence A B)) ≤
          P.real (sectionErase e A) * P.real (sectionInsert e B) +
            P.real (sectionInsert e A) * P.real (sectionErase e B) := by
      refine (add_le_add (measureReal_mono c₁) (measureReal_mono (c₀.trans (Set.subset_inter
        (disjointOccurrence_mono subset_rfl hBs) (disjointOccurrence_mono hAs subset_rfl))))).trans
          ?_
      rw [measureReal_union_add_inter
        (measurableSet_of_dependsOn (dependsOn_disjointOccurrence a₁ b₀ a₁' b₀'))]
      exact add_le_add (ih a₀ b₁ a₀' b₁') (ih a₁ b₀ a₁' b₀')
    rw [measureReal_eq_sections he (dependsOn_disjointOccurrence hA hB hA' hB'),
      measureReal_eq_sections he hA, measureReal_eq_sections he hB]
    have hq₀ : 0 ≤ P.real {ω | e ∈ ω} := measureReal_nonneg
    have hq₁ : 0 ≤ 1 - P.real {ω | e ∈ ω} := sub_nonneg.2 measureReal_le_one
    generalize P.real {ω | e ∈ ω} = q at *
    have e₁ := mul_le_mul_of_nonneg_left h₁₁ (mul_nonneg hq₀ hq₀)
    have e₂ := mul_le_mul_of_nonneg_left h₀₀ (mul_nonneg hq₁ hq₁)
    have e₃ := mul_le_mul_of_nonneg_left h₀₁ (mul_nonneg hq₀ hq₁)
    linarith

/-- The **van den Berg–Kesten inequality**: the probability that two increasing events occur
disjointly is at most the product of their probabilities. -/
theorem bk_inequality [Countable ι] (hA : IsUpperSet A) (hB : IsUpperSet B) (p : I) :
    setBer(u, p).real (disjointOccurrence A B) ≤ setBer(u, p).real A * setBer(u, p).real B := by
  classical
  -- The restriction of an increasing event to a finite set of coordinates.
  let R (A : Set (Set ι)) (F : Finset ι) : Set (Set ι) := {ω | ω ∩ F ∈ A}
  have hR {A : Set (Set ι)} (hA : IsUpperSet A) (F : Finset ι) :
      DependsOn (coordEvent (R A F)) F ∧ IsUpperSet (R A F) ∧ R A F ⊆ A := by
    refine ⟨dependsOn_coordEvent_iff.2 fun ω ω' H ↦ ?_,
      fun _ _ h ↦ hA (Set.inter_subset_inter_left _ h), fun _ h ↦ hA Set.inter_subset_left h⟩
    have : ω ∩ F = ω' ∩ F := Set.ext fun i ↦ and_congr_left fun hi ↦ H i hi
    simp only [R, Set.mem_ofPred_eq, this]
  have hmono {A : Set (Set ι)} (hA : IsUpperSet A) : Monotone (R A) := fun F F' h ω ↦
    hA (Set.inter_subset_inter_right _ (Finset.coe_subset.2 h))
  have hcover : disjointOccurrence A B ⊆ ⋃ F, disjointOccurrence (R A F) (R B F) := by
    intro ω hω
    obtain ⟨K, L, hKL, hK, hL, hKA, hLB⟩ := (mem_disjointOccurrence_iff hA hB).1 hω
    refine Set.mem_iUnion.2 ⟨K ∪ L, (mem_disjointOccurrence_iff (hR hA _).2.1 (hR hB _).2.1).2
      ⟨K, L, hKL, hK, hL, ?_, ?_⟩⟩
    · change (K : Set ι) ∩ ↑(K ∪ L) ∈ A
      rwa [Set.inter_eq_left.2 (by simp)]
    · change (L : Set ι) ∩ ↑(K ∪ L) ∈ B
      rwa [Set.inter_eq_left.2 (by simp)]
  have hdir : Directed (· ⊆ ·) fun F ↦ disjointOccurrence (R A F) (R B F) :=
    Monotone.directed_le fun F F' h ↦ disjointOccurrence_mono (hmono hA h) (hmono hB h)
  have key (F : Finset ι) : setBer(u, p) (disjointOccurrence (R A F) (R B F)) ≤
      setBer(u, p) A * setBer(u, p) B := by
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
    exact (bk_of_dependsOn (hR hA F).1 (hR hB F).1 (hR hA F).2.1 (hR hB F).2.1 p).trans
      (mul_le_mul (measureReal_mono (hR hA F).2.2) (measureReal_mono (hR hB F).2.2)
        measureReal_nonneg measureReal_nonneg)
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) ?_
  exact (measure_mono hcover).trans (hdir.measure_iUnion.trans_le (iSup_le key))

end TruthMines.Core.Probability.StatMech
