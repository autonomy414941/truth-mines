module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import TruthMines.Core.Probability.StatMech.BernoulliEvents

/-!
# Resampling a Bernoulli random set

If the coordinates off a finite set `F` are replaced by those of an independent copy, the law of a
Bernoulli random set does not change (`measurePreserving_merge`). Consequences:

* `measure_eq_zero_or_one_of_finite_symmDiff`: an event which is not affected by changing finitely
  many coordinates has probability `0` or `1` (Kolmogorov);
* `measure_insert_mem_eq_zero`: insertion tolerance. For `p > 0`, adding a point of `u` to the
  random set maps no event of positive probability into a null event.

Two statements hold for the law of any random set, or for any finite measure:

* `exists_local_symmDiff_lt`: every measurable event is approximated by events which depend on
  finitely many coordinates;
* `measureReal_le_mul_of_local`: an inequality `ν ≤ C μ` for these local events holds for all
  measurable events.

Reference: R. Lyons and Y. Peres, *Probability on Trees and Networks*, Chapter 7.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure ProbabilityTheory unitInterval

variable {ι : Type*} {A B : Set (Set ι)} {u : Set ι}

/-- The configuration which agrees with `ω` on `F` and with `ω'` off `F`. -/
def merge (F : Finset ι) (ω ω' : Set ι) : Set ι := {i | (i ∈ F ∧ i ∈ ω) ∨ (i ∉ F ∧ i ∈ ω')}

/-- Resampling the coordinates off `F` preserves the law of a Bernoulli random set. -/
theorem measurePreserving_merge (F : Finset ι) (p : I) :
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
theorem exists_local_symmDiff_lt (μ : Measure (Set ι)) [IsFiniteMeasure μ] (hA : MeasurableSet A)
    {ε : ENNReal} (hε : 0 < ε) : ∃ (F : Finset ι) (H : Set (Set ι)), DependsOn (coordEvent H) F ∧
      μ (symmDiff H A) < ε := by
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
    (μ := μ) hC ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.2 ⟨∅, fun _ _ _ ↦ rfl⟩, by simp⟩ hgen hA hε
  exact ⟨F, H, hF, hH⟩

/-- An inequality between two finite measures which holds for local events holds for all measurable
events. -/
theorem measureReal_le_mul_of_local {μ ν : Measure (Set ι)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ (F : Finset ι) (H : Set (Set ι)), DependsOn (coordEvent H) F →
      ν.real H ≤ C * μ.real H) (hA : MeasurableSet A) : ν.real A ≤ C * μ.real A := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨F, H, hF, hH⟩ := exists_local_symmDiff_lt (μ + ν) hA
    (ε := ENNReal.ofReal (ε / (C + 1))) (by simp only [ENNReal.ofReal_pos]; positivity)
  have hHm := measurableSet_of_dependsOn hF
  have h₁ : μ.real (symmDiff H A) ≤ ε / (C + 1) := ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((Measure.le_add_right le_rfl _).trans hH.le)
  have h₂ : ν.real (symmDiff H A) ≤ ε / (C + 1) := ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((Measure.le_add_left le_rfl _).trans hH.le)
  have h₃ := (abs_le.1 (abs_measureReal_sub_le_measureReal_symmDiff (μ := μ)
    hHm.nullMeasurableSet hA.nullMeasurableSet)).2
  have h₄ := (abs_le.1 (abs_measureReal_sub_le_measureReal_symmDiff (μ := ν)
    hHm.nullMeasurableSet hA.nullMeasurableSet)).1
  calc ν.real A ≤ ν.real H + ε / (C + 1) := by linarith
    _ ≤ C * μ.real H + ε / (C + 1) := by linarith [h F H hF]
    _ ≤ C * (μ.real A + ε / (C + 1)) + ε / (C + 1) := by gcongr; linarith
    _ = C * μ.real A + ε := by field_simp; ring

/-- **Zero-one law.** An event which is not affected by finite changes has probability `0` or
`1`. -/
theorem measure_eq_zero_or_one_of_finite_symmDiff (hA : MeasurableSet A)
    (h : ∀ ω ω' : Set ι, (symmDiff ω ω').Finite → ω ∈ A → ω' ∈ A) (p : I) :
    setBer(u, p) A = 0 ∨ setBer(u, p) A = 1 := by
  -- `A` is independent of every local event.
  have hind {F : Finset ι} {H : Set (Set ι)} (hH : DependsOn (coordEvent H) F) :
      setBer(u, p).real (A ∩ H) = setBer(u, p).real A * setBer(u, p).real H := by
    have hmA (ω ω' : Set ι) : merge F ω ω' ∈ A ↔ ω' ∈ A := by
      have hfin : (symmDiff (merge F ω ω') ω').Finite := by
        refine F.finite_toSet.subset fun i hi ↦ ?_
        by_contra hiF
        have hiF' : i ∉ F := hiF
        simp [Set.mem_symmDiff, merge, hiF'] at hi
      exact ⟨h _ _ hfin, h _ _ (symmDiff_comm (merge F ω ω') ω' ▸ hfin)⟩
    have hmH (ω ω' : Set ι) : merge F ω ω' ∈ H ↔ ω ∈ H :=
      dependsOn_coordEvent_iff.1 hH fun i hi ↦ by
        have hi : i ∈ F := hi
        simp [merge, hi]
    have hpre : (fun x : Set ι × Set ι ↦ merge F x.1 x.2) ⁻¹' (A ∩ H) = H ×ˢ A := by
      ext x
      simp [hmA, hmH, and_comm]
    rw [measureReal_def, ← (measurePreserving_merge F p).measure_preimage
      (hA.inter (measurableSet_of_dependsOn hH)).nullMeasurableSet, hpre, prod_prod,
      ENNReal.toReal_mul, mul_comm]
    rfl
  -- Approximate `A` by a local event.
  have hsq : setBer(u, p).real A = setBer(u, p).real A * setBer(u, p).real A := by
    refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
    obtain ⟨F, H, hH, hε'⟩ := exists_local_symmDiff_lt setBer(u, p) hA
      (ε := ENNReal.ofReal (ε / 2)) (by simpa using hε)
    have hd : setBer(u, p).real (symmDiff H A) ≤ ε / 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hε'.le
    have hHm := measurableSet_of_dependsOn hH
    have h₁ : |setBer(u, p).real H - setBer(u, p).real A| ≤ ε / 2 :=
      (abs_measureReal_sub_le_measureReal_symmDiff hHm.nullMeasurableSet
        hA.nullMeasurableSet).trans hd
    have h₂ : setBer(u, p).real A - setBer(u, p).real (A ∩ H) ≤ ε / 2 := by
      rw [← measureReal_sdiff_add_inter (μ := setBer(u, p)) (s := A) hHm]
      have : setBer(u, p).real (A \ H) ≤ setBer(u, p).real (symmDiff H A) :=
        measureReal_mono (Set.subset_union_right)
      linarith
    have h₃ : setBer(u, p).real (A ∩ H) ≤ setBer(u, p).real A :=
      measureReal_mono Set.inter_subset_left
    have h₄ := hind hH
    have h₅ : (0 : ℝ) ≤ setBer(u, p).real A := measureReal_nonneg
    have h₆ : setBer(u, p).real A ≤ 1 := measureReal_le_one
    rw [abs_le] at h₁ ⊢
    constructor <;> nlinarith
  have h01 : setBer(u, p).real A = 0 ∨ setBer(u, p).real A = 1 := by
    rcases eq_or_ne (setBer(u, p).real A) 0 with h0 | h0
    · exact .inl h0
    · exact .inr (mul_left_cancel₀ h0 (by linarith))
  refine h01.imp (fun h0 ↦ (measureReal_eq_zero_iff).1 h0) fun h1 ↦ ?_
  rw [← ENNReal.toReal_eq_one_iff]
  exact h1

/-- **Insertion tolerance.** If `A` is a null event and `p > 0`, then almost surely adding the
point `e` to the random set does not lead to `A`. -/
theorem measure_insert_mem_eq_zero (hA : MeasurableSet A) {e : ι} (he : e ∈ u) {p : I}
    (hp : 0 < (p : ℝ)) (h : setBer(u, p) A = 0) : setBer(u, p) {ω | insert e ω ∈ A} = 0 := by
  have hsub : {ω : Set ι | e ∈ ω} ×ˢ {ω | insert e ω ∈ A} ⊆
      (fun x : Set ι × Set ι ↦ merge {e} x.1 x.2) ⁻¹' A := by
    rintro ⟨ω, ω'⟩ ⟨h₁, h₂⟩
    have : merge {e} ω ω' = insert e ω' := by
      ext i
      by_cases hi : i = e
      · simp_all [merge]
      · simp [merge, hi]
    change merge {e} ω ω' ∈ A
    rw [this]
    exact h₂
  have h0 := measure_mono_null hsub
    (((measurePreserving_merge {e} p).measure_preimage hA.nullMeasurableSet).trans h)
  rw [prod_prod, mul_eq_zero] at h0
  refine h0.resolve_left fun h1 ↦ hp.ne' ?_
  have h2 := measureReal_trace (u := u) (F := {e}) (by simpa using he) {e} p
  rw [traceWeight, measureReal_def] at h2
  simpa [h1] using h2.symm

end TruthMines.Core.Probability.StatMech
