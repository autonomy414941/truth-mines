module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import TruthMines.Core.Probability.StatMech.BernoulliEvents

/-!
# Local convergence of the laws of random sets

Let `ι` be countable. The laws of random subsets of `ι` form a compact space for the convergence of
the probabilities of all events which depend on finitely many coordinates. A law is determined by
the probabilities that the random set contains a given finite set (`measure_ext_of_subset`). Hence
laws converge if these probabilities do (`exists_measure_tendsto`). This is how infinite-volume
measures are obtained from measures in finite volume.

Inequalities for increasing events pass from local events to all measurable events. The reason is
that every measurable increasing event is approximated from inside by a decreasing intersection of
local increasing events (`exists_local_isUpperSet_approx`). This gives stochastic domination
(`measureReal_le_of_local`) and positive association (`measureReal_mul_le_of_local`). If one law
dominates another one and all coordinates have the same probabilities, then the laws are equal
(`measure_eq_of_le_of_forall_mem`).

References: H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., Section 4.1;
G. Grimmett, *The Random-Cluster Model*, Springer, 2006, Section 4.1.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure Filter Topology

variable {ι : Type*}

theorem dependsOn_subset (K : Finset ι) : DependsOn (coordEvent {ω : Set ι | ↑K ⊆ ω}) K :=
  dependsOn_coordEvent_iff.2 fun _ _ H ↦ forall₂_congr fun i hi ↦ H i hi

/-- The law of a random set is determined by the probabilities that it contains a finite set. -/
theorem measure_ext_of_subset {μ ν : Measure (Set ι)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : ∀ K : Finset ι, μ.real {ω | ↑K ⊆ ω} = ν.real {ω | ↑K ⊆ ω}) : μ = ν := by
  classical
  let C : Set (Set (Set ι)) := Set.range fun K : Finset ι ↦ {ω : Set ι | ↑K ⊆ ω}
  have hgen : (Set.instMeasurableSpace : MeasurableSpace (Set ι)) = .generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · have : @Measurable _ _ (.generateFrom C) _ (id : Set ι → Set ι) := by
        refine @measurable_set_iff _ _ (.generateFrom C) _ |>.2 fun i ↦ ?_
        exact @measurableSet_setOfPred _ (.generateFrom C) _ |>.1
          (MeasurableSpace.measurableSet_generateFrom ⟨{i}, by simp⟩)
      exact fun s hs ↦ by simpa using this hs
    · rintro _ ⟨K, rfl⟩
      exact measurableSet_of_dependsOn (dependsOn_subset K)
  refine ext_of_generate_finite C hgen ?_ ?_ (by simp)
  · rintro _ ⟨K, rfl⟩ _ ⟨L, rfl⟩ -
    exact ⟨K ∪ L, by ext ω; simp⟩
  · rintro _ ⟨K, rfl⟩
    exact (measureReal_eq_measureReal_iff).1 (h K)

open Classical in
variable (ι) in
/-- Random sets as random `0`-`1` functions. -/
private noncomputable def boolEquiv : (ι → Bool) ≃ᵐ Set ι where
  toFun x := {i | x i = true}
  invFun ω i := decide (i ∈ ω)
  left_inv x := by ext i; simp
  right_inv ω := by ext i; simp
  measurable_toFun := measurable_set_iff.2 fun i ↦
    (Measurable.of_discrete (f := fun b : Bool ↦ b = true)).comp (measurable_pi_apply i)
  measurable_invFun := measurable_pi_iff.2 fun i ↦
    (Measurable.of_discrete (f := fun P : Prop ↦ decide P)).comp (measurable_set_mem i)

/-- Along an ultrafilter, the laws of random sets converge on local events. -/
private theorem exists_measure_tendsto_ultrafilter [Countable ι] {κ : Type*} (U : Ultrafilter κ)
    {μs : κ → Measure (Set ι)} (hμ : ∀ k, IsProbabilityMeasure (μs k)) :
    ∃ μ : Measure (Set ι), IsProbabilityMeasure μ ∧ ∀ (F : Finset ι) (A : Set (Set ι)),
      DependsOn (coordEvent A) F → Tendsto (fun k ↦ (μs k).real A) U (𝓝 (μ.real A)) := by
  classical
  let e := boolEquiv ι
  have he : Measurable e := e.measurable
  have he' : Measurable e.symm := e.symm.measurable
  let νs : κ → ProbabilityMeasure (ι → Bool) := fun k ↦
    ⟨(μs k).map e.symm, (isProbabilityMeasure_map_iff he'.aemeasurable).2 (hμ k)⟩
  obtain ⟨ν, -, hν⟩ := isCompact_univ.ultrafilter_le_nhds (U.map νs) (by simp)
  have hν : Tendsto νs U (𝓝 ν) := hν
  refine ⟨(ν : Measure (ι → Bool)).map e, (isProbabilityMeasure_map_iff he.aemeasurable).2 ν.2,
    fun F A hA ↦ ?_⟩
  have hAm := measurableSet_of_dependsOn hA
  -- Local events are open and closed.
  have hcl : IsClopen (e ⁻¹' A) := by
    have : e ⁻¹' A = (fun x (i : F) ↦ x i) ⁻¹' {g | {i | ∃ hi : i ∈ F, g ⟨i, hi⟩ = true} ∈ A} := by
      ext x
      exact dependsOn_coordEvent_iff.1 hA fun i hi ↦ ⟨fun hx ↦ ⟨hi, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
    rw [this]
    exact (isClopen_discrete _).preimage (by fun_prop)
  have h₁ := (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hν hcl)
  have h₂ := (NNReal.continuous_coe.tendsto _).comp h₁
  have h₃ (k : κ) : ((νs k (e ⁻¹' A) : NNReal) : ℝ) = (μs k).real A := by
    change ((μs k).map e.symm).real (e ⁻¹' A) = _
    rw [map_measureReal_apply he' (he hAm), ← Set.preimage_comp]
    simp
  have h₄ : ((ν (e ⁻¹' A) : NNReal) : ℝ) = ((ν : Measure (ι → Bool)).map e).real A := by
    rw [map_measureReal_apply he hAm]
    rfl
  rw [← h₄]
  exact h₂.congr h₃

/-- **Existence of local limits.** If the probabilities that the random sets contain `K` converge
for every finite set `K`, then there is a law to which the probabilities of all local events
converge. -/
theorem exists_measure_tendsto [Countable ι] {κ : Type*} {L : Filter κ} [L.NeBot]
    {μs : κ → Measure (Set ι)} (hμ : ∀ k, IsProbabilityMeasure (μs k))
    (h : ∀ K : Finset ι, ∃ c, Tendsto (fun k ↦ (μs k).real {ω | ↑K ⊆ ω}) L (𝓝 c)) :
    ∃ μ : Measure (Set ι), IsProbabilityMeasure μ ∧ ∀ (F : Finset ι) (A : Set (Set ι)),
      DependsOn (coordEvent A) F → Tendsto (fun k ↦ (μs k).real A) L (𝓝 (μ.real A)) := by
  choose c hc using h
  obtain ⟨μ, hμp, hμt⟩ := exists_measure_tendsto_ultrafilter (Ultrafilter.of L) hμ
  refine ⟨μ, hμp, fun F A hA ↦ tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU ↦ ?_⟩
  obtain ⟨ν, hνp, hνt⟩ := exists_measure_tendsto_ultrafilter U hμ
  have : ν = μ := measure_ext_of_subset fun K ↦
    (tendsto_nhds_unique (hνt K _ (dependsOn_subset K)) ((hc K).mono_left hU)).trans
      (tendsto_nhds_unique (hμt K _ (dependsOn_subset K))
        ((hc K).mono_left (Ultrafilter.of_le L))).symm
  exact this ▸ hνt F A hA

/-! ## Increasing events -/

/-- A measurable increasing event contains a decreasing intersection of local increasing events of
almost the same probability. -/
theorem exists_local_isUpperSet_approx [Countable ι] (μ : Measure (Set ι)) [IsProbabilityMeasure μ]
    {A : Set (Set ι)} (hAm : MeasurableSet A) (hA : IsUpperSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ A' : Finset ι → Set (Set ι), (∀ F, DependsOn (coordEvent (A' F)) F) ∧
      (∀ F, IsUpperSet (A' F)) ∧ Antitone A' ∧ ⋂ F, A' F ⊆ A ∧
        μ.real A ≤ μ.real (⋂ F, A' F) + ε := by
  classical
  let e := boolEquiv ι
  have he : Measurable e := e.measurable
  have he' : Measurable e.symm := e.symm.measurable
  have hν : IsProbabilityMeasure (μ.map e.symm) :=
    (isProbabilityMeasure_map_iff he'.aemeasurable).2 inferInstance
  -- A compact subset of almost the same probability.
  obtain ⟨K, hKA, hK, hKε⟩ := (he hAm).exists_isCompact_lt_add (μ := μ.map e.symm)
    (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hε).ne'
  let A' : Finset ι → Set (Set ι) := fun F ↦ {ω | ∃ x ∈ K, ∀ i ∈ F, x i = true → i ∈ ω}
  refine ⟨A', fun F ↦ ?_, fun F ω ω' h ⟨x, hx, H⟩ ↦ ⟨x, hx, fun i hi hxi ↦ h (H i hi hxi)⟩,
    fun F F' h ω ⟨x, hx, H⟩ ↦ ⟨x, hx, fun i hi ↦ H i (h hi)⟩, fun ω hω ↦ ?_, ?_⟩
  · exact dependsOn_coordEvent_iff.2 fun ω ω' H ↦ exists_congr fun x ↦ and_congr_right fun _ ↦
      forall₂_congr fun i hi ↦ imp_congr_right fun _ ↦ H i hi
  · -- By compactness a single point of `K` lies below `ω`.
    let C : Finset ι → Set (ι → Bool) := fun F ↦ K ∩ {x | ∀ i ∈ F, x i = true → i ∈ ω}
    have hC (F : Finset ι) : IsClosed {x : ι → Bool | ∀ i ∈ F, x i = true → i ∈ ω} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ ?_
      exact IsClosed.preimage (f := fun x : ι → Bool ↦ x i) (continuous_apply i)
        (isClosed_discrete {b : Bool | b = true → i ∈ ω})
    have hanti : Antitone C := fun F F' h x hx ↦ ⟨hx.1, fun i hi ↦ hx.2 i (h hi)⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
      hanti.directed_ge (fun F ↦ (Set.mem_iInter.1 hω F).imp fun x hx ↦ ⟨hx.1, hx.2⟩)
      (fun F ↦ hK.inter_right (hC F)) fun F ↦ hK.isClosed.inter (hC F)
    have hx := Set.mem_iInter.1 hx
    exact hA (fun i hi ↦ (hx {i}).2 i (by simp) hi) (hKA (hx ∅).1)
  · rw [map_apply he' (he hAm), ← Set.preimage_comp, map_apply he' hK.measurableSet] at hKε
    have h₁ : (e ∘ e.symm) ⁻¹' A = A := by simp
    have h₂ : e.symm ⁻¹' K ⊆ ⋂ F, A' F := fun ω hω ↦ Set.mem_iInter.2 fun F ↦
      ⟨e.symm ω, hω, fun i _ hi ↦ by simpa [e, boolEquiv] using hi⟩
    rw [h₁] at hKε
    have h₃ := hKε.le.trans (add_le_add_left (measure_mono h₂) _)
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal hε.le,
      ← ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top]
    exact ENNReal.toReal_mono (by finiteness) h₃

private theorem tendsto_measureReal_iInter [Countable ι] (μ : Measure (Set ι))
    [IsProbabilityMeasure μ] {A' : Finset ι → Set (Set ι)}
    (h : ∀ F, DependsOn (coordEvent (A' F)) F) (hanti : Antitone A') :
    Tendsto (fun F ↦ μ.real (A' F)) atTop (𝓝 (μ.real (⋂ F, A' F))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun F ↦ (measurableSet_of_dependsOn (h F)).nullMeasurableSet) hanti ⟨∅, measure_ne_top _ _⟩)

/-- **Stochastic domination** for local events implies it for all measurable events. -/
theorem measureReal_le_of_local [Countable ι] {μ ν : Measure (Set ι)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ (F : Finset ι) (A : Set (Set ι)), DependsOn (coordEvent A) F →
      IsUpperSet A → μ.real A ≤ ν.real A) {A : Set (Set ι)} (hAm : MeasurableSet A)
    (hA : IsUpperSet A) : μ.real A ≤ ν.real A := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨A', hl, hu, hanti, hsub, hε'⟩ := exists_local_isUpperSet_approx μ hAm hA hε
  have := le_of_tendsto_of_tendsto' (tendsto_measureReal_iInter μ hl hanti)
    (tendsto_measureReal_iInter ν hl hanti) fun F ↦ h F _ (hl F) (hu F)
  linarith [measureReal_mono (μ := ν) hsub]

/-- Two laws are equal if one dominates the other and all coordinates have the same
probabilities. -/
theorem measure_eq_of_le_of_forall_mem {μ ν : Measure (Set ι)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hle : ∀ (F : Finset ι) (A : Set (Set ι)), DependsOn (coordEvent A) F →
      IsUpperSet A → μ.real A ≤ ν.real A)
    (h : ∀ i, μ.real {ω | i ∈ ω} = ν.real {ω | i ∈ ω}) : μ = ν := by
  classical
  refine measure_ext_of_subset fun K ↦ ?_
  induction K using Finset.induction_on with
  | empty => simp
  | insert i K _ ih =>
    let A : Set (Set ι) := {ω | ↑K ⊆ ω}
    let B : Set (Set ι) := {ω | i ∈ ω}
    have hA : IsUpperSet A := fun _ _ h h' ↦ h'.trans h
    have hB : IsUpperSet B := fun _ _ h h' ↦ h h'
    have hAK : DependsOn (coordEvent A) (insert i K : Finset ι) :=
      (dependsOn_subset K).mono (by simp)
    have hBK : DependsOn (coordEvent B) (insert i K : Finset ι) :=
      (dependsOn_mem i).mono (by simp)
    have hBm : MeasurableSet B := measurableSet_of_dependsOn hBK
    have hAB : DependsOn (coordEvent (A ∩ B)) (insert i K : Finset ι) := by
      simpa using dependsOn_coordEvent_inter hAK hBK
    have hAB' : DependsOn (coordEvent (A ∪ B)) (insert i K : Finset ι) :=
      dependsOn_coordEvent_iff.2 fun _ _ H ↦ or_congr (dependsOn_coordEvent_iff.1 hAK H)
        (dependsOn_coordEvent_iff.1 hBK H)
    have heq : {ω : Set ι | ↑(insert i K : Finset ι) ⊆ ω} = A ∩ B := by
      ext ω
      simp [A, B, Set.insert_subset_iff, and_comm]
    have h₁ := measureReal_union_add_inter (μ := μ) (s := A) hBm
    have h₂ := measureReal_union_add_inter (μ := ν) (s := A) hBm
    have h₃ := hle _ _ hAB (hA.inter hB)
    have h₄ := hle _ _ hAB' (hA.union hB)
    have h₅ : μ.real A = ν.real A := ih
    have h₆ : μ.real B = ν.real B := h i
    rw [heq]
    linarith

/-- **Positive association** for local events implies it for all measurable events. -/
theorem measureReal_mul_le_of_local [Countable ι] {μ : Measure (Set ι)} [IsProbabilityMeasure μ]
    (h : ∀ (F : Finset ι) (A B : Set (Set ι)), DependsOn (coordEvent A) F →
      DependsOn (coordEvent B) F → IsUpperSet A → IsUpperSet B →
        μ.real A * μ.real B ≤ μ.real (A ∩ B)) {A B : Set (Set ι)} (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) (hA : IsUpperSet A) (hB : IsUpperSet B) :
    μ.real A * μ.real B ≤ μ.real (A ∩ B) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨A', hAl, hAu, hAa, hAs, hAε⟩ := exists_local_isUpperSet_approx μ hAm hA (half_pos hε)
  obtain ⟨B', hBl, hBu, hBa, hBs, hBε⟩ := exists_local_isUpperSet_approx μ hBm hB (half_pos hε)
  have hl (F : Finset ι) : DependsOn (coordEvent (A' F ∩ B' F)) F := by
    simpa using dependsOn_coordEvent_inter (hAl F) (hBl F)
  have h₁ := le_of_tendsto_of_tendsto' ((tendsto_measureReal_iInter μ hAl hAa).mul
    (tendsto_measureReal_iInter μ hBl hBa)) (tendsto_measureReal_iInter μ hl fun F F' hF ↦
      Set.inter_subset_inter (hAa hF) (hBa hF)) fun F ↦ h F _ _ (hAl F) (hBl F) (hAu F) (hBu F)
  have h₂ : μ.real (⋂ F, A' F ∩ B' F) ≤ μ.real (A ∩ B) := measureReal_mono <| by
    rw [Set.iInter_inter_distrib]
    exact Set.inter_subset_inter hAs hBs
  have hA₁ : μ.real A ≤ 1 := measureReal_le_one
  have hB₁ : μ.real (⋂ F, B' F) ≤ 1 := measureReal_le_one
  have hA₀ : 0 ≤ μ.real A := measureReal_nonneg
  have hB₀ : 0 ≤ μ.real (⋂ F, B' F) := measureReal_nonneg
  nlinarith

end TruthMines.Core.Probability.StatMech
