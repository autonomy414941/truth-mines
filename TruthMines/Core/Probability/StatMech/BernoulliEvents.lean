module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Local events of a Bernoulli random set and Russo's formula

Mathlib's `setBer(u, p)` is the law of a random subset of `u` which contains each point
independently with probability `p`. This file studies events which depend on finitely many
coordinates.

* `DependsOnCoords A F`: whether `ω ∈ A` is determined by `ω ∩ F`;
* `DependsOnCoords.measure_inter`: events depending on disjoint finite sets are independent;
* `DependsOnCoords.measureReal_eq`: the probability of a local event is a polynomial in `p`;
* `russo_formula`: for an increasing local event `A`, the derivative in `p` of its probability is
  the expected number of pivotal coordinates;
* `DependsOnCoords.measureReal_mono`: the probability of an increasing local event is monotone.

References: L. Russo, *Z. Wahrsch. Verw. Gebiete* 56 (1981) 229–237;
G. Grimmett, *Percolation*, 2nd ed., Theorem 2.25.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure ProbabilityTheory unitInterval

variable {ι : Type*} {A B : Set (Set ι)} {u : Set ι}

/-- The event `A` is determined by the coordinates in `F`. -/
def DependsOnCoords (A : Set (Set ι)) (F : Set ι) : Prop :=
  DependsOn (fun g : ι → Prop ↦ {i | g i} ∈ A) F

theorem dependsOnCoords_iff {F : Set ι} :
    DependsOnCoords A F ↔ ∀ ⦃ω ω' : Set ι⦄, (∀ i ∈ F, i ∈ ω ↔ i ∈ ω') → (ω ∈ A ↔ ω' ∈ A) :=
  ⟨fun h ω ω' H ↦ iff_of_eq (h (x := (· ∈ ω)) (y := (· ∈ ω')) fun i hi ↦ propext (H i hi)),
    fun h _ _ H ↦ propext (h fun i hi ↦ iff_of_eq (H i hi))⟩

/-- It suffices to transfer membership in one direction. -/
theorem dependsOnCoords_of_imp {F : Set ι}
    (h : ∀ ⦃ω ω' : Set ι⦄, (∀ i ∈ F, i ∈ ω ↔ i ∈ ω') → ω ∈ A → ω' ∈ A) :
    DependsOnCoords A F :=
  dependsOnCoords_iff.2 fun _ _ H ↦ ⟨h H, h fun i hi ↦ (H i hi).symm⟩

namespace DependsOnCoords

theorem mono {E F : Set ι} (h : DependsOnCoords A E) (hEF : E ⊆ F) : DependsOnCoords A F :=
  DependsOn.mono hEF h

theorem inter {E F : Set ι} (hA : DependsOnCoords A E) (hB : DependsOnCoords B F) :
    DependsOnCoords (A ∩ B) (E ∪ F) :=
  dependsOnCoords_iff.2 fun _ _ H ↦ and_congr
    (dependsOnCoords_iff.1 hA fun i hi ↦ H i (.inl hi))
    (dependsOnCoords_iff.1 hB fun i hi ↦ H i (.inr hi))

theorem compl {F : Set ι} (hA : DependsOnCoords A F) : DependsOnCoords Aᶜ F :=
  dependsOnCoords_iff.2 fun _ _ H ↦ not_congr (dependsOnCoords_iff.1 hA H)

/-- A local event is the preimage of a set of finite configurations. -/
private theorem preimage_eq {F : Set ι} (h : DependsOnCoords A F) :
    (fun g : ι → Prop ↦ {i | g i}) ⁻¹' A =
      (fun g (i : F) ↦ g i) ⁻¹' {g : F → Prop | {i | ∃ hi : i ∈ F, g ⟨i, hi⟩} ∈ A} := by
  ext g
  exact dependsOnCoords_iff.1 h fun i hi ↦ ⟨fun hg ↦ ⟨hi, hg⟩, fun ⟨_, hg⟩ ↦ hg⟩

theorem measurableSet {F : Finset ι} (h : DependsOnCoords A F) : MeasurableSet A := by
  rw [← MeasurableEquiv.setOfPred.measurableSet_preimage]
  change MeasurableSet ((fun g : ι → Prop ↦ {i | g i}) ⁻¹' A)
  rw [h.preimage_eq]
  have hm : Measurable fun (g : ι → Prop) (i : (F : Set ι)) ↦ g i :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ι)
  exact hm .of_discrete

/-- Events which depend on disjoint finite sets of coordinates are independent. -/
theorem measure_inter {E F : Finset ι} (hA : DependsOnCoords A E) (hB : DependsOnCoords B F)
    (hEF : Disjoint E F) (p : I) :
    setBer(u, p) (A ∩ B) = setBer(u, p) A * setBer(u, p) B := by
  have key := ((iIndepFun_infinitePi (P := fun i : ι ↦ Ber(i ∈ u, False, p))
    (X := fun _ x ↦ x) fun _ ↦ measurable_id).indepFun_finset E F hEF
    fun i ↦ measurable_pi_apply i).measure_inter_preimage_eq_mul
      {g : E → Prop | {i | ∃ hi : i ∈ E, g ⟨i, hi⟩} ∈ A}
      {g : F → Prop | {i | ∃ hi : i ∈ F, g ⟨i, hi⟩} ∈ B} .of_discrete .of_discrete
  rw [setBernoulli_apply', setBernoulli_apply', setBernoulli_apply', Set.preimage_inter,
    hA.preimage_eq, hB.preimage_eq]
  exact key

theorem measureReal_inter {E F : Finset ι} (hA : DependsOnCoords A E) (hB : DependsOnCoords B F)
    (hEF : Disjoint E F) (p : I) :
    setBer(u, p).real (A ∩ B) = setBer(u, p).real A * setBer(u, p).real B := by
  simp only [measureReal_def, hA.measure_inter hB hEF, ENNReal.toReal_mul]

end DependsOnCoords

/-- The law `setBer(u, p)` is invariant under permutations of the index set which preserve `u`. -/
theorem setBernoulli_preimage_equiv (e : ι ≃ ι) (he : ∀ i, e i ∈ u ↔ i ∈ u)
    (hA : MeasurableSet A) (p : I) : setBer(u, p) {ω | e ⁻¹' ω ∈ A} = setBer(u, p) A := by
  have key : (infinitePi fun i : ι ↦ Ber(i ∈ u, False, p)).map (fun g i ↦ g (e i)) =
      infinitePi fun i : ι ↦ Ber(i ∈ u, False, p) := by
    refine eq_infinitePi _ fun s t ht ↦ ?_
    have h : (fun (g : ι → Prop) i ↦ g (e i)) ⁻¹' Set.pi s t =
        Set.pi (s.map e.toEmbedding : Finset ι) fun i ↦ t (e.symm i) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map_equiv]
      exact ⟨fun h i hi ↦ by simpa using h _ hi, fun h i hi ↦ by simpa using h (e i) (by simpa)⟩
    rw [map_apply (by fun_prop) (.pi s.countable_toSet fun i _ ↦ ht i), h,
      infinitePi_pi _ (fun i _ ↦ ht _), Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [he]
  have hA' : MeasurableSet ((fun g : ι → Prop ↦ {i | g i}) ⁻¹' A) :=
    MeasurableEquiv.setOfPred.measurableSet_preimage.2 hA
  rw [setBernoulli_apply', setBernoulli_apply']
  conv_rhs => rw [← key, map_apply (by fun_prop) hA']
  rfl

/-! ## Finite configurations -/

open Classical in
/-- The probability that the trace on `F` of a Bernoulli set is `s`. -/
noncomputable def traceWeight (F s : Finset ι) (t : ℝ) : ℝ :=
  ∏ i ∈ F, if i ∈ s then t else 1 - t

theorem traceWeight_nonneg (F s : Finset ι) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ traceWeight F s t :=
  Finset.prod_nonneg fun i _ ↦ by split_ifs <;> linarith [ht.1, ht.2]

theorem dependsOn_trace (F s : Finset ι) :
    DependsOnCoords {ω : Set ι | ∀ i ∈ F, i ∈ ω ↔ i ∈ s} F :=
  dependsOnCoords_iff.2 fun _ _ H ↦ forall₂_congr fun i hi ↦ iff_congr (H i hi) Iff.rfl

/-- The trace on `F` is `s` with probability `traceWeight F s p`. -/
theorem measureReal_trace {F : Finset ι} (hF : ↑F ⊆ u) (s : Finset ι) (p : I) :
    setBer(u, p).real {ω | ∀ i ∈ F, i ∈ ω ↔ i ∈ s} = traceWeight F s p := by
  classical
  have h : (fun g : ι → Prop ↦ {i | g i}) ⁻¹' {ω | ∀ i ∈ F, i ∈ ω ↔ i ∈ s} =
      Set.pi (F : Set ι) fun i ↦ {x : Prop | x ↔ i ∈ s} := by
    ext g; simp [Set.mem_pi]
  rw [measureReal_def, setBernoulli_apply', h, infinitePi_pi _ (fun _ _ ↦ .of_discrete),
    ENNReal.toReal_prod, traceWeight]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hu : i ∈ u := hF hi
  rw [← measureReal_def, bernoulliMeasure_real_apply _ .of_discrete]
  by_cases his : i ∈ s <;> simp [hu, his]

open Classical in
/-- The probability of a local event, as a polynomial. -/
noncomputable def localPoly (F : Finset ι) (A : Set (Set ι)) (t : ℝ) : ℝ :=
  ∑ s ∈ F.powerset.filter fun s : Finset ι ↦ (s : Set ι) ∈ A, traceWeight F s t

theorem continuous_localPoly (F : Finset ι) (A : Set (Set ι)) : Continuous (localPoly F A) := by
  unfold localPoly traceWeight
  refine continuous_finsetSum _ fun s _ ↦ continuous_finsetProd _ fun i _ ↦ ?_
  split_ifs <;> fun_prop

/-- The probability of a local event is a polynomial in the parameter. -/
theorem DependsOnCoords.measureReal_eq {F : Finset ι} (hA : DependsOnCoords A F) (hF : ↑F ⊆ u)
    (p : I) : setBer(u, p).real A = localPoly F A p := by
  classical
  have h : A = ⋃ s ∈ F.powerset.filter fun s : Finset ι ↦ (s : Set ι) ∈ A,
      {ω | ∀ i ∈ F, i ∈ ω ↔ i ∈ s} := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_powerset, Set.mem_iUnion, exists_prop]
    constructor
    · intro hω
      have H : ∀ i ∈ F, i ∈ ω ↔ i ∈ F.filter (· ∈ ω) := fun i hi ↦ by simp [hi]
      exact ⟨F.filter (· ∈ ω), ⟨Finset.filter_subset _ _,
        (dependsOnCoords_iff.1 hA fun i hi ↦ H i hi).1 hω⟩, H⟩
    · rintro ⟨s, ⟨-, hs⟩, H⟩
      exact (dependsOnCoords_iff.1 hA fun i hi ↦ H i hi).2 hs
  conv_lhs => rw [h]
  rw [measureReal_biUnion_finset, localPoly]
  · exact Finset.sum_congr rfl fun s _ ↦ measureReal_trace hF s p
  · intro s hs t ht hst
    refine Set.disjoint_left.2 fun ω h₁ h₂ ↦ hst ?_
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hs ht
    ext i
    exact ⟨fun hi ↦ (h₂ i (hs.1 hi)).1 ((h₁ i (hs.1 hi)).2 hi),
      fun hi ↦ (h₁ i (ht.1 hi)).1 ((h₂ i (ht.1 hi)).2 hi)⟩
  · exact fun s _ ↦ (dependsOn_trace F s).measurableSet

/-! ## Russo's formula -/

/-- The coordinate `e` is pivotal for `A`: adding it gives `A`, and removing it leaves `A`. -/
def pivotal (A : Set (Set ι)) (e : ι) : Set (Set ι) := {ω | insert e ω ∈ A ∧ ω \ {e} ∉ A}

open Classical in
theorem DependsOnCoords.pivotal {F : Finset ι} (hA : DependsOnCoords A F) (e : ι) :
    DependsOnCoords (pivotal A e) (F.erase e : Finset ι) :=
  dependsOnCoords_iff.2 fun ω ω' H ↦ by
    refine and_congr (dependsOnCoords_iff.1 hA fun i hi ↦ ?_)
      (not_congr (dependsOnCoords_iff.1 hA fun i hi ↦ ?_)) <;>
    · by_cases hie : i = e
      · simp [hie]
      · simp [hie, H i (by simpa [hie] using hi)]

open Classical in
/-- The probability that `e` is pivotal, as a polynomial. -/
theorem DependsOnCoords.measureReal_pivotal_eq {F : Finset ι} (hA : DependsOnCoords A F)
    (hF : ↑F ⊆ u) (e : ι) (p : I) :
    setBer(u, p).real (StatMech.pivotal A e) =
      localPoly (F.erase e) (StatMech.pivotal A e) p :=
  (hA.pivotal e).measureReal_eq (fun _ hi ↦ hF (Finset.mem_of_mem_erase hi)) p

private theorem localPoly_eq_sum_ite (F : Finset ι) (A : Set (Set ι)) [DecidablePred (· ∈ A)]
    (t : ℝ) : localPoly F A t = ∑ s ∈ F.powerset, if (s : Set ι) ∈ A then traceWeight F s t else 0 := by
  rw [localPoly, Finset.sum_filter]
  exact Finset.sum_congr rfl fun s _ ↦ by congr

open Classical in
theorem hasDerivAt_localPoly {F : Finset ι} (hA : IsUpperSet A) (t : ℝ) :
    HasDerivAt (localPoly F A)
      (∑ e ∈ F, localPoly (F.erase e) (pivotal A e) t) t := by
  have h₀ (s : Finset ι) : HasDerivAt (traceWeight F s)
      (∑ e ∈ F, (∏ i ∈ F.erase e, if i ∈ s then t else 1 - t) * if e ∈ s then 1 else -1) t := by
    have := HasDerivAt.fun_finsetProd (u := F) (x := t)
      (f := fun i t ↦ if i ∈ s then t else 1 - t) (f' := fun i ↦ if i ∈ s then 1 else -1)
      fun i _ ↦ by
        by_cases hi : i ∈ s
        · simp only [hi, ite_true]
          exact hasDerivAt_id' t
        · simp only [hi, ite_false]
          exact (hasDerivAt_id' t).const_sub 1
    simp only [smul_eq_mul] at this
    exact this
  have h₁ : HasDerivAt (localPoly F A) (∑ s ∈ F.powerset.filter fun s : Finset ι ↦ (s : Set ι) ∈ A,
      ∑ e ∈ F, (∏ i ∈ F.erase e, if i ∈ s then t else 1 - t) * if e ∈ s then 1 else -1) t :=
    HasDerivAt.fun_sum fun s _ ↦ h₀ s
  convert h₁ using 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hne : e ∉ F.erase e := Finset.notMem_erase e F
  rw [Finset.sum_filter, ← Finset.insert_erase he, Finset.sum_powerset_insert hne,
    Finset.erase_insert hne, localPoly_eq_sum_ite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hes : e ∉ s := fun h ↦ hne (Finset.mem_powerset.1 hs h)
  have hprod : (∏ i ∈ F.erase e, if i ∈ insert e s then t else 1 - t) =
      ∏ i ∈ F.erase e, if i ∈ s then t else 1 - t :=
    Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  have hpiv : ((s : Set ι) ∈ pivotal A e) ↔ (insert e (s : Set ι) ∈ A ∧ (s : Set ι) ∉ A) := by
    simp [pivotal, hes]
  have hup : (s : Set ι) ∈ A → insert e (s : Set ι) ∈ A := hA (Set.subset_insert _ _)
  rw [hprod, Finset.coe_insert]
  simp only [hpiv, hes, traceWeight, Finset.mem_insert_self, ite_true, ite_false]
  by_cases h1 : (s : Set ι) ∈ A
  · simp [h1, hup h1]
  · by_cases h2 : insert e (s : Set ι) ∈ A <;> simp [h1, h2]

/-- **Russo's formula.** For an increasing event `A` depending on the finite set `F`, the
derivative of its probability is the sum over `e ∈ F` of the probability that `e` is pivotal. -/
theorem russo_formula {F : Finset ι} (hA : DependsOnCoords A F) (hF : ↑F ⊆ u)
    (hup : IsUpperSet A) (p : I) (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ setBer(u, Set.projIcc 0 1 zero_le_one t).real A)
      (∑ e ∈ F, setBer(u, p).real (pivotal A e)) p := by
  classical
  have h := hasDerivAt_localPoly (F := F) hup p
  rw [Finset.sum_congr rfl fun e _ ↦ hA.measureReal_pivotal_eq hF e p]
  refine HasDerivAt.congr_of_eventuallyEq (by convert h) ?_
  filter_upwards [Icc_mem_nhds hp.1 hp.2] with t ht
  rw [hA.measureReal_eq hF, Set.projIcc_of_mem _ ht]

theorem localPoly_nonneg (F : Finset ι) (A : Set (Set ι)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ localPoly F A t :=
  Finset.sum_nonneg fun s _ ↦ traceWeight_nonneg F s ht

theorem monotoneOn_localPoly (F : Finset ι) (hA : IsUpperSet A) :
    MonotoneOn (localPoly F A) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (continuous_localPoly F A).continuousOn
    (fun t _ ↦ (hasDerivAt_localPoly hA t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [(hasDerivAt_localPoly hA t).deriv]
  exact Finset.sum_nonneg fun e _ ↦ localPoly_nonneg _ _ (interior_subset ht)

/-- The probability of an increasing local event is monotone in the parameter. -/
theorem DependsOnCoords.measureReal_mono {F : Finset ι} (hA : DependsOnCoords A F) (hF : ↑F ⊆ u)
    (hup : IsUpperSet A) {p q : I} (hpq : p ≤ q) :
    setBer(u, p).real A ≤ setBer(u, q).real A := by
  rw [hA.measureReal_eq hF, hA.measureReal_eq hF]
  exact monotoneOn_localPoly F hup p.2 q.2 hpq

/-- A local event which excludes the empty configuration is not almost sure if `p < 1`. -/
theorem DependsOnCoords.measureReal_lt_one {F : Finset ι} (hA : DependsOnCoords A F)
    (hF : ↑F ⊆ u) (h : ∅ ∉ A) {p : I} (hp : (p : ℝ) < 1) : setBer(u, p).real A < 1 := by
  have h₁ : 0 < setBer(u, p).real {ω | ∀ i ∈ F, i ∈ ω ↔ i ∈ (∅ : Finset ι)} := by
    rw [measureReal_trace hF, traceWeight]
    exact Finset.prod_pos fun i _ ↦ by simpa using hp
  have h₂ : {ω | ∀ i ∈ F, i ∈ ω ↔ i ∈ (∅ : Finset ι)} ⊆ Aᶜ := fun ω hω hωA ↦
    h ((dependsOnCoords_iff.1 hA fun i hi ↦ by simpa using hω i hi).1 hωA)
  have h₃ := h₁.trans_le (MeasureTheory.measureReal_mono (μ := setBer(u, p)) h₂)
  rw [probReal_compl_eq_one_sub hA.measurableSet] at h₃
  linarith

end TruthMines.Core.Probability.StatMech
