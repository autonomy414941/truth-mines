module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import TruthMines.Core.Combinatorics.LovaszLocalLemma

/-!
# Local events of a Bernoulli random set and Russo's formula

Mathlib's `setBer(u, p)` is the law of a random subset of `u` which contains each point
independently with probability `p`. This file studies events which depend on finitely many
coordinates.

* `coordEvent A`: the event `A` as a predicate on the coordinates. Whether `ω ∈ A` is determined by
  `ω ∩ F` is expressed by Mathlib's `DependsOn (coordEvent A) F`. For finite `F` this is Core's
  `Combinatorics.ProbabilisticCombinatorics.DependsOnCoords` (`dependsOnCoords_iff_dependsOn`);
* `measure_inter_of_dependsOn`: events depending on disjoint finite sets are independent;
* `setBernoulli_preimage_of_injective`: the trace of `setBer(u, p)` along an injective map is again a
  Bernoulli random set, and `setBernoulli_univ_compl`: its complement has parameter `1 - p`;
* `measureReal_eq_localPoly`: the probability of a local event is a polynomial in `p`;
* `hasDerivAt_localMean`: Russo's formula for the mean of a function of finitely many coordinates;
* `russo_formula`: for an increasing local event `A` and `0 < p < 1`, the derivative in `p` of its
  probability is the expected number of pivotal coordinates;
* `measureReal_mono_parameter`: the probability of an increasing local event is monotone in `p`.

References: L. Russo, *Z. Wahrsch. Verw. Gebiete* 56 (1981) 229–237;
G. Grimmett, *Percolation*, 2nd ed., Theorem 2.25.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory Measure ProbabilityTheory unitInterval

variable {ι : Type*} {A B : Set (Set ι)} {u : Set ι}

/-- Core's finite-support predicate `DependsOnCoords` agrees with Mathlib's `DependsOn`. -/
theorem dependsOnCoords_iff_dependsOn {Ω : ι → Type*} {S : Finset ι} {E : (Π i, Ω i) → Prop} :
    Combinatorics.ProbabilisticCombinatorics.DependsOnCoords S E ↔ DependsOn E S :=
  ⟨fun h _ _ H ↦ propext (h _ _ H), fun h _ _ H ↦ iff_of_eq (h H)⟩

/-- An event of a random set, as a predicate on the coordinates. The event `A` is determined by the
coordinates in `F` if `DependsOn (coordEvent A) F`. -/
def coordEvent (A : Set (Set ι)) (g : ι → Prop) : Prop := {i | g i} ∈ A

theorem dependsOn_coordEvent_iff {F : Set ι} : DependsOn (coordEvent A) F ↔
    ∀ ⦃ω ω' : Set ι⦄, (∀ i ∈ F, i ∈ ω ↔ i ∈ ω') → (ω ∈ A ↔ ω' ∈ A) :=
  ⟨fun h ω ω' H ↦ iff_of_eq (h (x := (· ∈ ω)) (y := (· ∈ ω')) fun i hi ↦ propext (H i hi)),
    fun h _ _ H ↦ propext (h fun i hi ↦ iff_of_eq (H i hi))⟩

/-- It suffices to transfer membership in one direction. -/
theorem dependsOn_coordEvent_of_imp {F : Set ι}
    (h : ∀ ⦃ω ω' : Set ι⦄, (∀ i ∈ F, i ∈ ω ↔ i ∈ ω') → ω ∈ A → ω' ∈ A) :
    DependsOn (coordEvent A) F :=
  dependsOn_coordEvent_iff.2 fun _ _ H ↦ ⟨h H, h fun i hi ↦ (H i hi).symm⟩

theorem dependsOn_coordEvent_inter {E F : Set ι} (hA : DependsOn (coordEvent A) E)
    (hB : DependsOn (coordEvent B) F) : DependsOn (coordEvent (A ∩ B)) (E ∪ F) :=
  dependsOn_coordEvent_iff.2 fun _ _ H ↦ and_congr
    (dependsOn_coordEvent_iff.1 hA fun i hi ↦ H i (.inl hi))
    (dependsOn_coordEvent_iff.1 hB fun i hi ↦ H i (.inr hi))

theorem dependsOn_mem (e : ι) :
    DependsOn (coordEvent {ω : Set ι | e ∈ ω}) (({e} : Finset ι) : Set ι) :=
  dependsOn_coordEvent_iff.2 fun _ _ H ↦ H e (by simp)

theorem dependsOn_notMem (e : ι) :
    DependsOn (coordEvent {ω : Set ι | e ∉ ω}) (({e} : Finset ι) : Set ι) :=
  dependsOn_coordEvent_iff.2 fun _ _ H ↦ not_congr (H e (by simp))

/-- A local event is the preimage of a set of finite configurations. -/
private theorem preimage_eq_of_dependsOn {F : Set ι} (h : DependsOn (coordEvent A) F) :
    (fun g : ι → Prop ↦ {i | g i}) ⁻¹' A =
      (fun g (i : F) ↦ g i) ⁻¹' {g : F → Prop | {i | ∃ hi : i ∈ F, g ⟨i, hi⟩} ∈ A} := by
  ext g
  exact dependsOn_coordEvent_iff.1 h fun i hi ↦ ⟨fun hg ↦ ⟨hi, hg⟩, fun ⟨_, hg⟩ ↦ hg⟩

theorem measurableSet_of_dependsOn {F : Finset ι} (h : DependsOn (coordEvent A) F) :
    MeasurableSet A := by
  rw [← MeasurableEquiv.setOfPred.measurableSet_preimage]
  change MeasurableSet ((fun g : ι → Prop ↦ {i | g i}) ⁻¹' A)
  rw [preimage_eq_of_dependsOn h]
  have hm : Measurable fun (g : ι → Prop) (i : (F : Set ι)) ↦ g i :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ι)
  exact hm .of_discrete

/-- Events which depend on disjoint finite sets of coordinates are independent. -/
theorem measure_inter_of_dependsOn {E F : Finset ι} (hA : DependsOn (coordEvent A) E)
    (hB : DependsOn (coordEvent B) F) (hEF : Disjoint E F) (p : I) :
    setBer(u, p) (A ∩ B) = setBer(u, p) A * setBer(u, p) B := by
  have key := ((iIndepFun_infinitePi (P := fun i : ι ↦ Ber(i ∈ u, False, p))
    (X := fun _ x ↦ x) fun _ ↦ measurable_id).indepFun_finset E F hEF
    fun i ↦ measurable_pi_apply i).measure_inter_preimage_eq_mul
      {g : E → Prop | {i | ∃ hi : i ∈ E, g ⟨i, hi⟩} ∈ A}
      {g : F → Prop | {i | ∃ hi : i ∈ F, g ⟨i, hi⟩} ∈ B} .of_discrete .of_discrete
  rw [setBernoulli_apply', setBernoulli_apply', setBernoulli_apply', Set.preimage_inter,
    preimage_eq_of_dependsOn hA, preimage_eq_of_dependsOn hB]
  exact key

theorem measureReal_inter_of_dependsOn {E F : Finset ι} (hA : DependsOn (coordEvent A) E)
    (hB : DependsOn (coordEvent B) F) (hEF : Disjoint E F) (p : I) :
    setBer(u, p).real (A ∩ B) = setBer(u, p).real A * setBer(u, p).real B := by
  simp only [measureReal_def, measure_inter_of_dependsOn hA hB hEF, ENNReal.toReal_mul]

/-- The trace of `setBer(u, p)` along an injective map is a Bernoulli random set. -/
theorem setBernoulli_preimage_of_injective {κ : Type*} {v : Set κ} {f : κ → ι}
    (hf : Function.Injective f) (hu : ∀ k, f k ∈ u ↔ k ∈ v) {A : Set (Set κ)}
    (hA : MeasurableSet A) (p : I) : setBer(u, p) {ω | f ⁻¹' ω ∈ A} = setBer(v, p) A := by
  have hA' : MeasurableSet ((fun g : κ → Prop ↦ {i | g i}) ⁻¹' A) :=
    MeasurableEquiv.setOfPred.measurableSet_preimage.2 hA
  have key := map_infinitePi_infinitePi_of_inj (P := fun i : ι ↦ Ber(i ∈ u, False, p)) hf
  simp only [hu] at key
  rw [setBernoulli_apply', setBernoulli_apply', ← key, map_apply (by fun_prop) hA']
  rfl

/-- The complement of a Bernoulli random set with parameter `p` has parameter `1 - p`. -/
theorem setBernoulli_univ_compl (hA : MeasurableSet A) (p : I) :
    setBer(Set.univ, p) {ω | ωᶜ ∈ A} = setBer(Set.univ, σ p) A := by
  have hA' : MeasurableSet ((fun g : ι → Prop ↦ {i | g i}) ⁻¹' A) :=
    MeasurableEquiv.setOfPred.measurableSet_preimage.2 hA
  have h : Ber(True, False, p).map Not = Ber(True, False, σ p) := by
    rw [map_bernoulliMeasure' _ _ .of_discrete]
    ext s hs
    simp [bernoulliMeasure_def, add_comm]
  have key := infinitePi_map_pi (μ := fun _ : ι ↦ Ber(True, False, p)) (f := fun _ ↦ Not)
    fun _ ↦ .of_discrete
  have hm : Measurable fun (x : ι → Prop) i ↦ ¬ x i := measurable_pi_iff.2 fun i ↦
    (Measurable.of_discrete (f := Not)).comp (measurable_pi_apply i)
  simp only [h] at key
  rw [setBernoulli_apply', setBernoulli_apply']
  simp only [Set.mem_univ]
  rw [← key, map_apply hm hA']
  rfl

/-! ## Finite configurations -/

open Classical in
/-- The probability that the trace on `F` of a Bernoulli set is `s ∩ F`. -/
noncomputable def traceWeight (F s : Finset ι) (t : ℝ) : ℝ :=
  ∏ i ∈ F, if i ∈ s then t else 1 - t

theorem traceWeight_nonneg (F s : Finset ι) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ traceWeight F s t :=
  Finset.prod_nonneg fun i _ ↦ by split_ifs <;> linarith [ht.1, ht.2]

theorem dependsOn_trace (F s : Finset ι) :
    DependsOn (coordEvent {ω : Set ι | ∀ i ∈ F, i ∈ ω ↔ i ∈ s}) F :=
  dependsOn_coordEvent_iff.2 fun _ _ H ↦ forall₂_congr fun i hi ↦ iff_congr (H i hi) Iff.rfl

/-- The trace on `F` is `s ∩ F` with probability `traceWeight F s p`. -/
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
theorem measureReal_eq_localPoly {F : Finset ι} (hA : DependsOn (coordEvent A) F) (hF : ↑F ⊆ u)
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
        (dependsOn_coordEvent_iff.1 hA fun i hi ↦ H i hi).1 hω⟩, H⟩
    · rintro ⟨s, ⟨-, hs⟩, H⟩
      exact (dependsOn_coordEvent_iff.1 hA fun i hi ↦ H i hi).2 hs
  conv_lhs => rw [h]
  rw [measureReal_biUnion_finset, localPoly]
  · exact Finset.sum_congr rfl fun s _ ↦ measureReal_trace hF s p
  · intro s hs t ht hst
    refine Set.disjoint_left.2 fun ω h₁ h₂ ↦ hst ?_
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hs ht
    ext i
    exact ⟨fun hi ↦ (h₂ i (hs.1 hi)).1 ((h₁ i (hs.1 hi)).2 hi),
      fun hi ↦ (h₁ i (ht.1 hi)).1 ((h₂ i (ht.1 hi)).2 hi)⟩
  · exact fun s _ ↦ measurableSet_of_dependsOn (dependsOn_trace F s)

/-! ## Russo's formula -/

/-- The coordinate `e` is pivotal for `A`: adding it gives a configuration in `A`, and removing it
gives one outside `A`. -/
def pivotal (A : Set (Set ι)) (e : ι) : Set (Set ι) := {ω | insert e ω ∈ A ∧ ω \ {e} ∉ A}

open Classical in
theorem dependsOn_pivotal {F : Finset ι} (hA : DependsOn (coordEvent A) F) (e : ι) :
    DependsOn (coordEvent (pivotal A e)) (F.erase e : Finset ι) :=
  dependsOn_coordEvent_iff.2 fun ω ω' H ↦ by
    refine and_congr (dependsOn_coordEvent_iff.1 hA fun i hi ↦ ?_)
      (not_congr (dependsOn_coordEvent_iff.1 hA fun i hi ↦ ?_)) <;>
    · by_cases hie : i = e
      · simp [hie]
      · simp [hie, H i (by simpa [hie] using hi)]

open Classical in
/-- The probability that `e` is pivotal, as a polynomial. -/
theorem measureReal_pivotal_eq {F : Finset ι} (hA : DependsOn (coordEvent A) F)
    (hF : ↑F ⊆ u) (e : ι) (p : I) :
    setBer(u, p).real (pivotal A e) = localPoly (F.erase e) (pivotal A e) p :=
  measureReal_eq_localPoly (dependsOn_pivotal hA e) (fun _ hi ↦ hF (Finset.mem_of_mem_erase hi)) p

/-- The mean of a function of the trace on `F`, as a polynomial. -/
noncomputable def localMean (F : Finset ι) (f : Set ι → ℝ) (t : ℝ) : ℝ :=
  ∑ s ∈ F.powerset, traceWeight F s t * f s

theorem localPoly_eq_localMean (F : Finset ι) (A : Set (Set ι)) (t : ℝ) :
    localPoly F A t = localMean F (A.indicator 1) t := by
  classical
  rw [localPoly, localMean, Finset.sum_filter]
  exact Finset.sum_congr rfl fun s _ ↦ by by_cases h : (s : Set ι) ∈ A <;> simp [h]

theorem localMean_mono (F : Finset ι) {f g : Set ι → ℝ} (h : ∀ ω, f ω ≤ g ω) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : localMean F f t ≤ localMean F g t :=
  Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (h s) (traceWeight_nonneg F s ht)

/-- **Russo's formula for functions.** The derivative of the mean of `f` is the sum over the
coordinates `e` of the mean increment of `f` when `e` is added. -/
theorem hasDerivAt_localMean [DecidableEq ι] (F : Finset ι) (f : Set ι → ℝ) (t : ℝ) :
    HasDerivAt (localMean F f)
      (∑ e ∈ F, localMean (F.erase e) (fun ω ↦ f (insert e ω) - f (ω \ {e})) t) t := by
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
    convert this using 1
    funext x
    exact Finset.prod_congr rfl fun i _ ↦ by congr
  have h₁ : HasDerivAt (localMean F f) (∑ s ∈ F.powerset,
      (∑ e ∈ F, (∏ i ∈ F.erase e, if i ∈ s then t else 1 - t) * if e ∈ s then 1 else -1) * f s) t :=
    HasDerivAt.fun_sum fun s _ ↦ (h₀ s).mul_const (f s)
  convert h₁ using 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hne : e ∉ F.erase e := Finset.notMem_erase e F
  rw [← Finset.insert_erase he, Finset.sum_powerset_insert hne, Finset.erase_insert hne, localMean,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hes : e ∉ s := fun h ↦ hne (Finset.mem_powerset.1 hs h)
  have hprod : (∏ i ∈ F.erase e, if i ∈ insert e s then t else 1 - t) =
      ∏ i ∈ F.erase e, if i ∈ s then t else 1 - t :=
    Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
  have hw : traceWeight (F.erase e) s t = ∏ i ∈ F.erase e, if i ∈ s then t else 1 - t :=
    Finset.prod_congr rfl fun i _ ↦ by congr
  rw [hprod, hw, Finset.coe_insert, Set.sdiff_singleton_eq_self (by simpa using hes)]
  simp only [hes, Finset.mem_insert_self, ite_true, ite_false]
  ring

open Classical in
theorem hasDerivAt_localPoly {F : Finset ι} (hA : IsUpperSet A) (t : ℝ) :
    HasDerivAt (localPoly F A)
      (∑ e ∈ F, localPoly (F.erase e) (pivotal A e) t) t := by
  have h := hasDerivAt_localMean F (A.indicator 1) t
  rw [funext (localPoly_eq_localMean F A)]
  convert h using 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [localPoly_eq_localMean]
  congr 1
  funext ω
  have hup : ω \ {e} ∈ A → insert e ω ∈ A := hA (Set.sdiff_subset.trans (Set.subset_insert _ _))
  by_cases h₁ : insert e ω ∈ A <;> by_cases h₂ : ω \ {e} ∈ A <;>
    simp_all [pivotal, Set.indicator]

/-- **Russo's formula.** For an increasing event `A` depending on the finite set `F` and
`0 < p < 1`, the derivative of its probability at `p` is the sum over `e ∈ F` of the probability
that `e` is pivotal. -/
theorem russo_formula {F : Finset ι} (hA : DependsOn (coordEvent A) F) (hF : ↑F ⊆ u)
    (hup : IsUpperSet A) (p : I) (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ setBer(u, Set.projIcc 0 1 zero_le_one t).real A)
      (∑ e ∈ F, setBer(u, p).real (pivotal A e)) p := by
  classical
  have h := hasDerivAt_localPoly (F := F) hup p
  rw [Finset.sum_congr rfl fun e _ ↦ measureReal_pivotal_eq hA hF e p]
  refine HasDerivAt.congr_of_eventuallyEq (by convert h) ?_
  filter_upwards [Icc_mem_nhds hp.1 hp.2] with t ht
  rw [measureReal_eq_localPoly hA hF, Set.projIcc_of_mem _ ht]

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
theorem measureReal_mono_parameter {F : Finset ι} (hA : DependsOn (coordEvent A) F)
    (hF : ↑F ⊆ u) (hup : IsUpperSet A) {p q : I} (hpq : p ≤ q) :
    setBer(u, p).real A ≤ setBer(u, q).real A := by
  rw [measureReal_eq_localPoly hA hF, measureReal_eq_localPoly hA hF]
  exact monotoneOn_localPoly F hup p.2 q.2 hpq

/-- A local event which excludes the empty configuration is not almost sure if `p < 1`. -/
theorem measureReal_lt_one_of_dependsOn {F : Finset ι} (hA : DependsOn (coordEvent A) F)
    (hF : ↑F ⊆ u) (h : ∅ ∉ A) {p : I} (hp : (p : ℝ) < 1) : setBer(u, p).real A < 1 := by
  have h₁ : 0 < setBer(u, p).real {ω | ∀ i ∈ F, i ∈ ω ↔ i ∈ (∅ : Finset ι)} := by
    rw [measureReal_trace hF, traceWeight]
    exact Finset.prod_pos fun i _ ↦ by simpa using hp
  have h₂ : {ω | ∀ i ∈ F, i ∈ ω ↔ i ∈ (∅ : Finset ι)} ⊆ Aᶜ := fun ω hω hωA ↦
    h ((dependsOn_coordEvent_iff.1 hA fun i hi ↦ by simpa using hω i hi).1 hωA)
  have h₃ := h₁.trans_le (MeasureTheory.measureReal_mono (μ := setBer(u, p)) h₂)
  rw [probReal_compl_eq_one_sub (measurableSet_of_dependsOn hA)] at h₃
  linarith

end TruthMines.Core.Probability.StatMech
