module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Tactic

/-! # Randomized Neyman–Pearson tests

For every positive level through one, a likelihood-ratio threshold test attains the oracle
power. Randomizing on the cutoff gives the exact null rejection probability even on atoms.
The chosen tests are pointwise nested across levels.
-/

@[expose] public section

open MeasureTheory Set

namespace TruthMines.Core.Probability.NeymanPearson

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A randomized test gives the conditional rejection probability at each observation. -/
def IsTest (P : Measure Ω) (α : ℝ) (φ : Ω → ℝ) : Prop :=
  Measurable φ ∧ (∀ x, φ x ∈ Icc 0 1) ∧ (∫ x, φ x ∂P) ≤ α

/-- Optimal power among randomized level-α tests. -/
noncomputable def oracle (P Q : Measure Ω) (α : ℝ) : ℝ :=
  sSup ((fun φ : Ω → ℝ => ∫ x, φ x ∂Q) '' {φ | IsTest P α φ})

lemma integrable_unit {Q : Measure Ω} [IsFiniteMeasure Q] {f : Ω → ℝ}
    (hm : Measurable f) (hv : ∀ x, f x ∈ Icc 0 1) : Integrable f Q :=
  (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all Q fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hv x).1] using (hv x).2)

/-- Multiplying an integrable density by a randomized rejection probability
preserves integrability. -/
lemma integrable_test_mul {P : Measure Ω} {φ f : Ω → ℝ}
    (hm : Measurable φ) (hv : ∀ x, φ x ∈ Icc 0 1) (hi : Integrable f P) :
    Integrable (fun x => φ x * f x) P :=
  hi.bdd_mul (c := 1) hm.aestronglyMeasurable (ae_of_all P fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hv x).1] using (hv x).2)

lemma test_power_le_one {Q : Measure Ω} [IsProbabilityMeasure Q] {f : Ω → ℝ}
    (hm : Measurable f) (hv : ∀ x, f x ∈ Icc 0 1) : (∫ x, f x ∂Q) ≤ 1 := by
  simpa using integral_mono (integrable_unit (Q := Q) hm hv) (integrable_const (1 : ℝ)) (fun x => (hv x).2)

lemma le_oracle {P Q : Measure Ω} [IsProbabilityMeasure Q] {α : ℝ} {φ : Ω → ℝ}
    (hφ : IsTest P α φ) : ∫ x, φ x ∂Q ≤ oracle P Q α := by
  unfold oracle
  refine le_csSup ?_ (mem_image_of_mem _ hφ)
  refine ⟨1, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact test_power_le_one hf.1 hf.2.1

lemma zero_test {P : Measure Ω} {α : ℝ} (hα : 0 ≤ α) : IsTest P α (fun _ => 0) :=
  ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩, by simpa using hα⟩

lemma oracle_le {P Q : Measure Ω} {α c : ℝ} (hα : 0 ≤ α)
    (h : ∀ φ, IsTest P α φ → (∫ x, φ x ∂Q) ≤ c) : oracle P Q α ≤ c := by
  unfold oracle
  refine csSup_le ⟨_, mem_image_of_mem _ (zero_test hα)⟩ ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact h φ hφ

/-- At level one the oracle rejects every observation. -/
lemma oracle_one (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    oracle P Q 1 = 1 := by
  apply le_antisymm (oracle_le zero_le_one fun _ hf => test_power_le_one hf.1 hf.2.1)
  have ht : IsTest P 1 (fun _ => 1) :=
    ⟨measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩, by simp⟩
  simpa using le_oracle (Q := Q) ht

/-- The real-valued likelihood ratio. Its value on the null set where the
Radon–Nikodym derivative is infinite does not affect any test. -/
noncomputable def likelihood (P Q : Measure Ω) (x : Ω) : ℝ := (Q.rnDeriv P x).toReal

lemma likelihood_measurable (P Q : Measure Ω) : Measurable (likelihood P Q) :=
  (Measure.measurable_rnDeriv Q P).ennreal_toReal

lemma likelihood_nonneg (P Q : Measure Ω) (x : Ω) : 0 ≤ likelihood P Q x :=
  ENNReal.toReal_nonneg

lemma likelihood_integrable (P Q : Measure Ω) [IsFiniteMeasure Q] : Integrable (likelihood P Q) P :=
  integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top Q univ))

section Likelihood

variable {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma integral_likelihood (h : Q ≪ P) : (∫ x, likelihood P Q x ∂P) = 1 := by
  simpa only [likelihood, probReal_univ] using Measure.integral_toReal_rnDeriv h

lemma integral_likelihood_mul (h : Q ≪ P) (f : Ω → ℝ) :
    (∫ x, likelihood P Q x * f x ∂P) = ∫ x, f x ∂Q :=
  integral_toReal_rnDeriv_mul h

end Likelihood

/-- A likelihood-ratio threshold test at an exact null budget. -/
structure ThresholdTest (P : Measure Ω) (R : Ω → ℝ) (t : ℝ) where
  test : Ω → ℝ
  measurable : Measurable test
  nonneg : ∀ x, 0 ≤ test x
  le_one : ∀ x, test x ≤ 1
  mass : ∫ x, test x ∂P = t
  cut : ℝ
  cut_nonneg : 0 ≤ cut
  above : ∀ x, cut < R x → test x = 1
  below : ∀ x, R x < cut → test x = 0
  fraction : ℝ
  onCut : ∀ x, R x = cut → test x = fraction

/-- A cutoff brackets the requested level between its strict and weak upper tails. -/
lemma exists_likelihood_cutoff (P : Measure Ω) [IsProbabilityMeasure P] (R : Ω → ℝ)
    (hR : Measurable R) (hR0 : ∀ x, 0 ≤ R x) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ c : ℝ, 0 ≤ c ∧ P.real {x | c < R x} ≤ t ∧ t ≤ P.real {x | c ≤ R x} := by
  classical
  let tail (z : ℝ) := {x | z < R x}
  have hm (z : ℝ) : MeasurableSet (tail z) := measurableSet_lt measurable_const hR
  have ha : Antitone tail := fun _ _ hij _ hx => lt_of_le_of_lt hij hx
  let S := {z : ℝ | 0 ≤ z ∧ P (tail z) ≤ ENNReal.ofReal t}
  have hNon : S.Nonempty := by
    have hm' : Antitone (fun n : ℕ => tail n) := fun i j hij => ha (by exact_mod_cast hij)
    have he : (⋂ n : ℕ, tail n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_gt (R x)
      exact (lt_asymm hn) (mem_iInter.mp hx n)
    have infzero := hm'.measure_iInter (μ := P) (fun n => (hm n).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩
    rw [he, measure_empty] at infzero
    have hlt : (⨅ n : ℕ, P (tail n)) < ENNReal.ofReal t := by
      rw [← infzero]; exact ENNReal.ofReal_pos.mpr ht
    obtain ⟨n, hn⟩ := iInf_lt_iff.mp hlt
    exact ⟨n, Nat.cast_nonneg n, hn.le⟩
  let c := sInf S
  have hBdd : BddBelow S := ⟨0, fun _ hz => hz.1⟩
  have hc0 : 0 ≤ c := le_csInf hNon (fun _ hz => hz.1)
  have hAbove {z : ℝ} (hz : c < z) : P (tail z) ≤ ENNReal.ofReal t := by
    obtain ⟨y, hy, hyz⟩ := exists_lt_of_csInf_lt hNon hz
    exact (measure_mono (ha hyz.le)).trans hy.2
  have hBelow {z : ℝ} (hz : z < c) : ENNReal.ofReal t ≤ P (tail z) := by
    by_cases hz0 : 0 ≤ z
    · by_contra! hn
      exact (not_le_of_gt hz) (csInf_le hBdd (show z ∈ S from ⟨hz0, hn.le⟩))
    · have huniv : tail z = univ := eq_univ_of_forall (fun x => lt_of_lt_of_le (lt_of_not_ge hz0) (hR0 x))
      rw [huniv, measure_univ]
      exact_mod_cast (ENNReal.ofReal_le_ofReal ht1)
  let d (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hd n : 0 < d n := by dsimp [d]; positivity
  have hdanti : Antitone d := by
    intro i j hij
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hij 1
  refine ⟨c, hc0, ?_, ?_⟩
  · apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ht.le).mp
    have hu : (⋃ n : ℕ, tail (c + d n)) = tail c := by
      ext x
      simp only [mem_iUnion, tail, mem_ofPred_eq]
      constructor
      · rintro ⟨n, hn⟩; linarith [hd n]
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨n, by dsimp [d]; linarith⟩
    have hmono : Monotone (fun n => tail (c + d n)) :=
      fun _ _ hij => ha (add_le_add_right (hdanti hij) _)
    change P (tail c) ≤ _
    rw [← hu, hmono.measure_iUnion]
    exact iSup_le (fun n => hAbove (by linarith [hd n]))
  · apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
    have hi : (⋂ n : ℕ, tail (c - d n)) = {x | c ≤ R x} := by
      ext x
      simp only [mem_iInter, tail, mem_ofPred_eq]
      constructor
      · intro hx
        by_contra! hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        have hh := hx n
        dsimp [d] at hh
        linarith
      · intro hx n; linarith [hd n]
    have hanti : Antitone (fun n => tail (c - d n)) :=
      fun _ _ hij => ha (sub_le_sub_left (hdanti hij) _)
    rw [← hi, hanti.measure_iInter (fun n => (hm _).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    exact le_iInf (fun n => hBelow (by linarith [hd n]))

/-- The mass missing above the cutoff is supplied by a common rejection
probability on its level set. -/
noncomputable def thresholdTest (P : Measure Ω) [IsProbabilityMeasure P] (R : Ω → ℝ)
    (hR : Measurable R) (hR0 : ∀ x, 0 ≤ R x) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ThresholdTest P R t := by
  classical
  let c := (exists_likelihood_cutoff P R hR hR0 ht0 ht1).choose
  obtain ⟨hc0, hcLo, hcHi⟩ := (exists_likelihood_cutoff P R hR hR0 ht0 ht1).choose_spec
  change 0 ≤ c at hc0
  change P.real {x | c < R x} ≤ t at hcLo
  change t ≤ P.real {x | c ≤ R x} at hcHi
  let U := {x | c < R x}
  let F := {x | R x = c}
  have hU : MeasurableSet U := measurableSet_lt measurable_const hR
  have hF : MeasurableSet F := measurableSet_eq_fun hR measurable_const
  have hdis : Disjoint U F := Set.disjoint_left.mpr (fun x hx he =>
    (ne_of_gt (show c < R x from hx)) he)
  have hun : U ∪ F = {x | c ≤ R x} := by ext x; simp [U, F, le_iff_lt_or_eq, eq_comm]
  rw [← hun, measureReal_union hdis hF] at hcHi
  let θ := (t - P.real U) / P.real F
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hcLo) measureReal_nonneg
  have hθ1 : θ ≤ 1 := by
    by_cases h : P.real F = 0
    · simp [θ, h]
    · apply (div_le_iff₀ (lt_of_le_of_ne measureReal_nonneg (Ne.symm h))).mpr
      linarith
  have hθ : P.real U + P.real F * θ = t := by
    by_cases h : P.real F = 0
    · rw [h] at hcHi ⊢; linarith
    · dsimp [θ]; field_simp; ring
  let f (x : Ω) : ℝ := U.indicator (fun _ => 1) x + F.indicator (fun _ => θ) x
  have hfabove (x : Ω) (h : c < R x) : f x = 1 := by simp [f, U, F, h, ne_of_gt h]
  have hfbelow (x : Ω) (h : R x < c) : f x = 0 := by simp [f, U, F, not_lt.mpr h.le, h.ne]
  have hfon (x : Ω) (h : R x = c) : f x = θ := by simp [f, U, F, h]
  refine { test := f, measurable := (measurable_const.indicator hU).add (measurable_const.indicator hF)
           nonneg := ?_, le_one := ?_, mass := ?_, cut := c, cut_nonneg := hc0
           above := hfabove, below := hfbelow, fraction := θ, onCut := hfon }
  · intro x
    rcases lt_trichotomy (R x) c with h|h|h
    · simp [hfbelow x h]
    · simpa [hfon x h] using hθ0
    · simp [hfabove x h]
  · intro x
    rcases lt_trichotomy (R x) c with h|h|h
    · simp [hfbelow x h]
    · simpa [hfon x h] using hθ1
    · simp [hfabove x h]
  · dsimp only [f]
    rw [integral_add ((integrable_const _).indicator hU) ((integrable_const _).indicator hF),
      integral_indicator_const _ hU, integral_indicator_const _ hF]
    simpa only [smul_eq_mul, mul_one] using hθ

variable {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → ℝ} {t u : ℝ}

lemma ThresholdTest.integrable (T : ThresholdTest P R t) : Integrable T.test P :=
  integrable_unit T.measurable (fun x => ⟨T.nonneg x, T.le_one x⟩)

/-- The threshold test maximizes alternative power against each competing
randomized test at the same null budget. -/
theorem ThresholdTest.optimal (T : ThresholdTest P R t) (hRi : Integrable R P)
    {ψ : Ω → ℝ} (hψ : Measurable ψ) (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∀ x, ψ x ≤ 1)
    (hbudget : (∫ x, ψ x ∂P) ≤ t) :
    (∫ x, R x * ψ x ∂P) ≤ ∫ x, R x * T.test x ∂P := by
  have hψi := integrable_unit (Q := P) hψ (fun x => ⟨hψ0 x, hψ1 x⟩)
  have hmono (x : Ω) : R x * ψ x - T.cut * ψ x ≤ R x * T.test x - T.cut * T.test x := by
    rcases lt_trichotomy (R x) T.cut with h|h|h
    · rw [T.below x h]; nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (hψ0 x)]
    · simp [h]
    · rw [T.above x h]; nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr (hψ1 x))]
  have hwi : Integrable (fun x => R x * ψ x) P := by
    simpa only [mul_comm] using integrable_test_mul hψ (fun x => ⟨hψ0 x, hψ1 x⟩) hRi
  have hwt : Integrable (fun x => R x * T.test x) P := by
    simpa only [mul_comm] using integrable_test_mul T.measurable (fun x => ⟨T.nonneg x, T.le_one x⟩) hRi
  have h := integral_mono (hwi.sub (hψi.const_mul T.cut)) (hwt.sub (T.integrable.const_mul T.cut)) hmono
  simp only [Pi.sub_apply, integral_sub hwi (hψi.const_mul T.cut),
    integral_sub hwt (T.integrable.const_mul T.cut), integral_const_mul, T.mass] at h
  linarith [mul_le_mul_of_nonneg_left hbudget T.cut_nonneg]

omit [IsProbabilityMeasure P] in
private lemma ordered_of_cut_lt (T : ThresholdTest P R t) (U : ThresholdTest P R u)
    (h : U.cut < T.cut) (x : Ω) : T.test x ≤ U.test x := by
  by_cases hx : R x < T.cut
  · rw [T.below x hx]; exact U.nonneg x
  · rw [U.above x (lt_of_lt_of_le h (le_of_not_gt hx))]; exact T.le_one x

omit [IsProbabilityMeasure P] in
private lemma ordered_of_cut_eq (T : ThresholdTest P R t) (U : ThresholdTest P R u)
    (h : T.cut = U.cut) (hf : T.fraction ≤ U.fraction) (x : Ω) : T.test x ≤ U.test x := by
  rcases lt_trichotomy (R x) T.cut with hx|hx|hx
  · rw [T.below x hx, U.below x (h ▸ hx)]
  · rw [T.onCut x hx, U.onCut x (hx.trans h)]; exact hf
  · rw [T.above x hx, U.above x (h ▸ hx)]

/-- Distinct ordered budgets give nested rejection probabilities, including
when both budgets lie in the same atom. -/
theorem ThresholdTest.mono (T : ThresholdTest P R t) (U : ThresholdTest P R u)
    (htu : t < u) (x : Ω) : T.test x ≤ U.test x := by
  have noReverse (hr : ∀ y, U.test y ≤ T.test y) : False := by
    have hh := integral_mono U.integrable T.integrable hr
    rw [U.mass, T.mass] at hh
    exact htu.not_ge hh
  rcases lt_trichotomy T.cut U.cut with h|h|h
  · exact False.elim (noReverse (ordered_of_cut_lt U T h))
  · apply ordered_of_cut_eq T U h _ x
    by_contra! hf
    exact noReverse (ordered_of_cut_eq U T h.symm hf.le)
  · exact ordered_of_cut_lt T U h x

theorem thresholdTest_mono (P : Measure Ω) [IsProbabilityMeasure P] (R : Ω → ℝ)
    (hR : Measurable R) (hR0 : ∀ x, 0 ≤ R x) {t u : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hu0 : 0 < u) (hu1 : u ≤ 1) (htu : t ≤ u) (x : Ω) :
    (thresholdTest P R hR hR0 ht0 ht1).test x ≤ (thresholdTest P R hR hR0 hu0 hu1).test x := by
  obtain h|rfl := htu.lt_or_eq
  · exact ThresholdTest.mono _ _ h x
  · exact le_rfl

omit [IsProbabilityMeasure P] in
/-- A fractional threshold represents a randomized test on the original observations. -/
lemma ThresholdTest.isTest (T : ThresholdTest P R t) : IsTest P t T.test :=
  ⟨T.measurable, fun x => ⟨T.nonneg x, T.le_one x⟩, T.mass.le⟩

/-- Under an absolutely continuous alternative the threshold attains the oracle power. -/
theorem ThresholdTest.power_eq_oracle {Q : Measure Ω} [IsProbabilityMeasure Q] (hQP : Q ≪ P) (ht : 0 ≤ t)
    (T : ThresholdTest P (likelihood P Q) t) : (∫ x, T.test x ∂Q) = oracle P Q t := by
  apply le_antisymm (le_oracle T.isTest)
  apply oracle_le ht
  intro φ hφ
  rw [← integral_likelihood_mul hQP φ, ← integral_likelihood_mul hQP T.test]
  exact T.optimal (likelihood_integrable P Q) hφ.1 (fun x => (hφ.2.1 x).1)
    (fun x => (hφ.2.1 x).2) hφ.2.2

end TruthMines.Core.Probability.NeymanPearson
