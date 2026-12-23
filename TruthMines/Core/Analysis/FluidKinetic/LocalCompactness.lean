module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import TruthMines.Core.Analysis.FluidKinetic.WeightedDuality

/-!
# Local compactness from fractional regularity

A sequence bounded in `L²(X)` for which `∫ |ξ|^α |û|² dξ` is bounded, for some `α > 0`, has a
subsequence that converges in `L²(K)` for every set `K` of finite measure
(`exists_subseq_tendsto_of_lintegral_fourier_le`). This is the Rellich–Kondrachov theorem for the
fractional Sobolev space `H^{α/2}(X)`.

A subsequence of the Fourier transforms converges weakly (`exists_subseq_tendsto_inner`). The high
frequencies are uniformly small. On bounded frequencies the inverse Fourier integral converges at every
point and is uniformly bounded, so dominated convergence applies on `K`.

* `fourierInv_toLp_ae_eq`: on `L¹ ∩ L²` the inverse `L²` Fourier transform is the inverse Fourier
  integral.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set Filter Topology
open scoped RealInnerProductSpace SchwartzMap FourierTransform ENNReal ContDiff

namespace TruthMines.Core.Analysis.FluidKinetic

/-- Bounded sequences in a separable Hilbert space have weakly convergent subsequences. -/
theorem exists_subseq_tendsto_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {r : ℕ → H} {M : ℝ}
    (hM : ∀ n, ‖r n‖ ≤ M) :
    ∃ (k : ℕ → ℕ) (r' : H), StrictMono k ∧
      ∀ q : H, Tendsto (fun n => inner ℂ q (r (k n))) atTop (𝓝 (inner ℂ q r')) := by
  let ℓ : ℕ → WeakDual ℂ H := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H (r n))
  have hℓ : ∀ n, ℓ n ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ H) M := by
    intro n
    rw [mem_preimage, mem_closedBall_zero_iff]
    exact ((InnerProductSpace.toDual ℂ H).norm_map (r n)).trans_le (hM n)
  obtain ⟨ℓ', -, k, hk, hlim⟩ := WeakDual.isSeqCompact_closedBall ℂ H 0 M hℓ
  refine ⟨k, (InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual ℓ'), hk, fun q => ?_⟩
  have h1 : Tendsto (fun n => ℓ (k n) q) atTop (𝓝 (ℓ' q)) :=
    ((WeakDual.eval_continuous q).tendsto ℓ').comp hlim
  have h2 : ∀ n, inner ℂ q (r (k n)) = (starRingEnd ℂ) (ℓ (k n) q) := fun n =>
    (inner_conj_symm q (r (k n))).symm
  have h3 : inner ℂ q ((InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual ℓ')) =
      (starRingEnd ℂ) (ℓ' q) := by
    rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
    rfl
  simp only [h2, h3]
  exact (Complex.continuous_conj.tendsto _).comp h1

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- The inverse Fourier integral of an integrable function is continuous. -/
lemma continuous_fourierInv_of_integrable {q : X → ℂ} (h1 : Integrable q) :
    Continuous (𝓕⁻ q) := by
  have h : 𝓕⁻ q = fun x => ∫ ξ, Real.fourierChar ⟪ξ, x⟫ • q ξ := by
    funext x
    exact Real.fourierInv_eq q x
  rw [h]
  refine continuous_of_dominated (bound := fun ξ => ‖q ξ‖) (fun x => ?_)
    (fun x => .of_forall fun ξ => ?_) h1.norm (.of_forall fun ξ => ?_)
  · exact ((Real.continuous_fourierChar.comp
      (by fun_prop : Continuous fun ξ : X => ⟪ξ, x⟫)).aestronglyMeasurable).smul
        h1.aestronglyMeasurable
  · rw [Circle.norm_smul]
  · exact (Real.continuous_fourierChar.comp
      (by fun_prop : Continuous fun x : X => ⟪ξ, x⟫)).smul continuous_const

/-- On integrable functions the inverse `L²` Fourier transform is the inverse Fourier integral. -/
theorem fourierInv_toLp_ae_eq {q : X → ℂ} (h1 : Integrable q) (h2 : MemLp q 2) :
    (𝓕⁻ (h2.toLp q) : Lp ℂ 2 (volume : Measure X)) =ᵐ[volume] 𝓕⁻ q := by
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable one_le_two)
    (continuous_fourierInv_of_integrable h1).locallyIntegrable fun φ hφ hφc => ?_
  have hc1 : HasCompactSupport fun x => (φ x : ℂ) := hφc.comp_left (g := Complex.ofReal) rfl
  have hc2 : ContDiff ℝ ∞ fun x => (φ x : ℂ) := Complex.ofRealCLM.contDiff.comp hφ
  let Φ : 𝓢(X, ℂ) := hc1.toSchwartzMap hc2
  have hΦ : ∀ x, Φ x = φ x := fun _ => rfl
  have e1 := congrArg (fun T : 𝓢'(X, ℂ) => T Φ) (Lp.fourierInv_toTemperedDistribution_eq (h2.toLp q))
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul] at e1
  have hint : Integrable (fun p : X × X => Φ p.1 * (Real.fourierChar ⟪p.2, p.1⟫ • q p.2))
      ((volume : Measure X).prod volume) := by
    have h3 : Integrable (fun p : X × X => Φ p.1 * q p.2) ((volume : Measure X).prod volume) :=
      Φ.integrable.mul_prod h1
    refine h3.mono ?_ (.of_forall fun p => ?_)
    · have hc : Continuous fun p : X × X => Real.fourierChar ⟪p.2, p.1⟫ :=
        Real.continuous_fourierChar.comp (by fun_prop)
      exact (Φ.continuous.comp continuous_fst).aestronglyMeasurable.mul
        (hc.aestronglyMeasurable.smul h1.aestronglyMeasurable.comp_snd)
    · rw [norm_mul, norm_mul, Circle.norm_smul]
  calc ∫ x, φ x • (𝓕⁻ (h2.toLp q) : Lp ℂ 2 (volume : Measure X)) x
      = ∫ x, Φ x * (𝓕⁻ (h2.toLp q) : Lp ℂ 2 (volume : Measure X)) x := by
        simp only [hΦ, Complex.real_smul]
    _ = ∫ ξ, (𝓕⁻ Φ : 𝓢(X, ℂ)) ξ * (h2.toLp q) ξ := e1.symm
    _ = ∫ ξ, (∫ x, Φ x * (Real.fourierChar ⟪ξ, x⟫ • q ξ)) := by
        refine integral_congr_ae ?_
        filter_upwards [h2.coeFn_toLp] with ξ hξ
        rw [hξ, SchwartzMap.fourierInv_coe, Real.fourierInv_eq, ← integral_mul_const]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [Circle.smul_def, smul_eq_mul, real_inner_comm ξ x]
        ring
    _ = ∫ x, (∫ ξ, Φ x * (Real.fourierChar ⟪ξ, x⟫ • q ξ)) := (integral_integral_swap hint).symm
    _ = ∫ x, φ x • 𝓕⁻ q x := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [integral_const_mul]
        rw [hΦ, Real.fourierInv_eq, Complex.real_smul]

/-- Restriction of an `L²` function to a measurable set of frequencies. -/
def freqCutoff {B : Set X} (hB : MeasurableSet B) (r : Lp ℂ 2 (volume : Measure X)) :
    Lp ℂ 2 (volume : Measure X) := ((Lp.memLp r).indicator hB.nullMeasurableSet).toLp _

lemma coeFn_freqCutoff {B : Set X} (hB : MeasurableSet B) (r : Lp ℂ 2 (volume : Measure X)) :
    freqCutoff hB r =ᵐ[volume] B.indicator r :=
  MemLp.coeFn_toLp ((Lp.memLp r).indicator hB.nullMeasurableSet)

lemma freqCutoff_add_freqCutoff_compl {B : Set X} (hB : MeasurableSet B)
    (r : Lp ℂ 2 (volume : Measure X)) : freqCutoff hB r + freqCutoff hB.compl r = r := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (freqCutoff hB r) (freqCutoff hB.compl r), coeFn_freqCutoff hB r,
    coeFn_freqCutoff hB.compl r] with ξ h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  exact congrFun (indicator_self_add_compl B r) ξ

/-- Low frequencies turn weak into strong convergence on sets of finite measure. -/
lemma tendsto_eLpNorm_fourierInv_freqCutoff {d : ℕ → Lp ℂ 2 (volume : Measure X)} {M : ℝ}
    (hM : ∀ n, ‖d n‖ ≤ M) (hd : ∀ q, Tendsto (fun n => inner ℂ q (d n)) atTop (𝓝 0)) {B : Set X}
    (hB : MeasurableSet B) (hB' : volume B ≠ ⊤) {K : Set X} (hK : volume K ≠ ⊤) :
    Tendsto (fun n => eLpNorm (𝓕⁻ (freqCutoff hB (d n)) : Lp ℂ 2 (volume : Measure X)) 2
      (volume.restrict K)) atTop (𝓝 0) := by
  let e : X → X → ℂ := fun x => B.indicator fun ξ => (Real.fourierChar (-⟪ξ, x⟫) : ℂ)
  have hem : ∀ x, AEStronglyMeasurable (e x) volume := by
    intro x
    have hc : Continuous fun ξ : X => (Real.fourierChar (-⟪ξ, x⟫) : ℂ) :=
      continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))
    exact hc.aestronglyMeasurable.indicator hB
  have h1B : MemLp (B.indicator fun _ => (1 : ℝ)) 2 (volume : Measure X) :=
    memLp_indicator_const 2 hB.nullMeasurableSet _ (Or.inr hB')
  have hen : ∀ x ξ, ‖e x ξ‖ = ‖B.indicator (fun _ => (1 : ℝ)) ξ‖ := by
    intro x ξ
    by_cases hξ : ξ ∈ B <;> simp [e, hξ]
  have he : ∀ x, MemLp (e x) 2 volume := fun x =>
    h1B.mono (hem x) (.of_forall fun ξ => (hen x ξ).le)
  have hq1 : ∀ n, Integrable (B.indicator (d n)) := by
    intro n
    rw [integrable_indicator_iff hB]
    have : IsFiniteMeasure ((volume : Measure X).restrict B) := ⟨by simpa using hB'.lt_top⟩
    exact ((Lp.memLp (d n)).restrict B).integrable one_le_two
  -- the inverse Fourier integral at a point is an inner product
  have hval : ∀ n x, 𝓕⁻ (B.indicator (d n)) x = inner ℂ ((he x).toLp _) (d n) := by
    intro n x
    rw [Real.fourierInv_eq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(he x).coeFn_toLp] with ξ hξ
    rw [hξ]
    by_cases h : ξ ∈ B
    · simp only [e, indicator_of_mem h, RCLike.inner_apply, Circle.smul_def, smul_eq_mul]
      rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg, mul_comm]
    · simp [e, indicator_of_notMem h]
  have hnorm : ∀ x, ‖(he x).toLp _‖ ≤ (eLpNorm (B.indicator fun _ => (1 : ℝ)) 2 volume).toReal := by
    intro x
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono h1B.ne (eLpNorm_mono (hem x) fun ξ => (hen x ξ).le)
  set c : ℝ := (eLpNorm (B.indicator fun _ => (1 : ℝ)) 2 (volume : Measure X)).toReal with hc
  have hbound : ∀ n x, ‖𝓕⁻ (B.indicator (d n)) x‖ₑ ^ 2 ≤ ENNReal.ofReal ((c * M) ^ 2) := by
    intro n x
    have h1 : ‖𝓕⁻ (B.indicator (d n)) x‖ ≤ c * M := by
      rw [hval]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hnorm x) (hM n) (norm_nonneg _) ENNReal.toReal_nonneg)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  have hsq : ∀ n, eLpNorm (𝓕⁻ (freqCutoff hB (d n)) : Lp ℂ 2 (volume : Measure X)) 2
      (volume.restrict K) ^ 2 = ∫⁻ x in K, ‖𝓕⁻ (B.indicator (d n)) x‖ₑ ^ 2 := by
    intro n
    rw [eLpNorm_two_sq (Lp.aestronglyMeasurable _).restrict]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [fourierInv_toLp_ae_eq (hq1 n)
      ((Lp.memLp (d n)).indicator hB.nullMeasurableSet)] with x hx
    rw [← hx]
    rfl
  have hlim : Tendsto (fun n => ∫⁻ x in K, ‖𝓕⁻ (B.indicator (d n)) x‖ₑ ^ 2) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := (volume : Measure X).restrict K)
      (F := fun n x => ‖𝓕⁻ (B.indicator (d n)) x‖ₑ ^ 2) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal ((c * M) ^ 2))
      (fun n => ((continuous_fourierInv_of_integrable (hq1 n)).measurable.enorm.pow_const
        2).aemeasurable)
      (fun n => .of_forall (hbound n)) ?_ (.of_forall fun x => ?_)
    · simpa using this
    · simpa using ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK
    · simp only [hval]
      have h2 : Tendsto (fun n => ‖(inner ℂ ((he x).toLp _) (d n) : ℂ)‖ₑ ^ 2) atTop
          (𝓝 (‖(0 : ℂ)‖ₑ ^ 2)) :=
        ((ENNReal.continuous_pow 2).comp continuous_enorm).tendsto (0 : ℂ) |>.comp (hd _)
      simpa using h2
  have h3 : ∀ n, eLpNorm (𝓕⁻ (freqCutoff hB (d n)) : Lp ℂ 2 (volume : Measure X)) 2
      (volume.restrict K) = (∫⁻ x in K, ‖𝓕⁻ (B.indicator (d n)) x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := fun n =>
    eq_rpow_half_of_sq_eq (hsq n)
  simp only [h3]
  have h4 : Tendsto (fun n => (∫⁻ x in K, ‖𝓕⁻ (B.indicator (d n)) x‖ₑ ^ 2) ^ (1 / 2 : ℝ)) atTop
      (𝓝 ((0 : ℝ≥0∞) ^ (1 / 2 : ℝ))) :=
    (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp hlim
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at h4

lemma freqCutoff_sub {B : Set X} (hB : MeasurableSet B) (r s : Lp ℂ 2 (volume : Measure X)) :
    freqCutoff hB (r - s) = freqCutoff hB r - freqCutoff hB s := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (freqCutoff hB r) (freqCutoff hB s), coeFn_freqCutoff hB r, coeFn_freqCutoff hB s,
    coeFn_freqCutoff hB (r - s), Lp.coeFn_sub r s] with ξ h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4]
  by_cases hξ : ξ ∈ B
  · simp only [indicator_of_mem hξ, h5, Pi.sub_apply]
  · simp only [indicator_of_notMem hξ, sub_zero]

lemma enorm_freqCutoff_sq {B : Set X} (hB : MeasurableSet B) (r : Lp ℂ 2 (volume : Measure X)) :
    ‖freqCutoff hB r‖ₑ ^ 2 = ∫⁻ ξ, B.indicator (fun ξ => ‖r ξ‖ₑ ^ 2) ξ := by
  rw [Lp.enorm_def, eLpNorm_two_sq (Lp.aestronglyMeasurable _)]
  refine lintegral_congr_ae ?_
  filter_upwards [coeFn_freqCutoff hB r] with ξ hξ
  rw [hξ]
  by_cases h : ξ ∈ B
  · simp only [indicator_of_mem h]
  · simp [indicator_of_notMem h]

/-- A bound on `∫ |ξ|^α |r|²` controls the high frequencies uniformly. -/
lemma enorm_freqCutoff_compl_sq_le {r : Lp ℂ 2 (volume : Measure X)} {α : ℝ} (hα : 0 < α) {A : ℝ≥0∞}
    (h : ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ α) * ‖r ξ‖ₑ ^ 2 ≤ A) {N : ℝ} (hN : 0 < N) :
    ‖freqCutoff (measurableSet_closedBall (x := (0 : X)) (ε := N)).compl r‖ₑ ^ 2 ≤
      ENNReal.ofReal (N ^ (-α)) * A := by
  rw [enorm_freqCutoff_sq]
  refine le_trans ?_ (mul_le_mul_right h _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  by_cases hξ : ξ ∈ (closedBall (0 : X) N)ᶜ
  · rw [indicator_of_mem hξ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have h1 : N < ‖ξ‖ := by simpa using hξ
    have h2 : 1 ≤ N ^ (-α) * ‖ξ‖ ^ α := by
      rw [Real.rpow_neg hN.le, ← div_eq_inv_mul, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hN.le h1.le hα.le
    calc ‖r ξ‖ₑ ^ 2 = 1 * ‖r ξ‖ₑ ^ 2 := (one_mul _).symm
      _ ≤ _ := mul_le_mul_left (ENNReal.one_le_ofReal.mpr h2) _
  · rw [indicator_of_notMem hξ]
    exact zero_le

lemma tendsto_enorm_freqCutoff_compl (r : Lp ℂ 2 (volume : Measure X)) :
    Tendsto (fun N : ℕ => ‖freqCutoff (measurableSet_closedBall (x := (0 : X)) (ε := N)).compl r‖ₑ ^ 2)
      atTop (𝓝 0) := by
  simp only [enorm_freqCutoff_sq]
  have hr : ∫⁻ ξ, ‖r ξ‖ₑ ^ 2 ≠ ⊤ := by
    rw [← eLpNorm_two_sq (Lp.aestronglyMeasurable r)]
    exact ENNReal.pow_ne_top (Lp.memLp r).ne
  have hm : AEMeasurable (fun ξ => ‖r ξ‖ₑ ^ 2) volume :=
    (Lp.aestronglyMeasurable r).enorm.pow_const 2
  have := tendsto_lintegral_of_dominated_convergence' (μ := (volume : Measure X))
    (F := fun (N : ℕ) ξ => (closedBall (0 : X) N)ᶜ.indicator (fun ξ => ‖r ξ‖ₑ ^ 2) ξ)
    (f := fun _ => 0) (fun ξ => ‖r ξ‖ₑ ^ 2)
    (fun N => hm.indicator measurableSet_closedBall.compl)
    (fun N => .of_forall fun ξ => indicator_le_self _ _ ξ) hr (.of_forall fun ξ => ?_)
  · simpa using this
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖ξ‖⌉₊] with N hN
    have hmem : ξ ∈ closedBall (0 : X) N := by
      rw [mem_closedBall_zero_iff]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hN)
    exact (indicator_of_notMem (notMem_compl_iff.mpr hmem) _).symm

/-- **Local compactness** (Rellich–Kondrachov for fractional regularity on `L²`). A sequence bounded in
`L²` for which `∫ |ξ|^α |û|²` is bounded, `α > 0`, has a subsequence converging in `L²` on every set
of finite measure. -/
theorem exists_subseq_tendsto_of_lintegral_fourier_le {u : ℕ → Lp ℂ 2 (volume : Measure X)} {M : ℝ}
    (hM : ∀ n, ‖u n‖ ≤ M) {α : ℝ} (hα : 0 < α) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (h : ∀ n, ∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ α) * ‖𝓕 (u n) ξ‖ₑ ^ 2 ≤ A) :
    ∃ (k : ℕ → ℕ) (u' : Lp ℂ 2 (volume : Measure X)), StrictMono k ∧
      ∀ K : Set X, volume K ≠ ⊤ →
        Tendsto (fun n => eLpNorm (fun x => u (k n) x - u' x) 2 (volume.restrict K)) atTop
          (𝓝 0) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let J := Lp.fourierTransformₗᵢ X ℂ
  have hr : ∀ n, ‖J (u n)‖ ≤ M := fun n => (J.norm_map (u n)).trans_le (hM n)
  obtain ⟨k, r', hk, hweak⟩ := exists_subseq_tendsto_inner hr
  let d : ℕ → Lp ℂ 2 (volume : Measure X) := fun n => J (u (k n)) - r'
  have hd : ∀ q, Tendsto (fun n => inner ℂ q (d n)) atTop (𝓝 0) := by
    intro q
    simpa [d, inner_sub_right] using (hweak q).sub_const (inner ℂ q r')
  have hdM : ∀ n, ‖d n‖ ≤ M + ‖r'‖ := fun n => (norm_sub_le _ _).trans (by gcongr; exact hr _)
  refine ⟨k, J.symm r', hk, fun K hK => ?_⟩
  -- the high frequencies
  let H : ℕ → ℝ≥0∞ := fun N => (ENNReal.ofReal ((N : ℝ) ^ (-α)) * A) ^ (1 / 2 : ℝ) +
    ‖freqCutoff (measurableSet_closedBall (x := (0 : X)) (ε := N)).compl r'‖ₑ
  have hroot : ∀ x : ℝ≥0∞, x = (x ^ 2) ^ (1 / 2 : ℝ) := fun x => eq_rpow_half_of_sq_eq rfl
  have hrpow0 : Tendsto (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  have hH : Tendsto H atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => ENNReal.ofReal ((N : ℝ) ^ (-α)) * A) atTop (𝓝 0) := by
      have h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-α)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
      have h3 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h2) (Or.inr hA)
      simpa using h3
    have h4 := hrpow0.comp (tendsto_enorm_freqCutoff_compl r')
    have h5 := (hrpow0.comp h1).add h4
    rw [add_zero] at h5
    refine h5.congr fun N => ?_
    simp only [H, Function.comp_apply]
    rw [← hroot]
  -- splitting of the difference
  have hsplit : ∀ N : ℕ, 0 < N → ∀ n,
      eLpNorm (fun x => u (k n) x - (J.symm r') x) 2 (volume.restrict K) ≤
        eLpNorm (𝓕⁻ (freqCutoff (measurableSet_closedBall (x := (0 : X)) (ε := N)) (d n)) :
          Lp ℂ 2 (volume : Measure X)) 2 (volume.restrict K) + H N := by
    intro N hN n
    set hB := measurableSet_closedBall (x := (0 : X)) (ε := (N : ℝ))
    have e1 : u (k n) - J.symm r' = J.symm (freqCutoff hB (d n)) + J.symm (freqCutoff hB.compl (d n)) := by
      rw [← map_add, freqCutoff_add_freqCutoff_compl]
      simp only [d, map_sub, LinearIsometryEquiv.symm_apply_apply]
    have e2 : (fun x => u (k n) x - (J.symm r') x) =ᵐ[volume.restrict K]
        (J.symm (freqCutoff hB (d n)) : X → ℂ) + (J.symm (freqCutoff hB.compl (d n)) : X → ℂ) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [Lp.coeFn_sub (u (k n)) (J.symm r'),
        Lp.coeFn_add (J.symm (freqCutoff hB (d n))) (J.symm (freqCutoff hB.compl (d n)))] with x h1 h2
      rw [← h2, ← e1, h1, Pi.sub_apply]
    rw [eLpNorm_congr_ae e2]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ?_)
    calc eLpNorm (J.symm (freqCutoff hB.compl (d n)) : X → ℂ) 2 (volume.restrict K)
        ≤ eLpNorm (J.symm (freqCutoff hB.compl (d n)) : X → ℂ) 2 volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = ‖freqCutoff hB.compl (d n)‖ₑ := by
          rw [← Lp.enorm_def, ← ofReal_norm, J.symm.norm_map, ofReal_norm]
      _ ≤ ‖freqCutoff hB.compl (J (u (k n)))‖ₑ + ‖freqCutoff hB.compl r'‖ₑ := by
          rw [freqCutoff_sub]
          exact enorm_sub_le
      _ ≤ H N := by
          refine add_le_add ?_ le_rfl
          rw [hroot ‖freqCutoff hB.compl (J (u (k n)))‖ₑ]
          exact ENNReal.rpow_le_rpow
            (enorm_freqCutoff_compl_sq_le hα (h (k n)) (by exact_mod_cast hN)) (by norm_num)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨N, hN1, hN2⟩ := ((ENNReal.tendsto_nhds_zero.mp hH (ε / 2) hε2).and
    (eventually_gt_atTop 0)).exists
  have hlow := tendsto_eLpNorm_fourierInv_freqCutoff hdM hd
    (measurableSet_closedBall (x := (0 : X)) (ε := (N : ℝ))) measure_closedBall_lt_top.ne hK
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hlow (ε / 2) hε2] with n hn
  calc _ ≤ _ := hsplit N hN2 n
    _ ≤ ε / 2 + ε / 2 := add_le_add hn hN1
    _ = ε := ENNReal.add_halves ε

end TruthMines.Core.Analysis.FluidKinetic
