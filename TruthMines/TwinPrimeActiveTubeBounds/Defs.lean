import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Maynard-Tao-Polymath Simplex Functionals, Active-Tube Operators, and Shifted Divisor Fibers

Core definitions and coordinate-slicing Fubini identities for the Maynard-Tao standard simplex
functional `M_k`, the Polymath enlarged-simplex functional `M_{k, ε}`, the reduced
`(k - 1)`-dimensional boundary-defect operator `A_k = (1 + S_{k-1}) I - L_{k-1}` governing
the active-tube regime, and the arithmetic divisor-pair fibers of shifted integers `(n, n + 2h)`.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace TruthMines.TwinPrimeActiveTubeBounds

/-- The closed dilated `k`-dimensional simplex
`scale • R_k = {t ∈ [0, ∞)^k : ∑ i, t i ≤ scale}`. -/
def dilatedSimplex (k : ℕ) (scale : ℝ) : Set (Fin k → ℝ) :=
  {t | (∀ i : Fin k, 0 ≤ t i) ∧ ∑ i : Fin k, t i ≤ scale}

/-- The standard `k`-dimensional Maynard-Tao simplex `R_k = dilatedSimplex k 1`. -/
def standardSimplex (k : ℕ) : Set (Fin k → ℝ) :=
  dilatedSimplex k 1

/-- Coordinate deletion `t_{-i} ∈ ℝ^k` obtained by omitting coordinate `i` from `t ∈ ℝ^{k+1}`. -/
def deletedCoord {k : ℕ} (i : Fin (k + 1)) (t : Fin (k + 1) → ℝ) : Fin k → ℝ :=
  i.removeNth t

/-- Sum of all coordinates of `t ∈ ℝ^{k+1}` other than coordinate `i`. -/
def deletedSum {k : ℕ} (i : Fin (k + 1)) (t : Fin (k + 1) → ℝ) : ℝ :=
  ∑ j : Fin k, deletedCoord i t j

/-- The `i`-th active tube `{t ∈ scale • R_{k+1} : S_{-i}(t) ≤ trunc}` inside `scale • R_{k+1}`. -/
def activeTubeSet {k : ℕ} (scale trunc : ℝ) (i : Fin (k + 1)) : Set (Fin (k + 1) → ℝ) :=
  {t ∈ dilatedSimplex (k + 1) scale | deletedSum i t ≤ trunc}

/-- Union `⋃ i, activeTubeSet scale trunc i` of all active marginal tubes in `scale • R_{k+1}`. -/
def activeTubeUnion (k : ℕ) (scale trunc : ℝ) : Set (Fin (k + 1) → ℝ) :=
  {t ∈ dilatedSimplex (k + 1) scale | ∃ i : Fin (k + 1), deletedSum i t ≤ trunc}

/-- The `L^2` denominator functional `I_{k, scale}(F) = ∫_{scale • R_k} F(t)^2 dt`. -/
noncomputable def simplexEnergy (k : ℕ) (scale : ℝ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ t in dilatedSimplex k scale, (F t) ^ 2

/-- Standard-simplex `L^2` energy `I(F) = ∫_{R_k} F(t)^2 dt`. -/
noncomputable def standardSimplexEnergy (k : ℕ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  simplexEnergy k 1 F

/-- One-dimensional marginal fiber integral `∫_0^{scale - ∑ s} F(insertNth i u s) du`. -/
noncomputable def marginalFiberIntegral {k : ℕ} (scale : ℝ) (i : Fin (k + 1))
    (F : (Fin (k + 1) → ℝ) → ℝ) (s : Fin k → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(scale - ∑ j : Fin k, s j), F (i.insertNth u s)

/-- Polymath `ε`-truncated `i`-th marginal functional
`J_{i, 1 - ε}(F) = ∫_{(1 - ε) • R_k} (∫_0^{1 + ε - ∑ s} F(insertNth i u s) du)^2 ds`. -/
noncomputable def truncatedMarginalEnergy {k : ℕ} (eps : ℝ) (i : Fin (k + 1))
    (F : (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  ∫ s in dilatedSimplex k (1 - eps), (marginalFiberIntegral (1 + eps) i F s) ^ 2

/-- Total `ε`-enlarged Maynard-Tao-Polymath numerator `∑_{i=1}^{k+1} J_{i, 1 - ε}(F)`. -/
noncomputable def totalTruncatedMarginalEnergy {k : ℕ} (eps : ℝ)
    (F : (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  ∑ i : Fin (k + 1), truncatedMarginalEnergy eps i F

/-- Standard-simplex `i`-th marginal functional `J_i(F) = J_{i, 1}(F)`. -/
noncomputable def standardMarginalEnergy {k : ℕ} (i : Fin (k + 1))
    (F : (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  truncatedMarginalEnergy 0 i F

/-- Total standard-simplex Maynard-Tao numerator `∑_{i=1}^{k+1} J_i(F)`. -/
noncomputable def totalStandardMarginalEnergy {k : ℕ}
    (F : (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  totalTruncatedMarginalEnergy 0 F

/-- Admissible square-integrable test functions on `scale • R_k` with strictly positive `L^2` norm. -/
def IsAdmissibleSimplexTest (k : ℕ) (scale : ℝ) (F : (Fin k → ℝ) → ℝ) : Prop :=
  IntegrableOn (fun t => (F t) ^ 2) (dilatedSimplex k scale) volume ∧
    IntegrableOn F (dilatedSimplex k scale) volume ∧
    0 < simplexEnergy k scale F

/-- Standard-simplex Maynard-Tao variational constant
`M_{k+1} = sup { (∑_i J_i(F)) / I(F) : F admissible on R_{k+1} }`. -/
noncomputable def standardMaynardConstant (k : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ F : (Fin (k + 1) → ℝ) → ℝ,
    IsAdmissibleSimplexTest (k + 1) 1 F ∧
      r = totalStandardMarginalEnergy F / standardSimplexEnergy (k + 1) F}

/-- Polymath `ε`-enlarged Maynard-Tao variational constant
`M_{k+1, ε} = sup { (∑_i J_{i, 1-ε}(F)) / I_{k+1, 1+ε}(F) : F admissible on (1+ε) • R_{k+1} }`. -/
noncomputable def enlargedMaynardConstant (k : ℕ) (eps : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ F : (Fin (k + 1) → ℝ) → ℝ,
    IsAdmissibleSimplexTest (k + 1) (1 + eps) F ∧
      r = totalTruncatedMarginalEnergy eps F / simplexEnergy (k + 1) (1 + eps) F}

/-- The standard Maynard-Tao integral operator
`(L_{m+1} φ)(u) = ∑_{j=1}^{m+1} ∫_0^{1 - S_{-j}(u)} φ(insertNth j w u_{-j}) dw` on `R_{m+1}`. -/
noncomputable def maynardSimplexOp {m : ℕ}
    (φ : (Fin (m + 1) → ℝ) → ℝ) (u : Fin (m + 1) → ℝ) : ℝ :=
  ∑ j : Fin (m + 1), marginalFiberIntegral 1 j φ (deletedCoord j u)

/-- The `(m + 1)`-dimensional boundary-defect operator
`(A_{m+2} φ)(u) = (1 + ∑_j u_j) φ(u) - (L_{m+1} φ)(u)` on `R_{m+1}` governing `M_{m+2, ε}`
in the active-tube regime `δ = 1 - ε`. -/
noncomputable def boundaryDefectOp {m : ℕ}
    (φ : (Fin (m + 1) → ℝ) → ℝ) (u : Fin (m + 1) → ℝ) : ℝ :=
  (1 + ∑ j : Fin (m + 1), u j) * φ u - maynardSimplexOp φ u

/-- Single-coordinate rescaled active-tube summand `φ(t_{-i} / δ) · 1_{S_{-i}(t) ≤ δ}`. -/
noncomputable def activeTubeTerm {m : ℕ} (delta : ℝ)
    (φ : (Fin (m + 1) → ℝ) → ℝ) (i : Fin (m + 2)) (t : Fin (m + 2) → ℝ) : ℝ :=
  if deletedSum i t ≤ delta then φ (fun j => deletedCoord i t j / delta) else 0

/-- Active-tube lift `F_φ(t) = ∑_{i=1}^{m+2} φ(t_{-i} / δ) · 1_{S_{-i}(t) ≤ δ}` supported on
`(2 - δ) • R_{m+2} = (1 + ε) • R_{m+2}` for `δ = 1 - ε`. -/
noncomputable def activeTubeLift {m : ℕ} (delta : ℝ)
    (φ : (Fin (m + 1) → ℝ) → ℝ) (t : Fin (m + 2) → ℝ) : ℝ :=
  (dilatedSimplex (m + 2) (2 - delta)).indicator
    (fun x => ∑ i : Fin (m + 2), activeTubeTerm delta φ i x) t

/-- Subset of primes in a finite sieve set `P` dividing `n`. -/
def primeDivisorSupport (P : Finset ℕ) (n : ℕ) : Finset ℕ :=
  P.filter (fun p => p ∣ n)

/-- Modulus `Q = ∏_{p ∈ P} p` of a finite prime sieve set `P`. -/
def sieveModulus (P : Finset ℕ) : ℕ :=
  ∏ p ∈ P, p

/-- Hypothesis that `P` consists of odd primes (`p ≥ 3`) coprime to the shift `shift`. -/
def IsOddCoprimePrimeSet (P : Finset ℕ) (shift : ℕ) : Prop :=
  ∀ p ∈ P, Nat.Prime p ∧ 1 + 2 ≤ p ∧ ¬ (p ∣ shift)

/-- Exact arithmetic fiber of `n ∈ {0, …, Q - 1}` whose prime divisor supports in `P` on the
shifted pair `(n, n + shift)` equal `(A, B)`. -/
def shiftedDivisorPairFiber (P : Finset ℕ) (shift : ℕ) (A B : Finset ℕ) : Finset ℕ :=
  (Finset.range (sieveModulus P)).filter
    (fun n => primeDivisorSupport P n = A ∧ primeDivisorSupport P (n + shift) = B)

/-- Joint prime-divisor fiber of `n ∈ {0, …, Q - 1}` where `D_P(n) ∪ D_P(n + shift) = S`. -/
def jointShiftedDivisorFiber (P : Finset ℕ) (shift : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (sieveModulus P)).filter
    (fun n => primeDivisorSupport P n ∪ primeDivisorSupport P (n + shift) = S)

/-! ### Basic measurability and coordinate-decomposition lemmas -/

lemma measurableSet_dilatedSimplex (k : ℕ) (scale : ℝ) :
    MeasurableSet (dilatedSimplex k scale) := by
  unfold dilatedSimplex
  have hcoord : MeasurableSet {t : Fin k → ℝ | ∀ i : Fin k, 0 ≤ t i} := by
    have : {t : Fin k → ℝ | ∀ i : Fin k, 0 ≤ t i} =
        ⋂ i : Fin k, {t : Fin k → ℝ | 0 ≤ t i} := by
      ext t; simp
    rw [this]
    exact MeasurableSet.iInter (fun i => measurableSet_le measurable_const (measurable_pi_apply i))
  have hsum : MeasurableSet {t : Fin k → ℝ | ∑ i : Fin k, t i ≤ scale} :=
    measurableSet_le (Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i))
      measurable_const
  exact hcoord.inter hsum

lemma measurableSet_standardSimplex (k : ℕ) :
    MeasurableSet (standardSimplex k) :=
  measurableSet_dilatedSimplex k 1

lemma deletedCoord_insertNth {k : ℕ} (i : Fin (k + 1)) (u : ℝ) (s : Fin k → ℝ) :
    deletedCoord i (i.insertNth u s) = s := by
  ext j
  simp [deletedCoord, Fin.removeNth]

lemma deletedSum_insertNth {k : ℕ} (i : Fin (k + 1)) (u : ℝ) (s : Fin k → ℝ) :
    deletedSum i (i.insertNth u s) = ∑ j : Fin k, s j := by
  simp [deletedSum, deletedCoord_insertNth]

lemma sum_eq_add_deletedSum {k : ℕ} (i : Fin (k + 1)) (t : Fin (k + 1) → ℝ) :
    ∑ j : Fin (k + 1), t j = t i + deletedSum i t := by
  simpa [deletedSum, deletedCoord, Fin.removeNth] using Fin.sum_univ_succAbove t i

lemma measurableSet_activeTubeSet {k : ℕ} (scale trunc : ℝ) (i : Fin (k + 1)) :
    MeasurableSet (activeTubeSet scale trunc i) := by
  unfold activeTubeSet
  refine (measurableSet_dilatedSimplex (k + 1) scale).inter ?_
  have hdel : Measurable (fun t : Fin (k + 1) → ℝ => deletedSum i t) :=
    Finset.measurable_sum Finset.univ (fun j _ => measurable_pi_apply (i.succAbove j))
  exact measurableSet_le hdel measurable_const

lemma measurableSet_activeTubeUnion (k : ℕ) (scale trunc : ℝ) :
    MeasurableSet (activeTubeUnion k scale trunc) := by
  have heq : activeTubeUnion k scale trunc = ⋃ i : Fin (k + 1), activeTubeSet scale trunc i := by
    ext t
    simp [activeTubeUnion, activeTubeSet]
  rw [heq]
  exact MeasurableSet.iUnion (measurableSet_activeTubeSet scale trunc)

lemma insertNth_mem_dilatedSimplex_iff {k : ℕ} (scale : ℝ) (i : Fin (k + 1))
    (u : ℝ) (s : Fin k → ℝ) :
    i.insertNth u s ∈ dilatedSimplex (k + 1) scale ↔
      (0 ≤ u ∧ ∀ j : Fin k, 0 ≤ s j) ∧ u + ∑ j : Fin k, s j ≤ scale := by
  constructor
  · rintro ⟨hnonneg, hsum⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa using hnonneg i
    · intro j
      simpa using hnonneg (i.succAbove j)
    · rw [sum_eq_add_deletedSum i (i.insertNth u s), Fin.insertNth_apply_same,
        deletedSum_insertNth] at hsum
      exact hsum
  · rintro ⟨⟨hu, hs⟩, hsum⟩
    refine ⟨?_, ?_⟩
    · intro j
      refine Fin.succAboveCases i ?_ ?_ j
      · simpa using hu
      · intro l
        simpa using hs l
    · rw [sum_eq_add_deletedSum i (i.insertNth u s), Fin.insertNth_apply_same,
        deletedSum_insertNth]
      exact hsum

lemma insertNth_mem_activeTubeSet_iff {k : ℕ} (scale trunc : ℝ)
    (_htrunc : trunc ≤ scale) (i : Fin (k + 1)) (u : ℝ) (s : Fin k → ℝ) :
    i.insertNth u s ∈ activeTubeSet scale trunc i ↔
      s ∈ dilatedSimplex k trunc ∧ u ∈ Set.Icc (0 : ℝ) (scale - ∑ j : Fin k, s j) := by
  change (i.insertNth u s ∈ dilatedSimplex (k + 1) scale ∧
      deletedSum i (i.insertNth u s) ≤ trunc) ↔ _
  rw [insertNth_mem_dilatedSimplex_iff, deletedSum_insertNth]
  simp only [dilatedSimplex, Set.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hu, hs⟩, hsum⟩, hdel⟩
    exact ⟨⟨hs, hdel⟩, ⟨hu, by linarith⟩⟩
  · rintro ⟨⟨hs, hdel⟩, ⟨hu, hu_hi⟩⟩
    exact ⟨⟨⟨hu, hs⟩, by linarith⟩, hdel⟩

/-- Coordinate-slicing Fubini identity on an active tube: integrating any integrable function
over `{t ∈ scale • R_{k+1} : S_{-i}(t) ≤ trunc}` (with `trunc ≤ scale`) equals iterating the base
integral over `s ∈ trunc • R_k` and the fiber interval integral `u ∈ 0..(scale - ∑ s)`. -/
theorem setIntegral_activeTubeSet_eq_iterated {k : ℕ} (scale trunc : ℝ)
    (htrunc : trunc ≤ scale) (i : Fin (k + 1)) (G : (Fin (k + 1) → ℝ) → ℝ)
    (hInt : IntegrableOn G (activeTubeSet scale trunc i) volume) :
    ∫ t in activeTubeSet scale trunc i, G t =
      ∫ s in dilatedSimplex k trunc,
        ∫ u in (0 : ℝ)..(scale - ∑ j : Fin k, s j), G (i.insertNth u s) := by
  let e : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
  let T : Set (ℝ × (Fin k → ℝ)) :=
    {p | p.2 ∈ dilatedSimplex k trunc ∧ p.1 ∈ Set.Icc (0 : ℝ) (scale - ∑ j : Fin k, p.2 j)}
  have hsymm_eq : ∀ p : ℝ × (Fin k → ℝ), e.symm p = i.insertNth p.1 p.2 := fun _ => rfl
  have hpre : e ⁻¹' T = activeTubeSet scale trunc i := by
    ext t
    have hrt : i.insertNth (e t).1 (e t).2 = t := by
      rw [← hsymm_eq (e t), e.symm_apply_apply]
    change (e t ∈ T) ↔ t ∈ activeTubeSet scale trunc i
    conv_rhs => rw [← hrt]
    exact (insertNth_mem_activeTubeSet_iff scale trunc htrunc i (e t).1 (e t).2).symm
  have hG_comp : ((fun p : ℝ × (Fin k → ℝ) => G (e.symm p)) ∘ e) = G := by
    funext t
    simp [Function.comp]
  have htrans : ∫ t in activeTubeSet scale trunc i, G t =
      ∫ p in T, G (e.symm p) := by
    conv_lhs => rw [← hpre, ← hG_comp]
    exact hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p => G (e.symm p)) T
  rw [htrans]
  have hT_meas : MeasurableSet T := by
    have hbase : MeasurableSet {p : ℝ × (Fin k → ℝ) | p.2 ∈ dilatedSimplex k trunc} :=
      (measurableSet_dilatedSimplex k trunc).preimage measurable_snd
    have hlo : MeasurableSet {p : ℝ × (Fin k → ℝ) | (0 : ℝ) ≤ p.1} :=
      measurableSet_le measurable_const measurable_fst
    have hhi : MeasurableSet {p : ℝ × (Fin k → ℝ) | p.1 ≤ scale - ∑ j : Fin k, p.2 j} :=
      measurableSet_le measurable_fst
        (measurable_const.sub (Finset.measurable_sum Finset.univ
          (fun j _ => (measurable_pi_apply j).comp measurable_snd)))
    have hTeq : T = {p : ℝ × (Fin k → ℝ) | p.2 ∈ dilatedSimplex k trunc} ∩
        ({p : ℝ × (Fin k → ℝ) | (0 : ℝ) ≤ p.1} ∩
          {p : ℝ × (Fin k → ℝ) | p.1 ≤ scale - ∑ j : Fin k, p.2 j}) := by
      ext p; simp [T, Set.Icc]
    rw [hTeq]
    exact hbase.inter (hlo.inter hhi)
  have hIntT : IntegrableOn (fun p : ℝ × (Fin k → ℝ) => G (e.symm p)) T volume := by
    rw [← hpre, ← hG_comp] at hInt
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp hInt
  have hInd : Integrable (T.indicator (fun p : ℝ × (Fin k → ℝ) => G (e.symm p)))
      (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using (integrable_indicator_iff hT_meas).mpr hIntT
  rw [← integral_indicator hT_meas]
  change ∫ p : ℝ × (Fin k → ℝ), T.indicator (fun p => G (e.symm p)) p ∂(volume.prod volume) = _
  rw [MeasureTheory.integral_prod_symm _ hInd]
  rw [← integral_indicator (measurableSet_dilatedSimplex k trunc)]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
  by_cases hs : s ∈ dilatedSimplex k trunc
  · rw [Set.indicator_of_mem hs]
    have hle : (0 : ℝ) ≤ scale - ∑ j : Fin k, s j := by
      have := hs.2; linarith
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    dsimp only
    by_cases hu : u ∈ Set.Icc (0 : ℝ) (scale - ∑ j : Fin k, s j)
    · have hm : (u, s) ∈ T := ⟨hs, hu⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hu, hsymm_eq]
    · have hm : (u, s) ∉ T := fun h => hu h.2
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hu]
  · rw [Set.indicator_of_notMem hs]
    have hzero : (fun u : ℝ => T.indicator (fun p => G (e.symm p)) (u, s)) = fun _ => 0 := by
      ext u
      have hm : (u, s) ∉ T := fun h => hs h.1
      exact Set.indicator_of_notMem hm _
    simp [hzero]

/-- Specializing `setIntegral_activeTubeSet_eq_iterated` to `trunc = scale` slices the full dilated
simplex `scale • R_{k+1}` along any coordinate `i`. -/
theorem setIntegral_dilatedSimplex_eq_iterated {k : ℕ} (scale : ℝ)
    (i : Fin (k + 1)) (G : (Fin (k + 1) → ℝ) → ℝ)
    (hInt : IntegrableOn G (dilatedSimplex (k + 1) scale) volume) :
    ∫ t in dilatedSimplex (k + 1) scale, G t =
      ∫ s in dilatedSimplex k scale,
        ∫ u in (0 : ℝ)..(scale - ∑ j : Fin k, s j), G (i.insertNth u s) := by
  have heq : activeTubeSet scale scale i = dilatedSimplex (k + 1) scale := by
    ext t
    simp only [activeTubeSet, Set.mem_sep_iff, and_iff_left_iff_imp]
    intro ht
    have hsum := ht.2
    have hnonneg := ht.1 i
    rw [sum_eq_add_deletedSum i t] at hsum
    linarith
  rw [← heq] at hInt ⊢
  exact setIntegral_activeTubeSet_eq_iterated scale scale le_rfl i G hInt

end TruthMines.TwinPrimeActiveTubeBounds
