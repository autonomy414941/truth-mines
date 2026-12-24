module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.SuccPred

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Compactness.Compact

/-!
# Maynard–Tao Variational Functional and Asymptotic Lower Bound

Canonical definitions and theorems for the continuous variational optimization problem on the
standard simplex $\Delta_k = \{t \in \mathbb{R}_{\ge 0}^k : \sum_{i=1}^k t_i \le 1\}$ from
Maynard (2015, *Small gaps between primes*, Ann. of Math. 181, Proposition 4.3 and §7;
equation (7.1) defines the supremum, Proposition 4.3(2) gives $M_{105} > 4$, Proposition 4.3(3)
states the asymptotic logarithmic bound, and §7 proves it):

* Canonical simplex and functional definitions shared with `TruthMines/TwinPrimeActiveTubeBounds/`
  and `TruthMines/MaynardMultiBodySieve/`: `dilatedSimplex`, `standardSimplex`, `deletedCoord`,
  `deletedSum`, `activeTubeSet`, `simplexEnergy`, `standardSimplexEnergy`, `marginalFiberIntegral`,
  `truncatedMarginalEnergy`, `totalTruncatedMarginalEnergy`, `standardMarginalEnergy`,
  `totalStandardMarginalEnergy`, `IsAdmissibleSimplexTest` ($L^2$-integrable, $L^1$-integrable,
  and strictly positive $L^2$ energy, compared with Maynard's Riemann-integrable tests with nonzero
  marginal energies), and `standardMaynardConstant k` ($= M_{k+1}$).
* Continuous test-function bridge (`isAdmissibleSimplexTest_of_continuousOn`), upper bound
  (`bddAbove_standardMaynardSet`: $M_{k+1} \le k + 1$) via fiberwise Cauchy–Schwarz and Fubini's
  theorem, and coordinate-symmetry reduction (`standardMaynardConstant_ge_of_coordSymmetric`).
* Unconditional proof of the logarithmic lower bound
  (`exists_continuousOn_standardSimplex_ratio_gt` and
  `standardMaynardConstant_gt_log_sub_two_log_log_sub_two`): for every $k$ with $k + 1 \ge 105$,
  $$M_{k+1} > \log(k + 1) - 2 \log\log(k + 1) - 2,$$
  proved via the continuous coordinate-symmetric ramp-smoothed trial function
  $g_\delta(u) = (1 + A \max(0, u))^{-1} \max(0, \min(1, (T - u)/\delta))$ with
  $A = \log n - 2 \log\log n$ and $T = (e^A - 1)/A$, together with elementary variance
  (Chebyshev) truncation on $[0, T]^{n-1}$. Unlike Maynard's Proposition 4.3(3) (stated for
  sufficiently large $k$, alongside Proposition 4.3(2)'s separate proof of $M_{105} > 4$), this
  formalization proves the logarithmic inequality explicitly for all $k + 1 \ge 105$. Note that
  for $105 \le k + 1 \le 212$ the right-hand side $\log(k + 1) - 2\log\log(k + 1) - 2$ is
  negative (turning positive at $k + 1 = 213$), so the bound is nontrivial for $k + 1 \ge 213$.
* Divergence corollary (`tendsto_standardMaynardConstant_atTop`): $M_{k+1} \to +\infty$ as
  $k \to \infty$.
-/

set_option autoImplicit false

open scoped BigOperators Topology
open MeasureTheory Filter

namespace TruthMines.Core.NumberTheory.Sieve

public noncomputable section

/-- The closed dilated `k`-dimensional simplex
`scale • R_k = {t ∈ [0, ∞)^k : ∑ i, t i ≤ scale}`. -/
@[expose] def dilatedSimplex (k : ℕ) (scale : ℝ) : Set (Fin k → ℝ) :=
  {t | (∀ i : Fin k, 0 ≤ t i) ∧ ∑ i : Fin k, t i ≤ scale}

/-- The standard `k`-dimensional Maynard-Tao simplex `R_k = dilatedSimplex k 1`. -/
@[expose] def standardSimplex (k : ℕ) : Set (Fin k → ℝ) :=
  dilatedSimplex k 1

/-- Coordinate deletion `t_{-i} ∈ ℝ^k` obtained by omitting coordinate `i` from `t ∈ ℝ^{k+1}`. -/
@[expose] def deletedCoord {k : ℕ} (i : Fin (k + 1)) (t : Fin (k + 1) → ℝ) : Fin k → ℝ :=
  i.removeNth t

/-- Sum of all coordinates of `t ∈ ℝ^{k+1}` other than coordinate `i`. -/
@[expose] def deletedSum {k : ℕ} (i : Fin (k + 1)) (t : Fin (k + 1) → ℝ) : ℝ :=
  ∑ j : Fin k, deletedCoord i t j

/-- The `i`-th active tube `{t ∈ scale • R_{k+1} : S_{-i}(t) ≤ trunc}` inside `scale • R_{k+1}`. -/
@[expose] def activeTubeSet {k : ℕ} (scale trunc : ℝ) (i : Fin (k + 1)) : Set (Fin (k + 1) → ℝ) :=
  {t ∈ dilatedSimplex (k + 1) scale | deletedSum i t ≤ trunc}

/-- Union `⋃ i, activeTubeSet scale trunc i` of all active marginal tubes in `scale • R_{k+1}`. -/
@[expose] def activeTubeUnion (k : ℕ) (scale trunc : ℝ) : Set (Fin (k + 1) → ℝ) :=
  {t ∈ dilatedSimplex (k + 1) scale | ∃ i : Fin (k + 1), deletedSum i t ≤ trunc}

/-- The `L^2` denominator functional `I_{k, scale}(F) = ∫_{scale • R_k} F(t)^2 dt`. -/
@[expose] def simplexEnergy (k : ℕ) (scale : ℝ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ t in dilatedSimplex k scale, (F t) ^ 2

/-- Standard-simplex `L^2` energy `I(F) = ∫_{R_k} F(t)^2 dt`. -/
@[expose] def standardSimplexEnergy (k : ℕ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  simplexEnergy k 1 F

/-- One-dimensional marginal fiber integral `∫_0^{scale - ∑ s} F(insertNth i u s) du`. -/
@[expose] def marginalFiberIntegral {k : ℕ} (scale : ℝ) (i : Fin (k + 1))
    (F : (Fin (k + 1) → ℝ) → ℝ) (s : Fin k → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..(scale - ∑ j : Fin k, s j), F (i.insertNth u s)

/-- Polymath `ε`-truncated `i`-th marginal functional
`J_{i, 1 - ε}(F) = ∫_{(1 - ε) • R_k} (∫_0^{1 + ε - ∑ s} F(insertNth i u s) du)^2 ds`. -/
@[expose] def truncatedMarginalEnergy {k : ℕ} (eps : ℝ) (i : Fin (k + 1))
    (F : (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  ∫ s in dilatedSimplex k (1 - eps), (marginalFiberIntegral (1 + eps) i F s) ^ 2

/-- Total `ε`-enlarged Maynard-Tao-Polymath numerator `∑_{i=1}^{k+1} J_{i, 1 - ε}(F)`. -/
@[expose] def totalTruncatedMarginalEnergy {k : ℕ} (eps : ℝ)
    (F : (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  ∑ i : Fin (k + 1), truncatedMarginalEnergy eps i F

/-- Standard-simplex `i`-th marginal functional `J_i(F) = J_{i, 1}(F)`. -/
@[expose] def standardMarginalEnergy {k : ℕ} (i : Fin (k + 1))
    (F : (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  truncatedMarginalEnergy 0 i F

/-- Total standard-simplex Maynard-Tao numerator `∑_{i=1}^{k+1} J_i(F)`. -/
@[expose] def totalStandardMarginalEnergy {k : ℕ}
    (F : (Fin (k + 1) → ℝ) → ℝ) : ℝ :=
  totalTruncatedMarginalEnergy 0 F

/-- Admissible square-integrable test functions on `scale • R_k` with strictly positive `L^2` norm. -/
@[expose] def IsAdmissibleSimplexTest (k : ℕ) (scale : ℝ) (F : (Fin k → ℝ) → ℝ) : Prop :=
  IntegrableOn (fun t => (F t) ^ 2) (dilatedSimplex k scale) volume ∧
    IntegrableOn F (dilatedSimplex k scale) volume ∧
    0 < simplexEnergy k scale F

/-- Standard-simplex Maynard-Tao variational constant
`M_{k+1} = sup { (∑_i J_i(F)) / I(F) : F admissible on R_{k+1} }`. -/
@[expose] def standardMaynardConstant (k : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ F : (Fin (k + 1) → ℝ) → ℝ,
    IsAdmissibleSimplexTest (k + 1) 1 F ∧
      r = totalStandardMarginalEnergy F / standardSimplexEnergy (k + 1) F}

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

/-- Coordinate-permutation invariance of a function on `ℝ^n`. -/
@[expose] def IsCoordSymmetric {n : ℕ} (φ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), φ (x ∘ σ) = φ x

/-- Canonical equivalence `Option (Fin n) ≃ Fin (n + 1)` sending `none ↦ p` and
`some l ↦ p.succAbove l`. -/
@[expose] def insertIdxEquiv {n : ℕ} (p : Fin (n + 1)) : Option (Fin n) ≃ Fin (n + 1) where
  toFun
    | none => p
    | some l => p.succAbove l
  invFun := Fin.succAboveCases p none (fun l => some l)
  left_inv o := by
    cases o with
    | none => simp
    | some l => simp
  right_inv r := by
    induction r using p.succAboveCases with
    | x => simp
    | p l => simp

/-- Coordinate permutation sending pivot `p` to pivot `q` and `p.succAbove l` to `q.succAbove l`. -/
@[expose] def swapInsertPerm {n : ℕ} (p q : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  (insertIdxEquiv p).symm.trans (insertIdxEquiv q)

lemma insertNth_comp_swapInsertPerm {n : ℕ} (p q : Fin (n + 1))
    (u : ℝ) (v : Fin n → ℝ) :
    (q.insertNth u v) ∘ swapInsertPerm p q = p.insertNth u v := by
  ext r
  induction r using p.succAboveCases with
  | x => simp [swapInsertPerm, insertIdxEquiv]
  | p l => simp [swapInsertPerm, insertIdxEquiv]

lemma isClosed_dilatedSimplex (k : ℕ) (scale : ℝ) :
    IsClosed (dilatedSimplex k scale) := by
  unfold dilatedSimplex
  have hcoord : IsClosed {t : Fin k → ℝ | ∀ i : Fin k, 0 ≤ t i} := by
    have : {t : Fin k → ℝ | ∀ i : Fin k, 0 ≤ t i} =
        ⋂ i : Fin k, {t : Fin k → ℝ | 0 ≤ t i} := by
      ext t; simp
    rw [this]
    exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
  have hsum : IsClosed {t : Fin k → ℝ | ∑ i : Fin k, t i ≤ scale} :=
    isClosed_le (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)) continuous_const
  exact hcoord.inter hsum

lemma isCompact_dilatedSimplex (k : ℕ) {scale : ℝ} (_hscale : 0 ≤ scale) :
    IsCompact (dilatedSimplex k scale) := by
  let box : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ : Fin k => Set.Icc (0 : ℝ) scale)
  have hbox : IsCompact box := isCompact_univ_pi (fun _ => isCompact_Icc)
  refine hbox.of_isClosed_subset (isClosed_dilatedSimplex k scale) ?_
  intro t ht i _
  refine ⟨ht.1 i, ?_⟩
  calc t i ≤ ∑ j : Fin k, t j :=
        Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
    _ ≤ scale := ht.2

lemma isCompact_standardSimplex (k : ℕ) :
    IsCompact (standardSimplex k) :=
  isCompact_dilatedSimplex k zero_le_one

/-- Weighted `L^2` Cauchy-Schwarz inequality on any measurable set `s` via non-negative quadratic
discriminant: `(∫_s f)^2 ≤ (∫_s g) (∫_s f^2 / g)` for `g > 0` on `s`. -/
lemma sq_setIntegral_le_mul_setIntegral_div {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s)
    {f g : α → ℝ} (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (hfg : IntegrableOn (fun x => (f x) ^ 2 / g x) s μ)
    (hg_pos : ∀ x ∈ s, 0 < g x) :
    (∫ x in s, f x ∂μ) ^ 2 ≤
      (∫ x in s, g x ∂μ) * (∫ x in s, (f x) ^ 2 / g x ∂μ) := by
  let A : ℝ := ∫ x in s, g x ∂μ
  let B : ℝ := ∫ x in s, f x ∂μ
  let C : ℝ := ∫ x in s, (f x) ^ 2 / g x ∂μ
  have hA_nonneg : 0 ≤ A :=
    setIntegral_nonneg hs (fun x hx => (hg_pos x hx).le)
  have hquad : ∀ r : ℝ, 0 ≤ C - 2 * r * B + r ^ 2 * A := by
    intro r
    have hnonneg : 0 ≤ ∫ x in s, (f x - r * g x) ^ 2 / g x ∂μ :=
      setIntegral_nonneg hs (fun x hx => div_nonneg (sq_nonneg _) (hg_pos x hx).le)
    have hcongr : ∫ x in s, (f x - r * g x) ^ 2 / g x ∂μ =
        ∫ x in s, (((f x) ^ 2 / g x - (2 * r) * f x) + r ^ 2 * g x) ∂μ := by
      refine setIntegral_congr_fun hs (fun x hx => ?_)
      have hg0 : g x ≠ 0 := (hg_pos x hx).ne'
      field_simp [hg0]; ring
    rw [hcongr] at hnonneg
    have hint1 : IntegrableOn (fun x => (f x) ^ 2 / g x - (2 * r) * f x) s μ :=
      hfg.sub (hf.const_mul (2 * r))
    have hint2 : IntegrableOn (fun x => r ^ 2 * g x) s μ :=
      hg.const_mul (r ^ 2)
    rw [integral_add hint1 hint2, integral_sub hfg (hf.const_mul (2 * r)),
      integral_const_mul, integral_const_mul] at hnonneg
    dsimp [A, B, C]
    linarith
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hBne
      have hq := hquad ((C + 1) / (2 * B))
      rw [← hA0, mul_zero, add_zero] at hq
      have hmul : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
        field_simp [hBne]
      linarith
    dsimp [A, B] at hA0 hB0
    rw [hB0, ← hA0]; norm_num
  · have hq := hquad (B / A)
    have hmul := mul_le_mul_of_nonneg_left hq hA_pos.le
    rw [mul_zero] at hmul
    have hident : A * (C - 2 * (B / A) * B + (B / A) ^ 2 * A) = A * C - B ^ 2 := by
      field_simp [hA_pos.ne']; ring
    rw [hident] at hmul
    dsimp [A, B, C] at hmul
    linarith

lemma sq_intervalIntegral_le_mul_intervalIntegral_div {b : ℝ} (hb : 0 ≤ b)
    {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 b)
    (hg : IntervalIntegrable g volume 0 b)
    (hfg : IntervalIntegrable (fun u => (f u) ^ 2 / g u) volume 0 b)
    (hg_pos : ∀ u ∈ Set.Icc (0 : ℝ) b, 0 < g u) :
    (∫ u in (0 : ℝ)..b, f u) ^ 2 ≤
      (∫ u in (0 : ℝ)..b, g u) * (∫ u in (0 : ℝ)..b, (f u) ^ 2 / g u) := by
  rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_of_le hb]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb] at hf hg hfg
  exact sq_setIntegral_le_mul_setIntegral_div measurableSet_Ioc hf hg hfg
    (fun u hu => hg_pos u (Set.Ioc_subset_Icc_self hu))

/-- Fubini extraction on `activeTubeSet scale trunc i`: any `IntegrableOn` function `G` on the tube
has almost-everywhere `IntervalIntegrable` fibers AND an `IntegrableOn` marginal fiber integral over
`dilatedSimplex k trunc`. -/
lemma fubini_fiber_activeTubeSet {k : ℕ}
    {scale trunc : ℝ} (htrunc : trunc ≤ scale) (i : Fin (k + 1))
    {G : (Fin (k + 1) → ℝ) → ℝ}
    (hInt : IntegrableOn G (activeTubeSet scale trunc i) volume) :
    (∀ᵐ s ∂(volume.restrict (dilatedSimplex k trunc)),
      IntervalIntegrable (fun u => G (i.insertNth u s)) volume 0 (scale - ∑ j : Fin k, s j)) ∧
    IntegrableOn (fun s => ∫ u in (0 : ℝ)..(scale - ∑ j : Fin k, s j), G (i.insertNth u s))
      (dilatedSimplex k trunc) volume := by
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
    funext t; simp [Function.comp]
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
  constructor
  · have hae_all := hInd.prod_left_ae
    rw [ae_restrict_iff' (measurableSet_dilatedSimplex k trunc)]
    filter_upwards [hae_all] with s hs_int hs
    have hb : 0 ≤ scale - ∑ j : Fin k, s j := by have := hs.2; linarith
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    have hIcc_eq : (Set.Icc (0 : ℝ) (scale - ∑ j : Fin k, s j)).indicator
        (fun u => G (i.insertNth u s)) =
        fun u => T.indicator (fun p => G (e.symm p)) (u, s) := by
      ext u
      by_cases hu : u ∈ Set.Icc (0 : ℝ) (scale - ∑ j : Fin k, s j)
      · have hm : (u, s) ∈ T := ⟨hs, hu⟩
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem hm, hsymm_eq]
      · have hm : (u, s) ∉ T := fun h => hu h.2
        rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hm]
    have hIntIcc : IntegrableOn (fun u => G (i.insertNth u s))
        (Set.Icc (0 : ℝ) (scale - ∑ j : Fin k, s j)) volume := by
      rw [← integrable_indicator_iff measurableSet_Icc, hIcc_eq]
      exact hs_int
    exact hIntIcc.mono_set Set.Ioc_subset_Icc_self
  · have hbase_all := hInd.integral_prod_right
    refine (hbase_all.integrableOn).congr_fun ?_ (measurableSet_dilatedSimplex k trunc)
    intro s hs
    dsimp only
    have hb : (0 : ℝ) ≤ scale - ∑ j : Fin k, s j := by have := hs.2; linarith
    rw [intervalIntegral.integral_of_le hb, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    dsimp only
    by_cases hu : u ∈ Set.Icc (0 : ℝ) (scale - ∑ j : Fin k, s j)
    · have hm : (u, s) ∈ T := ⟨hs, hu⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hu, hsymm_eq]
    · have hm : (u, s) ∉ T := fun h => hu h.2
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hu]

/-- For any coordinate-symmetric function `F : (Fin (k + 1) → ℝ) → ℝ`, the `i`-th marginal fiber
integral equals the `0`-th marginal fiber integral pointwise at every `s : Fin k → ℝ`. -/
theorem marginalFiberIntegral_eq_zero_of_coordSymmetric {k : ℕ} (scale : ℝ)
    (i : Fin (k + 1)) {F : (Fin (k + 1) → ℝ) → ℝ} (hSym : IsCoordSymmetric F)
    (s : Fin k → ℝ) :
    marginalFiberIntegral scale i F s = marginalFiberIntegral scale 0 F s := by
  unfold marginalFiberIntegral
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  rw [← insertNth_comp_swapInsertPerm i 0 u s]
  exact hSym (swapInsertPerm i 0) ((0 : Fin (k + 1)).insertNth u s)

/-- Coordinate symmetry equates every `ε`-truncated marginal energy `J_{i, 1 - ε}(F)` to `J_{0, 1 - ε}(F)`. -/
theorem truncatedMarginalEnergy_eq_zero_of_coordSymmetric {k : ℕ} (eps : ℝ)
    (i : Fin (k + 1)) {F : (Fin (k + 1) → ℝ) → ℝ} (hSym : IsCoordSymmetric F) :
    truncatedMarginalEnergy eps i F = truncatedMarginalEnergy eps 0 F := by
  unfold truncatedMarginalEnergy
  simp_rw [marginalFiberIntegral_eq_zero_of_coordSymmetric (1 + eps) i hSym]

/-- Coordinate symmetry equates every standard marginal energy `J_i(F)` to `J_0(F)`. -/
theorem standardMarginalEnergy_eq_zero_of_coordSymmetric {k : ℕ}
    (i : Fin (k + 1)) {F : (Fin (k + 1) → ℝ) → ℝ} (hSym : IsCoordSymmetric F) :
    standardMarginalEnergy i F = standardMarginalEnergy 0 F :=
  truncatedMarginalEnergy_eq_zero_of_coordSymmetric 0 i hSym

/-- For any coordinate-symmetric `F` on `R_{k+1}`, the total standard marginal energy equals
`(k + 1) * standardMarginalEnergy 0 F`. -/
theorem totalStandardMarginalEnergy_eq_mul_zero_of_coordSymmetric {k : ℕ}
    {F : (Fin (k + 1) → ℝ) → ℝ} (hSym : IsCoordSymmetric F) :
    totalStandardMarginalEnergy F = ((k : ℝ) + 1) * standardMarginalEnergy 0 F := by
  unfold totalStandardMarginalEnergy totalTruncatedMarginalEnergy
  have hterm : ∀ i : Fin (k + 1),
      truncatedMarginalEnergy 0 i F = standardMarginalEnergy 0 F :=
    fun i => truncatedMarginalEnergy_eq_zero_of_coordSymmetric 0 i hSym
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

/-- Unweighted Cauchy–Schwarz bound `J_i(F) ≤ I_{k+1}(F)` for each coordinate `i : Fin (k + 1)`. -/
private lemma truncatedMarginalEnergy_zero_le_simplexEnergy {k : ℕ} (i : Fin (k + 1))
    {F : (Fin (k + 1) → ℝ) → ℝ}
    (hF2 : IntegrableOn (fun t => (F t) ^ 2) (dilatedSimplex (k + 1) 1) volume)
    (hF1 : IntegrableOn F (dilatedSimplex (k + 1) 1) volume) :
    truncatedMarginalEnergy 0 i F ≤ standardSimplexEnergy (k + 1) F := by
  unfold truncatedMarginalEnergy standardSimplexEnergy simplexEnergy
  simp only [sub_zero, add_zero]
  have htube_eq : activeTubeSet 1 1 i = dilatedSimplex (k + 1) 1 := by
    ext t
    simp only [activeTubeSet, dilatedSimplex, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    rintro ⟨ht0, htsum⟩
    have hti : 0 ≤ t i := ht0 i
    have hsplit := sum_eq_add_deletedSum i t
    linarith
  have hF_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) i (G := F)
    (by rwa [htube_eq])
  have hF2_fub := fubini_fiber_activeTubeSet (le_rfl : (1 : ℝ) ≤ 1) i
    (G := fun t => (F t) ^ 2) (by rwa [htube_eq])
  rw [setIntegral_dilatedSimplex_eq_iterated 1 i (fun t => (F t) ^ 2) hF2]
  have hae1 := hF_fub.1
  have hae2 := hF2_fub.1
  rw [ae_restrict_iff' (measurableSet_dilatedSimplex k 1)] at hae1 hae2
  have hae_le : ∀ᵐ s ∂(volume.restrict (dilatedSimplex k 1)),
      (marginalFiberIntegral 1 i F s) ^ 2 ≤
        ∫ u in (0 : ℝ)..(1 - ∑ j : Fin k, s j), (F (i.insertNth u s)) ^ 2 := by
    rw [ae_restrict_iff' (measurableSet_dilatedSimplex k 1)]
    filter_upwards [hae1, hae2] with s hFi hF2i hs
    have hb0 : 0 ≤ 1 - ∑ j : Fin k, s j := by linarith [hs.2]
    have hsum_nn : 0 ≤ ∑ j : Fin k, s j := Finset.sum_nonneg (fun j _ => hs.1 j)
    have hb1 : 1 - ∑ j : Fin k, s j ≤ 1 := by linarith
    have h1_int : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (1 - ∑ j : Fin k, s j) :=
      continuous_const.intervalIntegrable 0 _
    have hdiv_eq : (fun u : ℝ => (F (i.insertNth u s)) ^ 2 / (1 : ℝ)) =
        fun u => (F (i.insertNth u s)) ^ 2 := by
      ext u; exact div_one _
    have hcs := sq_intervalIntegral_le_mul_intervalIntegral_div hb0 (hFi hs) h1_int
      (by rw [hdiv_eq]; exact hF2i hs) (fun _ _ => zero_lt_one)
    rw [hdiv_eq] at hcs
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hcs
    have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..(1 - ∑ j : Fin k, s j), (F (i.insertNth u s)) ^ 2 :=
      intervalIntegral.integral_nonneg hb0 (fun _ _ => sq_nonneg _)
    unfold marginalFiberIntegral
    nlinarith
  have hsq_int : IntegrableOn (fun s => (marginalFiberIntegral 1 i F s) ^ 2)
      (dilatedSimplex k 1) volume := by
    refine Integrable.mono' hF2_fub.2
      ((continuous_pow 2).comp_aestronglyMeasurable hF_fub.2.aestronglyMeasurable) ?_
    filter_upwards [hae_le] with s hs_le
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hs_le
  exact integral_mono_ae hsq_int hF2_fub.2 hae_le

/-- The set of Maynard–Tao Rayleigh quotients on `R_{k+1}` is bounded above (by `k + 1`) for every `k : ℕ`. -/
lemma bddAbove_standardMaynardSet (k : ℕ) :
    BddAbove {r : ℝ | ∃ F : (Fin (k + 1) → ℝ) → ℝ,
      IsAdmissibleSimplexTest (k + 1) 1 F ∧
        r = totalStandardMarginalEnergy F / standardSimplexEnergy (k + 1) F} := by
  refine ⟨(k : ℝ) + 1, ?_⟩
  rintro r ⟨F, ⟨hF2, hF1, hFpos⟩, rfl⟩
  have hFpos' : 0 < standardSimplexEnergy (k + 1) F := hFpos
  rw [div_le_iff₀ hFpos']
  unfold totalStandardMarginalEnergy totalTruncatedMarginalEnergy
  calc
    ∑ i : Fin (k + 1), truncatedMarginalEnergy 0 i F
        ≤ ∑ _i : Fin (k + 1), standardSimplexEnergy (k + 1) F :=
      Finset.sum_le_sum (fun i _ => truncatedMarginalEnergy_zero_le_simplexEnergy i hF2 hF1)
    _ = ((k : ℝ) + 1) * standardSimplexEnergy (k + 1) F := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rfl

/-- **Coordinate-Symmetric Standard-Simplex Rayleigh Lower Bound**:
Every coordinate-symmetric admissible test function `F` on `R_{k+1}` satisfies
$$M_{k+1} \;\ge\; \frac{(k + 1) \, J_0(F)}{I_{k+1}(F)}.$$ -/
theorem standardMaynardConstant_ge_of_coordSymmetric {k : ℕ}
    {F : (Fin (k + 1) → ℝ) → ℝ}
    (hSym : IsCoordSymmetric F) (hAdm : IsAdmissibleSimplexTest (k + 1) 1 F) :
    (((k : ℝ) + 1) * standardMarginalEnergy 0 F) / standardSimplexEnergy (k + 1) F ≤
      standardMaynardConstant k := by
  rw [← totalStandardMarginalEnergy_eq_mul_zero_of_coordSymmetric hSym]
  exact le_csSup (bddAbove_standardMaynardSet k) ⟨F, hAdm, rfl⟩


theorem standardSimplex_subset_unitCube (k : ℕ) :
    standardSimplex k ⊆ Set.univ.pi fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1 := fun _ ⟨h0, hs⟩ i _ ↦
  ⟨h0 i, (Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)).trans hs⟩

theorem insertNth_mem_standardSimplex_iff {k : ℕ} (i : Fin (k + 1)) (s : ℝ) (t : Fin k → ℝ) :
    i.insertNth (α := fun _ ↦ ℝ) s t ∈ standardSimplex (k + 1) ↔
      t ∈ standardSimplex k ∧ s ∈ Set.Icc (0 : ℝ) (1 - ∑ j, t j) := by
  change i.insertNth (α := fun _ ↦ ℝ) s t ∈ dilatedSimplex (k + 1) 1 ↔
    t ∈ dilatedSimplex k 1 ∧ s ∈ Set.Icc (0 : ℝ) (1 - ∑ j, t j)
  rw [insertNth_mem_dilatedSimplex_iff]
  simp only [dilatedSimplex, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨⟨hs, ht⟩, hsum⟩; exact ⟨⟨ht, by linarith⟩, hs, by linarith⟩
  · rintro ⟨⟨ht, _⟩, hs, hhi⟩; exact ⟨⟨hs, ht⟩, by linarith⟩

/-- Every function continuous on `standardSimplex k` with strictly positive `L²` energy is
admissible under `IsAdmissibleSimplexTest k 1`. -/
theorem isAdmissibleSimplexTest_of_continuousOn {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hcont : ContinuousOn F (standardSimplex k))
    (hpos : 0 < standardSimplexEnergy k F) :
    IsAdmissibleSimplexTest k 1 F :=
  ⟨(hcont.pow 2).integrableOn_compact (isCompact_standardSimplex k),
   hcont.integrableOn_compact (isCompact_standardSimplex k),
   hpos⟩

/-- For `s ∈ standardSimplex k`, the interval integral `marginalFiberIntegral 1 i F s` equals the
set integral over `Set.Icc 0 (1 - ∑ j, s j)`. -/
theorem marginalFiberIntegral_one_eq_setIntegral_Icc {k : ℕ} (i : Fin (k + 1))
    (F : (Fin (k + 1) → ℝ) → ℝ) {s : Fin k → ℝ} (hs : s ∈ standardSimplex k) :
    marginalFiberIntegral 1 i F s =
      ∫ u in Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, s j), F (i.insertNth u s) := by
  rw [marginalFiberIntegral, intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2),
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Unfolded formula for `standardMarginalEnergy` over `standardSimplex k`. -/
theorem standardMarginalEnergy_eq {k : ℕ} (i : Fin (k + 1)) (F : (Fin (k + 1) → ℝ) → ℝ) :
    standardMarginalEnergy i F =
      ∫ s in standardSimplex k, (marginalFiberIntegral 1 i F s) ^ 2 := by
  simp only [standardMarginalEnergy, truncatedMarginalEnergy, sub_zero, add_zero, standardSimplex]


lemma continuous_insertNth_left {k : ℕ} (i : Fin (k + 1)) (t : Fin k → ℝ) :
    Continuous (fun s : ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) s t) :=
  continuous_pi fun l ↦ i.succAboveCases
    (by
      have h : (fun s : ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) s t i) = id := funext fun s ↦ by
        simp [Fin.insertNth_apply_same]
      rw [h]; exact continuous_id)
    (fun j ↦ by
      have h : (fun s : ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) s t (i.succAbove j)) = fun _ ↦ t j :=
        funext fun s ↦ by simp [Fin.insertNth_apply_succAbove]
      rw [h]; exact continuous_const) l

private abbrev insertNthEquiv {k : ℕ} (i : Fin (k + 1)) :
    (ℝ × (Fin k → ℝ)) ≃ᵐ (Fin (k + 1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm

private lemma insertNthEquiv_apply {k : ℕ} (i : Fin (k + 1)) (s : ℝ) (t : Fin k → ℝ) :
    insertNthEquiv i (s, t) = i.insertNth s t := by
  show (Fin.insertNthEquiv (fun _ : Fin (k + 1) ↦ ℝ) i) (s, t) = i.insertNth s t
  rfl

private lemma volume_preserving_insertNth {k : ℕ} (i : Fin (k + 1)) :
    MeasurePreserving (insertNthEquiv i) (volume.prod volume) volume :=
  (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i).symm


theorem continuousOn_marginalFiberIntegral {k : ℕ} {F : (Fin (k + 1) → ℝ) → ℝ}
    (hF : ContinuousOn F (standardSimplex (k + 1))) (i : Fin (k + 1)) :
    ContinuousOn (marginalFiberIntegral 1 i F) (standardSimplex k) := by
  obtain ⟨M, hM⟩ := (isCompact_standardSimplex (k + 1)).exists_bound_of_continuousOn hF
  have hM0 : 0 ≤ M := by
    have h0 : (0 : Fin (k + 1) → ℝ) ∈ standardSimplex (k + 1) :=
      ⟨fun _ ↦ le_rfl, by simp⟩
    exact (norm_nonneg _).trans (hM 0 h0)
  have heq : ∀ t ∈ standardSimplex k,
      marginalFiberIntegral 1 i F t =
        ∫ s in Set.Icc (0 : ℝ) 1,
          (standardSimplex (k + 1)).indicator F (i.insertNth s t) := fun t ht ↦ by
    rw [marginalFiberIntegral_one_eq_setIntegral_Icc i F ht]
    have hsub : Set.Icc (0 : ℝ) (1 - ∑ j, t j) ⊆ Set.Icc 0 1 :=
      Set.Icc_subset_Icc_right (by linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ ht.1 j])
    rw [← MeasureTheory.integral_indicator measurableSet_Icc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    congr 1; ext s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) (1 - ∑ j, t j)
    · have hmem : i.insertNth s t ∈ standardSimplex (k + 1) :=
        (insertNth_mem_standardSimplex_iff i s t).mpr ⟨ht, hs⟩
      simp [hs, hsub hs, hmem]
    · have hnot : i.insertNth s t ∉ standardSimplex (k + 1) := fun h ↦
        hs ((insertNth_mem_standardSimplex_iff i s t).mp h).2
      by_cases h1 : s ∈ Set.Icc (0 : ℝ) 1 <;> simp [hs, h1, hnot]
  refine ContinuousOn.congr ?_ heq
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_standardSimplex (k + 1)).uniformContinuousOn_of_continuous hF)
    (ε / 2) (by linarith)
  let δ' := min δ (ε / (4 * (M + 1) * (k + 1)))
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  refine ⟨δ', hδ', fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hL0 : 0 ≤ 1 - ∑ j, t₀ j := sub_nonneg.mpr ht₀.2
  have hLt : 0 ≤ 1 - ∑ j, t j := sub_nonneg.mpr ht.2
  have hLdiff : |(1 - ∑ j, t j) - (1 - ∑ j, t₀ j)| ≤ (k : ℝ) * dist t t₀ := by
    rw [show (1 - ∑ j, t j) - (1 - ∑ j, t₀ j) = ∑ j, (t₀ j - t j) by
      rw [Finset.sum_sub_distrib]; ring]
    calc |∑ j : Fin k, (t₀ j - t j)|
        ≤ ∑ j : Fin k, |t₀ j - t j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, dist t t₀ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_sub_comm]; exact (dist_le_pi_dist t t₀ j)
      _ = (k : ℝ) * dist t t₀ := by simp
  have hmin_eq : min (1 - ∑ j, t j) (1 - ∑ j, t₀ j) ≥ 0 := le_min hLt hL0
  let Lmin := min (1 - ∑ j, t j) (1 - ∑ j, t₀ j)
  let Lmax := max (1 - ∑ j, t j) (1 - ∑ j, t₀ j)
  have hsplit : ∀ (u : Fin k → ℝ), u ∈ standardSimplex k → Lmin ≤ 1 - ∑ j, u j →
      1 - ∑ j, u j ≤ Lmax →
      ∫ s in Set.Icc (0 : ℝ) (1 - ∑ j, u j), F (i.insertNth s u) =
        (∫ s in (0 : ℝ)..Lmin, F (i.insertNth s u)) +
        ∫ s in Lmin..(1 - ∑ j, u j), F (i.insertNth s u) := fun u hu hlo hhi ↦ by
    have hcu : ContinuousOn (fun s : ℝ ↦ F (i.insertNth s u)) (Set.Icc 0 (1 - ∑ j, u j)) :=
      hF.comp (continuous_insertNth_left i u).continuousOn
        fun s hs ↦ (insertNth_mem_standardSimplex_iff i s u).mpr ⟨hu, hs⟩
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hu.2])]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hcu.mono (Set.Icc_subset_Icc_right hlo)).intervalIntegrable_of_Icc hmin_eq)
      ((hcu.mono (Set.Icc_subset_Icc_left hmin_eq)).intervalIntegrable_of_Icc hlo)).symm
  have h1 : |∫ s in (0 : ℝ)..Lmin, (F (i.insertNth s t) - F (i.insertNth s t₀))| ≤ ε / 2 := by
    have hct : ContinuousOn (fun s : ℝ ↦ F (i.insertNth s t)) (Set.Icc 0 Lmin) :=
      hF.comp (continuous_insertNth_left i _).continuousOn
        fun s hs ↦ (insertNth_mem_standardSimplex_iff i s t).mpr
          ⟨ht, hs.1, hs.2.trans (min_le_left _ _)⟩
    have hct0 : ContinuousOn (fun s : ℝ ↦ F (i.insertNth s t₀)) (Set.Icc 0 Lmin) :=
      hF.comp (continuous_insertNth_left i _).continuousOn
        fun s hs ↦ (insertNth_mem_standardSimplex_iff i s t₀).mpr
          ⟨ht₀, hs.1, hs.2.trans (min_le_right _ _)⟩
    have hbound : ∀ s ∈ Set.Icc (0 : ℝ) Lmin,
        ‖F (i.insertNth s t) - F (i.insertNth s t₀)‖ ≤ ε / 2 := fun s hs ↦ by
      have hm1 : i.insertNth s t ∈ standardSimplex (k + 1) :=
        (insertNth_mem_standardSimplex_iff i s t).mpr ⟨ht, hs.1, hs.2.trans (min_le_left _ _)⟩
      have hm2 : i.insertNth s t₀ ∈ standardSimplex (k + 1) :=
        (insertNth_mem_standardSimplex_iff i s t₀).mpr ⟨ht₀, hs.1, hs.2.trans (min_le_right _ _)⟩
      have hdp : dist (i.insertNth (α := fun _ ↦ ℝ) s t) (i.insertNth (α := fun _ ↦ ℝ) s t₀) < δ := by
        refine (dist_pi_lt_iff hδ).mpr fun l ↦ ?_
        refine i.succAboveCases ?_ (fun j ↦ ?_) l
        · simpa using hδ
        · simp only [Fin.insertNth_apply_succAbove]
          exact (dist_le_pi_dist t t₀ j).trans_lt (hdist.trans_le (min_le_left _ _))
      exact (huc _ hm1 _ hm2 hdp).le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Lmin)
      (C := ε / 2) fun s hs ↦ by
        rw [Set.uIoc_of_le hmin_eq] at hs
        exact hbound s ⟨hs.1.le, hs.2⟩
    have hLmin_le : Lmin ≤ 1 := (min_le_right _ _).trans (by linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ ht₀.1 j])
    calc |∫ s in (0 : ℝ)..Lmin, (F (i.insertNth s t) - F (i.insertNth s t₀))|
        ≤ ε / 2 * |Lmin - 0| := hnorm
      _ = ε / 2 * Lmin := by rw [sub_zero, abs_of_nonneg hmin_eq]
      _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left hLmin_le (by linarith)
      _ = ε / 2 := mul_one _
  have htail : ∀ (u : Fin k → ℝ), u ∈ standardSimplex k → Lmin ≤ 1 - ∑ j, u j →
      |∫ s in Lmin..(1 - ∑ j, u j), F (i.insertNth s u)| ≤ M * ((1 - ∑ j, u j) - Lmin) :=
    fun u hu hlo ↦ by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := Lmin)
        (b := 1 - ∑ j, u j) (C := M) fun s hs ↦ by
          rw [Set.uIoc_of_le hlo] at hs
          exact hM _ ((insertNth_mem_standardSimplex_iff i s u).mpr ⟨hu, hmin_eq.trans hs.1.le, hs.2⟩)
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlo)] using hnorm
  rw [← heq t ht, ← heq t₀ ht₀, marginalFiberIntegral_one_eq_setIntegral_Icc i F ht, marginalFiberIntegral_one_eq_setIntegral_Icc i F ht₀,
    hsplit t ht (min_le_left _ _) (le_max_left _ _),
    hsplit t₀ ht₀ (min_le_right _ _) (le_max_right _ _)]
  have hsub_eq :
      (∫ s in (0 : ℝ)..Lmin, F (i.insertNth s t)) -
        (∫ s in (0 : ℝ)..Lmin, F (i.insertNth s t₀)) =
      ∫ s in (0 : ℝ)..Lmin, (F (i.insertNth s t) - F (i.insertNth s t₀)) := by
    have hct : ContinuousOn (fun s : ℝ ↦ F (i.insertNth s t)) (Set.Icc 0 Lmin) :=
      hF.comp (continuous_insertNth_left i _).continuousOn
        fun s hs ↦ (insertNth_mem_standardSimplex_iff i s t).mpr
          ⟨ht, hs.1, hs.2.trans (min_le_left _ _)⟩
    have hct0 : ContinuousOn (fun s : ℝ ↦ F (i.insertNth s t₀)) (Set.Icc 0 Lmin) :=
      hF.comp (continuous_insertNth_left i _).continuousOn
        fun s hs ↦ (insertNth_mem_standardSimplex_iff i s t₀).mpr
          ⟨ht₀, hs.1, hs.2.trans (min_le_right _ _)⟩
    exact (intervalIntegral.integral_sub
      (hct.intervalIntegrable_of_Icc hmin_eq)
      (hct0.intervalIntegrable_of_Icc hmin_eq)).symm
  have htails_le : M * (((1 - ∑ j, t j) - Lmin) + ((1 - ∑ j, t₀ j) - Lmin)) < ε / 2 := by
    have hsum_eq : ((1 - ∑ j, t j) - Lmin) + ((1 - ∑ j, t₀ j) - Lmin) =
        |(1 - ∑ j, t j) - (1 - ∑ j, t₀ j)| := by
      dsimp only [Lmin]
      rcases le_total (1 - ∑ j, t j) (1 - ∑ j, t₀ j) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    rw [hsum_eq]
    have hdist2 : dist t t₀ < ε / (4 * (M + 1) * (k + 1)) := hdist.trans_le (min_le_right _ _)
    have h1' : M * |(1 - ∑ j, t j) - (1 - ∑ j, t₀ j)| ≤ M * ((k : ℝ) * dist t t₀) :=
      mul_le_mul_of_nonneg_left hLdiff hM0
    have h2' : M * ((k : ℝ) * dist t t₀) < (M + 1) * ((k + 1 : ℝ) * (ε / (4 * (M + 1) * (k + 1)))) := by
      have hpos : 0 < (M + 1) * (k + 1 : ℝ) := by positivity
      calc M * ((k : ℝ) * dist t t₀)
          ≤ (M + 1) * ((k + 1 : ℝ) * dist t t₀) := by
            apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
              (by positivity) (by positivity)
        _ < (M + 1) * ((k + 1 : ℝ) * (ε / (4 * (M + 1) * (k + 1)))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hdist2 (by positivity)) (by positivity)
    have hsimp : (M + 1) * ((k + 1 : ℝ) * (ε / (4 * (M + 1) * (k + 1)))) = ε / 4 := by
      field_simp [(show M + 1 ≠ 0 by positivity), (show (k + 1 : ℝ) ≠ 0 by positivity)]
    linarith
  have htri :=
    calc |((∫ s in (0 : ℝ)..Lmin, F (i.insertNth s t)) +
              ∫ s in Lmin..(1 - ∑ j, t j), F (i.insertNth s t)) -
            ((∫ s in (0 : ℝ)..Lmin, F (i.insertNth s t₀)) +
              ∫ s in Lmin..(1 - ∑ j, t₀ j), F (i.insertNth s t₀))|
        = |((∫ s in (0 : ℝ)..Lmin, F (i.insertNth s t)) -
              (∫ s in (0 : ℝ)..Lmin, F (i.insertNth s t₀))) +
            (∫ s in Lmin..(1 - ∑ j, t j), F (i.insertNth s t)) -
            (∫ s in Lmin..(1 - ∑ j, t₀ j), F (i.insertNth s t₀))| := by ring_nf
      _ ≤ |∫ s in (0 : ℝ)..Lmin, (F (i.insertNth s t) - F (i.insertNth s t₀))| +
            |∫ s in Lmin..(1 - ∑ j, t j), F (i.insertNth s t)| +
            |∫ s in Lmin..(1 - ∑ j, t₀ j), F (i.insertNth s t₀)| := by
          rw [← hsub_eq]
          set a := (∫ s in (0 : ℝ)..Lmin, F (i.insertNth s t)) -
            (∫ s in (0 : ℝ)..Lmin, F (i.insertNth s t₀))
          set b := ∫ s in Lmin..(1 - ∑ j, t j), F (i.insertNth s t)
          set c := ∫ s in Lmin..(1 - ∑ j, t₀ j), F (i.insertNth s t₀)
          linarith [abs_sub (a + b) c, abs_add_le a b]
      _ ≤ ε / 2 + M * ((1 - ∑ j, t j) - Lmin) + M * ((1 - ∑ j, t₀ j) - Lmin) := by
          linarith [htail t ht (min_le_left _ _), htail t₀ ht₀ (min_le_right _ _)]
      _ = ε / 2 + M * (((1 - ∑ j, t j) - Lmin) + ((1 - ∑ j, t₀ j) - Lmin)) := by ring
      _ < ε := by linarith
  exact htri


private lemma integral_setPi_Icc_prod {n : ℕ} {T : ℝ} {f : ℝ → ℝ} :
    ∫ u in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) T), ∏ i, f (u i) =
      (∫ s in Set.Icc (0 : ℝ) T, f s) ^ n := by
  induction n with
  | zero =>
    simp [Measure.real]
  | succ m ih =>
    have hmp := volume_preserving_insertNth (k := m) 0
    let Qm : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) T
    let Qs : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) T
    have hQ : ∀ s u, (0 : Fin (m + 1)).insertNth (α := fun _ ↦ ℝ) s u ∈ Qs ↔ s ∈ Set.Icc 0 T ∧ u ∈ Qm :=
      fun s u ↦ by
        simp only [Qs, Qm, Set.mem_univ_pi]
        exact ⟨fun h ↦ ⟨by simpa using h 0, fun j ↦ by simpa using h j.succ⟩,
          fun ⟨hs, hu⟩ l ↦ Fin.cases (by simpa using hs) (fun j ↦ by simpa using hu j) l⟩
    have hind : (fun p : ℝ × (Fin m → ℝ) ↦ Qs.indicator (fun x ↦ ∏ i, f (x i))
          (insertNthEquiv 0 p)) =
        fun p ↦ (Set.Icc (0 : ℝ) T).indicator f p.1 *
          Qm.indicator (fun u ↦ ∏ j, f (u j)) p.2 := funext fun ⟨s, u⟩ ↦ by
      have hmem : insertNthEquiv (0 : Fin (m + 1)) (s, u) ∈ Qs ↔ s ∈ Set.Icc 0 T ∧ u ∈ Qm := hQ s u
      by_cases hs : s ∈ Set.Icc 0 T <;> by_cases hu : u ∈ Qm
      · rw [Set.indicator_of_mem (hmem.mpr ⟨hs, hu⟩), Set.indicator_of_mem hs,
          Set.indicator_of_mem hu, Fin.prod_univ_succ]
        simp [insertNthEquiv]
      · rw [Set.indicator_of_notMem (mt hmem.mp (by tauto)), Set.indicator_of_notMem hu, mul_zero]
      · rw [Set.indicator_of_notMem (mt hmem.mp (by tauto)), Set.indicator_of_notMem hs, zero_mul]
      · rw [Set.indicator_of_notMem (mt hmem.mp (by tauto)), Set.indicator_of_notMem hs, zero_mul]
    rw [← MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
      ← hmp.integral_comp' (g := Qs.indicator fun x ↦ ∏ i, f (x i)),
      hind, MeasureTheory.integral_prod_mul,
      MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
      ih, pow_succ']

private lemma integral_setPi_Icc_coord_mul_prod {n : ℕ} {T : ℝ} {f h : ℝ → ℝ} (j : Fin n) :
    ∫ u in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) T), h (u j) * ∏ i, f (u i) =
      (∫ s in Set.Icc (0 : ℝ) T, h s * f s) * (∫ s in Set.Icc (0 : ℝ) T, f s) ^ (n - 1) := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    have hmp := volume_preserving_insertNth j
    let Qm : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) T
    let Qs : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) T
    have hQ : ∀ s u, j.insertNth s u ∈ Qs ↔ s ∈ Set.Icc 0 T ∧ u ∈ Qm := fun s u ↦ by
      simp only [Qs, Qm, Set.mem_univ_pi]
      exact ⟨fun h ↦ ⟨by simpa using h j, fun l ↦ by simpa using h (j.succAbove l)⟩,
        fun ⟨hs, hu⟩ l ↦ j.succAboveCases (by simpa using hs) (fun r ↦ by simpa using hu r) l⟩
    have hind : (fun p : ℝ × (Fin m → ℝ) ↦
          Qs.indicator (fun x ↦ h (x j) * ∏ i, f (x i)) (insertNthEquiv j p)) =
        fun p ↦ (Set.Icc (0 : ℝ) T).indicator (fun s ↦ h s * f s) p.1 *
          Qm.indicator (fun u ↦ ∏ r, f (u r)) p.2 := funext fun ⟨s, u⟩ ↦ by
      have happ : insertNthEquiv j (s, u) = j.insertNth s u := insertNthEquiv_apply j s u
      rw [happ]
      by_cases hs : s ∈ Set.Icc 0 T <;> by_cases hu : u ∈ Qm
      · rw [Set.indicator_of_mem ((hQ s u).mpr ⟨hs, hu⟩), Set.indicator_of_mem hs,
          Set.indicator_of_mem hu, Fin.prod_univ_succAbove _ j]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; ring
      · rw [Set.indicator_of_notMem (mt (hQ s u).mp (by tauto)), Set.indicator_of_notMem hu, mul_zero]
      · rw [Set.indicator_of_notMem (mt (hQ s u).mp (by tauto)), Set.indicator_of_notMem hs, zero_mul]
      · rw [Set.indicator_of_notMem (mt (hQ s u).mp (by tauto)), Set.indicator_of_notMem hs, zero_mul]
    rw [← MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
      ← hmp.integral_comp' (g := Qs.indicator fun x ↦ h (x j) * ∏ i, f (x i)),
      hind, MeasureTheory.integral_prod_mul,
      MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
      integral_setPi_Icc_prod]
    simp

private lemma integral_setPi_Icc_two_coords_mul_prod {n : ℕ} {T : ℝ} {f h : ℝ → ℝ}
    {j l : Fin n} (hjl : j ≠ l) :
    ∫ u in Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) T), h (u j) * h (u l) * ∏ i, f (u i) =
      (∫ s in Set.Icc (0 : ℝ) T, h s * f s) ^ 2 * (∫ s in Set.Icc (0 : ℝ) T, f s) ^ (n - 2) := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hjl.symm
    have hmp := volume_preserving_insertNth j
    let Qm : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) T
    let Qs : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) T
    have hQ : ∀ s u, j.insertNth s u ∈ Qs ↔ s ∈ Set.Icc 0 T ∧ u ∈ Qm := fun s u ↦ by
      simp only [Qs, Qm, Set.mem_univ_pi]
      exact ⟨fun h ↦ ⟨by simpa using h j, fun t ↦ by simpa using h (j.succAbove t)⟩,
        fun ⟨hs, hu⟩ t ↦ j.succAboveCases (by simpa using hs) (fun t' ↦ by simpa using hu t') t⟩
    have hind : (fun p : ℝ × (Fin m → ℝ) ↦
          Qs.indicator (fun x ↦ h (x j) * h (x (j.succAbove r)) * ∏ i, f (x i))
            (insertNthEquiv j p)) =
        fun p ↦ (Set.Icc (0 : ℝ) T).indicator (fun s ↦ h s * f s) p.1 *
          Qm.indicator (fun u ↦ h (u r) * ∏ t, f (u t)) p.2 := funext fun ⟨s, u⟩ ↦ by
      have happ : insertNthEquiv j (s, u) = j.insertNth s u := insertNthEquiv_apply j s u
      rw [happ]
      by_cases hs : s ∈ Set.Icc 0 T <;> by_cases hu : u ∈ Qm
      · rw [Set.indicator_of_mem ((hQ s u).mpr ⟨hs, hu⟩), Set.indicator_of_mem hs,
          Set.indicator_of_mem hu, Fin.prod_univ_succAbove _ j]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; ring
      · rw [Set.indicator_of_notMem (mt (hQ s u).mp (by tauto)), Set.indicator_of_notMem hu, mul_zero]
      · rw [Set.indicator_of_notMem (mt (hQ s u).mp (by tauto)), Set.indicator_of_notMem hs, zero_mul]
      · rw [Set.indicator_of_notMem (mt (hQ s u).mp (by tauto)), Set.indicator_of_notMem hs, zero_mul]
    rw [← MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
      ← hmp.integral_comp' (g := Qs.indicator fun x ↦ h (x j) * h (x (j.succAbove r)) * ∏ i, f (x i)),
      hind, MeasureTheory.integral_prod_mul,
      MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
      integral_setPi_Icc_coord_mul_prod r]
    rw [show m + 1 - 2 = m - 1 by omega]; ring

private lemma chebyshev_cube_lower_bound {m : ℕ} {T : ℝ} {g : ℝ → ℝ}
    (hg : Continuous g)
    {α c m2 B : ℝ} (hα : 0 < α)
    (hα_eq : ∫ s in Set.Icc (0 : ℝ) T, (g s) ^ 2 = α)
    (hc_eq : (∫ s in Set.Icc (0 : ℝ) T, s * (g s) ^ 2) / α = c)
    (hm2_le : (∫ s in Set.Icc (0 : ℝ) T, s ^ 2 * (g s) ^ 2) / α ≤ m2)
    (hΔ : 0 < B - (m : ℝ) * c) :
    (1 - (m : ℝ) * m2 / (B - (m : ℝ) * c) ^ 2) * α ^ m ≤
      ∫ u in (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) T) ∩ {u | ∑ j, u j ≤ B},
        ∏ j, (g (u j)) ^ 2 := by
  let Q : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) T
  let S : Set (Fin m → ℝ) := {u | ∑ j, u j ≤ B}
  let p : ℝ → ℝ := fun s ↦ (g s) ^ 2 / α
  have hp_cont : Continuous p := (hg.pow 2).div_const α
  have hp0 : ∀ s, 0 ≤ p s := fun s ↦ div_nonneg (sq_nonneg _) hα.le
  have hp_int1 : ∫ s in Set.Icc (0 : ℝ) T, p s = 1 := by
    simp [p, MeasureTheory.integral_div, hα_eq, div_self hα.ne']
  have hp_mean : ∫ s in Set.Icc (0 : ℝ) T, (s - c) * p s = 0 := by
    have h1 : IntegrableOn (fun s ↦ s * p s) (Set.Icc 0 T) volume :=
      (continuous_id.mul hp_cont).continuousOn.integrableOn_compact isCompact_Icc
    have h2 : IntegrableOn (fun s ↦ c * p s) (Set.Icc 0 T) volume :=
      (continuous_const.mul hp_cont).continuousOn.integrableOn_compact isCompact_Icc
    have heq : (fun s ↦ (s - c) * p s) = fun s ↦ s * p s - c * p s := by ext s; ring
    rw [heq, MeasureTheory.integral_sub h1 h2, MeasureTheory.integral_const_mul, hp_int1, mul_one]
    have hsp : ∫ s in Set.Icc (0 : ℝ) T, s * p s = c := by
      rw [← hc_eq, ← MeasureTheory.integral_div]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
      dsimp only [p]; ring
    linarith
  have hp_var : ∫ s in Set.Icc (0 : ℝ) T, (s - c) ^ 2 * p s ≤ m2 := by
    have h1 : IntegrableOn (fun s ↦ s ^ 2 * p s) (Set.Icc 0 T) volume :=
      ((continuous_pow 2).mul hp_cont).continuousOn.integrableOn_compact isCompact_Icc
    have h2 : IntegrableOn (fun s ↦ s * p s) (Set.Icc 0 T) volume :=
      (continuous_id.mul hp_cont).continuousOn.integrableOn_compact isCompact_Icc
    have h3 : IntegrableOn p (Set.Icc 0 T) volume :=
      hp_cont.continuousOn.integrableOn_compact isCompact_Icc
    have hexp : (fun s ↦ (s - c) ^ 2 * p s) =
        fun s ↦ (s ^ 2 * p s - (2 * c) * (s * p s)) + c ^ 2 * p s := by ext s; ring
    have hsp : ∫ s in Set.Icc (0 : ℝ) T, s * p s = c := by
      rw [← hc_eq, ← MeasureTheory.integral_div]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by dsimp [p]; ring
    have hs2p : ∫ s in Set.Icc (0 : ℝ) T, s ^ 2 * p s ≤ m2 := by
      refine le_trans (le_of_eq ?_) hm2_le
      rw [← MeasureTheory.integral_div]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by dsimp [p]; ring
    have h12 : IntegrableOn (fun s ↦ s ^ 2 * p s - (2 * c) * (s * p s)) (Set.Icc 0 T) volume :=
      h1.sub (h2.const_mul _)
    rw [hexp, MeasureTheory.integral_add h12 (h3.const_mul _),
      MeasureTheory.integral_sub h1 (h2.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hsp, hp_int1]
    nlinarith [sq_nonneg c]
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hS_meas : MeasurableSet S :=
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j) continuous_const).measurableSet
  have hvar_sum : ∫ u in Q, (∑ j : Fin m, (u j - c)) ^ 2 * ∏ j, p (u j) ≤ (m : ℝ) * m2 := by
    have hexp : (fun u : Fin m → ℝ ↦ (∑ j, (u j - c)) ^ 2 * ∏ i, p (u i)) =
        fun u ↦ ∑ j : Fin m, ∑ l : Fin m, ((u j - c) * (u l - c) * ∏ i, p (u i)) := by
      ext u; rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hexp]
    have hcont_term : ∀ j l : Fin m,
        IntegrableOn (fun u : Fin m → ℝ ↦ (u j - c) * (u l - c) * ∏ i, p (u i)) Q volume :=
      fun j l ↦ (((((continuous_apply j).sub continuous_const).mul
        ((continuous_apply l).sub continuous_const)).mul
        (continuous_finsetProd Finset.univ fun i _ ↦ hp_cont.comp (continuous_apply i)))).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun l _ ↦ hcont_term j l]
    calc ∑ j : Fin m, ∫ u in Q, ∑ l : Fin m, (u j - c) * (u l - c) * ∏ i, p (u i)
        = ∑ j : Fin m, ∑ l : Fin m, ∫ u in Q, (u j - c) * (u l - c) * ∏ i, p (u i) :=
          Finset.sum_congr rfl fun j _ ↦
            MeasureTheory.integral_finsetSum _ fun l _ ↦ hcont_term j l
      _ = ∑ j : Fin m, ∫ u in Q, (u j - c) ^ 2 * ∏ i, p (u i) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single j]
          · exact MeasureTheory.setIntegral_congr_fun hQ_meas fun u _ ↦ by ring
          · intro l _ hlj
            rw [integral_setPi_Icc_two_coords_mul_prod (f := p) (h := fun s ↦ s - c) hlj.symm, hp_mean]
            simp
          · intro h; exact (h (Finset.mem_univ j)).elim
      _ = ∑ _j : Fin m, (∫ s in Set.Icc (0 : ℝ) T, (s - c) ^ 2 * p s) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_setPi_Icc_coord_mul_prod (f := p) (h := fun s ↦ (s - c) ^ 2) j, hp_int1]
          simp
      _ ≤ ∑ _j : Fin m, m2 := Finset.sum_le_sum fun _ _ ↦ hp_var
      _ = (m : ℝ) * m2 := by simp
  have htail : ∫ u in Q ∩ Sᶜ, ∏ j, p (u j) ≤ (m : ℝ) * m2 / (B - (m : ℝ) * c) ^ 2 := by
    let Δ := B - (m : ℝ) * c
    have h1 : IntegrableOn (fun u : Fin m → ℝ ↦ ∏ j, p (u j)) (Q ∩ Sᶜ) volume :=
      (continuous_finsetProd Finset.univ fun j _ ↦
        hp_cont.comp (continuous_apply j)).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc) |>.mono_set Set.inter_subset_left
    have h2Q : IntegrableOn (fun u : Fin m → ℝ ↦ (∑ j, (u j - c)) ^ 2 / Δ ^ 2 * ∏ j, p (u j))
        Q volume :=
      (((((continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_apply j).sub continuous_const).pow 2).div_const (Δ ^ 2)).mul
        (continuous_finsetProd Finset.univ fun j _ ↦
          hp_cont.comp (continuous_apply j)))).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have h2 : IntegrableOn (fun u : Fin m → ℝ ↦ (∑ j, (u j - c)) ^ 2 / Δ ^ 2 * ∏ j, p (u j))
        (Q ∩ Sᶜ) volume := h2Q.mono_set Set.inter_subset_left
    calc ∫ u in Q ∩ Sᶜ, ∏ j, p (u j)
        ≤ ∫ u in Q ∩ Sᶜ, (∑ j, (u j - c)) ^ 2 / Δ ^ 2 * ∏ j, p (u j) :=
          MeasureTheory.setIntegral_mono_on h1 h2 (hQ_meas.inter hS_meas.compl) fun u ⟨_, hu⟩ ↦ by
            have hgt : B < ∑ j, u j := lt_of_not_ge hu
            have hge : Δ ≤ ∑ j, (u j - c) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              linarith
            have hfrac : 1 ≤ (∑ j, (u j - c)) ^ 2 / Δ ^ 2 :=
              (one_le_div (sq_pos_of_pos hΔ)).mpr (by nlinarith)
            exact le_mul_of_one_le_left (Finset.prod_nonneg fun j _ ↦ hp0 (u j)) hfrac
      _ ≤ ∫ u in Q, (∑ j, (u j - c)) ^ 2 / Δ ^ 2 * ∏ j, p (u j) :=
          MeasureTheory.setIntegral_mono_set h2Q
            (Filter.Eventually.of_forall fun u ↦ mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
              (Finset.prod_nonneg fun j _ ↦ hp0 (u j)))
            (Filter.Eventually.of_forall Set.inter_subset_left)
      _ = (∫ u in Q, (∑ j, (u j - c)) ^ 2 * ∏ j, p (u j)) / Δ ^ 2 := by
          rw [← MeasureTheory.integral_div]
          exact MeasureTheory.setIntegral_congr_fun hQ_meas fun u _ ↦ by ring
      _ ≤ (m : ℝ) * m2 / Δ ^ 2 := div_le_div_of_nonneg_right hvar_sum (sq_nonneg _)
  have hQ_total : ∫ u in Q, ∏ j, p (u j) = 1 := by
    rw [integral_setPi_Icc_prod, hp_int1, one_pow]
  have hp_split : ∫ u in Q, ∏ j, p (u j) =
      (∫ u in Q ∩ S, ∏ j, p (u j)) + ∫ u in Q ∩ Sᶜ, ∏ j, p (u j) := by
    have hI : IntegrableOn (fun u : Fin m → ℝ ↦ ∏ j, p (u j)) Q volume :=
      (continuous_finsetProd Finset.univ fun j _ ↦
        hp_cont.comp (continuous_apply j)).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hun : Q ∩ S ∪ Q ∩ Sᶜ = Q := by ext u; simp
    have hdisj : Disjoint (Q ∩ S) (Q ∩ Sᶜ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    rw [← MeasureTheory.setIntegral_union hdisj (hQ_meas.inter hS_meas.compl)
      (hI.mono_set Set.inter_subset_left) (hI.mono_set Set.inter_subset_left), hun]
  have hgood_p : 1 - (m : ℝ) * m2 / (B - (m : ℝ) * c) ^ 2 ≤ ∫ u in Q ∩ S, ∏ j, p (u j) := by
    linarith
  have hscale : ∫ u in Q ∩ S, ∏ j, (g (u j)) ^ 2 = α ^ m * ∫ u in Q ∩ S, ∏ j, p (u j) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (hQ_meas.inter hS_meas) fun u _ ↦ ?_
    simp only [p, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
    field_simp [hα.ne']
  rw [hscale]
  linarith [mul_le_mul_of_nonneg_left hgood_p (pow_nonneg hα.le m)]

private lemma log_105_gt : (46 / 10 : ℝ) < Real.log 105 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : (Real.exp 1) ^ (23 : ℕ) < (105 : ℝ) ^ (5 : ℕ) := by
    calc (Real.exp 1) ^ (23 : ℕ)
        < (2.7182818286 : ℝ) ^ (23 : ℕ) :=
          pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      _ < (105 : ℝ) ^ (5 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (pow_pos (Real.exp_pos 1) 23) hpow
  rw [Real.log_pow, Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog; linarith

private lemma log_46_10_lt : Real.log (46 / 10 : ℝ) < 155 / 100 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 155 / 100) 7
  have hnum : (46 / 10 : ℝ) < ∑ i ∈ Finset.range 7, ((155 / 100 : ℝ) ^ i) / i.factorial := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (hnum.trans_le hsum)

private lemma exp_three_halves_gt : (44 / 10 : ℝ) < Real.exp (3 / 2 : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 6
  have hnum : (44 / 10 : ℝ) < ∑ i ∈ Finset.range 6, ((3 / 2 : ℝ) ^ i) / i.factorial := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  exact hnum.trans_le hsum

private lemma maynard_param_ineq {n : ℕ} (hn : 105 ≤ n) :
    let A := Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ))
    let T := (Real.exp A - 1) / A
    let α := (1 - Real.exp (-A)) / A
    let m1 := (A - 1 + Real.exp (-A)) / (A * (1 - Real.exp (-A)))
    let m2 := Real.exp A / A ^ 2
    0 < A ∧ 0 < T ∧ 0 < α ∧
      0 < (n : ℝ) - T - ((n - 1 : ℕ) : ℝ) * m1 ∧
      A - 2 < (1 / α) * (1 - ((n - 1 : ℕ) : ℝ) * m2 / ((n : ℝ) - T - ((n - 1 : ℕ) : ℝ) * m1) ^ 2) := by
  intro A T α m1 m2
  have hnR : (105 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge : (46 / 10 : ℝ) < Real.log (n : ℝ) :=
    log_105_gt.trans_le (Real.log_le_log (by norm_num) hnR)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hf_mono : ∀ x : ℝ, 46 / 10 ≤ x → (46 / 10 : ℝ) - 2 * Real.log (46 / 10) ≤ x - 2 * Real.log x := by
    intro x hx
    have hderiv : ∀ t ∈ Set.Ici (46 / 10 : ℝ), 0 ≤ 1 - 2 / t := fun t ht ↦ by
      have : 2 / t ≤ 1 := (div_le_one (by linarith [Set.mem_Ici.mp ht])).mpr (by linarith [Set.mem_Ici.mp ht])
      linarith
    have hhd : ∀ t ∈ Set.Ici (46 / 10 : ℝ), HasDerivAt (fun u : ℝ ↦ u - 2 * Real.log u) (1 - 2 / t) t :=
      fun t ht ↦ by
        have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
        exact ((hasDerivAt_id t).sub ((Real.hasDerivAt_log ht0).const_mul 2)).congr_deriv (by ring)
    exact monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht ↦ (hhd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hhd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hhd t (interior_subset ht)).deriv]; exact hderiv t (interior_subset ht))
      (le_rfl : (46 / 10 : ℝ) ∈ Set.Ici (46 / 10 : ℝ)) hx hx
  have hA_ge : (3 / 2 : ℝ) ≤ A := by
    have := hf_mono (Real.log (n : ℝ)) hlog_ge.le
    linarith [log_46_10_lt]
  have hA_pos : 0 < A := by linarith
  have hA_lt_log : A < Real.log (n : ℝ) := by
    have : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
    dsimp only [A]; linarith
  have hexpA : Real.exp A = (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
    dsimp only [A]
    rw [Real.exp_sub, Real.exp_log (by linarith), show 2 * Real.log (Real.log (n : ℝ)) =
        ((2 : ℕ) : ℝ) * Real.log (Real.log (n : ℝ)) by norm_num,
      Real.exp_nat_mul, Real.exp_log hlog_pos]
  have hexpA_gt1 : 1 < Real.exp A := by
    rw [Real.one_lt_exp_iff]; exact hA_pos
  have hT_pos : 0 < T := div_pos (by linarith) hA_pos
  have h1e_pos : 0 < 1 - Real.exp (-A) := by
    have : Real.exp (-A) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hα_pos : 0 < α := div_pos h1e_pos hA_pos
  have hAe_le : (A + 1) * Real.exp (-A) ≤ 57 / 100 := by
    have hdec : (A + 1) * Real.exp (-A) ≤ (3 / 2 + 1) * Real.exp (-(3 / 2 : ℝ)) := by
      have hhd : ∀ t ∈ Set.Ici (3 / 2 : ℝ),
          HasDerivAt (fun u : ℝ ↦ (u + 1) * Real.exp (-u)) (-t * Real.exp (-t)) t := fun t _ ↦
        (((hasDerivAt_id t).add_const 1).mul
          ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).congr_deriv
          (by simp only [Function.comp_apply, id_eq]; ring)
      have hanti := antitoneOn_of_deriv_nonpos (convex_Ici (3 / 2 : ℝ))
        (fun t ht ↦ (hhd t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hhd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hhd t (interior_subset ht)).deriv]
          have : 0 ≤ t := by linarith [Set.mem_Ici.mp (interior_subset ht)]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le)
      exact hanti (le_rfl : (3 / 2 : ℝ) ∈ Set.Ici (3 / 2 : ℝ)) hA_ge hA_ge
    calc (A + 1) * Real.exp (-A)
        ≤ (5 / 2 : ℝ) * (Real.exp (3 / 2 : ℝ))⁻¹ := by
          rw [Real.exp_neg (3 / 2 : ℝ)] at hdec; linarith
      _ ≤ (5 / 2 : ℝ) * (44 / 10 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) exp_three_halves_gt.le) (by norm_num)
      _ ≤ 57 / 100 := by norm_num
  have h1m1_ge : (1 - (A + 1) * Real.exp (-A)) / A ≤ 1 - m1 := by
    have hdiff : 1 - m1 = (1 - (A + 1) * Real.exp (-A)) / (A * (1 - Real.exp (-A))) := by
      dsimp only [m1]; field_simp [hA_pos.ne', h1e_pos.ne']; ring
    rw [hdiff]
    have hnum_nn : 0 ≤ 1 - (A + 1) * Real.exp (-A) := by linarith
    have hdenom_le : A * (1 - Real.exp (-A)) ≤ A := by
      have : 0 < Real.exp (-A) := Real.exp_pos _
      nlinarith
    exact div_le_div_of_nonneg_left hnum_nn (mul_pos hA_pos h1e_pos) hdenom_le
  have hT_le : T ≤ (n : ℝ) / (A * (Real.log (n : ℝ)) ^ 2) := by
    dsimp only [T]
    rw [hexpA]
    calc ((n : ℝ) / (Real.log (n : ℝ)) ^ 2 - 1) / A
        ≤ ((n : ℝ) / (Real.log (n : ℝ)) ^ 2) / A :=
          div_le_div_of_nonneg_right (by linarith) hA_pos.le
      _ = (n : ℝ) / (A * (Real.log (n : ℝ)) ^ 2) := by rw [div_div, mul_comm]
  have hinvlog2 : 1 / (Real.log (n : ℝ)) ^ 2 ≤ 5 / 100 := by
    rw [div_le_iff₀ (sq_pos_of_pos hlog_pos)]; nlinarith
  have hm1_nn : 0 ≤ m1 := by
    dsimp only [m1]
    exact div_nonneg (by linarith [Real.exp_pos (-A)]) (mul_pos hA_pos h1e_pos).le
  have hΔ_ge : (n : ℝ) / (3 * A) ≤ (n : ℝ) - T - ((n - 1 : ℕ) : ℝ) * m1 := by
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
    have hrhs : (n : ℝ) - T - ((n - 1 : ℕ) : ℝ) * m1 = (n : ℝ) * (1 - m1) - T + m1 := by
      rw [hcast]; ring
    rw [hrhs]
    have h1 : (n : ℝ) * (1 - m1) - T ≥ (n : ℝ) / A * (1 - (A + 1) * Real.exp (-A) - 1 / (Real.log (n : ℝ)) ^ 2) := by
      have ha : (n : ℝ) * ((1 - (A + 1) * Real.exp (-A)) / A) ≤ (n : ℝ) * (1 - m1) :=
        mul_le_mul_of_nonneg_left h1m1_ge (by linarith)
      have hb : T ≤ (n : ℝ) / A * (1 / (Real.log (n : ℝ)) ^ 2) :=
        hT_le.trans_eq (by field_simp [hA_pos.ne', hlog_pos.ne'])
      have heq : (n : ℝ) * ((1 - (A + 1) * Real.exp (-A)) / A) - (n : ℝ) / A * (1 / (Real.log (n : ℝ)) ^ 2) =
          (n : ℝ) / A * (1 - (A + 1) * Real.exp (-A) - 1 / (Real.log (n : ℝ)) ^ 2) := by ring
      linarith
    have h2 : (1 / 3 : ℝ) ≤ 1 - (A + 1) * Real.exp (-A) - 1 / (Real.log (n : ℝ)) ^ 2 := by linarith
    calc (n : ℝ) / (3 * A)
        = (n : ℝ) / A * (1 / 3) := by field_simp [hA_pos.ne']
      _ ≤ (n : ℝ) / A * (1 - (A + 1) * Real.exp (-A) - 1 / (Real.log (n : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg (by linarith) hA_pos.le)
      _ ≤ (n : ℝ) * (1 - m1) - T := h1
      _ ≤ (n : ℝ) * (1 - m1) - T + m1 := by linarith
  have hΔ_pos : 0 < (n : ℝ) - T - ((n - 1 : ℕ) : ℝ) * m1 :=
    (div_pos (by linarith) (by positivity)).trans_le hΔ_ge
  have hratio_lt : ((n - 1 : ℕ) : ℝ) * m2 / ((n : ℝ) - T - ((n - 1 : ℕ) : ℝ) * m1) ^ 2 < 2 / A := by
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hnum : ((n - 1 : ℕ) : ℝ) * m2 ≤ (n : ℝ) ^ 2 / (A ^ 2 * (Real.log (n : ℝ)) ^ 2) := by
      dsimp only [m2]; rw [hexpA]
      calc ((n - 1 : ℕ) : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2 / A ^ 2)
          ≤ (n : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2 / A ^ 2) :=
            mul_le_mul_of_nonneg_right hcast (by positivity)
        _ = (n : ℝ) ^ 2 / (A ^ 2 * (Real.log (n : ℝ)) ^ 2) := by
          field_simp [hA_pos.ne', hlog_pos.ne']
    have hden : ((n : ℝ) / (3 * A)) ^ 2 ≤ ((n : ℝ) - T - ((n - 1 : ℕ) : ℝ) * m1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hΔ_ge 2
    calc ((n - 1 : ℕ) : ℝ) * m2 / ((n : ℝ) - T - ((n - 1 : ℕ) : ℝ) * m1) ^ 2
        ≤ ((n : ℝ) ^ 2 / (A ^ 2 * (Real.log (n : ℝ)) ^ 2)) / ((n : ℝ) / (3 * A)) ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 9 / (Real.log (n : ℝ)) ^ 2 := by
          field_simp [hA_pos.ne', hlog_pos.ne', (show (n : ℝ) ≠ 0 by linarith)]; ring
      _ < 2 / A := by
          rw [div_lt_div_iff₀ (sq_pos_of_pos hlog_pos) hA_pos]
          nlinarith
  have h1α : A ≤ 1 / α := by
    dsimp only [α]
    rw [one_div_div]
    exact (le_div_iff₀ h1e_pos).mpr (by nlinarith [Real.exp_pos (-A)])
  have hmain : A - 2 < (1 / α) * (1 - ((n - 1 : ℕ) : ℝ) * m2 /
      ((n : ℝ) - T - ((n - 1 : ℕ) : ℝ) * m1) ^ 2) := by
    have hpos_br : 0 < 1 - ((n - 1 : ℕ) : ℝ) * m2 /
        ((n : ℝ) - T - ((n - 1 : ℕ) : ℝ) * m1) ^ 2 := by
      have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hnum : ((n - 1 : ℕ) : ℝ) * m2 ≤ (n : ℝ) ^ 2 / (A ^ 2 * (Real.log (n : ℝ)) ^ 2) := by
        dsimp only [m2]; rw [hexpA]
        calc ((n - 1 : ℕ) : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2 / A ^ 2)
            ≤ (n : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 2 / A ^ 2) :=
              mul_le_mul_of_nonneg_right hcast (by positivity)
          _ = (n : ℝ) ^ 2 / (A ^ 2 * (Real.log (n : ℝ)) ^ 2) := by
            field_simp [hA_pos.ne', hlog_pos.ne']
      have hden : ((n : ℝ) / (3 * A)) ^ 2 ≤ ((n : ℝ) - T - ((n - 1 : ℕ) : ℝ) * m1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hΔ_ge 2
      have hlt1 : ((n - 1 : ℕ) : ℝ) * m2 / ((n : ℝ) - T - ((n - 1 : ℕ) : ℝ) * m1) ^ 2 ≤
          9 / (Real.log (n : ℝ)) ^ 2 := by
        calc _ ≤ ((n : ℝ) ^ 2 / (A ^ 2 * (Real.log (n : ℝ)) ^ 2)) / ((n : ℝ) / (3 * A)) ^ 2 :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = 9 / (Real.log (n : ℝ)) ^ 2 := by
              field_simp [hA_pos.ne', hlog_pos.ne', (show (n : ℝ) ≠ 0 by linarith)]; ring
      have h9 : 9 / (Real.log (n : ℝ)) ^ 2 < 1 := by
        rw [div_lt_one (sq_pos_of_pos hlog_pos)]; nlinarith
      linarith
    have hcalc : A * (1 - ((n - 1 : ℕ) : ℝ) * m2 /
        ((n : ℝ) - T - ((n - 1 : ℕ) : ℝ) * m1) ^ 2) > A - 2 := by
      have := mul_lt_mul_of_pos_left hratio_lt hA_pos
      rw [mul_div_cancel₀ _ hA_pos.ne'] at this
      linarith
    nlinarith
  exact ⟨hA_pos, hT_pos, hα_pos, hΔ_pos, hmain⟩

/-- Auxiliary positivity lemma for `standardSimplexEnergy` when a continuous test function is
strictly positive at the origin. -/
private lemma standardSimplexEnergy_pos_of_pos_zero {n : ℕ} (hn : 0 < n) {F : (Fin n → ℝ) → ℝ}
    (hF_cont : Continuous F) (hF0 : 0 < F 0) :
    0 < standardSimplexEnergy n F := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hF0_sq : 0 < (F 0) ^ 2 / 2 := by positivity
  have hcont_sq : Continuous fun t : Fin n → ℝ ↦ (F t) ^ 2 := hF_cont.pow 2
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp (hcont_sq.continuousAt (x := 0))
    ((F 0) ^ 2 / 2) hF0_sq
  let η := min (ε / 2) (1 / (n : ℝ))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  let box : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) η
  have hbox_sub : box ⊆ standardSimplex n := fun t ht ↦
    ⟨fun i ↦ (ht i (Set.mem_univ i)).1,
      calc ∑ i : Fin n, t i ≤ ∑ _i : Fin n, η := Finset.sum_le_sum fun i _ ↦ (ht i (Set.mem_univ i)).2
        _ = (n : ℝ) * η := by simp
        _ ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hn_pos.le
        _ = 1 := mul_one_div_cancel hn_pos.ne'⟩
  have hbox_vol : 0 < ∫ _t in box, (F 0) ^ 2 / 2 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    refine mul_pos ?_ hF0_sq
    have hvol_box : volume box = ENNReal.ofReal (η ^ n) := by
      rw [show box = Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) η from rfl,
        MeasureTheory.volume_pi_pi]
      simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow hη_pos.le]
    rw [Measure.real, hvol_box, ENNReal.toReal_ofReal (pow_nonneg hη_pos.le n)]
    exact pow_pos hη_pos n
  calc 0 < ∫ _t in box, (F 0) ^ 2 / 2 := hbox_vol
    _ ≤ ∫ t in box, (F t) ^ 2 :=
        MeasureTheory.setIntegral_mono_on
          (integrableOn_const (hs := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top.ne))
          (hcont_sq.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc))
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun t ht ↦ by
            have hdist : dist t 0 < ε := by
              refine (dist_pi_lt_iff hε).mpr fun i ↦ ?_
              have hi := ht i (Set.mem_univ i)
              simp only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg hi.1]
              exact hi.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
            have := hball hdist
            rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
    _ ≤ standardSimplexEnergy n F := MeasureTheory.setIntegral_mono_set
        (hcont_sq.continuousOn.integrableOn_compact (isCompact_standardSimplex n))
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall hbox_sub)

private lemma maynard_truncated_profile_bound {k : ℕ} {A T α m1 m2 : ℝ}
    (hA_pos : 0 < A) (hT_pos : 0 < T) (hα_pos : 0 < α)
    (hΔ_pos : 0 < ((k + 1 : ℕ) : ℝ) - T - ((k + 1 - 1 : ℕ) : ℝ) * m1)
    (hmain : A - 2 < (1 / α) *
      (1 - ((k + 1 - 1 : ℕ) : ℝ) * m2 / (((k + 1 : ℕ) : ℝ) - T - ((k + 1 - 1 : ℕ) : ℝ) * m1) ^ 2))
    (hβ_eq : ∫ u in Set.Icc (0 : ℝ) T, (1 + A * u)⁻¹ = 1)
    (hα_eq : ∫ u in Set.Icc (0 : ℝ) T, ((1 + A * u)⁻¹) ^ 2 = α)
    (hm1_eq : ∫ u in Set.Icc (0 : ℝ) T, u * ((1 + A * u)⁻¹) ^ 2 = α * m1)
    (hm2_le : ∫ u in Set.Icc (0 : ℝ) T, u ^ 2 * ((1 + A * u)⁻¹) ^ 2 ≤ α * m2) :
    ∃ F : (Fin (k + 1) → ℝ) → ℝ,
      IsCoordSymmetric F ∧
      ContinuousOn F (standardSimplex (k + 1)) ∧
      0 < standardSimplexEnergy (k + 1) F ∧
      A - 2 < totalStandardMarginalEnergy F / standardSimplexEnergy (k + 1) F := by
  let n : ℕ := k + 1
  let g : ℝ → ℝ := fun u ↦ (1 + A * u)⁻¹
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := fun u hu ↦
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.inv₀
      (by dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]; linarith [mul_nonneg hA_pos.le hu.1])).continuousWithinAt
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hΔ' : 0 < (n : ℝ) - T - (k : ℝ) * m1 := by
    simpa only [n, Nat.add_sub_cancel] using hΔ_pos
  let Lfun : ℝ → ℝ := fun δ ↦
    ((1 - δ) ^ 2 / α) *
      (1 - (k : ℝ) * (α * m2 / (α - δ)) / ((n : ℝ) - T - (k : ℝ) * (α * m1 / (α - δ))) ^ 2)
  have hL0 : Lfun 0 =
      (1 / α) * (1 - ((n - 1 : ℕ) : ℝ) * m2 / ((n : ℝ) - T - ((n - 1 : ℕ) : ℝ) * m1) ^ 2) := by
    dsimp only [Lfun, n]
    simp only [sub_zero, one_pow, mul_div_cancel_left₀ _ hα_ne, Nat.add_sub_cancel]
  have hL_cont : ContinuousAt Lfun 0 := by
    have hα0 : α - 0 ≠ 0 := by rw [sub_zero]; exact hα_ne
    have h1 : ContinuousAt (fun δ : ℝ ↦ (1 - δ) ^ 2 / α) 0 :=
      ((continuous_const.sub continuous_id).pow 2).continuousAt.div_const α
    have hden_cont : ContinuousAt (fun δ : ℝ ↦ (n : ℝ) - T - (k : ℝ) * (α * m1 / (α - δ))) 0 :=
      continuousAt_const.sub (continuousAt_const.mul
        (continuousAt_const.div (continuous_const.sub continuous_id).continuousAt hα0))
    have hden0 : (n : ℝ) - T - (k : ℝ) * (α * m1 / (α - 0)) ≠ 0 := by
      rw [sub_zero, mul_div_cancel_left₀ _ hα_ne]
      exact hΔ'.ne'
    have hnum_cont : ContinuousAt (fun δ : ℝ ↦ (k : ℝ) * (α * m2 / (α - δ))) 0 :=
      continuousAt_const.mul (continuousAt_const.div
        (continuous_const.sub continuous_id).continuousAt hα0)
    exact h1.mul (continuousAt_const.sub (hnum_cont.div (hden_cont.pow 2) (pow_ne_zero 2 hden0)))
  have hev1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), A - 2 < Lfun δ :=
    (hL_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds (by rwa [hL0]))
  have hev2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < min T (min α 1) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hT_pos (lt_min hα_pos one_pos)))
  have hev3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < (n : ℝ) - T - (k : ℝ) * (α * m1 / (α - δ)) := by
    have hα0 : α - 0 ≠ 0 := by rw [sub_zero]; exact hα_ne
    have hden_cont : ContinuousAt (fun δ : ℝ ↦ (n : ℝ) - T - (k : ℝ) * (α * m1 / (α - δ))) 0 :=
      continuousAt_const.sub (continuousAt_const.mul
        (continuousAt_const.div (continuous_const.sub continuous_id).continuousAt hα0))
    have hden0 : 0 < (n : ℝ) - T - (k : ℝ) * (α * m1 / (α - 0)) := by
      rw [sub_zero, mul_div_cancel_left₀ _ hα_ne]; exact hΔ'
    exact (hden_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hden0)
  have hall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ A - 2 < Lfun δ ∧ δ < min T (min α 1) ∧
      0 < (n : ℝ) - T - (k : ℝ) * (α * m1 / (α - δ)) := by
    filter_upwards [self_mem_nhdsWithin, hev1, hev2, hev3] with δ h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨δ, hδ_pos, hδ_L, hδ_min, hδ_Δ⟩ := hall.exists
  have hδ_T : δ < T := hδ_min.trans_le (min_le_left _ _)
  have hδ_α : δ < α := hδ_min.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_1 : δ < 1 := hδ_min.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let gδ : ℝ → ℝ := fun u ↦ (1 + A * max 0 u)⁻¹ * max 0 (min 1 ((T - u) / δ))
  have hgδ_cont : Continuous gδ :=
    ((continuous_const.add (continuous_const.mul (continuous_const.max continuous_id))).inv₀
      fun u ↦ by
        change 1 + A * max 0 u ≠ 0
        linarith [mul_nonneg hA_pos.le (le_max_left (0 : ℝ) u)]).mul
      (continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const δ)))
  have hgδ_nn : ∀ u, 0 ≤ gδ u := fun u ↦ mul_nonneg
    (inv_nonneg.mpr (by linarith [mul_nonneg hA_pos.le (le_max_left (0 : ℝ) u)]))
    (le_max_left _ _)
  have hgδ_le_g : ∀ u ∈ Set.Icc (0 : ℝ) T, gδ u ≤ g u := fun u hu ↦ by
    dsimp only [gδ, g]; rw [max_eq_right hu.1]
    exact mul_le_of_le_one_right
      (inv_nonneg.mpr (by linarith [mul_nonneg hA_pos.le hu.1]))
      (max_le zero_le_one (min_le_left _ _))
  have hgδ_eq_g : ∀ u ∈ Set.Icc (0 : ℝ) (T - δ), gδ u = g u := fun u hu ↦ by
    have h1 : 1 ≤ (T - u) / δ := (one_le_div hδ_pos).mpr (by linarith [hu.2])
    simp [gδ, g, max_eq_right hu.1, min_eq_left h1]
  have hgδ_zero : ∀ u, T ≤ u → gδ u = 0 := fun u hu ↦ by
    have h0 : (T - u) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
    simp [gδ, max_eq_left ((min_le_right 1 _).trans h0)]
  have hg_le1 : ∀ u ∈ Set.Icc (0 : ℝ) T, g u ≤ 1 := fun u hu ↦
    inv_le_one_of_one_le₀ (by linarith [mul_nonneg hA_pos.le hu.1])
  let αδ := ∫ u in Set.Icc (0 : ℝ) T, (gδ u) ^ 2
  let βδ := ∫ u in Set.Icc (0 : ℝ) T, gδ u
  have hαδ_lo : α - δ ≤ αδ := by
    have hsub : ∫ u in Set.Icc (0 : ℝ) (T - δ), (g u) ^ 2 ≤ αδ := by
      calc ∫ u in Set.Icc (0 : ℝ) (T - δ), (g u) ^ 2
          = ∫ u in Set.Icc (0 : ℝ) (T - δ), (gδ u) ^ 2 :=
            MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by
              rw [hgδ_eq_g u hu]
        _ ≤ αδ := MeasureTheory.setIntegral_mono_set
            ((hgδ_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Filter.Eventually.of_forall (Set.Icc_subset_Icc_right (by linarith)))
    have hTδ0 : 0 ≤ T - δ := by linarith
    have hTδT : T - δ ≤ T := by linarith
    have hdiff : α - ∫ u in Set.Icc (0 : ℝ) (T - δ), (g u) ^ 2 ≤ δ := by
      rw [← hα_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hT_pos.le,
        ← intervalIntegral.integral_of_le hTδ0]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (f := fun u ↦ (g u) ^ 2)
        ((hg_cont.pow 2).mono (Set.Icc_subset_Icc_right hTδT) |>.intervalIntegrable_of_Icc hTδ0)
        ((hg_cont.pow 2).mono (Set.Icc_subset_Icc_left hTδ0) |>.intervalIntegrable_of_Icc hTδT)
      change (∫ u in (0 : ℝ)..T, (g u) ^ 2) - (∫ u in (0 : ℝ)..(T - δ), (g u) ^ 2) ≤ δ
      rw [← hsplit, add_sub_cancel_left]
      have hle : ∫ u in (T - δ)..T, (g u) ^ 2 ≤ ∫ _u in (T - δ)..T, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hTδT
          ((hg_cont.pow 2).mono (Set.Icc_subset_Icc_left hTδ0) |>.intervalIntegrable_of_Icc hTδT)
          intervalIntegrable_const fun u hu ↦ by
            have := hg_le1 u ⟨by linarith [hu.1], hu.2⟩
            have := inv_nonneg.mpr (show 0 ≤ 1 + A * u by linarith [mul_nonneg hA_pos.le (show 0 ≤ u by linarith [hu.1])])
            nlinarith
      simpa using hle
    linarith
  have hαδ_pos : 0 < αδ := by linarith
  have hαδ_le : αδ ≤ α := by
    rw [← hα_eq]
    exact MeasureTheory.setIntegral_mono_on
      ((hgδ_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      ((hg_cont.pow 2).integrableOn_compact isCompact_Icc) measurableSet_Icc fun u hu ↦
      pow_le_pow_left₀ (hgδ_nn u) (hgδ_le_g u hu) 2
  have hβδ_lo : 1 - δ ≤ βδ := by
    have hsub : ∫ u in Set.Icc (0 : ℝ) (T - δ), g u ≤ βδ := by
      calc ∫ u in Set.Icc (0 : ℝ) (T - δ), g u
          = ∫ u in Set.Icc (0 : ℝ) (T - δ), gδ u :=
            MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun u hu ↦ (hgδ_eq_g u hu).symm
        _ ≤ βδ := MeasureTheory.setIntegral_mono_set
            (hgδ_cont.continuousOn.integrableOn_compact isCompact_Icc)
            (Filter.Eventually.of_forall hgδ_nn)
            (Filter.Eventually.of_forall (Set.Icc_subset_Icc_right (by linarith)))
    have hTδ0 : 0 ≤ T - δ := by linarith
    have hTδT : T - δ ≤ T := by linarith
    have hdiff : 1 - ∫ u in Set.Icc (0 : ℝ) (T - δ), g u ≤ δ := by
      rw [← hβ_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hT_pos.le,
        ← intervalIntegral.integral_of_le hTδ0]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (f := g)
        ((hg_cont.mono (Set.Icc_subset_Icc_right hTδT)).intervalIntegrable_of_Icc hTδ0)
        ((hg_cont.mono (Set.Icc_subset_Icc_left hTδ0)).intervalIntegrable_of_Icc hTδT)
      change (∫ u in (0 : ℝ)..T, g u) - (∫ u in (0 : ℝ)..(T - δ), g u) ≤ δ
      rw [← hsplit, add_sub_cancel_left]
      have hle : ∫ u in (T - δ)..T, g u ≤ ∫ _u in (T - δ)..T, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hTδT
          ((hg_cont.mono (Set.Icc_subset_Icc_left hTδ0)).intervalIntegrable_of_Icc hTδT)
          intervalIntegrable_const fun u hu ↦ hg_le1 u ⟨by linarith [hu.1], hu.2⟩
      simpa using hle
    linarith
  have hcδ_le : (∫ u in Set.Icc (0 : ℝ) T, u * (gδ u) ^ 2) / αδ ≤ α * m1 / (α - δ) := by
    have hnum : ∫ u in Set.Icc (0 : ℝ) T, u * (gδ u) ^ 2 ≤ α * m1 := by
      rw [← hm1_eq]
      exact MeasureTheory.setIntegral_mono_on
        ((continuous_id.mul (hgδ_cont.pow 2)).continuousOn.integrableOn_compact isCompact_Icc)
        ((continuous_id.continuousOn.mul (hg_cont.pow 2)).integrableOn_compact isCompact_Icc)
        measurableSet_Icc fun u hu ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hgδ_nn u) (hgδ_le_g u hu) 2) hu.1
    have hαm1_nn : 0 ≤ α * m1 := by
      rw [← hm1_eq]
      exact MeasureTheory.setIntegral_nonneg measurableSet_Icc fun u hu ↦
        mul_nonneg hu.1 (sq_nonneg _)
    exact div_le_div₀ hαm1_nn hnum (by linarith) hαδ_lo
  have hαm2_nn : 0 ≤ α * m2 :=
    le_trans (MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by positivity) hm2_le
  have hm2δ_le : (∫ u in Set.Icc (0 : ℝ) T, u ^ 2 * (gδ u) ^ 2) / αδ ≤ α * m2 / (α - δ) := by
    have hnum : ∫ u in Set.Icc (0 : ℝ) T, u ^ 2 * (gδ u) ^ 2 ≤ α * m2 := by
      calc ∫ u in Set.Icc (0 : ℝ) T, u ^ 2 * (gδ u) ^ 2
          ≤ ∫ u in Set.Icc (0 : ℝ) T, u ^ 2 * (g u) ^ 2 :=
            MeasureTheory.setIntegral_mono_on
              (((continuous_pow 2).mul (hgδ_cont.pow 2)).continuousOn.integrableOn_compact isCompact_Icc)
              (((continuous_pow 2).continuousOn.mul (hg_cont.pow 2)).integrableOn_compact isCompact_Icc)
              measurableSet_Icc fun u hu ↦
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hgδ_nn u) (hgδ_le_g u hu) 2) (sq_nonneg u)
        _ ≤ α * m2 := hm2_le
    exact div_le_div₀ hαm2_nn hnum (by linarith) hαδ_lo
  -- Define F(t) = ∏_i gδ(n * t_i)
  let F : (Fin n → ℝ) → ℝ := fun t ↦ ∏ i : Fin n, gδ ((n : ℝ) * t i)
  have hF_cont : Continuous F :=
    continuous_finsetProd Finset.univ fun i _ ↦ hgδ_cont.comp (continuous_const.mul (continuous_apply i))
  have hF_sym : ∀ (σ : Equiv.Perm (Fin n)) (t : Fin n → ℝ), F (t ∘ σ) = F t := fun σ t ↦ by
    dsimp only [F]; exact Equiv.prod_comp σ fun i ↦ gδ ((n : ℝ) * t i)
  -- Helper for scaling by n
  let Qn : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) T
  let Qk : Set (Fin k → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) T
  have hI_ub : standardSimplexEnergy n F ≤ (n : ℝ)⁻¹ ^ n * αδ ^ n := by
    have hcomp := MeasureTheory.Measure.integral_comp_smul volume
      (Qn.indicator fun u ↦ ∏ i, (gδ (u i)) ^ 2) (n : ℝ)
    have hdet : |((n : ℝ) ^ Module.finrank ℝ (Fin n → ℝ))⁻¹| = (n : ℝ)⁻¹ ^ n := by
      simp [abs_of_pos hn_pos, inv_pow]
    calc standardSimplexEnergy n F
        ≤ ∫ t : Fin n → ℝ, Qn.indicator (fun u ↦ ∏ i, (gδ (u i)) ^ 2) ((n : ℝ) • t) := by
          rw [standardSimplexEnergy, simplexEnergy, show dilatedSimplex n 1 = standardSimplex n from rfl, ← MeasureTheory.integral_indicator (measurableSet_standardSimplex n)]
          refine MeasureTheory.integral_mono
            ((integrable_indicator_iff (measurableSet_standardSimplex n)).mpr
              ((hF_cont.pow 2).continuousOn.integrableOn_compact (isCompact_standardSimplex n)))
            (((integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
              ((continuous_finsetProd Finset.univ fun i _ ↦ (hgδ_cont.comp (continuous_apply i)).pow 2).continuousOn.integrableOn_compact
                (isCompact_univ_pi fun _ ↦ isCompact_Icc))).comp_smul hn_pos.ne')
            fun t ↦ by
              by_cases ht : t ∈ standardSimplex n
              · rw [Set.indicator_of_mem ht]
                by_cases hu : (n : ℝ) • t ∈ Qn
                · rw [Set.indicator_of_mem hu]
                  dsimp only [F]; simp [Finset.prod_pow]
                · rw [Set.indicator_of_notMem hu]
                  simp only [Qn, Set.mem_univ_pi, Set.mem_Icc, Pi.smul_apply, smul_eq_mul, not_forall] at hu
                  rcases hu with ⟨i₀, hi₀⟩
                  have hge : T ≤ (n : ℝ) * t i₀ := by
                    by_contra hlt; exact hi₀ ⟨mul_nonneg hn_pos.le (ht.1 i₀), by linarith⟩
                  have h0 : F t = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) (hgδ_zero _ hge)
                  simp [h0]
              · rw [Set.indicator_of_notMem ht]
                exact Set.indicator_nonneg (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) _
      _ = (n : ℝ)⁻¹ ^ n * ∫ u in Qn, ∏ i, (gδ (u i)) ^ 2 := by
          rw [hcomp, hdet, smul_eq_mul,
            MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
      _ = (n : ℝ)⁻¹ ^ n * αδ ^ n := by
          dsimp only [Qn]
          rw [integral_setPi_Icc_prod (f := fun s ↦ (gδ s) ^ 2)]
  have hJ_lb : (n : ℝ)⁻¹ ^ (k + 2) * βδ ^ 2 *
      (1 - (k : ℝ) * (α * m2 / (α - δ)) / ((n : ℝ) - T - (k : ℝ) * (α * m1 / (α - δ))) ^ 2) *
      αδ ^ k ≤ standardMarginalEnergy 0 F := by
    let S : Set (Fin k → ℝ) := {u | ∑ j, u j ≤ (n : ℝ) - T}
    have hS_meas : MeasurableSet S :=
      (isClosed_le (continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j) continuous_const).measurableSet
    have hQk_meas : MeasurableSet Qk := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    have hcheb := chebyshev_cube_lower_bound (m := k) hgδ_cont hαδ_pos rfl
      (by rfl) hm2δ_le (by
        have hmul := mul_le_mul_of_nonneg_left hcδ_le (Nat.cast_nonneg k)
        exact lt_of_lt_of_le hδ_Δ (by change (n : ℝ) - T - (k : ℝ) * (α * m1 / (α - δ)) ≤
          (n : ℝ) - T - (k : ℝ) * ((∫ u in Set.Icc (0 : ℝ) T, u * (gδ u) ^ 2) / αδ); linarith))
    have hcheb2 : (1 - (k : ℝ) * (α * m2 / (α - δ)) /
        ((n : ℝ) - T - (k : ℝ) * (α * m1 / (α - δ))) ^ 2) * αδ ^ k ≤
        ∫ u in Qk ∩ S, ∏ j, (gδ (u j)) ^ 2 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hαδ_pos.le k)) hcheb
      have hΔ1 : (n : ℝ) - T - (k : ℝ) * (α * m1 / (α - δ)) ≤
          (n : ℝ) - T - (k : ℝ) * ((∫ u in Set.Icc (0 : ℝ) T, u * (gδ u) ^ 2) / αδ) := by
        linarith [mul_le_mul_of_nonneg_left hcδ_le (Nat.cast_nonneg k)]
      have hdiv'' : (k : ℝ) * (α * m2 / (α - δ)) /
            ((n : ℝ) - T - (k : ℝ) * ((∫ u in Set.Icc (0 : ℝ) T, u * (gδ u) ^ 2) / αδ)) ^ 2 ≤
          (k : ℝ) * (α * m2 / (α - δ)) /
            ((n : ℝ) - T - (k : ℝ) * (α * m1 / (α - δ))) ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg k) (div_nonneg hαm2_nn (by linarith)))
          (sq_pos_of_pos hδ_Δ) (pow_le_pow_left₀ hδ_Δ.le hΔ1 2)
      linarith
    have hcomp_k := MeasureTheory.Measure.integral_comp_smul volume
      ((Qk ∩ S).indicator fun u : Fin k → ℝ ↦ ∏ j, (gδ (u j)) ^ 2) (n : ℝ)
    have hdet_k : |((n : ℝ) ^ Module.finrank ℝ (Fin k → ℝ))⁻¹| = (n : ℝ)⁻¹ ^ k := by
      simp [abs_of_pos hn_pos, inv_pow]
    calc (n : ℝ)⁻¹ ^ (k + 2) * βδ ^ 2 *
            (1 - (k : ℝ) * (α * m2 / (α - δ)) / ((n : ℝ) - T - (k : ℝ) * (α * m1 / (α - δ))) ^ 2) *
            αδ ^ k
        = (n : ℝ)⁻¹ ^ 2 * βδ ^ 2 *
            ((n : ℝ)⁻¹ ^ k *
              ((1 - (k : ℝ) * (α * m2 / (α - δ)) / ((n : ℝ) - T - (k : ℝ) * (α * m1 / (α - δ))) ^ 2) *
                αδ ^ k)) := by ring
      _ ≤ (n : ℝ)⁻¹ ^ 2 * βδ ^ 2 * ((n : ℝ)⁻¹ ^ k * ∫ u in Qk ∩ S, ∏ j, (gδ (u j)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcheb2 (by positivity)) (by positivity)
      _ = ∫ t : Fin k → ℝ,
            ((n : ℝ)⁻¹ * βδ) ^ 2 *
              (Qk ∩ S).indicator (fun u : Fin k → ℝ ↦ ∏ j, (gδ (u j)) ^ 2) ((n : ℝ) • t) := by
          rw [MeasureTheory.integral_const_mul, hcomp_k, hdet_k, smul_eq_mul,
            MeasureTheory.integral_indicator (hQk_meas.inter hS_meas)]; ring
      _ ≤ standardMarginalEnergy 0 F := by
          rw [standardMarginalEnergy_eq, ← MeasureTheory.integral_indicator (measurableSet_standardSimplex k)]
          have hmem_Qk : ∀ (u : Fin k → ℝ), u ∈ Qk → ∀ j, 0 ≤ u j ∧ u j ≤ T :=
            fun u hu j ↦ hu j (Set.mem_univ j)
          have hmem_S : ∀ (u : Fin k → ℝ), u ∈ S → ∑ j, u j ≤ (n : ℝ) - T := fun _ h ↦ h
          have hint_l : Integrable (fun t : Fin k → ℝ ↦
              ((n : ℝ)⁻¹ * βδ) ^ 2 *
                (Qk ∩ S).indicator (fun u : Fin k → ℝ ↦ ∏ j, (gδ (u j)) ^ 2) ((n : ℝ) • t)) volume :=
            (((integrable_indicator_iff (hQk_meas.inter hS_meas)).mpr
              (((continuous_finsetProd Finset.univ fun j _ ↦
                (hgδ_cont.comp (continuous_apply j)).pow 2).continuousOn.integrableOn_compact
                (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set Set.inter_subset_left)).comp_smul
              hn_pos.ne').const_mul _
          have hint_r : Integrable
              ((standardSimplex k).indicator fun t ↦ (marginalFiberIntegral 1 0 F t) ^ 2) volume :=
            (integrable_indicator_iff (measurableSet_standardSimplex k)).mpr
              (((continuousOn_marginalFiberIntegral hF_cont.continuousOn 0).pow 2).integrableOn_compact
                (isCompact_standardSimplex k))
          refine MeasureTheory.integral_mono hint_l hint_r fun t ↦ by
              by_cases hu : (n : ℝ) • t ∈ Qk ∩ S
              · have hu1 := hmem_Qk ((n : ℝ) • t) hu.1
                have hu2 := hmem_S ((n : ℝ) • t) hu.2
                have ht_mem : t ∈ standardSimplex k := ⟨fun j ↦ by
                    have h0 : 0 ≤ (n : ℝ) * t j := (hu1 j).1
                    exact nonneg_of_mul_nonneg_right h0 hn_pos,
                  by
                    have hsum : (n : ℝ) * ∑ j, t j ≤ (n : ℝ) - T := by
                      simpa only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum] using hu2
                    have hmul : (n : ℝ) * ∑ j, t j ≤ (n : ℝ) * 1 := by linarith
                    exact le_of_mul_le_mul_left hmul hn_pos⟩
                rw [Set.indicator_of_mem hu, Set.indicator_of_mem ht_mem, marginalFiberIntegral_one_eq_setIntegral_Icc 0 F ht_mem]
                calc ((n : ℝ)⁻¹ * βδ) ^ 2 * ∏ j, (gδ (((n : ℝ) • t) j)) ^ 2
                    = ((n : ℝ)⁻¹ * βδ * ∏ j, gδ ((n : ℝ) * t j)) ^ 2 := by
                      simp [Finset.prod_pow]; ring
                  _ ≤ (∫ s in Set.Icc (0 : ℝ) (1 - ∑ j, t j),
                        F ((0 : Fin (k + 1)).insertNth s t)) ^ 2 := ?_
                have hprod_eq : ∀ s : ℝ, F ((0 : Fin (k + 1)).insertNth s t) =
                    gδ ((n : ℝ) * s) * ∏ j : Fin k, gδ ((n : ℝ) * t j) := fun s ↦ by
                  dsimp only [F]; rw [Fin.prod_univ_succ]; simp
                have hL_ge : T / (n : ℝ) ≤ 1 - ∑ j, t j := by
                  have : ∑ j, (n : ℝ) * t j ≤ (n : ℝ) - T := hu.2
                  rw [← Finset.mul_sum] at this
                  exact (div_le_iff₀ hn_pos).mpr (by linarith)
                have hinner' : (n : ℝ)⁻¹ * βδ * ∏ j : Fin k, gδ ((n : ℝ) * t j) ≤
                    ∫ s in Set.Icc (0 : ℝ) (1 - ∑ j, t j), F ((0 : Fin (k + 1)).insertNth s t) := by
                  calc (n : ℝ)⁻¹ * βδ * ∏ j : Fin k, gδ ((n : ℝ) * t j)
                      = (∫ s in Set.Icc (0 : ℝ) (T / (n : ℝ)), gδ ((n : ℝ) * s)) *
                          ∏ j : Fin k, gδ ((n : ℝ) * t j) := by
                        congr 1
                        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
                          ← intervalIntegral.integral_of_le (by positivity),
                          intervalIntegral.integral_comp_mul_left gδ hn_pos.ne',
                          mul_zero, mul_div_cancel₀ _ hn_pos.ne',
                          intervalIntegral.integral_of_le hT_pos.le,
                          ← MeasureTheory.integral_Icc_eq_integral_Ioc, smul_eq_mul]
                    _ = ∫ s in Set.Icc (0 : ℝ) (T / (n : ℝ)),
                          F ((0 : Fin (k + 1)).insertNth s t) := by
                        rw [← MeasureTheory.integral_mul_const]
                        exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun s _ ↦
                          (hprod_eq s).symm
                    _ ≤ ∫ s in Set.Icc (0 : ℝ) (1 - ∑ j, t j),
                          F ((0 : Fin (k + 1)).insertNth s t) :=
                        MeasureTheory.setIntegral_mono_set
                          ((hF_cont.comp (continuous_insertNth_left 0 t)).continuousOn.integrableOn_compact isCompact_Icc)
                          (Filter.Eventually.of_forall fun _ ↦
                            Finset.prod_nonneg fun _ _ ↦ hgδ_nn _)
                          (Filter.Eventually.of_forall (Set.Icc_subset_Icc_right hL_ge))
                exact pow_le_pow_left₀
                  (mul_nonneg (mul_nonneg (by positivity) (by linarith))
                    (Finset.prod_nonneg fun _ _ ↦ hgδ_nn _))
                  hinner' 2
              · rw [Set.indicator_of_notMem hu, mul_zero]
                exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  have hI_pos : 0 < standardSimplexEnergy n F := by
    refine standardSimplexEnergy_pos_of_pos_zero (Nat.succ_pos k) hF_cont ?_
    dsimp only [F]
    refine Finset.prod_pos fun _ _ ↦ ?_
    simp only [Pi.zero_apply, mul_zero, hgδ_eq_g 0 ⟨le_rfl, by linarith⟩, g, add_zero, inv_one, one_pos]
  have hLδ_le : Lfun δ ≤ ((n : ℝ) * standardMarginalEnergy 0 F) / standardSimplexEnergy n F := by
    let br : ℝ := 1 - (k : ℝ) * (α * m2 / (α - δ)) /
      ((n : ℝ) - T - (k : ℝ) * (α * m1 / (α - δ))) ^ 2
    have hL_eq : Lfun δ = ((1 - δ) ^ 2 / α) * br := rfl
    by_cases hbr : 0 ≤ br
    · have hnum : Lfun δ * ((n : ℝ)⁻¹ ^ n * αδ ^ n) ≤ (n : ℝ) * standardMarginalEnergy 0 F := by
        have hstep1 : Lfun δ * ((n : ℝ)⁻¹ ^ n * αδ ^ n) ≤
            (n : ℝ) * ((n : ℝ)⁻¹ ^ (k + 2) * βδ ^ 2 * br * αδ ^ k) := by
          have h1 : (1 - δ) ^ 2 / α ≤ βδ ^ 2 / αδ :=
            div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by linarith) hβδ_lo 2) hαδ_pos hαδ_le
          have hpow : (n : ℝ) * (n : ℝ)⁻¹ ^ (k + 2) = (n : ℝ)⁻¹ ^ n := by
            show (n : ℝ) * (n : ℝ)⁻¹ ^ (k + 1 + 1) = (n : ℝ)⁻¹ ^ (k + 1)
            rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
          have hαpow : αδ ^ n = αδ ^ k * αδ := by
            show αδ ^ (k + 1) = αδ ^ k * αδ; rw [pow_succ]
          calc Lfun δ * ((n : ℝ)⁻¹ ^ n * αδ ^ n)
              = (n : ℝ)⁻¹ ^ n * αδ ^ n * ((1 - δ) ^ 2 / α) * br := by rw [hL_eq]; ring
            _ ≤ (n : ℝ)⁻¹ ^ n * αδ ^ n * (βδ ^ 2 / αδ) * br :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h1 (by positivity)) hbr
            _ = (n : ℝ) * ((n : ℝ)⁻¹ ^ (k + 2) * βδ ^ 2 * br * αδ ^ k) := by
                rw [hαpow, ← hpow]; field_simp [hαδ_pos.ne']
        exact hstep1.trans (mul_le_mul_of_nonneg_left hJ_lb hn_pos.le)
      have hL_nn : 0 ≤ Lfun δ := hL_eq ▸ mul_nonneg (div_nonneg (sq_nonneg _) hα_pos.le) hbr
      exact (le_div_iff₀ hI_pos).mpr ((mul_le_mul_of_nonneg_left hI_ub hL_nn).trans hnum)
    · push Not at hbr
      have hL_neg : Lfun δ ≤ 0 := hL_eq ▸ mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (sq_nonneg _) hα_pos.le) hbr.le
      exact hL_neg.trans (div_nonneg (mul_nonneg hn_pos.le (by
        rw [standardMarginalEnergy_eq]
        exact MeasureTheory.setIntegral_nonneg (measurableSet_standardSimplex k) fun _ _ ↦ sq_nonneg _))
        hI_pos.le)
  refine ⟨F, hF_sym, hF_cont.continuousOn, hI_pos, ?_⟩
  rw [totalStandardMarginalEnergy_eq_mul_zero_of_coordSymmetric hF_sym]
  simpa only [n, Nat.cast_add, Nat.cast_one] using hδ_L.trans_le hLδ_le

/-- Maynard (2015, Proposition 4.3(3) and §7): explicit continuous coordinate-symmetric witness
achieving `J(F) / I(F) > log(k + 1) - 2 log log(k + 1) - 2` for every `k` with `k + 1 ≥ 105`.
(Maynard's Proposition 4.3(3) states the asymptotic inequality for sufficiently large `k`, while
Proposition 4.3(2) separately records `M_105 > 4`. Note that for `105 ≤ k + 1 ≤ 212` the RHS
`log(k + 1) - 2 log log(k + 1) - 2` is negative, turning positive at `k + 1 = 213`, so this bound
is nontrivial for `k + 1 ≥ 213`.) -/
theorem exists_continuousOn_standardSimplex_ratio_gt {k : ℕ} (hk : 105 ≤ k + 1) :
    ∃ F : (Fin (k + 1) → ℝ) → ℝ,
      IsCoordSymmetric F ∧
      ContinuousOn F (standardSimplex (k + 1)) ∧
      0 < standardSimplexEnergy (k + 1) F ∧
      Real.log ((k + 1 : ℕ) : ℝ) - 2 * Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - 2 <
        totalStandardMarginalEnergy F / standardSimplexEnergy (k + 1) F := by
  let n : ℕ := k + 1
  let A : ℝ := Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ))
  let T : ℝ := (Real.exp A - 1) / A
  let α : ℝ := (1 - Real.exp (-A)) / A
  let m1 : ℝ := (A - 1 + Real.exp (-A)) / (A * (1 - Real.exp (-A)))
  let m2 : ℝ := Real.exp A / A ^ 2
  obtain ⟨hA_pos, hT_pos, hα_pos, hΔ_pos, hmain⟩ := maynard_param_ineq hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hAT : 1 + A * T = Real.exp A := by
    dsimp only [T]; rw [mul_div_cancel₀ _ hA_pos.ne']; ring
  -- Exact 1D integrals of sharp profile g(u) = (1 + A u)⁻¹ on [0, T]
  let g : ℝ → ℝ := fun u ↦ (1 + A * u)⁻¹
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := fun u hu ↦
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.inv₀
      (by dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]; linarith [mul_nonneg hA_pos.le hu.1])).continuousWithinAt
  have hβ_eq : ∫ u in Set.Icc (0 : ℝ) T, g u = 1 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT_pos.le]
    let G : ℝ → ℝ := fun u ↦ Real.log (1 + A * u) / A
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) T, HasDerivAt G (g u) u := fun u hu ↦ by
      rw [Set.uIcc_of_le hT_pos.le] at hu
      have hpos : 0 < 1 + A * u := by linarith [mul_nonneg hA_pos.le hu.1]
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + A * x) A u :=
        ((hasDerivAt_id u).const_mul A).const_add 1 |>.congr_deriv (by ring)
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + A * x) / A) ((1 + A * u)⁻¹ * A / A) u := by
        simpa only [Function.comp_def] using ((Real.hasDerivAt_log hpos.ne').comp u h1).div_const A
      exact h2.congr_deriv (by dsimp only [g]; rw [mul_div_cancel_right₀ _ hA_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg_cont.intervalIntegrable_of_Icc hT_pos.le)]
    simp only [G, hAT, Real.log_exp, mul_zero, add_zero, Real.log_one, zero_div, sub_zero]
    exact div_self hA_pos.ne'
  have hα_eq : ∫ u in Set.Icc (0 : ℝ) T, (g u) ^ 2 = α := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT_pos.le]
    let G : ℝ → ℝ := fun u ↦ -(1 + A * u)⁻¹ / A
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) T, HasDerivAt G ((g u) ^ 2) u := fun u hu ↦ by
      rw [Set.uIcc_of_le hT_pos.le] at hu
      have hpos : 0 < 1 + A * u := by linarith [mul_nonneg hA_pos.le hu.1]
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + A * x) A u :=
        ((hasDerivAt_id u).const_mul A).const_add 1 |>.congr_deriv (by ring)
      exact (((h1.inv hpos.ne').neg).div_const A).congr_deriv
        (by
          dsimp only [g]
          have hne : 1 + A * u ≠ 0 := hpos.ne'
          have hA0 : A ≠ 0 := hA_pos.ne'
          field_simp [hA0, hne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hg_cont.pow 2).intervalIntegrable_of_Icc hT_pos.le)]
    simp only [G, hAT, mul_zero, add_zero, inv_one, ← Real.exp_neg]
    dsimp only [α]; ring
  have hm1_eq : ∫ u in Set.Icc (0 : ℝ) T, u * (g u) ^ 2 = α * m1 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT_pos.le]
    have hrewrite : ∀ u ∈ Set.Icc (0 : ℝ) T, u * (g u) ^ 2 = (g u - (g u) ^ 2) / A := fun u hu ↦ by
      have hpos : 0 < 1 + A * u := by linarith [mul_nonneg hA_pos.le hu.1]
      dsimp only [g]
      have hne : 1 + A * u ≠ 0 := hpos.ne'
      have hA0 : A ≠ 0 := hA_pos.ne'
      field_simp [hA0, hne]; ring
    rw [intervalIntegral.integral_congr (fun u hu ↦ hrewrite u (by rwa [Set.uIcc_of_le hT_pos.le] at hu)),
      intervalIntegral.integral_div]
    have hsub : ∫ x in (0 : ℝ)..T, (g x - (g x) ^ 2) =
        (∫ x in (0 : ℝ)..T, g x) - ∫ x in (0 : ℝ)..T, (g x) ^ 2 :=
      intervalIntegral.integral_sub (hg_cont.intervalIntegrable_of_Icc hT_pos.le)
        ((hg_cont.pow 2).intervalIntegrable_of_Icc hT_pos.le)
    rw [hsub, intervalIntegral.integral_of_le hT_pos.le, intervalIntegral.integral_of_le hT_pos.le,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      hβ_eq, hα_eq]
    have h1e : 1 - Real.exp (-A) ≠ 0 := by
      have := Real.exp_lt_one_iff.mpr (show -A < 0 by linarith); linarith
    have hA0 : A ≠ 0 := hA_pos.ne'
    dsimp only [α, m1]
    field_simp [hA0, h1e]; ring
  have hm2_le : ∫ u in Set.Icc (0 : ℝ) T, u ^ 2 * (g u) ^ 2 ≤ α * m2 := by
    have h1 : IntegrableOn (fun u ↦ u ^ 2 * (g u) ^ 2) (Set.Icc 0 T) volume :=
      ((continuous_pow 2).continuousOn.mul (hg_cont.pow 2)).integrableOn_compact isCompact_Icc
    have h2 : IntegrableOn (fun _ : ℝ ↦ (A ^ 2)⁻¹) (Set.Icc 0 T) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    calc ∫ u in Set.Icc (0 : ℝ) T, u ^ 2 * (g u) ^ 2
        ≤ ∫ _u in Set.Icc (0 : ℝ) T, (A ^ 2)⁻¹ :=
          MeasureTheory.setIntegral_mono_on h1 h2 measurableSet_Icc fun u hu ↦ by
            have hpos : 0 < 1 + A * u := by linarith [mul_nonneg hA_pos.le hu.1]
            dsimp only [g]
            rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hpos), inv_mul_eq_div,
              le_div_iff₀ (sq_pos_of_pos hA_pos)]
            nlinarith [mul_nonneg hA_pos.le hu.1]
      _ = T / A ^ 2 := by
          rw [MeasureTheory.setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal hT_pos.le, smul_eq_mul]
          exact (div_eq_mul_inv T (A ^ 2)).symm
      _ = α * m2 := by
          have h1e : 1 - Real.exp (-A) ≠ 0 := by
            have := Real.exp_lt_one_iff.mpr (show -A < 0 by linarith); linarith
          dsimp only [T, α, m2]
          rw [Real.exp_neg]
          field_simp [hA_pos.ne', (Real.exp_pos A).ne', h1e]
  -- Continuous ramp smoothing g_δ(u) = (1 + A * max 0 u)⁻¹ * max 0 (min 1 ((T - u) / δ))
  exact maynard_truncated_profile_bound hA_pos hT_pos hα_pos hΔ_pos hmain hβ_eq hα_eq hm1_eq hm2_le

/-- Maynard (2015, Proposition 4.3(3) and §7; explicit threshold `k + 1 ≥ 105`):
for every `k` with `k + 1 ≥ 105`,
`log(k + 1) - 2 log log(k + 1) - 2 < standardMaynardConstant k`.
Unlike Maynard's Proposition 4.3(3) (stated for sufficiently large `k`, alongside Proposition 4.3(2)'s
separate `M_105 > 4`), this formalization proves the explicit threshold `k + 1 ≥ 105`; note that the
right-hand side is negative for `105 ≤ k + 1 ≤ 212` and turns positive at `k + 1 = 213`, so the
inequality is nontrivial for `k + 1 ≥ 213`. -/
theorem standardMaynardConstant_gt_log_sub_two_log_log_sub_two {k : ℕ} (hk : 105 ≤ k + 1) :
    Real.log ((k + 1 : ℕ) : ℝ) - 2 * Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - 2 <
      standardMaynardConstant k := by
  obtain ⟨F, _, hcont, hpos, hgt⟩ := exists_continuousOn_standardSimplex_ratio_gt hk
  exact hgt.trans_le (le_csSup (bddAbove_standardMaynardSet k)
    ⟨F, isAdmissibleSimplexTest_of_continuousOn hcont hpos, rfl⟩)

/-- For every real threshold `B`, there exist a dimension `k + 1` and a continuous
coordinate-symmetric test function on `standardSimplex (k + 1)` with strictly positive `L²` energy
whose Rayleigh quotient exceeds `B`. -/
theorem exists_continuousOn_standardSimplex_ratio_gt_bound (B : ℝ) :
    ∃ (k : ℕ) (F : (Fin (k + 1) → ℝ) → ℝ),
      IsCoordSymmetric F ∧
      ContinuousOn F (standardSimplex (k + 1)) ∧
      0 < standardSimplexEnergy (k + 1) F ∧
      B < totalStandardMarginalEnergy F / standardSimplexEnergy (k + 1) F := by
  have hlog : Tendsto (fun x : ℝ ↦ x - 2 * Real.log x - 2) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      have hsq : Tendsto (fun x : ℝ ↦ 2 / Real.sqrt x) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (2 : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        exact div_nonneg (Real.log_nonneg hx) (by linarith)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hpos : 0 < x := by linarith
        have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hpos
        have hle : Real.log x ≤ 2 * Real.sqrt x := by
          have h1' : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
            Real.log_le_sub_one_of_pos hspos
          rw [Real.log_sqrt hpos.le] at h1'
          linarith
        calc Real.log x / x ≤ 2 * Real.sqrt x / x :=
              div_le_div_of_nonneg_right hle hpos.le
          _ = 2 / Real.sqrt x := by
              have hsqeq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hpos.le
              field_simp [hpos.ne', hspos.ne']; linarith
    have h2 : Tendsto (fun x : ℝ ↦ x * (1 - 2 * (Real.log x / x)) - 2) atTop atTop := by
      refine (Tendsto.atTop_mul_pos (by norm_num : (0 : ℝ) < 1) tendsto_id ?_).atTop_add
        tendsto_const_nhds
      simpa using tendsto_const_nhds.sub (h1.const_mul 2)
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  have hcomp : Tendsto (fun k : ℕ ↦ Real.log ((k + 1 : ℕ) : ℝ) -
      2 * Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - 2) atTop atTop :=
    hlog.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp hcomp) B
  let k := max K 104
  obtain ⟨F, hsym, hcont, hpos, hgt⟩ := exists_continuousOn_standardSimplex_ratio_gt (k := k) (by omega)
  exact ⟨k, F, hsym, hcont, hpos, (hK k (le_max_left K 104)).trans_lt hgt⟩

/-- The Maynard–Tao variational constants diverge: `M_{k+1} → +∞` as `k → ∞`. -/
theorem tendsto_standardMaynardConstant_atTop : Tendsto standardMaynardConstant atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun B ↦ ?_
  have hlog : Tendsto (fun x : ℝ ↦ x - 2 * Real.log x - 2) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      have hsq : Tendsto (fun x : ℝ ↦ 2 / Real.sqrt x) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (2 : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        exact div_nonneg (Real.log_nonneg hx) (by linarith)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        have hpos : 0 < x := by linarith
        have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hpos
        have hle : Real.log x ≤ 2 * Real.sqrt x := by
          have h1' : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
            Real.log_le_sub_one_of_pos hspos
          rw [Real.log_sqrt hpos.le] at h1'
          linarith
        calc Real.log x / x ≤ 2 * Real.sqrt x / x :=
              div_le_div_of_nonneg_right hle hpos.le
          _ = 2 / Real.sqrt x := by
              have hsqeq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hpos.le
              field_simp [hpos.ne', hspos.ne']; linarith
    have h2 : Tendsto (fun x : ℝ ↦ x * (1 - 2 * (Real.log x / x)) - 2) atTop atTop := by
      refine (Tendsto.atTop_mul_pos (by norm_num : (0 : ℝ) < 1) tendsto_id ?_).atTop_add
        tendsto_const_nhds
      simpa using tendsto_const_nhds.sub (h1.const_mul 2)
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  have hcomp : Tendsto (fun k : ℕ ↦ Real.log ((k + 1 : ℕ) : ℝ) -
      2 * Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - 2) atTop atTop :=
    hlog.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp hcomp) B
  refine ⟨max K 104, fun k hk ↦ ?_⟩
  exact (hK k ((le_max_left K 104).trans hk)).trans
    (standardMaynardConstant_gt_log_sub_two_log_log_sub_two (by omega)).le

end

end TruthMines.Core.NumberTheory.Sieve
