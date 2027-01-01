/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Separation.Regular
public import TruthMines.Core.Topology.NagataSmirnov.SigmaLocallyFinite
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UrysohnsLemma

set_option autoImplicit false

@[expose] public section

open Set Filter TopologicalSpace
open scoped Topology

namespace TruthMines.Core.Topology.NagataSmirnov

/-!
# The Nagata–Smirnov, Bing, and Smirnov Metrization Theorems

This module completes the classical general-topology metrization theorems:

1. **Urysohn separating functions for open $F_\sigma$ sets (`exists_continuous_pos_iff_mem`)**:
   in any normal space, every open $F_\sigma$ set is the positivity set `{x | 0 < f x}` of a
   continuous function `f : X → [0, 1]`.
2. **Nagata–Smirnov Metrization Theorem (`nagata_smirnov_metrization`)**:
   a topological space `X` is metrizable if and only if it is regular, $T_1$, and has a
   $\sigma$-locally finite basis (Nagata 1950; Smirnov 1951).
3. **Bing Metrization Theorem (`bing_metrization`)**:
   a topological space `X` is metrizable if and only if it is regular, $T_1$, and has a
   $\sigma$-discrete basis (Bing 1951).
4. **Smirnov's Metrization Theorem (`smirnov_metrization`, `smirnov_metrization_iff`)**:
   a topological space `X` is metrizable if and only if it is paracompact, Hausdorff, and
   locally metrizable (Smirnov 1951).

## References

- J. Nagata, "On a necessary and sufficient condition of metrizability," *Journal of the
  Institute of Polytechnics, Osaka City University* 1 (1950), 93–100.
- Yu. M. Smirnov, "A necessary and sufficient condition for metrizability of a topological space,"
  *Doklady Akademii Nauk SSSR* 77 (1951), 197–200.
- R. H. Bing, "Metrization of topological spaces," *Canadian Journal of Mathematics* 3 (1951),
  175–186.
- J. R. Munkres, *Topology* (2nd ed., Prentice Hall, 2000), §40 (Theorem 40.3) & §42
  (Theorem 42.1).
- R. Engelking, *General Topology* (rev. ed., Heldermann, 1989), §§4.4, 5.4
  (Theorems 4.4.7, 4.4.8, 4.4.19).
- J. L. Kelley, *General Topology* (Van Nostrand, 1955), Ch. 4.
-/

private theorem hasSum_half_pow_succ : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) 1 := by
  have hgeom : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) (1 - 1 / 2 : ℝ)⁻¹ :=
    hasSum_geometric_of_lt_one (by positivity) (by norm_num)
  have hmul : HasSum (fun n : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) ((1 / 2 : ℝ) * (1 - 1 / 2)⁻¹) :=
    hgeom.mul_left (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹ = 1 := by norm_num
  rw [hval] at hmul
  refine hmul.congr_fun fun n => ?_
  rw [pow_succ']

/-- In a normal space, every open $F_\sigma$ set is the strict positivity set of a continuous
function valued in `[0, 1]`. -/
theorem exists_continuous_pos_iff_mem
    {X : Type*} [TopologicalSpace X] [NormalSpace X] {U : Set X}
    (hUo : IsOpen U) (hU : ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ U = ⋃ n, F n) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x, 0 < f x ↔ x ∈ U) := by
  obtain ⟨F, hFc, hUeq⟩ := hU
  have hdisj : ∀ n, Disjoint Uᶜ (F n) := fun n => by
    rw [disjoint_left]
    intro x hxUc hxF
    exact hxUc (by rw [hUeq]; exact mem_iUnion.mpr ⟨n, hxF⟩)
  choose g hg0 hg1 hgb using fun n : ℕ =>
    exists_continuous_zero_one_of_isClosed hUo.isClosed_compl (hFc n) (hdisj n)
  let w : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 1)
  have hw_hasSum : HasSum w 1 := hasSum_half_pow_succ
  have hw_summable : Summable w := hw_hasSum.summable
  have hw_pos : ∀ n, 0 < w n := fun n => by positivity
  have hterm_nonneg : ∀ n x, 0 ≤ w n * g n x := fun n x =>
    mul_nonneg (hw_pos n).le (hgb n x).1
  have hterm_le : ∀ n x, w n * g n x ≤ w n := fun n x =>
    mul_le_of_le_one_right (hw_pos n).le (hgb n x).2
  have hsumm : ∀ x, Summable (fun n => w n * g n x) := fun x =>
    Summable.of_nonneg_of_le (fun n => hterm_nonneg n x) (fun n => hterm_le n x) hw_summable
  refine ⟨fun x => ∑' n, w n * g n x, ?_, ?_, ?_⟩
  · refine continuous_tsum (fun n => continuous_const.mul (g n).continuous) hw_summable ?_
    intro n x
    rw [Real.norm_eq_abs, abs_of_nonneg (hterm_nonneg n x)]
    exact hterm_le n x
  · intro x
    refine ⟨tsum_nonneg fun n => hterm_nonneg n x, ?_⟩
    rw [← hw_hasSum.tsum_eq]
    exact (hsumm x).tsum_le_tsum (fun n => hterm_le n x) hw_summable
  · intro x
    constructor
    · intro hpos
      by_contra hxU
      have hzero : (∑' n, w n * g n x) = 0 := by
        have hfun : (fun n => w n * g n x) = fun _ => 0 := by
          ext n
          rw [hg0 n hxU]
          simp
        rw [hfun, tsum_zero]
      linarith
    · intro hxU
      rw [hUeq] at hxU
      obtain ⟨n, hxn⟩ := mem_iUnion.mp hxU
      have hgn : g n x = 1 := hg1 n hxn
      have hle : w n * g n x ≤ ∑' k, w k * g k x :=
        (hsumm x).le_tsum n (fun k _ => hterm_nonneg k x)
      rw [hgn, mul_one] at hle
      linarith [hw_pos n]

/-- **Nagata–Smirnov sufficiency (pseudometrizable form)**: every regular space with a
$\sigma$-locally finite basis is pseudometrizable. -/
theorem pseudoMetrizableSpace_of_sigmaLocallyFiniteBasis
    {X : Type*} [t : TopologicalSpace X] [RegularSpace X]
    (hB : HasSigmaLocallyFiniteBasis X) :
    TopologicalSpace.PseudoMetrizableSpace X := by
  have _ : NormalSpace X := normalSpace_of_sigmaLocallyFiniteBasis hB
  obtain ⟨B, hLF, hbasis⟩ := hB
  have hB_open : ∀ n (U : B n), IsOpen (U : Set X) := fun n U =>
    hbasis.isOpen (mem_iUnion.mpr ⟨n, U.2⟩)
  choose f hf_cont hf_bounds hf_pos using fun n (U : B n) =>
    exists_continuous_pos_iff_mem (hB_open n U)
      (isFsigma_of_isOpen_of_sigmaLocallyFiniteBasis ⟨B, hLF, hbasis⟩ (hB_open n U))
  have hf_zero : ∀ n (U : B n) {x : X}, x ∉ (U : Set X) → f n U x = 0 := fun n U x hx => by
    have hnot : ¬ 0 < f n U x := mt (hf_pos n U x).mp hx
    linarith [(hf_bounds n U x).1]
  have habs_le : ∀ n (U : B n) (x y : X), |f n U x - f n U y| ≤ 1 := fun n U x y => by
    rw [abs_le]
    constructor <;> linarith [(hf_bounds n U x).1, (hf_bounds n U x).2,
      (hf_bounds n U y).1, (hf_bounds n U y).2]
  let dn : ℕ → X → X → ℝ := fun n x y => ⨆ U : B n, |f n U x - f n U y|
  have hdn_bdd : ∀ n x y, BddAbove (range fun U : B n => |f n U x - f n U y|) := fun n x y =>
    ⟨1, forall_mem_range.mpr fun U => habs_le n U x y⟩
  have hdn_nonneg : ∀ n x y, 0 ≤ dn n x y := fun n x y =>
    Real.iSup_nonneg fun _ => abs_nonneg _
  have hdn_le_one : ∀ n x y, dn n x y ≤ 1 := fun n x y =>
    Real.iSup_le (fun U => habs_le n U x y) zero_le_one
  have hdn_self : ∀ n x, dn n x x = 0 := fun n x => by
    simp [dn]
  have hdn_comm : ∀ n x y, dn n x y = dn n y x := fun n x y => by
    simp only [dn, abs_sub_comm]
  have hdn_tri : ∀ n x y z, dn n x z ≤ dn n x y + dn n y z := fun n x y z =>
    Real.iSup_le
      (fun U =>
        (abs_sub_le (f n U x) (f n U y) (f n U z)).trans
          (add_le_add (le_ciSup (hdn_bdd n x y) U) (le_ciSup (hdn_bdd n y z) U)))
      (add_nonneg (hdn_nonneg n x y) (hdn_nonneg n y z))
  have hdn_nhds : ∀ n x {ε : ℝ}, 0 < ε → {y : X | dn n x y < ε} ∈ 𝓝 x := by
    intro n x ε hε
    obtain ⟨W, hW_nhds, hW_fin⟩ := hLF n x
    have hxW : x ∈ W := mem_of_mem_nhds hW_nhds
    let S : Finset (B n) := hW_fin.toFinset
    have hU_nhds : ∀ U : B n, {y : X | |f n U x - f n U y| < ε / 2} ∈ 𝓝 x := by
      intro U
      have hball : Metric.ball (f n U x) (ε / 2) ∈ 𝓝 (f n U x) :=
        Metric.ball_mem_nhds _ (half_pos hε)
      have hpre := (hf_cont n U).continuousAt.preimage_mem_nhds hball
      refine mem_of_superset hpre fun y hy => ?_
      simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hy
    have hN_mem : W ∩ ⋂ U ∈ S, {y : X | |f n U x - f n U y| < ε / 2} ∈ 𝓝 x :=
      inter_mem hW_nhds ((biInter_finset_mem S).mpr fun U _ => hU_nhds U)
    refine mem_of_superset hN_mem fun y ⟨hyW, hyS⟩ => ?_
    have hle : dn n x y ≤ ε / 2 := by
      refine Real.iSup_le (fun U => ?_) (by positivity)
      by_cases hUS : U ∈ S
      · exact (mem_iInter₂.mp hyS U hUS).le
      · have hnot : ¬ ((U : Set X) ∩ W).Nonempty := by
          simpa [S] using hUS
        have hxU : x ∉ (U : Set X) := fun hxU => hnot ⟨x, hxU, hxW⟩
        have hyU : y ∉ (U : Set X) := fun hyU => hnot ⟨y, hyU, hyW⟩
        rw [hf_zero n U hxU, hf_zero n U hyU, sub_self, abs_zero]
        positivity
    change dn n x y < ε
    linarith
  let w : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 1)
  have hw_hasSum : HasSum w 1 := hasSum_half_pow_succ
  have hw_summable : Summable w := hw_hasSum.summable
  have hw_pos : ∀ n, 0 < w n := fun n => by positivity
  let d : X → X → ℝ := fun x y => ∑' n, w n * dn n x y
  have hd_summ : ∀ x y, Summable (fun n => w n * dn n x y) := fun x y =>
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (hw_pos n).le (hdn_nonneg n x y))
      (fun n => mul_le_of_le_one_right (hw_pos n).le (hdn_le_one n x y))
      hw_summable
  have hd_self : ∀ x, d x x = 0 := fun x => by
    simp [d, hdn_self]
  have hd_comm : ∀ x y, d x y = d y x := fun x y => by
    simp only [d, hdn_comm]
  have hd_tri : ∀ x y z, d x z ≤ d x y + d y z := fun x y z => by
    calc
      d x z ≤ ∑' n, (w n * dn n x y + w n * dn n y z) :=
        (hd_summ x z).tsum_le_tsum
          (fun n => by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (hdn_tri n x y z) (hw_pos n).le)
          ((hd_summ x y).add (hd_summ y z))
      _ = d x y + d y z := (hd_summ x y).tsum_add (hd_summ y z)
  let pm : PseudoMetricSpace X :=
    { dist := d
      dist_self := hd_self
      dist_comm := hd_comm
      dist_triangle := hd_tri }
  have htop : pm.toUniformSpace.toTopologicalSpace = t := by
    refine TopologicalSpace.ext_nhds fun x => Filter.ext fun s => ?_
    rw [@Metric.mem_nhds_iff X pm]
    constructor
    · rintro ⟨ε, hε, hball⟩
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
      have hM_mem : ⋂ n ∈ Finset.range N, {y : X | dn n x y < ε / 2} ∈ @nhds X t x :=
        (biInter_finset_mem (Finset.range N)).mpr fun n _ => hdn_nhds n x (half_pos hε)
      refine mem_of_superset hM_mem fun y hyM => hball ?_
      change d y x < ε
      rw [hd_comm y x]
      have hsplit :
          d x y = (∑ n ∈ Finset.range N, w n * dn n x y) +
            ∑' k, w (k + N) * dn (k + N) x y :=
        ((hd_summ x y).sum_add_tsum_nat_add N).symm
      have hhead : ∑ n ∈ Finset.range N, w n * dn n x y ≤ ε / 2 := by
        have h1 : ∑ n ∈ Finset.range N, w n * dn n x y ≤
            ∑ n ∈ Finset.range N, w n * (ε / 2) :=
          Finset.sum_le_sum fun n hn =>
            mul_le_mul_of_nonneg_left (mem_iInter₂.mp hyM n hn).le (hw_pos n).le
        have h2 : ∑ n ∈ Finset.range N, w n * (ε / 2) =
            (∑ n ∈ Finset.range N, w n) * (ε / 2) := by
          rw [Finset.sum_mul]
        have h3 : ∑ n ∈ Finset.range N, w n ≤ 1 := by
          rw [← hw_hasSum.tsum_eq]
          exact hw_summable.sum_le_tsum (Finset.range N) fun n _ => (hw_pos n).le
        nlinarith
      have htail : ∑' k, w (k + N) * dn (k + N) x y ≤ (1 / 2 : ℝ) ^ N := by
        have hshift_summ : Summable (fun k => w (k + N)) :=
          (summable_nat_add_iff N).mpr hw_summable
        have hshift_le : ∑' k, w (k + N) * dn (k + N) x y ≤ ∑' k, w (k + N) :=
          ((summable_nat_add_iff N).mpr (hd_summ x y)).tsum_le_tsum
            (fun k => mul_le_of_le_one_right (hw_pos (k + N)).le (hdn_le_one (k + N) x y))
            hshift_summ
        have hshift_eq : ∑' k, w (k + N) = (1 / 2 : ℝ) ^ N := by
          have hfun : (fun k => w (k + N)) = fun k => (1 / 2 : ℝ) ^ N * w k := by
            ext k
            simp only [w]
            rw [← pow_add]
            ring_nf
          rw [hfun, tsum_mul_left, hw_hasSum.tsum_eq, mul_one]
        linarith
      linarith
    · intro hs
      obtain ⟨U, hU_mem, hxU, hUs⟩ := hbasis.mem_nhds_iff.mp hs
      obtain ⟨n, hU_Bn⟩ := mem_iUnion.mp hU_mem
      let u : B n := ⟨U, hU_Bn⟩
      have hfx : 0 < f n u x := (hf_pos n u x).mpr hxU
      refine ⟨w n * f n u x, mul_pos (hw_pos n) hfx, fun y hy => hUs ?_⟩
      change d y x < w n * f n u x at hy
      rw [hd_comm y x] at hy
      have hterm : w n * |f n u x - f n u y| ≤ d x y := by
        have h1 : w n * |f n u x - f n u y| ≤ w n * dn n x y :=
          mul_le_mul_of_nonneg_left (le_ciSup (hdn_bdd n x y) u) (hw_pos n).le
        have h2 : w n * dn n x y ≤ d x y :=
          (hd_summ x y).le_tsum n fun k _ => mul_nonneg (hw_pos k).le (hdn_nonneg k x y)
        exact h1.trans h2
      have habs : |f n u x - f n u y| < f n u x := by
        have hlt : w n * |f n u x - f n u y| < w n * f n u x := hterm.trans_lt hy
        exact lt_of_mul_lt_mul_left hlt (hw_pos n).le
      have hfy : 0 < f n u y := by
        have hsub : f n u x - f n u y < f n u x := (le_abs_self _).trans_lt habs
        linarith
      exact (hf_pos n u y).mp hfy
  have hpm : @TopologicalSpace.PseudoMetrizableSpace X pm.toUniformSpace.toTopologicalSpace :=
    @PseudoEMetricSpace.pseudoMetrizableSpace X pm.toPseudoEMetricSpace
  rwa [htop] at hpm

/-- **Nagata–Smirnov sufficiency**: every regular $T_1$ space with a $\sigma$-locally finite
basis is metrizable (Nagata 1950; Smirnov 1951). -/
theorem metrizableSpace_of_sigmaLocallyFiniteBasis
    {X : Type*} [TopologicalSpace X] [RegularSpace X] [T1Space X]
    (hB : HasSigmaLocallyFiniteBasis X) :
    TopologicalSpace.MetrizableSpace X := by
  have _ : TopologicalSpace.PseudoMetrizableSpace X :=
    pseudoMetrizableSpace_of_sigmaLocallyFiniteBasis hB
  exact PseudoMetrizableSpace.toMetrizableSpace

/-- **Nagata–Smirnov Metrization Theorem** (Nagata 1950; Smirnov 1951): a topological space is
metrizable if and only if it is regular, $T_1$, and has a $\sigma$-locally finite basis. -/
theorem nagata_smirnov_metrization (X : Type*) [TopologicalSpace X] :
    TopologicalSpace.MetrizableSpace X ↔
      RegularSpace X ∧ T1Space X ∧ HasSigmaLocallyFiniteBasis X := by
  constructor
  · intro _
    exact ⟨inferInstance, inferInstance, hasSigmaLocallyFiniteBasis_of_metrizableSpace X⟩
  · rintro ⟨_, _, hB⟩
    exact metrizableSpace_of_sigmaLocallyFiniteBasis hB

/-- **Bing Metrization Theorem** (Bing 1951): a topological space is metrizable if and only if
it is regular, $T_1$, and has a $\sigma$-discrete basis. -/
theorem bing_metrization (X : Type*) [TopologicalSpace X] :
    TopologicalSpace.MetrizableSpace X ↔
      RegularSpace X ∧ T1Space X ∧ HasSigmaDiscreteBasis X := by
  constructor
  · intro _
    exact ⟨inferInstance, inferInstance, hasSigmaDiscreteBasis_of_metrizableSpace X⟩
  · rintro ⟨_, _, hB⟩
    exact metrizableSpace_of_sigmaLocallyFiniteBasis hB.hasSigmaLocallyFiniteBasis

/-- A topological space is *locally metrizable* if every point has an open neighborhood that is
metrizable in the subspace topology. -/
def LocallyMetrizableSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, IsOpen U ∧ TopologicalSpace.MetrizableSpace U

/-- **Smirnov's Metrization Theorem** (Smirnov 1951; Munkres Theorem 42.1; Engelking Theorem
5.4.19 / 4.4.19): every paracompact Hausdorff locally metrizable space is metrizable. -/
theorem smirnov_metrization (X : Type*) [TopologicalSpace X]
    [ParacompactSpace X] [T2Space X] (hloc : LocallyMetrizableSpace X) :
    TopologicalSpace.MetrizableSpace X := by
  have _ : NormalSpace X := NormalSpace.of_paracompactSpace_r1Space
  have _ : T4Space X := ⟨⟩
  choose U hU_nhds hUo hU_metr using hloc
  have hW_exists : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ closure W ⊆ U x := by
    intro x
    obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hCU⟩ := (closed_nhds_basis x).mem_iff.mp (hU_nhds x)
    refine ⟨interior C, isOpen_interior, mem_interior_iff_mem_nhds.mpr hC_nhds, ?_⟩
    exact (closure_minimal interior_subset hC_closed).trans hCU
  choose W hWo hxW hWcl using hW_exists
  have hWcov : ⋃ x : X, W x = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨x, hxW x⟩
  obtain ⟨V, hVo, hVcov, hVlf, hVW⟩ := precise_refinement W hWo hWcov
  have hVcl : ∀ a : X, closure (V a) ⊆ U a := fun a =>
    (closure_mono (hVW a)).trans (hWcl a)
  choose C hClf hCbasis using fun a : X =>
    @hasSigmaLocallyFiniteBasis_of_metrizableSpace (U a) _ (hU_metr a)
  let push : ∀ a : X, Set (U a) → Set X := fun a S => ((↑) : U a → X) '' S ∩ V a
  let B : ℕ → Set (Set X) := fun n => ⋃ a : X, push a '' C a n
  have hB : HasSigmaLocallyFiniteBasis X := by
    refine ⟨B, ?_, ?_⟩
    · intro n x
      obtain ⟨O₀, hO₀_nhds, hO₀_fin⟩ := hVlf x
      let F : Finset X := hO₀_fin.toFinset
      have hNa : ∀ a : X, ∃ N : Set X, N ∈ 𝓝 x ∧
          (∀ hx : x ∈ closure (V a),
            {S : C a n | (((↑) : U a → X) '' (S : Set (U a)) ∩ N).Nonempty}.Finite) ∧
          (x ∉ closure (V a) → Disjoint (V a) N) := by
        intro a
        by_cases hx : x ∈ closure (V a)
        · have hxa : x ∈ U a := hVcl a hx
          obtain ⟨M, hM_nhds, hM_fin⟩ := hClf a n ⟨x, hxa⟩
          let N : Set X := ((↑) : U a → X) '' interior M
          have hN_open : IsOpen N := (hUo a).isOpenMap_subtype_val _ isOpen_interior
          have hxN : x ∈ N := ⟨⟨x, hxa⟩, mem_interior_iff_mem_nhds.mpr hM_nhds, rfl⟩
          refine ⟨N, hN_open.mem_nhds hxN, fun _ => ?_, fun hnot => (hnot hx).elim⟩
          refine hM_fin.subset ?_
          rintro S ⟨z, ⟨u, huS, rfl⟩, ⟨v, hvM, hvz⟩⟩
          have huv : u = v := Subtype.ext hvz.symm
          subst huv
          exact ⟨u, huS, interior_subset hvM⟩
        · refine ⟨(closure (V a))ᶜ, isClosed_closure.isOpen_compl.mem_nhds hx,
            fun hmem => (hx hmem).elim, fun _ => ?_⟩
          exact disjoint_compl_right.mono_left subset_closure
      choose Na hNa_nhds hNa_fin hNa_disj using hNa
      let N : Set X := O₀ ∩ ⋂ a ∈ F, Na a
      have hN_nhds : N ∈ 𝓝 x :=
        inter_mem hO₀_nhds ((biInter_finset_mem F).mpr fun a _ => hNa_nhds a)
      refine ⟨N, hN_nhds, ?_⟩
      have hfin_sets : {T : Set X | T ∈ B n ∧ (T ∩ N).Nonempty}.Finite := by
        have hsub : {T : Set X | T ∈ B n ∧ (T ∩ N).Nonempty} ⊆
            ⋃ a ∈ (F : Set X), ⋃ (hx : x ∈ closure (V a)),
              (fun S : C a n => push a (S : Set (U a))) ''
                {S : C a n | (((↑) : U a → X) '' (S : Set (U a)) ∩ Na a).Nonempty} := by
          rintro T ⟨hTB, ⟨z, hzT, hzN⟩⟩
          obtain ⟨a, S, hSC, rfl⟩ := mem_iUnion.mp hTB
          have haF : a ∈ F := by
            simp only [F, Finite.mem_toFinset, mem_ofPred_eq]
            exact ⟨z, hzT.2, hzN.1⟩
          have hzNa : z ∈ Na a := mem_iInter₂.mp hzN.2 a haF
          have hxcl : x ∈ closure (V a) := by
            by_contra hnot
            exact (hNa_disj a hnot).le_bot ⟨hzT.2, hzNa⟩
          refine mem_biUnion haF (mem_iUnion.mpr ⟨hxcl, ⟨⟨S, hSC⟩, ⟨z, hzT.1, hzNa⟩, rfl⟩⟩)
        refine (F.finite_toSet.biUnion fun a _ => ?_).subset hsub
        by_cases hx : x ∈ closure (V a)
        · simp only [hx, iUnion_true]
          exact (hNa_fin a hx).image _
        · simp [hx]
      refine Set.Finite.of_finite_image (f := fun s : B n => (s : Set X)) ?_ Subtype.val_injective.injOn
      refine hfin_sets.subset ?_
      rintro T ⟨s, hs, rfl⟩
      exact ⟨s.2, hs⟩
    · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · intro T hT
        obtain ⟨n, hTn⟩ := mem_iUnion.mp hT
        obtain ⟨a, hTa⟩ := mem_iUnion.mp hTn
        obtain ⟨S, hSC, rfl⟩ := hTa
        have hS_open : IsOpen S := (hCbasis a).isOpen (mem_iUnion.mpr ⟨n, hSC⟩)
        exact ((hUo a).isOpenMap_subtype_val _ hS_open).inter (hVo a)
      · intro x G hxG hGo
        have hx_cov : x ∈ ⋃ a, V a := by rw [hVcov]; trivial
        obtain ⟨a, hxV⟩ := mem_iUnion.mp hx_cov
        have hxU : x ∈ U a := hVcl a (subset_closure hxV)
        have hpre_open : IsOpen (((↑) : U a → X) ⁻¹' (G ∩ V a)) :=
          (hGo.inter (hVo a)).preimage continuous_subtype_val
        have hpre_mem : (⟨x, hxU⟩ : U a) ∈ ((↑) : U a → X) ⁻¹' (G ∩ V a) := ⟨hxG, hxV⟩
        obtain ⟨S, hS_mem, hxS, hS_sub⟩ :=
          (hCbasis a).mem_nhds_iff.mp (hpre_open.mem_nhds hpre_mem)
        obtain ⟨n, hSC⟩ := mem_iUnion.mp hS_mem
        refine ⟨push a S, ?_, ⟨⟨⟨x, hxU⟩, hxS, rfl⟩, hxV⟩, ?_⟩
        · exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨a, S, hSC, rfl⟩⟩
        · rintro y ⟨⟨u, huS, rfl⟩, _⟩
          exact (hS_sub huS).1
  exact metrizableSpace_of_sigmaLocallyFiniteBasis hB

/-- **Smirnov's Metrization Theorem (equivalence form)**: a topological space is metrizable
if and only if it is paracompact, Hausdorff, and locally metrizable. -/
theorem smirnov_metrization_iff (X : Type*) [TopologicalSpace X] :
    TopologicalSpace.MetrizableSpace X ↔
      ParacompactSpace X ∧ T2Space X ∧ LocallyMetrizableSpace X := by
  constructor
  · intro _
    let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
    refine ⟨inferInstance, inferInstance, fun x => ⟨univ, univ_mem, isOpen_univ, ?_⟩⟩
    exact MetrizableSpace.subtype univ
  · rintro ⟨_, _, hloc⟩
    exact smirnov_metrization X hloc

end TruthMines.Core.Topology.NagataSmirnov
