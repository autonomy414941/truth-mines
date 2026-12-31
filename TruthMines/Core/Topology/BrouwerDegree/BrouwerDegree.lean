/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TruthMines.Core.Topology.BrouwerDegree.HeinzIntegral
public import TruthMines.Core.Topology.BrouwerDegree.RegularDegree
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.TietzeExtension

/-!
# Continuous Brouwer Topological Degree and Full Axiom Suite

This module extends the smooth degree (`HeinzIntegral.lean`) to arbitrary continuous maps on the
closure of bounded open domains `Ω ⊂ EuclideanSpace ℝ (Fin n)` and establishes the complete
axiomatic theory of Brouwer topological degree, following Fonseca–Gangbo (*Degree Theory in
Analysis and Applications*, Ch. 2), Deimling (*Nonlinear Functional Analysis*, Ch. 1), and
Outerelo–Ruiz (*Mapping Degree Theory*, Ch. IV):

1. `exists_contDiff_uniform_approx`: smooth (`C^∞`) uniform approximation on compact subsets of
   `ℝⁿ` via Tietze extension (`ContinuousMap.exists_restrict_eq`) and `ContDiffBump` mollification
   (`HasCompactSupport.contDiff_convolution_left`, `ContDiffBump.dist_normed_convolution_le`).
2. `brouwerDegree`: the continuous Brouwer degree `brouwerDegree f Ω y : ℤ`, well-defined and
   agreeing with `smoothDegree` and `regularDegree`.
3. **Full Axiom Suite**:
   - Normalization (`brouwerDegree_id_of_mem`, `brouwerDegree_id_of_not_mem`, `brouwerDegree_empty`)
   - Existence / Kronecker (`exists_eq_of_brouwerDegree_ne_zero`)
   - Domain Additivity (`brouwerDegree_additivity`)
   - Excision (`brouwerDegree_excision`)
   - Homotopy Invariance (`brouwerDegree_homotopy`)
   - Boundary Dependence (`brouwerDegree_eq_of_eqOn_frontier`)
   - Local Constancy on Connected Components (`brouwerDegree_eq_of_isPreconnected`)
   - Uniform Perturbation Stability (`brouwerDegree_eq_of_norm_sub_lt`, `brouwerDegree_eq_of_lt_infDist`)
   - Linear Map Formula (`brouwerDegree_continuousLinearMap`)
-/

set_option autoImplicit false

open Bornology MeasureTheory Metric Set
open scoped Classical _root_.Topology

@[expose] public section

namespace TruthMines.Core.Topology.BrouwerDegree

/-! ### Smooth Uniform Approximation on Compact Sets -/

/-- **Smooth Uniform Approximation on Compact Sets**:
For any compact `K ⊂ ℝⁿ`, any `f : ℝⁿ → ℝⁿ` continuous on `K`, and any `ε > 0`, there exists a
globally smooth (`C^∞`) map `g : ℝⁿ → ℝⁿ` such that `∀ x ∈ K, ‖g x - f x‖ < ε`.
Proved via Tietze extension (`ContinuousMap.exists_restrict_eq`) and `ContDiffBump` convolution. -/
theorem exists_contDiff_uniform_approx {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ x ∈ K, ‖g x - f x‖ < ε := by
  -- Step 1: extend `f` from compact (hence closed) `K` to globally continuous `f_ext` via Tietze
  have hcoord_ext : ∀ i : Fin n, ∃ fi : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous fi ∧ ∀ x ∈ K, fi x = f x i := by
    intro i
    let fK : C(K, ℝ) :=
      ⟨fun x => f x.1 i, (EuclideanSpace.proj i).continuous.comp hf.domRestrict⟩
    obtain ⟨gC, hgC⟩ := fK.exists_restrict_eq hK.isClosed
    refine ⟨gC, gC.continuous, fun x hx => ?_⟩
    have h1 := congr_fun (congr_arg DFunLike.coe hgC) ⟨x, hx⟩
    exact h1
  choose f_coord hf_coord_cont hf_coord_eq using hcoord_ext
  let f_ext : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => WithLp.toLp 2 (fun i => f_coord i x)
  have hf_ext_cont : Continuous f_ext :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi hf_coord_cont)
  have hf_ext_eq : EqOn f_ext f K := fun x hx => by
    ext i; exact hf_coord_eq i x hx
  -- Step 2: uniform continuity of `f_ext` on a compact ball containing the 1-neighborhood of `K`
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0 + 1
  have hK_sub_R : K ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (by dsimp [R]; linarith [le_max_left R₀ 0]))
  have huc : UniformContinuousOn f_ext (Metric.closedBall 0 (R + 1)) :=
    (isCompact_closedBall 0 (R + 1)).uniformContinuousOn_of_continuous hf_ext_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc (ε / 2) (half_pos hε)
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos zero_lt_one
  -- Step 3: mollify `f_ext` with a normalized `ContDiffBump` of outer radius `δ`
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    convolution (φ.normed volume) f_ext (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
      φ.contDiff_normed hf_ext_cont.locallyIntegrable
  refine ⟨g, hg_cd, fun x hxK => ?_⟩
  have hx_mem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1) :=
    (Metric.closedBall_subset_closedBall (by linarith)) (hK_sub_R hxK)
  have hball_close : ∀ z ∈ Metric.ball x φ.rOut, dist (f_ext z) (f_ext x) ≤ ε / 2 := by
    intro z hz
    have hzx : dist z x < δ := by simpa [φ] using mem_ball.mp hz
    have hz_mem : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1) := by
      rw [mem_closedBall]
      have hxR : dist x 0 ≤ R := mem_closedBall.mp (hK_sub_R hxK)
      calc dist z 0 ≤ dist z x + dist x 0 := dist_triangle z x 0
        _ ≤ δ + R := by linarith
        _ ≤ R + 1 := by linarith [min_le_right δ₀ 1]
    exact (hδ₀ z hz_mem x hx_mem (lt_of_lt_of_le hzx (min_le_left _ _))).le
  have hdist : dist (g x) (f_ext x) ≤ ε / 2 :=
    φ.dist_normed_convolution_le hf_ext_cont.aestronglyMeasurable hball_close
  rw [← dist_eq_norm, ← hf_ext_eq hxK]
  linarith

/-! ### Continuous Brouwer Degree Definition and Well-Definedness -/

/-- Positive lower bound on `‖f x - y‖` over a compact set `K` avoiding `y`. -/
private lemma exists_pos_le_norm_sub_of_compact {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn f K) (hy : y ∉ f '' K) :
    ∃ ε > 0, ∀ x ∈ K, ε ≤ ‖f x - y‖ := by
  by_cases hKne : K.Nonempty
  · have hcont : ContinuousOn (fun x => ‖f x - y‖) K :=
      (hf.sub continuousOn_const).norm
    obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK.exists_isMinOn hKne hcont
    have hpos : 0 < ‖f x₀ - y‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      intro hEq
      exact hy ⟨x₀, hx₀K, hEq⟩
    exact ⟨‖f x₀ - y‖, hpos, fun x hx => hx₀_min hx⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨1, zero_lt_one, fun _ h => absurd h (notMem_empty _)⟩

/-- **Continuous Brouwer Topological Degree** `brouwerDegree f Ω y : ℤ`:
For a bounded open domain `Ω ⊂ ℝⁿ`, a continuous map `f` on `closure Ω`, and a target
`y ∉ f '' frontier Ω`, `brouwerDegree f Ω y` is the common `smoothDegree g Ω y` of all smooth
maps `g` satisfying `‖g x - f x‖ < ‖f x - y‖` on `frontier Ω`. -/
noncomputable def brouwerDegree {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : ℤ :=
  if h : ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ x ∈ frontier Ω, ‖g x - f x‖ < ‖f x - y‖
  then smoothDegree h.choose Ω y
  else 0

/-- Helper: any two `C²` maps within strict boundary tolerance `‖gᵢ x - f x‖ < ‖f x - y‖`
have the same `smoothDegree` (by linear homotopy invariance). -/
private lemma smoothDegree_eq_of_norm_sub_lt_aux {n : ℕ}
    {f g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hg₁_cont : ContinuousOn g₁ (closure Ω)) (hg₂_cont : ContinuousOn g₂ (closure Ω))
    (hg₁_diff : ContDiffOn ℝ 2 g₁ Ω) (hg₂_diff : ContDiffOn ℝ 2 g₂ Ω)
    (h₁ : ∀ x ∈ frontier Ω, ‖g₁ x - f x‖ < ‖f x - y‖)
    (h₂ : ∀ x ∈ frontier Ω, ‖g₂ x - f x‖ < ‖f x - y‖) :
    smoothDegree g₁ Ω y = smoothDegree g₂ Ω y := by
  refine smoothDegree_linear_homotopy hΩ_open hΩ_bdd hg₁_cont hg₂_cont hg₁_diff hg₂_diff ?_
  intro t ht
  rintro ⟨x, hxfr, hEq⟩
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  have ht0 : 0 ≤ t := ht.1
  have hcomb : ((1 - t) • g₁ x + t • g₂ x) - f x =
      (1 - t) • (g₁ x - f x) + t • (g₂ x - f x) := by
    rw [smul_sub, smul_sub]
    have hf_split : (1 - t) • f x + t • f x = f x := by
      rw [← add_smul, sub_add_cancel, one_smul]
    calc (1 - t) • g₁ x + t • g₂ x - f x
        = (1 - t) • g₁ x + t • g₂ x - ((1 - t) • f x + t • f x) := by rw [hf_split]
      _ = (1 - t) • g₁ x - (1 - t) • f x + (t • g₂ x - t • f x) := by abel
  have hlt : ‖((1 - t) • g₁ x + t • g₂ x) - f x‖ < ‖f x - y‖ := by
    rw [hcomb]
    calc ‖(1 - t) • (g₁ x - f x) + t • (g₂ x - f x)‖
        ≤ ‖(1 - t) • (g₁ x - f x)‖ + ‖t • (g₂ x - f x)‖ := norm_add_le _ _
      _ = (1 - t) * ‖g₁ x - f x‖ + t * ‖g₂ x - f x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1t, abs_of_nonneg ht0]
      _ < (1 - t) * ‖f x - y‖ + t * ‖f x - y‖ := by
          rcases eq_or_lt_of_le ht0 with rfl | ht_pos
          · simp [h₁ x hxfr]
          · have hterm1 : (1 - t) * ‖g₁ x - f x‖ ≤ (1 - t) * ‖f x - y‖ :=
              mul_le_mul_of_nonneg_left (h₁ x hxfr).le h1t
            have hterm2 : t * ‖g₂ x - f x‖ < t * ‖f x - y‖ :=
              mul_lt_mul_of_pos_left (h₂ x hxfr) ht_pos
            linarith
      _ = ‖f x - y‖ := by ring
  dsimp only at hEq
  rw [hEq, norm_sub_rev] at hlt
  exact lt_irrefl _ hlt

/-- **Characterization of `brouwerDegree` via Any Close `C²` Map**:
For bounded open `Ω`, `f` continuous on `closure Ω`, `y ∉ f '' frontier Ω`, and ANY map
`g ∈ C(closure Ω) ∩ C²(Ω)` satisfying `‖g x - f x‖ < ‖f x - y‖` on `frontier Ω`,
`brouwerDegree f Ω y = smoothDegree g Ω y`. -/
theorem brouwerDegree_eq_smoothDegree_of_norm_sub_lt {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hy_bdry : y ∉ f '' frontier Ω)
    (hg_cont : ContinuousOn g (closure Ω))
    (hg_diff : ContDiffOn ℝ 2 g Ω)
    (hclose : ∀ x ∈ frontier Ω, ‖g x - f x‖ < ‖f x - y‖) :
    brouwerDegree f Ω y = smoothDegree g Ω y := by
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨ε, hε_pos, hε_le⟩ :=
    exists_pos_le_norm_sub_of_compact hfr_comp (hf_cont.mono frontier_subset_closure) hy_bdry
  obtain ⟨g₀, hg₀_cd, hg₀_approx⟩ :=
    exists_contDiff_uniform_approx hΩ_bdd.isCompact_closure hf_cont hε_pos
  have hex : ∃ h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ (⊤ : ℕ∞) h ∧ ∀ x ∈ frontier Ω, ‖h x - f x‖ < ‖f x - y‖ :=
    ⟨g₀, hg₀_cd, fun x hx =>
      lt_of_lt_of_le (hg₀_approx x (frontier_subset_closure hx)) (hε_le x hx)⟩
  have hdef : brouwerDegree f Ω y = smoothDegree hex.choose Ω y := by
    simp [brouwerDegree, hex]
  rw [hdef]
  obtain ⟨hch_cd, hch_close⟩ := hex.choose_spec
  exact smoothDegree_eq_of_norm_sub_lt_aux hΩ_open hΩ_bdd
    hch_cd.continuous.continuousOn hg_cont
    (hch_cd.of_le (by simp)).contDiffOn hg_diff hch_close hclose

/-- Consistency with `smoothDegree`: if `f ∈ C(closure Ω) ∩ C²(Ω)` and `y ∉ f '' frontier Ω`,
then `brouwerDegree f Ω y = smoothDegree f Ω y`. -/
theorem brouwerDegree_eq_smoothDegree {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hf_diff : ContDiffOn ℝ 2 f Ω)
    (hy_bdry : y ∉ f '' frontier Ω) :
    brouwerDegree f Ω y = smoothDegree f Ω y := by
  refine brouwerDegree_eq_smoothDegree_of_norm_sub_lt hΩ_open hΩ_bdd hf_cont hy_bdry
    hf_cont hf_diff fun x hx => ?_
  rw [sub_self, norm_zero, norm_pos_iff, sub_ne_zero]
  intro hEq
  exact hy_bdry ⟨x, hx, hEq⟩

/-- Consistency with `regularDegree`: if `f ∈ C(closure Ω) ∩ C²(Ω)` and `y ∉ f '' frontier Ω`
is a regular value of `f` on `Ω`, then `brouwerDegree f Ω y = regularDegree f Ω y`. -/
theorem brouwerDegree_eq_regularDegree {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hf_diff : ContDiffOn ℝ 2 f Ω)
    (hy_bdry : y ∉ f '' frontier Ω)
    (hy_reg : IsRegularValue f Ω y) :
    brouwerDegree f Ω y = regularDegree f Ω y := by
  rw [brouwerDegree_eq_smoothDegree hΩ_open hΩ_bdd hf_cont hf_diff hy_bdry,
    smoothDegree_eq_regularDegree hΩ_open hΩ_bdd hf_cont hf_diff hy_bdry hy_reg]

/-! ### Full Axiom Suite of Brouwer Degree -/

/-- **Axiom 8 (Uniform Perturbation Stability)**:
If `‖g x - f x‖ < ‖f x - y‖` for every `x ∈ frontier Ω`, then
`brouwerDegree f Ω y = brouwerDegree g Ω y`. -/
theorem brouwerDegree_eq_of_norm_sub_lt {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g (closure Ω))
    (hy_bdry : y ∉ f '' frontier Ω)
    (hclose : ∀ x ∈ frontier Ω, ‖g x - f x‖ < ‖f x - y‖) :
    brouwerDegree f Ω y = brouwerDegree g Ω y := by
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- Strict positive margin `ε := min_{x ∈ frontier Ω} (‖f x - y‖ - ‖g x - f x‖)`
  have hex_margin : ∃ ε > 0, ∀ x ∈ frontier Ω, ε ≤ ‖f x - y‖ - ‖g x - f x‖ := by
    by_cases hne : (frontier Ω).Nonempty
    · have hcont : ContinuousOn (fun x => ‖f x - y‖ - ‖g x - f x‖) (frontier Ω) :=
        ((hf_cont.mono frontier_subset_closure).sub continuousOn_const).norm.sub
          ((hg_cont.mono frontier_subset_closure).sub
            (hf_cont.mono frontier_subset_closure)).norm
      obtain ⟨x₀, hx₀, hx₀_min⟩ := hfr_comp.exists_isMinOn hne hcont
      exact ⟨‖f x₀ - y‖ - ‖g x₀ - f x₀‖, sub_pos.mpr (hclose x₀ hx₀), fun x hx => hx₀_min hx⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun x hx => absurd (hne ▸ hx) (notMem_empty _)⟩
  obtain ⟨ε, hε_pos, hε_le⟩ := hex_margin
  have hy_g_bdry : y ∉ g '' frontier Ω := by
    rintro ⟨x, hx, hgx⟩
    have h1 := hclose x hx
    rw [hgx, norm_sub_rev] at h1
    exact lt_irrefl _ h1
  obtain ⟨h, hh_cd, hh_approx⟩ :=
    exists_contDiff_uniform_approx hΩ_bdd.isCompact_closure hg_cont hε_pos
  have hh_f : ∀ x ∈ frontier Ω, ‖h x - f x‖ < ‖f x - y‖ := by
    intro x hx
    have h1 : ‖h x - g x‖ < ε := hh_approx x (frontier_subset_closure hx)
    have h2 : ε ≤ ‖f x - y‖ - ‖g x - f x‖ := hε_le x hx
    have htri : ‖h x - f x‖ ≤ ‖h x - g x‖ + ‖g x - f x‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (h x - g x) (g x - f x)
    linarith
  have hh_g : ∀ x ∈ frontier Ω, ‖h x - g x‖ < ‖g x - y‖ := by
    intro x hx
    have h1 : ‖h x - g x‖ < ε := hh_approx x (frontier_subset_closure hx)
    have h2 : ε ≤ ‖f x - y‖ - ‖g x - f x‖ := hε_le x hx
    have htri : ‖f x - y‖ ≤ ‖f x - g x‖ + ‖g x - y‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (f x - g x) (g x - y)
    rw [norm_sub_rev (f x) (g x)] at htri
    linarith
  rw [brouwerDegree_eq_smoothDegree_of_norm_sub_lt hΩ_open hΩ_bdd hf_cont hy_bdry
      hh_cd.continuous.continuousOn (hh_cd.of_le (by simp)).contDiffOn hh_f,
    brouwerDegree_eq_smoothDegree_of_norm_sub_lt hΩ_open hΩ_bdd hg_cont hy_g_bdry
      hh_cd.continuous.continuousOn (hh_cd.of_le (by simp)).contDiffOn hh_g]

/-- **Axiom 8b (Uniform Perturbation Stability via `Metric.infDist`)**:
If `(frontier Ω).Nonempty` and `∀ x ∈ frontier Ω, ‖g x - f x‖ < Metric.infDist y (f '' frontier Ω)`,
then `brouwerDegree f Ω y = brouwerDegree g Ω y`. -/
theorem brouwerDegree_eq_of_lt_infDist {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g (closure Ω))
    (hy_bdry : y ∉ f '' frontier Ω)
    (hclose : ∀ x ∈ frontier Ω, ‖g x - f x‖ < Metric.infDist y (f '' frontier Ω)) :
    brouwerDegree f Ω y = brouwerDegree g Ω y := by
  refine brouwerDegree_eq_of_norm_sub_lt hΩ_open hΩ_bdd hf_cont hg_cont hy_bdry fun x hx => ?_
  have hle : Metric.infDist y (f '' frontier Ω) ≤ ‖f x - y‖ := by
    have h1 : Metric.infDist y (f '' frontier Ω) ≤ dist y (f x) :=
      Metric.infDist_le_dist_of_mem ⟨x, hx, rfl⟩
    rwa [dist_comm, dist_eq_norm] at h1
  exact lt_of_lt_of_le (hclose x hx) hle

/-- **Axiom 6 (Boundary Dependence)**:
If `EqOn f g (frontier Ω)`, then `brouwerDegree f Ω y = brouwerDegree g Ω y`. -/
theorem brouwerDegree_eq_of_eqOn_frontier {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g (closure Ω))
    (hy_bdry : y ∉ f '' frontier Ω)
    (heq : EqOn f g (frontier Ω)) :
    brouwerDegree f Ω y = brouwerDegree g Ω y := by
  refine brouwerDegree_eq_of_norm_sub_lt hΩ_open hΩ_bdd hf_cont hg_cont hy_bdry fun x hx => ?_
  rw [← heq hx, sub_self, norm_zero, norm_pos_iff, sub_ne_zero]
  intro hEq
  exact hy_bdry ⟨x, hx, hEq⟩

/-- **Axiom 1a (Normalization — Interior Point)**:
If `Ω` is bounded and open and `y ∈ Ω`, then `brouwerDegree id Ω y = 1`. -/
theorem brouwerDegree_id_of_mem {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω) (hy : y ∈ Ω) :
    brouwerDegree id Ω y = 1 := by
  have hy_bdry : y ∉ id '' frontier Ω := by
    simp only [image_id]
    intro hfr
    have hnot : y ∉ interior Ω := hfr.2
    rw [hΩ_open.interior_eq] at hnot
    exact hnot hy
  have hy_reg : IsRegularValue id Ω y := by
    intro x _ _
    rw [fderiv_id]
    change LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) ≠ 0
    rw [LinearMap.det_id]
    exact one_ne_zero
  rw [brouwerDegree_eq_regularDegree hΩ_open hΩ_bdd continuousOn_id contDiffOn_id hy_bdry hy_reg,
    regularDegree_id_of_mem hy]

/-- **Axiom 1b (Normalization — Exterior Point)**:
If `Ω` is bounded and open and `y ∉ closure Ω`, then `brouwerDegree id Ω y = 0`. -/
theorem brouwerDegree_id_of_not_mem {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω) (hy : y ∉ closure Ω) :
    brouwerDegree id Ω y = 0 := by
  have hy_bdry : y ∉ id '' frontier Ω := by
    simp only [image_id]
    exact fun h => hy (frontier_subset_closure h)
  have hy_reg : IsRegularValue id Ω y := fun x hx hEq =>
    absurd (hEq ▸ subset_closure hx) hy
  rw [brouwerDegree_eq_regularDegree hΩ_open hΩ_bdd continuousOn_id contDiffOn_id hy_bdry hy_reg,
    regularDegree_id_of_not_mem (fun h => hy (subset_closure h))]

/-- **Axiom 1c (Empty Domain)**:
`brouwerDegree f ∅ y = 0` for every `f` and `y`. -/
theorem brouwerDegree_empty {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    brouwerDegree f ∅ y = 0 := by
  have h1 : brouwerDegree f ∅ y = smoothDegree (fun _ => 0) ∅ y :=
    brouwerDegree_eq_smoothDegree_of_norm_sub_lt isOpen_empty isBounded_empty
      (by simp) (by simp) (by simp) (by simp) (by simp)
  rw [h1, smoothDegree_eq_regularDegree isOpen_empty isBounded_empty
      (by simp) (by simp) (by simp) (fun _ h => absurd h (notMem_empty _))]
  exact regularDegree_eq_zero_of_not_mem_image (by simp)

/-- **Axiom 9 (Linear Map Formula)**:
For an invertible continuous linear map `A : ℝⁿ →L[ℝ] ℝⁿ` (`A.det ≠ 0`) and `y ∈ A '' Ω`
(in particular `y = 0` when `0 ∈ Ω`), `brouwerDegree A Ω y = detSign A`. -/
theorem brouwerDegree_continuousLinearMap {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : A.det ≠ 0)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hy : y ∈ A '' Ω) :
    brouwerDegree A Ω y = detSign A := by
  have hA_inj : Function.Injective A := by
    let eL := LinearMap.equivOfIsUnitDet (f := (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _))
      (isUnit_iff_ne_zero.mpr hA)
    intro u v huv
    have h1 : eL u = eL v := by
      rw [LinearMap.equivOfIsUnitDet_apply, LinearMap.equivOfIsUnitDet_apply]
      exact huv
    exact eL.injective h1
  have hy_bdry : y ∉ A '' frontier Ω := by
    obtain ⟨x₀, hx₀Ω, rfl⟩ := hy
    rintro ⟨x, hxfr, hEq⟩
    have hx_eq : x = x₀ := hA_inj hEq
    subst hx_eq
    have hnot : x ∉ interior Ω := hxfr.2
    rw [hΩ_open.interior_eq] at hnot
    exact hnot hx₀Ω
  have hy_reg : IsRegularValue A Ω y := by
    intro x _ _
    rw [ContinuousLinearMap.fderiv]
    exact hA
  rw [brouwerDegree_eq_regularDegree hΩ_open hΩ_bdd A.continuous.continuousOn
      A.contDiff.contDiffOn hy_bdry hy_reg,
    regularDegree_continuousLinearMap A hA hy]

/-- **Axiom 2 (Existence / Kronecker Theorem)**:
If `brouwerDegree f Ω y ≠ 0`, then there exists `x ∈ Ω` such that `f x = y`. -/
theorem exists_eq_of_brouwerDegree_ne_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hy_bdry : y ∉ f '' frontier Ω)
    (hdeg : brouwerDegree f Ω y ≠ 0) :
    ∃ x ∈ Ω, f x = y := by
  by_contra hno
  push Not at hno
  have hy_not_cl : y ∉ f '' closure Ω := by
    rintro ⟨x, hxcl, hfx⟩
    by_cases hxΩ : x ∈ Ω
    · exact hno x hxΩ hfx
    · apply hy_bdry
      refine ⟨x, ?_, hfx⟩
      rw [frontier_eq_closure_inter_closure]
      exact ⟨hxcl, subset_closure hxΩ⟩
  obtain ⟨ε, hε_pos, hε_le⟩ :=
    exists_pos_le_norm_sub_of_compact hΩ_bdd.isCompact_closure hf_cont hy_not_cl
  obtain ⟨g, hg_cd, hg_approx⟩ :=
    exists_contDiff_uniform_approx hΩ_bdd.isCompact_closure hf_cont hε_pos
  have hg_close : ∀ x ∈ frontier Ω, ‖g x - f x‖ < ‖f x - y‖ := fun x hx =>
    lt_of_lt_of_le (hg_approx x (frontier_subset_closure hx)) (hε_le x (frontier_subset_closure hx))
  have hy_not_g : y ∉ g '' closure Ω := by
    rintro ⟨x, hxcl, hgx⟩
    have h1 := hg_approx x hxcl
    have h2 := hε_le x hxcl
    rw [hgx, norm_sub_rev] at h1
    linarith
  have hy_g_bdry : y ∉ g '' frontier Ω := fun h =>
    hy_not_g (image_mono frontier_subset_closure h)
  have hy_g_reg : IsRegularValue g Ω y := fun x hxΩ hgx =>
    absurd ⟨x, subset_closure hxΩ, hgx⟩ hy_not_g
  have hdeg0 : brouwerDegree f Ω y = 0 := by
    rw [brouwerDegree_eq_smoothDegree_of_norm_sub_lt hΩ_open hΩ_bdd hf_cont hy_bdry
        hg_cd.continuous.continuousOn (hg_cd.of_le (by simp)).contDiffOn hg_close,
      smoothDegree_eq_regularDegree hΩ_open hΩ_bdd hg_cd.continuous.continuousOn
        (hg_cd.of_le (by simp)).contDiffOn hy_g_bdry hy_g_reg,
      regularDegree_eq_zero_of_not_mem_image fun h => hy_not_g (image_mono subset_closure h)]
  exact hdeg hdeg0

/-- **Axiom 3 (Domain Additivity)**:
If `Ω₁, Ω₂ ⊆ Ω` are disjoint open subsets of a bounded open set `Ω`, `f` is continuous on
`closure Ω`, and `y ∉ f '' (closure Ω \ (Ω₁ ∪ Ω₂))`, then
`brouwerDegree f Ω y = brouwerDegree f Ω₁ y + brouwerDegree f Ω₂ y`. -/
theorem brouwerDegree_additivity {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hΩ₁_open : IsOpen Ω₁) (hΩ₂_open : IsOpen Ω₂)
    (hΩ₁_sub : Ω₁ ⊆ Ω) (hΩ₂_sub : Ω₂ ⊆ Ω)
    (hdisj : Disjoint Ω₁ Ω₂)
    (hf_cont : ContinuousOn f (closure Ω))
    (hy_not : y ∉ f '' (closure Ω \ (Ω₁ ∪ Ω₂))) :
    brouwerDegree f Ω y = brouwerDegree f Ω₁ y + brouwerDegree f Ω₂ y := by
  set K := closure Ω \ (Ω₁ ∪ Ω₂)
  have hK_comp : IsCompact K := hΩ_bdd.isCompact_closure.diff (hΩ₁_open.union hΩ₂_open)
  have hfr_sub : frontier Ω ⊆ K := by
    intro x hx
    refine ⟨frontier_subset_closure hx, ?_⟩
    rintro (h1 | h2)
    · exact (hΩ_open.interior_eq ▸ hx.2) (hΩ₁_sub h1)
    · exact (hΩ_open.interior_eq ▸ hx.2) (hΩ₂_sub h2)
  have hfr₁_sub : frontier Ω₁ ⊆ K := by
    intro x hx
    refine ⟨closure_mono hΩ₁_sub (frontier_subset_closure hx), ?_⟩
    rintro (h1 | h2)
    · exact (hΩ₁_open.interior_eq ▸ hx.2) h1
    · have hnot : x ∉ closure Ω₁ := by
        intro hxcl
        obtain ⟨z, hz2, hz1⟩ := mem_closure_iff.mp hxcl Ω₂ hΩ₂_open h2
        exact Set.disjoint_left.mp hdisj hz1 hz2
      exact hnot (frontier_subset_closure hx)
  have hfr₂_sub : frontier Ω₂ ⊆ K := by
    intro x hx
    refine ⟨closure_mono hΩ₂_sub (frontier_subset_closure hx), ?_⟩
    rintro (h1 | h2)
    · have hnot : x ∉ closure Ω₂ := by
        intro hxcl
        obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp hxcl Ω₁ hΩ₁_open h1
        exact Set.disjoint_left.mp hdisj hz1 hz2
      exact hnot (frontier_subset_closure hx)
    · exact (hΩ₂_open.interior_eq ▸ hx.2) h2
  have hy_fr : y ∉ f '' frontier Ω := fun h => hy_not (image_mono hfr_sub h)
  have hy_fr₁ : y ∉ f '' frontier Ω₁ := fun h => hy_not (image_mono hfr₁_sub h)
  have hy_fr₂ : y ∉ f '' frontier Ω₂ := fun h => hy_not (image_mono hfr₂_sub h)
  obtain ⟨ε, hε_pos, hε_le⟩ :=
    exists_pos_le_norm_sub_of_compact hK_comp (hf_cont.mono sdiff_subset) hy_not
  obtain ⟨g, hg_cd, hg_approx⟩ :=
    exists_contDiff_uniform_approx hΩ_bdd.isCompact_closure hf_cont (half_pos hε_pos)
  have hg_close_K : ∀ x ∈ K, ‖g x - f x‖ < ‖f x - y‖ := fun x hx =>
    lt_of_lt_of_le (hg_approx x hx.1) (by linarith [hε_le x hx])
  have hdisj_gK : Disjoint (Metric.ball y (ε / 2)) (g '' K) := by
    rw [Set.disjoint_left]
    rintro z hz ⟨x, hxK, rfl⟩
    have h1 : ‖g x - y‖ < ε / 2 := by simpa [mem_ball, dist_eq_norm] using hz
    have h2 : ‖g x - f x‖ < ε / 2 := hg_approx x hxK.1
    have h3 : ε ≤ ‖f x - y‖ := hε_le x hxK
    have htri : ‖f x - y‖ ≤ ‖f x - g x‖ + ‖g x - y‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (f x - g x) (g x - y)
    rw [norm_sub_rev (f x) (g x)] at htri
    linarith
  have hΩ₁_bdd : IsBounded Ω₁ := hΩ_bdd.subset hΩ₁_sub
  have hΩ₂_bdd : IsBounded Ω₂ := hΩ_bdd.subset hΩ₂_sub
  -- Replace `brouwerDegree f` with `smoothDegree g` on `Ω`, `Ω₁`, `Ω₂`
  rw [brouwerDegree_eq_smoothDegree_of_norm_sub_lt hΩ_open hΩ_bdd hf_cont hy_fr
      hg_cd.continuous.continuousOn (hg_cd.of_le (by simp)).contDiffOn
      (fun x hx => hg_close_K x (hfr_sub hx)),
    brouwerDegree_eq_smoothDegree_of_norm_sub_lt hΩ₁_open hΩ₁_bdd
      (hf_cont.mono (closure_mono hΩ₁_sub)) hy_fr₁
      hg_cd.continuous.continuousOn (hg_cd.of_le (by simp)).contDiffOn
      (fun x hx => hg_close_K x (hfr₁_sub hx)),
    brouwerDegree_eq_smoothDegree_of_norm_sub_lt hΩ₂_open hΩ₂_bdd
      (hf_cont.mono (closure_mono hΩ₂_sub)) hy_fr₂
      hg_cd.continuous.continuousOn (hg_cd.of_le (by simp)).contDiffOn
      (fun x hx => hg_close_K x (hfr₂_sub hx))]
  -- Pick a single smooth normalized bump `ρ` supported in `ball 0 (ε / 2)`
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    ⟨ε / 8, ε / 4, by positivity, by linarith⟩
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := b.normed volume
  have hρ_supp : tsupport ρ ⊆ Metric.ball 0 (ε / 2) := by
    rw [b.tsupport_normed_eq]; exact Metric.closedBall_subset_ball (by dsimp [b]; linarith)
  have hdeg_Ω := smoothDegree_eq_heinzIntegral hΩ_open hΩ_bdd hg_cd.continuous.continuousOn
    (hg_cd.of_le (by simp)).contDiffOn (half_pos hε_pos)
    (hdisj_gK.mono_right (image_mono hfr_sub)) b.contDiff_normed hρ_supp b.integral_normed
  have hdeg_Ω₁ := smoothDegree_eq_heinzIntegral hΩ₁_open hΩ₁_bdd hg_cd.continuous.continuousOn
    (hg_cd.of_le (by simp)).contDiffOn (half_pos hε_pos)
    (hdisj_gK.mono_right (image_mono hfr₁_sub)) b.contDiff_normed hρ_supp b.integral_normed
  have hdeg_Ω₂ := smoothDegree_eq_heinzIntegral hΩ₂_open hΩ₂_bdd hg_cd.continuous.continuousOn
    (hg_cd.of_le (by simp)).contDiffOn (half_pos hε_pos)
    (hdisj_gK.mono_right (image_mono hfr₂_sub)) b.contDiff_normed hρ_supp b.integral_normed
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [hdeg_Ω, hdeg_Ω₁, hdeg_Ω₂, heinzIntegral, heinzIntegral, heinzIntegral]
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun x => ρ (g x - y) * (fderiv ℝ g x).det
  have hF_cont : Continuous F := by
    refine (b.continuous_normed.comp (hg_cd.continuous.sub continuous_const)).mul ?_
    exact ContinuousLinearMap.continuous_det.comp (hg_cd.continuous_fderiv (by simp))
  have hF_int₁ : IntegrableOn F Ω₁ :=
    (hF_cont.continuousOn.integrableOn_compact hΩ₁_bdd.isCompact_closure).mono_set subset_closure
  have hF_int₂ : IntegrableOn F Ω₂ :=
    (hF_cont.continuousOn.integrableOn_compact hΩ₂_bdd.isCompact_closure).mono_set subset_closure
  have hF_zero_diff : ∀ x ∈ Ω \ (Ω₁ ∪ Ω₂), F x = 0 := by
    intro x ⟨hxΩ, hx12⟩
    have hxK : x ∈ K := ⟨subset_closure hxΩ, hx12⟩
    have hnot_ball : g x - y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ε / 2) := by
      intro hmem
      have hgy : g x ∈ Metric.ball y (ε / 2) := by simpa [mem_ball, dist_eq_norm] using hmem
      exact Set.disjoint_left.mp hdisj_gK hgy ⟨x, hxK, rfl⟩
    have hnot_tsupp : g x - y ∉ tsupport ρ := fun h => hnot_ball (hρ_supp h)
    simp [F, image_eq_zero_of_notMem_tsupport hnot_tsupp]
  calc ∫ x in Ω, F x
      = ∫ x in Ω₁ ∪ Ω₂, F x :=
        setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ_open.measurableSet.nullMeasurableSet
          (union_subset hΩ₁_sub hΩ₂_sub) (Filter.Eventually.of_forall hF_zero_diff)
    _ = (∫ x in Ω₁, F x) + ∫ x in Ω₂, F x :=
        setIntegral_union hdisj hΩ₂_open.measurableSet hF_int₁ hF_int₂

/-- **Axiom 4 (Excision)**:
If `K ⊆ closure Ω` is closed and `y ∉ f '' K`, then
`brouwerDegree f (Ω \ K) y = brouwerDegree f Ω y`. -/
theorem brouwerDegree_excision {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω K : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hK_closed : IsClosed K)
    (hf_cont : ContinuousOn f (closure Ω))
    (hy_bdry : y ∉ f '' frontier Ω)
    (hy_K : y ∉ f '' K) :
    brouwerDegree f (Ω \ K) y = brouwerDegree f Ω y := by
  have hy_not : y ∉ f '' (closure Ω \ ((Ω \ K) ∪ ∅)) := by
    rintro ⟨x, ⟨hxcl, hxnot⟩, hfx⟩
    simp only [union_empty, mem_sdiff, not_and, not_not] at hxnot
    by_cases hxΩ : x ∈ Ω
    · exact hy_K ⟨x, hxnot hxΩ, hfx⟩
    · apply hy_bdry
      refine ⟨x, ?_, hfx⟩
      rw [frontier_eq_closure_inter_closure]
      exact ⟨hxcl, subset_closure hxΩ⟩
  have hadd := brouwerDegree_additivity hΩ_open hΩ_bdd (hΩ_open.sdiff hK_closed) isOpen_empty
    sdiff_subset (empty_subset _) (disjoint_empty _) hf_cont hy_not
  rw [brouwerDegree_empty, add_zero] at hadd
  exact hadd.symm

/-- **Axiom 5 (Continuous Homotopy Invariance)**:
If `H : ℝ × ℝⁿ → ℝⁿ` is continuous on `[0, 1] × closure Ω` and
`∀ t ∈ [0, 1], y ∉ H(t, ·) '' frontier Ω`, then
`brouwerDegree (fun x => H (0, x)) Ω y = brouwerDegree (fun x => H (1, x)) Ω y`. -/
theorem brouwerDegree_homotopy {n : ℕ}
    {H : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω))
    (hH_bdry : ∀ t ∈ Icc (0 : ℝ) 1, y ∉ (fun x => H (t, x)) '' frontier Ω) :
    brouwerDegree (fun x => H (0, x)) Ω y = brouwerDegree (fun x => H (1, x)) Ω y := by
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have huc : UniformContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
    (isCompact_Icc.prod hΩ_bdd.isCompact_closure).uniformContinuousOn_of_continuous hH_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  let d : ℝ → ℤ := fun t => brouwerDegree (fun x => H (t, x)) Ω y
  -- Show `d` is locally constant on `Icc 0 1`
  have hloc : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < η → d t = d t₀ := by
    intro t₀ ht₀
    have hslice₀ : ContinuousOn (fun x => H (t₀, x)) (closure Ω) :=
      hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht₀, hx⟩)
    obtain ⟨ε, hε_pos, hε_le⟩ := exists_pos_le_norm_sub_of_compact hfr_comp
      (hslice₀.mono frontier_subset_closure) (hH_bdry t₀ ht₀)
    obtain ⟨η, hη_pos, hη⟩ := huc ε hε_pos
    refine ⟨η, hη_pos, fun t ht hdist => ?_⟩
    have hslice : ContinuousOn (fun x => H (t, x)) (closure Ω) :=
      hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨ht, hx⟩)
    symm
    refine brouwerDegree_eq_of_norm_sub_lt hΩ_open hΩ_bdd hslice₀ hslice (hH_bdry t₀ ht₀)
      fun x hx => ?_
    have hpair_dist : dist (t, x) (t₀, x) < η := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
      exact hdist
    have hlt := hη (t, x) ⟨ht, frontier_subset_closure hx⟩ (t₀, x)
      ⟨ht₀, frontier_subset_closure hx⟩ hpair_dist
    rw [dist_eq_norm] at hlt
    exact lt_of_lt_of_le hlt (hε_le x hx)
  have hopen_eq : ∀ k : ℤ, IsOpen {t : Icc (0 : ℝ) 1 | d t.1 = k} := by
    intro k
    rw [Metric.isOpen_iff]
    rintro ⟨t₀, ht₀⟩ hk
    obtain ⟨η, hη_pos, hη⟩ := hloc t₀ ht₀
    refine ⟨η, hη_pos, fun ⟨t, ht⟩ hball => ?_⟩
    have hlt : |t - t₀| < η := by simpa [Subtype.dist_eq, Real.dist_eq] using mem_ball.mp hball
    exact (hη t ht hlt).trans hk
  have hclopen : IsClopen {t : Icc (0 : ℝ) 1 | d t.1 = d 0} := by
    refine ⟨?_, hopen_eq (d 0)⟩
    rw [← isOpen_compl_iff]
    have hcompl : ({t : Icc (0 : ℝ) 1 | d t.1 = d 0})ᶜ =
        ⋃ (k : ℤ) (_ : k ≠ d 0), {t : Icc (0 : ℝ) 1 | d t.1 = k} := by
      ext t
      simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
      exact ⟨fun h => ⟨d t.1, h, rfl⟩, fun ⟨_, hk, heq⟩ => heq ▸ hk⟩
    rw [hcompl]
    exact isOpen_iUnion fun k => isOpen_iUnion fun _ => hopen_eq k
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace ⟨nonempty_Icc.mpr zero_le_one, isPreconnected_Icc⟩
  have huniv := hclopen.eq_univ ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, rfl⟩
  have h1 : (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈
      {t : Icc (0 : ℝ) 1 | d t.1 = d 0} := by
    rw [huniv]; trivial
  exact h1.symm

/-- Local constancy of `brouwerDegree f Ω ·` on an open ball disjoint from `f '' frontier Ω`. -/
private lemma brouwerDegree_eq_of_ball_disjoint {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {y₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hdisj : Disjoint (Metric.ball y₀ r) (f '' frontier Ω))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball y₀ (r / 2)) :
    brouwerDegree f Ω y = brouwerDegree f Ω y₀ := by
  obtain ⟨g, hg_cd, hg_approx⟩ :=
    exists_contDiff_uniform_approx hΩ_bdd.isCompact_closure hf_cont (by positivity : 0 < r / 4)
  have hy₀_bdry : y₀ ∉ f '' frontier Ω :=
    fun h => Set.disjoint_left.mp hdisj (mem_ball_self hr) h
  have hy_bdry : y ∉ f '' frontier Ω :=
    fun h => Set.disjoint_left.mp hdisj (Metric.ball_subset_ball (by linarith) hy) h
  have hdist_ge : ∀ x ∈ frontier Ω, r ≤ ‖f x - y₀‖ := by
    intro x hx
    by_contra hlt
    push Not at hlt
    have hmem : f x ∈ Metric.ball y₀ r := by rwa [mem_ball, dist_eq_norm]
    exact Set.disjoint_left.mp hdisj hmem ⟨x, hx, rfl⟩
  have hg_close₀ : ∀ x ∈ frontier Ω, ‖g x - f x‖ < ‖f x - y₀‖ := fun x hx =>
    lt_of_lt_of_le (hg_approx x (frontier_subset_closure hx)) (by linarith [hdist_ge x hx])
  have hg_close : ∀ x ∈ frontier Ω, ‖g x - f x‖ < ‖f x - y‖ := by
    intro x hx
    have h1 : ‖g x - f x‖ < r / 4 := hg_approx x (frontier_subset_closure hx)
    have h2 : r ≤ ‖f x - y₀‖ := hdist_ge x hx
    have h3 : ‖y - y₀‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hy
    have htri : ‖f x - y₀‖ ≤ ‖f x - y‖ + ‖y - y₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (f x - y) (y - y₀)
    linarith
  have hdisj_g : Disjoint (Metric.ball y₀ (r / 2)) (g '' frontier Ω) := by
    rw [Set.disjoint_left]
    rintro z hz ⟨x, hx, rfl⟩
    have h1 : ‖g x - y₀‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hz
    have h2 : ‖g x - f x‖ < r / 4 := hg_approx x (frontier_subset_closure hx)
    have h3 : r ≤ ‖f x - y₀‖ := hdist_ge x hx
    have htri : ‖f x - y₀‖ ≤ ‖f x - g x‖ + ‖g x - y₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (f x - g x) (g x - y₀)
    rw [norm_sub_rev (f x) (g x)] at htri
    linarith
  rw [brouwerDegree_eq_smoothDegree_of_norm_sub_lt hΩ_open hΩ_bdd hf_cont hy_bdry
      hg_cd.continuous.continuousOn (hg_cd.of_le (by simp)).contDiffOn hg_close,
    brouwerDegree_eq_smoothDegree_of_norm_sub_lt hΩ_open hΩ_bdd hf_cont hy₀_bdry
      hg_cd.continuous.continuousOn (hg_cd.of_le (by simp)).contDiffOn hg_close₀]
  exact smoothDegree_eq_of_ball_disjoint (half_pos hr) hΩ_open hΩ_bdd
    hg_cd.continuous.continuousOn (hg_cd.of_le (by simp)).contDiffOn hdisj_g hy
    (mem_ball_self (half_pos hr))

/-- **Axiom 7 (Local Constancy on Connected Components of `(f '' frontier Ω)ᶜ`)**:
If `C ⊆ (f '' frontier Ω)ᶜ` is preconnected and `y₁, y₂ ∈ C`, then
`brouwerDegree f Ω y₁ = brouwerDegree f Ω y₂`. -/
theorem brouwerDegree_eq_of_isPreconnected {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω C : Set (EuclideanSpace ℝ (Fin n))} {y₁ y₂ : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hC_conn : IsPreconnected C)
    (hC_sub : C ⊆ (f '' frontier Ω)ᶜ)
    (hy₁ : y₁ ∈ C) (hy₂ : y₂ ∈ C) :
    brouwerDegree f Ω y₁ = brouwerDegree f Ω y₂ := by
  have hfr_comp : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hf_fr_closed : IsClosed (f '' frontier Ω) :=
    (hfr_comp.image_of_continuousOn (hf_cont.mono frontier_subset_closure)).isClosed
  -- For every `k : ℤ`, `{y ∈ (f '' frontier Ω)ᶜ | brouwerDegree f Ω y = k}` is open in `ℝⁿ`
  have hopen_level : ∀ k : ℤ,
      IsOpen {y ∈ (f '' frontier Ω)ᶜ | brouwerDegree f Ω y = k} := by
    intro k
    rw [Metric.isOpen_iff]
    intro y₀ ⟨hy₀_compl, hy₀_k⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hf_fr_closed.isOpen_compl y₀ hy₀_compl
    have hdisj : Disjoint (Metric.ball y₀ r) (f '' frontier Ω) :=
      Set.disjoint_left.mpr fun z hz => hr_sub hz
    refine ⟨r / 2, half_pos hr_pos, fun y hy => ⟨hr_sub (Metric.ball_subset_ball (by linarith) hy), ?_⟩⟩
    rw [brouwerDegree_eq_of_ball_disjoint hr_pos hΩ_open hΩ_bdd hf_cont hdisj hy, hy₀_k]
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    {y ∈ (f '' frontier Ω)ᶜ | brouwerDegree f Ω y = brouwerDegree f Ω y₁}
  let V : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ (k : ℤ) (_ : k ≠ brouwerDegree f Ω y₁), {y ∈ (f '' frontier Ω)ᶜ | brouwerDegree f Ω y = k}
  have hU_open : IsOpen U := hopen_level (brouwerDegree f Ω y₁)
  have hV_open : IsOpen V := isOpen_iUnion fun k => isOpen_iUnion fun _ => hopen_level k
  have hC_cov : C ⊆ U ∪ V := by
    intro y hyC
    by_cases hEq : brouwerDegree f Ω y = brouwerDegree f Ω y₁
    · exact Or.inl ⟨hC_sub hyC, hEq⟩
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨brouwerDegree f Ω y, hEq, hC_sub hyC, rfl⟩)
  have hdisj_UV : (C ∩ (U ∩ V)) = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    rintro _ ⟨_, h1⟩ hV
    simp only [V, mem_iUnion, exists_prop] at hV
    obtain ⟨k, hk, _, h2⟩ := hV
    exact hk (h2.symm.trans h1)
  have hCU_ne : (C ∩ U).Nonempty := ⟨y₁, hy₁, hC_sub hy₁, rfl⟩
  have hCV_emp : ¬ (C ∩ V).Nonempty := by
    intro hCV_ne
    have hne := hC_conn U V hU_open hV_open hC_cov hCU_ne hCV_ne
    rw [hdisj_UV] at hne
    exact Set.not_nonempty_empty hne
  have hy₂_mem : y₂ ∈ U := by
    rcases hC_cov hy₂ with hU | hV
    · exact hU
    · exact absurd ⟨y₂, hy₂, hV⟩ hCV_emp
  exact hy₂_mem.2.symm

end TruthMines.Core.Topology.BrouwerDegree
