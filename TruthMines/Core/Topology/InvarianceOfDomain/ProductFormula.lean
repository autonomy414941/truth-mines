/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import TruthMines.Core.Topology.BrouwerDegree.BrouwerDegree
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.TietzeExtension
import TruthMines.Core.Topology.BrouwerDegree.RegularDegree

/-!
# Leray's Product Formula for Brouwer Degree

This module establishes **Leray's Product (Multiplication) Theorem** for Brouwer topological degree
on bounded open domains in `EuclideanSpace ℝ (Fin n)` (Leray 1950; Fonseca–Gangbo, Theorem 2.10;
Deimling, Chapter 1, Section 5.2; Outerelo–Ruiz, Chapter IV, Section 5), building
directly on the pure-MIT Brouwer degree theory in `TruthMines.Core.Topology.BrouwerDegree`.

## Main results

- `exists_continuous_eqOn_of_isClosed`: Tietze extension of continuous maps from closed subsets of
  `ℝⁿ` to globally continuous maps `ℝⁿ → ℝⁿ`.
- `frontier_connectedComponentIn_subset`: for an open set `U` in a locally connected space,
  `frontier (connectedComponentIn U y) ⊆ frontier U`.
- `brouwerDegree_eq_on_connectedComponentIn`, `brouwerDegree_eq_zero_of_unbounded_component`,
  `connectedComponentIn_subset_image_of_brouwerDegree_ne_zero`: constancy on connected components
  of `(f '' frontier Ω)ᶜ` and vanishing on unbounded components.
- `brouwerDegree_comp_of_continuous` and `brouwerDegree_comp`: Leray's product formula
  `brouwerDegree (g ∘ f) Ω z = ∑ C ∈ S, brouwerDegree g C z * brouwerDegree f Ω (rep C)`
  for any finite collection `S` of bounded connected components of `(f '' frontier Ω)ᶜ` covering
  every bounded component meeting `g ⁻¹' {z} ∩ f '' closure Ω`.
- `brouwerDegree_comp_of_single_component` and `brouwerDegree_comp_eq_zero_of_no_bounded_component`:
  one-component and zero-component specializations used in Invariance of Domain and
  Jordan–Brouwer separation.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Topology.InvarianceOfDomain

open Set Filter Metric MeasureTheory Bornology
open TruthMines.Core.Topology.BrouwerDegree

/-! ### Tietze extension to `EuclideanSpace ℝ (Fin n)` -/

/-- Tietze extension for `EuclideanSpace ℝ (Fin n)`-valued maps: any continuous map on a closed
subset `K` of `EuclideanSpace ℝ (Fin n)` extends to a globally continuous map on all of
`EuclideanSpace ℝ (Fin n)`. -/
theorem exists_continuous_eqOn_of_isClosed {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn f K) :
    ∃ F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Continuous F ∧ EqOn F f K := by
  have hcoord : ∀ i : Fin n, ∃ fi : EuclideanSpace ℝ (Fin n) → ℝ,
      Continuous fi ∧ ∀ x ∈ K, fi x = f x i := by
    intro i
    let fK : C(K, ℝ) :=
      ⟨fun x => f x.1 i, (EuclideanSpace.proj i).continuous.comp hf.domRestrict⟩
    obtain ⟨gC, hgC⟩ := fK.exists_restrict_eq hK
    refine ⟨gC, gC.continuous, fun x hx => ?_⟩
    exact congr_fun (congr_arg DFunLike.coe hgC) ⟨x, hx⟩
  choose f_coord hf_coord_cont hf_coord_eq using hcoord
  refine ⟨fun x => WithLp.toLp 2 (fun i => f_coord i x), ?_, fun x hx => ?_⟩
  · exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp (continuous_pi hf_coord_cont)
  · ext i
    exact hf_coord_eq i x hx

/-! ### Connected components of open sets -/

/-- In a locally connected space, the frontier of any connected component of an open set `U`
is contained in `frontier U`. -/
theorem frontier_connectedComponentIn_subset {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U) (y : X) :
    frontier (connectedComponentIn U y) ⊆ frontier U := by
  intro x hx
  have hsub : connectedComponentIn U y ⊆ U := connectedComponentIn_subset U y
  have hx_clU : x ∈ closure U := closure_mono hsub hx.1
  refine ⟨hx_clU, ?_⟩
  rw [hU.interior_eq]
  intro hxU
  have hCx_open : IsOpen (connectedComponentIn U x) := hU.connectedComponentIn
  have hx_mem : x ∈ connectedComponentIn U x := mem_connectedComponentIn hxU
  obtain ⟨w, hw_Cx, hw_Cy⟩ :=
    (mem_closure_iff.mp hx.1) (connectedComponentIn U x) hCx_open hx_mem
  have hcomp_eq : connectedComponentIn U y = connectedComponentIn U x := by
    rw [connectedComponentIn_eq hw_Cy, ← connectedComponentIn_eq hw_Cx]
  have hCy_open : IsOpen (connectedComponentIn U y) := hU.connectedComponentIn
  have hx2 := hx.2
  rw [hCy_open.interior_eq, hcomp_eq] at hx2
  exact hx2 hx_mem

/-- In a locally connected space, the frontier of any connected component of the complement `Kᶜ`
of a closed set `K` is contained in `K`. -/
theorem frontier_connectedComponentIn_compl_subset {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {K : Set X} (hK : IsClosed K) (y : X) :
    frontier (connectedComponentIn Kᶜ y) ⊆ K := by
  refine (frontier_connectedComponentIn_subset hK.isOpen_compl y).trans ?_
  rw [frontier_compl]
  exact hK.frontier_subset

/-- Distinct connected components of a set `U` are disjoint. -/
lemma disjoint_connectedComponentIn_of_ne {X : Type*} [TopologicalSpace X]
    {U : Set X} {y₁ y₂ : X}
    (hne : connectedComponentIn U y₁ ≠ connectedComponentIn U y₂) :
    Disjoint (connectedComponentIn U y₁) (connectedComponentIn U y₂) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  apply hne
  rw [connectedComponentIn_eq hw₁, ← connectedComponentIn_eq hw₂]

/-- Every compact subset `K` of an open set `U ⊆ ℝⁿ` is covered by finitely many connected
components of `U`. -/
theorem exists_finset_connectedComponents_cover {n : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ T : Finset (Set (EuclideanSpace ℝ (Fin n))),
      (∀ C ∈ T, ∃ y ∈ U, C = connectedComponentIn U y) ∧
      K ⊆ ⋃ C ∈ T, C := by
  classical
  have hcov : K ⊆ ⋃ y ∈ K, connectedComponentIn U y := by
    intro y hy
    exact mem_biUnion hy (mem_connectedComponentIn (hKU hy))
  obtain ⟨t, htK, htfin, htcov⟩ :=
    hK.elim_finite_subcover_image (fun y _ => hU.connectedComponentIn) hcov
  refine ⟨htfin.toFinset.image (fun y => connectedComponentIn U y), ?_, ?_⟩
  · intro C hC
    obtain ⟨y, hyt, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨y, hKU (htK (htfin.mem_toFinset.mp hyt)), rfl⟩
  · intro x hx
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (htcov hx)
    exact mem_biUnion (Finset.mem_image_of_mem _ (htfin.mem_toFinset.mpr hyt)) hxy

/-! ### Behavior of `brouwerDegree` on components of `(f '' frontier Ω)ᶜ` -/

/-- `brouwerDegree f Ω` is constant on each connected component of `(f '' frontier Ω)ᶜ`. -/
theorem brouwerDegree_eq_on_connectedComponentIn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y₁ y₂ : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hy₁ : y₁ ∈ (f '' frontier Ω)ᶜ)
    (hy₂ : y₂ ∈ connectedComponentIn (f '' frontier Ω)ᶜ y₁) :
    brouwerDegree f Ω y₁ = brouwerDegree f Ω y₂ :=
  brouwerDegree_eq_of_isPreconnected hΩ_open hΩ_bdd hf_cont
    isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ y₁)
    (mem_connectedComponentIn hy₁) hy₂

/-- If `y ∉ f '' Ω` and `y ∉ f '' frontier Ω`, then `brouwerDegree f Ω y = 0`. -/
theorem brouwerDegree_eq_zero_of_not_mem_image {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hy_bdry : y ∉ f '' frontier Ω) (hy_img : y ∉ f '' Ω) :
    brouwerDegree f Ω y = 0 := by
  by_contra hne
  obtain ⟨x, hxΩ, hfx⟩ :=
    exists_eq_of_brouwerDegree_ne_zero hΩ_open hΩ_bdd hf_cont hy_bdry hne
  exact hy_img ⟨x, hxΩ, hfx⟩

/-- If `y ∈ (f '' frontier Ω)ᶜ` and `brouwerDegree f Ω y ≠ 0`, then the entire connected component
of `(f '' frontier Ω)ᶜ` containing `y` is contained in `f '' Ω`. -/
theorem connectedComponentIn_subset_image_of_brouwerDegree_ne_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hy : y ∈ (f '' frontier Ω)ᶜ)
    (hdeg : brouwerDegree f Ω y ≠ 0) :
    connectedComponentIn (f '' frontier Ω)ᶜ y ⊆ f '' Ω := by
  intro w hw
  have hw_bdry : w ∉ f '' frontier Ω := connectedComponentIn_subset _ y hw
  have hw_deg : brouwerDegree f Ω w ≠ 0 := by
    rw [← brouwerDegree_eq_on_connectedComponentIn hΩ_open hΩ_bdd hf_cont hy hw]
    exact hdeg
  obtain ⟨x, hxΩ, hfx⟩ :=
    exists_eq_of_brouwerDegree_ne_zero hΩ_open hΩ_bdd hf_cont hw_bdry hw_deg
  exact ⟨x, hxΩ, hfx⟩

/-- Any connected component of `(f '' frontier Ω)ᶜ` on which `brouwerDegree f Ω` is nonzero
is bounded. -/
theorem isBounded_connectedComponentIn_of_brouwerDegree_ne_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hy : y ∈ (f '' frontier Ω)ᶜ)
    (hdeg : brouwerDegree f Ω y ≠ 0) :
    IsBounded (connectedComponentIn (f '' frontier Ω)ᶜ y) := by
  have hsub :=
    connectedComponentIn_subset_image_of_brouwerDegree_ne_zero hΩ_open hΩ_bdd hf_cont hy hdeg
  have hcl_compact : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have himg_bdd : IsBounded (f '' closure Ω) := (hcl_compact.image_of_continuousOn hf_cont).isBounded
  exact himg_bdd.subset (hsub.trans (image_mono subset_closure))

/-- `brouwerDegree f Ω` vanishes on every unbounded connected component of `(f '' frontier Ω)ᶜ`. -/
theorem brouwerDegree_eq_zero_of_unbounded_component {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hy : y ∈ (f '' frontier Ω)ᶜ)
    (hunbdd : ¬ IsBounded (connectedComponentIn (f '' frontier Ω)ᶜ y)) :
    brouwerDegree f Ω y = 0 := by
  by_contra hne
  exact hunbdd (isBounded_connectedComponentIn_of_brouwerDegree_ne_zero hΩ_open hΩ_bdd hf_cont hy hne)

/-! ### Private helpers for Leray's product theorem -/

private lemma detSign_comp {n : ℕ}
    (A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    detSign (A.comp B) = detSign A * detSign B := by
  have hdet : (A.comp B).det = A.det * B.det := LinearMap.det_comp A.toLinearMap B.toLinearMap
  rcases lt_trichotomy A.det 0 with hA | hA | hA <;>
    rcases lt_trichotomy B.det 0 with hB | hB | hB
  · rw [detSign_of_neg hA, detSign_of_neg hB, detSign_of_pos (by rw [hdet]; nlinarith)]; ring
  · rw [detSign_of_zero hB, detSign_of_zero (by rw [hdet, hB, mul_zero]), mul_zero]
  · rw [detSign_of_neg hA, detSign_of_pos hB, detSign_of_neg (by rw [hdet]; nlinarith)]; ring
  · rw [detSign_of_zero hA, detSign_of_zero (by rw [hdet, hA, zero_mul]), zero_mul]
  · rw [detSign_of_zero hA, detSign_of_zero hB, detSign_of_zero (by rw [hdet, hA, zero_mul])]; ring
  · rw [detSign_of_zero hA, detSign_of_zero (by rw [hdet, hA, zero_mul]), zero_mul]
  · rw [detSign_of_pos hA, detSign_of_neg hB, detSign_of_neg (by rw [hdet]; nlinarith)]; ring
  · rw [detSign_of_zero hB, detSign_of_zero (by rw [hdet, hB, mul_zero]), mul_zero]
  · rw [detSign_of_pos hA, detSign_of_pos hB, detSign_of_pos (by rw [hdet]; nlinarith)]; ring

private lemma exists_common_regularValue_in_ball {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n)))
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∃ z' ∈ Metric.ball c r, IsRegularValue (g ∘ f) Ω₁ z' ∧ IsRegularValue g Ω₂ z' := by
  let crit₁ : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Ω₁ | (fderiv ℝ (g ∘ f) x).det = 0}
  let crit₂ : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ Ω₂ | (fderiv ℝ g y).det = 0}
  have hmeas₁ : volume ((g ∘ f) '' crit₁) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fderiv ℝ (g ∘ f))
      (fun x _ => ((hg.comp hf).differentiable (by simp)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
      (fun x hx => hx.2)
  have hmeas₂ : volume (g '' crit₂) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fderiv ℝ g)
      (fun y _ => (hg.differentiable (by simp)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
      (fun y hy => hy.2)
  have hmeas_union : volume ((g ∘ f) '' crit₁ ∪ g '' crit₂) = 0 :=
    measure_union_null hmeas₁ hmeas₂
  have hball_pos : 0 < volume (Metric.ball c r) := Metric.measure_ball_pos volume c hr
  have hne : (Metric.ball c r \ ((g ∘ f) '' crit₁ ∪ g '' crit₂)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    have hle : volume (Metric.ball c r) ≤ volume ((g ∘ f) '' crit₁ ∪ g '' crit₂) :=
      measure_mono hemp
    rw [hmeas_union] at hle
    exact (not_le_of_gt hball_pos) hle
  obtain ⟨z', hz'_ball, hz'_not⟩ := hne
  refine ⟨z', hz'_ball, ?_, ?_⟩
  · intro x hxΩ hgfx hdet0
    exact hz'_not (Or.inl ⟨x, ⟨hxΩ, hdet0⟩, hgfx⟩)
  · intro y hyΩ hgy hdet0
    exact hz'_not (Or.inr ⟨y, ⟨hyΩ, hdet0⟩, hgy⟩)

private lemma mem_cthickening_iff_exists_dist_le_of_isCompact {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsCompact F) {η : ℝ} (hη : 0 ≤ η)
    {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ Metric.cthickening η F ↔ ∃ w ∈ F, dist y w ≤ η := by
  constructor
  · intro hy
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · rw [Metric.cthickening_empty] at hy
      exact False.elim hy
    · obtain ⟨w, hwF, hmin⟩ :=
        hF.exists_isMinOn hFne (continuous_const.dist continuous_id).continuousOn
      refine ⟨w, hwF, ?_⟩
      have hle : Metric.infEDist y F ≤ ENNReal.ofReal η := Metric.mem_cthickening_iff.mp hy
      have hdist_eq : Metric.infDist y F = dist y w := by
        apply le_antisymm
        · exact Metric.infDist_le_dist_of_mem hwF
        · exact (Metric.le_infDist hFne).mpr (fun u hu => hmin hu)
      have hinf_le : Metric.infDist y F ≤ η := by
        rw [Metric.infDist]
        exact ENNReal.toReal_le_of_le_ofReal hη hle
      linarith
  · rintro ⟨w, hwF, hdist⟩
    rw [Metric.mem_cthickening_iff]
    calc Metric.infEDist y F ≤ edist y w := Metric.infEDist_le_edist_of_mem hwF
      _ = ENNReal.ofReal (dist y w) := edist_dist y w
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hdist

private lemma frontier_ssdiff_subset_of_isClosed {X : Type*} [TopologicalSpace X]
    {C A : Set X} (hC : IsOpen C) (hA : IsClosed A) :
    frontier (C \ A) ⊆ frontier C ∪ A := by
  intro x hx
  by_cases hxA : x ∈ A
  · exact Or.inr hxA
  · refine Or.inl ⟨closure_mono sdiff_subset hx.1, ?_⟩
    rw [hC.interior_eq]
    intro hxC
    have hopen : IsOpen (C \ A) := hC.sdiff hA
    have hx2 := hx.2
    rw [hopen.interior_eq] at hx2
    exact hx2 ⟨hxC, hxA⟩

/-! ### Leray's Product Theorem -/

/-- **Leray's Product (Multiplication) Theorem** for globally continuous `g`:
for bounded open `Ω ⊆ ℝⁿ`, `f` continuous on `closure Ω`, `g : ℝⁿ → ℝⁿ` continuous, and
`z ∉ (g ∘ f) '' frontier Ω`, if `S` is any finite collection of bounded connected components of
`(f '' frontier Ω)ᶜ` covering every bounded component that meets `g ⁻¹' {z} ∩ f '' closure Ω`,
and `rep C ∈ C` for each `C ∈ S`, then
`brouwerDegree (g ∘ f) Ω z = ∑ C ∈ S, brouwerDegree g C z * brouwerDegree f Ω (rep C)`. -/
theorem brouwerDegree_comp_of_continuous {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hg_cont : Continuous g)
    (hz : z ∉ (g ∘ f) '' frontier Ω)
    (S : Finset (Set (EuclideanSpace ℝ (Fin n))))
    (hS_comp : ∀ C ∈ S, ∃ y ∈ (f '' frontier Ω)ᶜ, C = connectedComponentIn (f '' frontier Ω)ᶜ y)
    (hS_bdd : ∀ C ∈ S, IsBounded C)
    (hS_cover : ∀ y ∈ f '' closure Ω, g y = z →
      IsBounded (connectedComponentIn (f '' frontier Ω)ᶜ y) → ∃ C ∈ S, y ∈ C)
    (rep : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (hrep : ∀ C ∈ S, rep C ∈ C) :
    brouwerDegree (g ∘ f) Ω z =
      ∑ C ∈ S, brouwerDegree g C z * brouwerDegree f Ω (rep C) := by
  classical
  -- Basic compactness and openness facts
  have hclΩ_compact : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hfrΩ_compact : IsCompact (frontier Ω) :=
    hclΩ_compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hf_frΩ_compact : IsCompact (f '' frontier Ω) :=
    hfrΩ_compact.image_of_continuousOn (hf_cont.mono frontier_subset_closure)
  have hf_clΩ_compact : IsCompact (f '' closure Ω) :=
    hclΩ_compact.image_of_continuousOn hf_cont
  let U : Set (EuclideanSpace ℝ (Fin n)) := (f '' frontier Ω)ᶜ
  have hU_open : IsOpen U := hf_frΩ_compact.isClosed.isOpen_compl
  -- Compact preimage K = g⁻¹({z}) ∩ f(closure Ω) ⊆ U
  let K : Set (EuclideanSpace ℝ (Fin n)) := g ⁻¹' {z} ∩ f '' closure Ω
  have hK_compact : IsCompact K :=
    hf_clΩ_compact.of_isClosed_subset ((isClosed_singleton.preimage hg_cont).inter hf_clΩ_compact.isClosed)
      inter_subset_right
  have hK_sub_U : K ⊆ U := by
    rintro y ⟨hgy, x, _, rfl⟩ hy_fr
    obtain ⟨x', hx'_fr, hfx'⟩ := hy_fr
    have hgy' : g (f x) = z := hgy
    exact hz ⟨x', hx'_fr, by simp [Function.comp, hfx', hgy']⟩
  -- Cover K by finitely many connected components of U, and join with S
  obtain ⟨T, hT_comp, hT_cover⟩ := exists_finset_connectedComponents_cover hU_open hK_compact hK_sub_U
  let S_unbdd : Finset (Set (EuclideanSpace ℝ (Fin n))) := T.filter (fun C => ¬ IsBounded C)
  let S_all : Finset (Set (EuclideanSpace ℝ (Fin n))) := S ∪ S_unbdd
  have hS_all_comp : ∀ C ∈ S_all, ∃ y ∈ U, C = connectedComponentIn U y := by
    intro C hC
    rcases Finset.mem_union.mp hC with hCS | hCu
    · exact hS_comp C hCS
    · exact hT_comp C (Finset.mem_filter.mp hCu).1
  have hS_all_open : ∀ C ∈ S_all, IsOpen C := by
    intro C hC
    obtain ⟨y, _, rfl⟩ := hS_all_comp C hC
    exact hU_open.connectedComponentIn
  let W : Set (EuclideanSpace ℝ (Fin n)) := ⋃ C ∈ S_all, C
  have hW_open : IsOpen W := isOpen_biUnion (fun C hC => hS_all_open C hC)
  have hK_sub_W : K ⊆ W := by
    intro y hy
    obtain ⟨C, hCT, hyC⟩ := mem_iUnion₂.mp (hT_cover hy)
    obtain ⟨y₀, _, rfl⟩ := hT_comp C hCT
    have hCeq : connectedComponentIn U y₀ = connectedComponentIn U y :=
      connectedComponentIn_eq hyC
    by_cases hbdd : IsBounded (connectedComponentIn U y)
    · obtain ⟨C', hC'S, hyC'⟩ := hS_cover y hy.2 hy.1 hbdd
      exact mem_biUnion (Finset.mem_union_left _ hC'S) hyC'
    · have hmem_u : connectedComponentIn U y₀ ∈ S_unbdd :=
        Finset.mem_filter.mpr ⟨hCT, by rwa [hCeq]⟩
      exact mem_biUnion (Finset.mem_union_right _ hmem_u) hyC
  -- Define compact remainder L = f(closure Ω) \ W and compact bad set F = f(frontier Ω) ∪ L
  let L : Set (EuclideanSpace ℝ (Fin n)) := f '' closure Ω \ W
  have hL_compact : IsCompact L :=
    hf_clΩ_compact.of_isClosed_subset (hf_clΩ_compact.isClosed.sdiff hW_open) sdiff_subset
  let F : Set (EuclideanSpace ℝ (Fin n)) := f '' frontier Ω ∪ L
  have hF_compact : IsCompact F := hf_frΩ_compact.union hL_compact
  have hF_sub : F ⊆ f '' closure Ω :=
    union_subset (image_mono frontier_subset_closure) sdiff_subset
  have hz_not_gF : z ∉ g '' F := by
    rintro ⟨y, hyF, hgy⟩
    rcases hyF with ⟨x, hxfr, rfl⟩ | ⟨hycl, hyW⟩
    · exact hz ⟨x, hxfr, hgy⟩
    · exact hyW (hK_sub_W ⟨hgy, hycl⟩)
  -- Positive distance 2 * r₀ from z to compact g '' F
  have hgF_closed : IsClosed (g '' F) := (hF_compact.image hg_cont).isClosed
  obtain ⟨r₁, hr₁_pos, hr₁_disj⟩ := Metric.isOpen_iff.mp hgF_closed.isOpen_compl z hz_not_gF
  let r₀ : ℝ := r₁ / 2
  have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
  have hgF_dist : ∀ y ∈ F, 2 * r₀ ≤ dist (g y) z := by
    intro y hyF
    have hnot : g y ∉ Metric.ball z r₁ := fun h => hr₁_disj h ⟨y, hyF, rfl⟩
    rw [Metric.mem_ball, not_lt] at hnot
    dsimp [r₀]; linarith
  -- Choose a large compact ball B covering the 1-thickening of f(closure Ω) ∪ ⋃ C ∈ S, closure C
  have hM_bdd : IsBounded (f '' closure Ω ∪ ⋃ C ∈ S, closure C) := by
    refine hf_clΩ_compact.isBounded.union ?_
    have hbdd_fin : ∀ T : Finset (Set (EuclideanSpace ℝ (Fin n))),
        (∀ C ∈ T, IsBounded C) → IsBounded (⋃ C ∈ T, closure C) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t _ ih =>
        intro hT
        rw [Finset.set_biUnion_insert]
        exact (hT a (Finset.mem_insert_self _ _)).closure.union
          (ih (fun C hC => hT C (Finset.mem_insert_of_mem hC)))
    exact hbdd_fin S hS_bdd
  obtain ⟨R₀, hR₀⟩ := hM_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 0 + 2
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
  have hB_compact : IsCompact B := isCompact_closedBall 0 R
  have hM_sub_B : f '' closure Ω ∪ ⋃ C ∈ S, closure C ⊆ Metric.closedBall 0 (max R₀ 0) :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hthick_sub_B : ∀ y w, w ∈ f '' closure Ω ∪ ⋃ C ∈ S, closure C → dist y w ≤ 1 → y ∈ B := by
    intro y w hw hdist
    have hwR : dist w 0 ≤ max R₀ 0 := Metric.mem_closedBall.mp (hM_sub_B hw)
    rw [Metric.mem_closedBall]
    calc dist y 0 ≤ dist y w + dist w 0 := dist_triangle y w 0
      _ ≤ 1 + max R₀ 0 := add_le_add hdist hwR
      _ ≤ R := by dsimp [R]; linarith
  -- Uniform continuity of g on B gives η > 0
  have hg_uc : UniformContinuousOn g B := hB_compact.uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hg_uc
  obtain ⟨δ_g, hδ_g_pos, hδ_g⟩ := hg_uc (r₀ / 2) (half_pos hr₀_pos)
  let η : ℝ := min (δ_g / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ_g_pos) (by norm_num)
  have hη_le_one : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hη_lt_δg : η < δ_g := (min_le_left _ _).trans_lt (half_lt_self hδ_g_pos)
  -- On cthickening η F, we stay in B and dist (g y) z > 3/2 * r₀
  have hcthickF_sub_B : Metric.cthickening η F ⊆ B := by
    intro y hy
    obtain ⟨w, hwF, hdist⟩ := (mem_cthickening_iff_exists_dist_le_of_isCompact hF_compact hη_pos.le).mp hy
    exact hthick_sub_B y w (Or.inl (hF_sub hwF)) (hdist.trans hη_le_one)
  have hcthickF_dist_g : ∀ y ∈ Metric.cthickening η F, (3 / 2 : ℝ) * r₀ < dist (g y) z := by
    intro y hy
    obtain ⟨w, hwF, hdist⟩ := (mem_cthickening_iff_exists_dist_le_of_isCompact hF_compact hη_pos.le).mp hy
    have hwB : w ∈ B := hthick_sub_B w w (Or.inl (hF_sub hwF)) (by simp)
    have hyB : y ∈ B := hcthickF_sub_B hy
    have hgw : dist (g y) (g w) < r₀ / 2 := hδ_g y hyB w hwB (hdist.trans_lt hη_lt_δg)
    have hgz : 2 * r₀ ≤ dist (g w) z := hgF_dist w hwF
    have htri : dist (g w) z ≤ dist (g w) (g y) + dist (g y) z := dist_triangle _ _ _
    rw [dist_comm (g w) (g y)] at htri
    linarith
  -- Step 1: Smooth approximation gs of g on B within r₀ / 2
  obtain ⟨gs, hgs_cd, hgs_close⟩ :=
    exists_contDiff_uniform_approx hB_compact hg_cont.continuousOn (half_pos hr₀_pos)
  have hgs_cont : Continuous gs := hgs_cd.continuous
  have hgs_dist_cthickF : ∀ y ∈ Metric.cthickening η F, r₀ < dist (gs y) z := by
    intro y hy
    have h1 := hcthickF_dist_g y hy
    have h2 : dist (gs y) (g y) < r₀ / 2 := by
      rw [dist_eq_norm]; exact hgs_close y (hcthickF_sub_B hy)
    have htri : dist (g y) z ≤ dist (g y) (gs y) + dist (gs y) z := dist_triangle _ _ _
    rw [dist_comm (g y) (gs y)] at htri
    linarith
  -- Step 2: Uniform continuity of gs on B gives η₁ ∈ (0, η / 2] and smooth approximation fs of f
  have hgs_uc : UniformContinuousOn gs B :=
    hB_compact.uniformContinuousOn_of_continuous hgs_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hgs_uc
  obtain ⟨δ_gs, hδ_gs_pos, hδ_gs⟩ := hgs_uc r₀ hr₀_pos
  let η₁ : ℝ := min (η / 2) δ_gs
  have hη₁_pos : 0 < η₁ := lt_min (half_pos hη_pos) hδ_gs_pos
  obtain ⟨fs, hfs_cd, hfs_close⟩ :=
    exists_contDiff_uniform_approx hclΩ_compact hf_cont hη₁_pos
  have hfs_cont : Continuous fs := hfs_cd.continuous
  -- Helper: f '' frontier Ω ⊆ cthickening η F
  have hfr_sub_cthick : f '' frontier Ω ⊆ Metric.cthickening η F := fun y hy =>
    (mem_cthickening_iff_exists_dist_le_of_isCompact hF_compact hη_pos.le).mpr
      ⟨y, Or.inl hy, by simp [hη_pos.le]⟩
  -- Compare LHS degrees: deg(g ∘ f, Ω, z) = deg(gs ∘ f, Ω, z) = deg(gs ∘ fs, Ω, z)
  have hdeg_gf_eq_gsf : brouwerDegree (g ∘ f) Ω z = brouwerDegree (gs ∘ f) Ω z := by
    refine brouwerDegree_eq_of_norm_sub_lt hΩ_open hΩ_bdd
      (hg_cont.comp_continuousOn hf_cont) (hgs_cont.comp_continuousOn hf_cont) hz ?_
    intro x hxfr
    have hfx_F : f x ∈ F := Or.inl ⟨x, hxfr, rfl⟩
    have hfx_B : f x ∈ B := hthick_sub_B (f x) (f x) (Or.inl (hF_sub hfx_F)) (by simp)
    have h1 : ‖gs (f x) - g (f x)‖ < r₀ / 2 := hgs_close (f x) hfx_B
    have h2 : 2 * r₀ ≤ ‖g (f x) - z‖ := by rw [← dist_eq_norm]; exact hgF_dist (f x) hfx_F
    change ‖gs (f x) - g (f x)‖ < ‖g (f x) - z‖
    linarith
  have hz_not_gsf_fr : z ∉ (gs ∘ f) '' frontier Ω := by
    rintro ⟨x, hxfr, hgx⟩
    have h1 := hgs_dist_cthickF (f x) (hfr_sub_cthick ⟨x, hxfr, rfl⟩)
    simp only [Function.comp] at hgx
    rw [hgx, dist_self] at h1
    linarith
  have hdeg_gsf_eq_gsfs : brouwerDegree (gs ∘ f) Ω z = brouwerDegree (gs ∘ fs) Ω z := by
    refine brouwerDegree_eq_of_norm_sub_lt hΩ_open hΩ_bdd
      (hgs_cont.comp_continuousOn hf_cont) (hgs_cont.comp_continuousOn hfs_cont.continuousOn)
      hz_not_gsf_fr ?_
    intro x hxfr
    have hxcl : x ∈ closure Ω := frontier_subset_closure hxfr
    have hfx_cl : f x ∈ f '' closure Ω := ⟨x, hxcl, rfl⟩
    have hfx_B : f x ∈ B := hthick_sub_B (f x) (f x) (Or.inl hfx_cl) (by simp)
    have hdist_f : dist (fs x) (f x) < η₁ := by rw [dist_eq_norm]; exact hfs_close x hxcl
    have hfsx_B : fs x ∈ B :=
      hthick_sub_B (fs x) (f x) (Or.inl hfx_cl)
        (hdist_f.le.trans ((min_le_left _ _).trans (by linarith)))
    have h1 : ‖gs (fs x) - gs (f x)‖ < r₀ := by
      rw [← dist_eq_norm]
      exact hδ_gs (fs x) hfsx_B (f x) hfx_B (hdist_f.trans_le (min_le_right _ _))
    have h2 : r₀ < ‖gs (f x) - z‖ := by
      rw [← dist_eq_norm]
      exact hgs_dist_cthickF (f x) (hfr_sub_cthick ⟨x, hxfr, rfl⟩)
    change ‖gs (fs x) - gs (f x)‖ < ‖gs (f x) - z‖
    linarith
  -- Ball B(z, r₀) is disjoint from (gs ∘ fs) '' frontier Ω
  have hball_disj_gsfs : Metric.ball z r₀ ⊆ ((gs ∘ fs) '' frontier Ω)ᶜ := by
    intro w hw ⟨x, hxfr, hgfx⟩
    have hdist_f : dist (fs x) (f x) ≤ η := by
      have h1 : dist (fs x) (f x) < η₁ := by
        rw [dist_eq_norm]; exact hfs_close x (frontier_subset_closure hxfr)
      exact h1.le.trans ((min_le_left _ _).trans (by linarith))
    have hfsx_cthick : fs x ∈ Metric.cthickening η F :=
      (mem_cthickening_iff_exists_dist_le_of_isCompact hF_compact hη_pos.le).mpr
        ⟨f x, Or.inl ⟨x, hxfr, rfl⟩, hdist_f⟩
    have hgt : r₀ < dist (gs (fs x)) z := hgs_dist_cthickF (fs x) hfsx_cthick
    have hlt : dist w z < r₀ := Metric.mem_ball.mp hw
    simp only [Function.comp] at hgfx
    rw [hgfx] at hgt
    linarith
  -- Define excised open domains C_η := C \ cthickening η (f '' frontier Ω) for C ∈ S
  let A_fr : Set (EuclideanSpace ℝ (Fin n)) := Metric.cthickening η (f '' frontier Ω)
  have hA_fr_closed : IsClosed A_fr := Metric.isClosed_cthickening
  have hA_fr_sub_cthickF : A_fr ⊆ Metric.cthickening η F :=
    Metric.cthickening_subset_of_subset η subset_union_left
  let C_η : Set (EuclideanSpace ℝ (Fin n)) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun C => C \ A_fr
  have hCη_open : ∀ C ∈ S, IsOpen (C_η C) := fun C hC =>
    (hS_all_open C (Finset.mem_union_left _ hC)).sdiff hA_fr_closed
  have hCη_bdd : ∀ C ∈ S, IsBounded (C_η C) := fun C hC => (hS_bdd C hC).subset sdiff_subset
  have hCη_fr_sub : ∀ C ∈ S, frontier (C_η C) ⊆ A_fr := by
    intro C hC
    have hC_open : IsOpen C := hS_all_open C (Finset.mem_union_left _ hC)
    refine (frontier_ssdiff_subset_of_isClosed hC_open hA_fr_closed).trans ?_
    refine union_subset ?_ subset_rfl
    obtain ⟨y₀, _, rfl⟩ := hS_comp C hC
    exact (frontier_connectedComponentIn_compl_subset hf_frΩ_compact.isClosed y₀).trans
      (fun y hy => (mem_cthickening_iff_exists_dist_le_of_isCompact hf_frΩ_compact hη_pos.le).mpr
        ⟨y, hy, by simp [hη_pos.le]⟩)
  have hball_disj_gsCη : ∀ C ∈ S, Metric.ball z r₀ ⊆ (gs '' frontier (C_η C))ᶜ := by
    intro C hC w hw ⟨y, hyfr, hgy⟩
    have hgt : r₀ < dist (gs y) z := hgs_dist_cthickF y (hA_fr_sub_cthickF (hCη_fr_sub C hC hyfr))
    have hlt : dist w z < r₀ := Metric.mem_ball.mp hw
    rw [hgy] at hgt
    linarith
  -- Step 3: Compare RHS degrees on C and C_η: deg(g, C, z) = deg(gs, C, z) = deg(gs, C_η, z)
  have hdeg_gC_eq_gsCη : ∀ C ∈ S, brouwerDegree g C z = brouwerDegree gs (C_η C) z := by
    intro C hC
    have hC_open : IsOpen C := hS_all_open C (Finset.mem_union_left _ hC)
    have hC_bdd : IsBounded C := hS_bdd C hC
    obtain ⟨y₀, _, hCeq⟩ := hS_comp C hC
    have hfrC_sub : frontier C ⊆ f '' frontier Ω := by
      rw [hCeq]
      exact frontier_connectedComponentIn_compl_subset hf_frΩ_compact.isClosed y₀
    have hz_not_gC : z ∉ g '' frontier C := by
      rintro ⟨y, hyfr, hgy⟩
      exact hz_not_gF ⟨y, Or.inl (hfrC_sub hyfr), hgy⟩
    have h1 : brouwerDegree g C z = brouwerDegree gs C z := by
      refine brouwerDegree_eq_of_norm_sub_lt hC_open hC_bdd
        hg_cont.continuousOn hgs_cont.continuousOn hz_not_gC ?_
      intro y hyfr
      have hy_F : y ∈ F := Or.inl (hfrC_sub hyfr)
      have hy_B : y ∈ B := hthick_sub_B y y (Or.inl (hF_sub hy_F)) (by simp)
      have hclose := hgs_close y hy_B
      have hdist : 2 * r₀ ≤ ‖g y - z‖ := by rw [← dist_eq_norm]; exact hgF_dist y hy_F
      linarith
    have hz_not_gsC : z ∉ gs '' frontier C := by
      rintro ⟨y, hyfr, hgy⟩
      have hgt := hgs_dist_cthickF y (hfr_sub_cthick (hfrC_sub hyfr))
      rw [hgy, dist_self] at hgt
      linarith
    have hz_not_gsA : z ∉ gs '' A_fr := by
      rintro ⟨y, hyA, hgy⟩
      have hgt := hgs_dist_cthickF y (hA_fr_sub_cthickF hyA)
      rw [hgy, dist_self] at hgt
      linarith
    rw [h1, ← brouwerDegree_excision hC_open hC_bdd hA_fr_closed hgs_cont.continuousOn hz_not_gsC hz_not_gsA]
  -- Step 4: On U \ A_fr, deg(fs, Ω, y) = deg(f, Ω, y)
  have hdeg_fs_eq_f : ∀ y ∈ U \ A_fr, brouwerDegree fs Ω y = brouwerDegree f Ω y := by
    intro y ⟨hyU, hyA⟩
    symm
    refine brouwerDegree_eq_of_norm_sub_lt hΩ_open hΩ_bdd hf_cont hfs_cont.continuousOn hyU ?_
    intro x hxfr
    have hgt : η < dist y (f x) := by
      by_contra hle
      push Not at hle
      exact hyA ((mem_cthickening_iff_exists_dist_le_of_isCompact hf_frΩ_compact hη_pos.le).mpr
        ⟨f x, ⟨x, hxfr, rfl⟩, hle⟩)
    have hlt : ‖fs x - f x‖ < η₁ := hfs_close x (frontier_subset_closure hxfr)
    have hη₁_le : η₁ ≤ η / 2 := min_le_left _ _
    have hgt' : η < ‖f x - y‖ := by rw [← dist_eq_norm, dist_comm]; exact hgt
    linarith
  have hy_not_fs_fr : ∀ y ∈ U \ A_fr, y ∉ fs '' frontier Ω := by
    intro y ⟨_, hyA⟩ ⟨x, hxfr, hfx⟩
    have hlt : dist y (f x) < η₁ := by
      rw [← hfx, dist_eq_norm]; exact hfs_close x (frontier_subset_closure hxfr)
    have hle : dist y (f x) ≤ η := hlt.le.trans ((min_le_left _ _).trans (by linarith))
    exact hyA ((mem_cthickening_iff_exists_dist_le_of_isCompact hf_frΩ_compact hη_pos.le).mpr
      ⟨f x, ⟨x, hxfr, rfl⟩, hle⟩)
  -- Step 5: Pick common regular value z' ∈ ball z r₀ via Sard's theorem
  let Ω_G : Set (EuclideanSpace ℝ (Fin n)) := ⋃ C ∈ S, C_η C
  obtain ⟨z', hz'_ball, hz'_reg_comp, hz'_reg_gs⟩ :=
    exists_common_regularValue_in_ball Ω Ω_G hfs_cd hgs_cd z hr₀_pos
  have hball_conn : IsPreconnected (Metric.ball z r₀) := (convex_ball z r₀).isPreconnected
  have hz_mem_ball : z ∈ Metric.ball z r₀ := Metric.mem_ball_self hr₀_pos
  -- Shift LHS and RHS from z to regular value z'
  have hLHS_reg : brouwerDegree (g ∘ f) Ω z = regularDegree (gs ∘ fs) Ω z' := by
    rw [hdeg_gf_eq_gsf, hdeg_gsf_eq_gsfs]
    rw [brouwerDegree_eq_of_isPreconnected hΩ_open hΩ_bdd
      (hgs_cont.comp_continuousOn hfs_cont.continuousOn) hball_conn hball_disj_gsfs
      hz_mem_ball hz'_ball]
    exact brouwerDegree_eq_regularDegree hΩ_open hΩ_bdd
      (hgs_cont.comp_continuousOn hfs_cont.continuousOn)
      ((hgs_cd.comp hfs_cd).of_le (by simp)).contDiffOn
      (hball_disj_gsfs hz'_ball) hz'_reg_comp
  have hRHS_reg : ∀ C ∈ S, brouwerDegree g C z = regularDegree gs (C_η C) z' := by
    intro C hC
    rw [hdeg_gC_eq_gsCη C hC]
    rw [brouwerDegree_eq_of_isPreconnected (hCη_open C hC) (hCη_bdd C hC)
      hgs_cont.continuousOn hball_conn (hball_disj_gsCη C hC) hz_mem_ball hz'_ball]
    refine brouwerDegree_eq_regularDegree (hCη_open C hC) (hCη_bdd C hC)
      hgs_cont.continuousOn (hgs_cd.of_le (by simp)).contDiffOn
      (hball_disj_gsCη C hC hz'_ball) ?_
    intro y hyCη hgy
    exact hz'_reg_gs y (mem_biUnion hC hyCη) hgy
  -- Step 6: Algebraic factorization of regularDegree at z'
  have hX_fin : (Ω ∩ (gs ∘ fs) ⁻¹' {z'}).Finite :=
    finite_preimage_inter_of_isRegularValue hΩ_open hΩ_bdd
      (hgs_cont.comp_continuousOn hfs_cont.continuousOn)
      ((hgs_cd.comp hfs_cd).of_le (by simp)).contDiffOn
      (hball_disj_gsfs hz'_ball) hz'_reg_comp
  let X : Finset (EuclideanSpace ℝ (Fin n)) := hX_fin.toFinset
  let Y : Finset (EuclideanSpace ℝ (Fin n)) := X.image fs
  -- For every x ∈ X, fs x lies in C \ A_fr for some C ∈ S_all
  have hfs_mem_S_all : ∀ x ∈ X, ∃ C ∈ S_all, fs x ∈ C \ A_fr := by
    intro x hxX
    have hx : x ∈ Ω ∧ gs (fs x) = z' := by
      simpa [X, Set.Finite.mem_toFinset] using hxX
    have hfsx_not_cthickF : fs x ∉ Metric.cthickening η F := by
      intro hmem
      have hgt := hgs_dist_cthickF (fs x) hmem
      rw [hx.2] at hgt
      have hlt : dist z' z < r₀ := Metric.mem_ball.mp hz'_ball
      linarith
    have hfsx_not_Afr : fs x ∉ A_fr := fun h => hfsx_not_cthickF (hA_fr_sub_cthickF h)
    have hdist_f : dist (fs x) (f x) < η / 2 :=
      (by rw [dist_eq_norm]; exact hfs_close x (subset_closure hx.1) : dist (fs x) (f x) < η₁).trans_le
        (min_le_left _ _)
    have hfx_not_L : f x ∉ L := by
      intro hfxL
      exact hfsx_not_cthickF ((mem_cthickening_iff_exists_dist_le_of_isCompact hF_compact hη_pos.le).mpr
        ⟨f x, Or.inr hfxL, by linarith⟩)
    have hfx_W : f x ∈ W := by
      by_contra hnot
      exact hfx_not_L ⟨⟨x, subset_closure hx.1, rfl⟩, hnot⟩
    obtain ⟨C, hCS_all, hfxC⟩ := mem_iUnion₂.mp hfx_W
    -- Line segment from f x to fs x stays inside U = (f '' frontier Ω)ᶜ
    have hseg_sub_U : segment ℝ (f x) (fs x) ⊆ U := by
      intro p hp hp_fr
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
      have hdist_p : dist (a • f x + b • fs x) (fs x) ≤ dist (f x) (fs x) := by
        rw [dist_eq_norm, dist_eq_norm]
        have heq : a • f x + b • fs x - fs x = a • (f x - fs x) := by
          have hb1 : b = 1 - a := by linarith
          rw [hb1, sub_smul, one_smul, smul_sub]
          abel
        rw [heq, norm_smul, Real.norm_of_nonneg ha]
        have ha1 : a ≤ 1 := by linarith
        exact mul_le_of_le_one_left (norm_nonneg _) ha1
      have hle_η : dist (fs x) (a • f x + b • fs x) ≤ η := by
        rw [dist_comm]
        calc dist (a • f x + b • fs x) (fs x) ≤ dist (f x) (fs x) := hdist_p
          _ = dist (fs x) (f x) := dist_comm _ _
          _ ≤ η := by linarith
      exact hfsx_not_Afr ((mem_cthickening_iff_exists_dist_le_of_isCompact hf_frΩ_compact hη_pos.le).mpr
        ⟨a • f x + b • fs x, hp_fr, hle_η⟩)
    obtain ⟨y₀, _, hCeq⟩ := hS_all_comp C hCS_all
    have hfsx_C : fs x ∈ C := by
      rw [hCeq] at hfxC ⊢
      rw [connectedComponentIn_eq hfxC]
      exact (convex_segment (f x) (fs x)).isPreconnected.subset_connectedComponentIn
        (left_mem_segment ℝ (f x) (fs x)) hseg_sub_U (right_mem_segment ℝ (f x) (fs x))
    exact ⟨C, hCS_all, hfsx_C, hfsx_not_Afr⟩
  -- Every y ∈ Y is a regular value of fs on Ω and satisfies deg(fs, Ω, y) = regularDegree fs Ω y
  have hY_sub_U : ∀ y ∈ Y, y ∈ U \ A_fr := by
    intro y hyY
    obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hyY
    obtain ⟨C, hCS_all, hfsxC, hfsxA⟩ := hfs_mem_S_all x hxX
    obtain ⟨y₀, _, hCeq⟩ := hS_all_comp C hCS_all
    rw [hCeq] at hfsxC
    exact ⟨connectedComponentIn_subset U y₀ hfsxC, hfsxA⟩
  have hY_reg : ∀ y ∈ Y, IsRegularValue fs Ω y := by
    intro y hyY x hxΩ hfx
    obtain ⟨x₀, hx₀X, rfl⟩ := Finset.mem_image.mp hyY
    have hx₀ : x₀ ∈ Ω ∧ gs (fs x₀) = z' := by
      simpa [X, Set.Finite.mem_toFinset] using hx₀X
    have hgfx : (gs ∘ fs) x = z' := by simp [Function.comp, hfx, hx₀.2]
    have hdet_comp : (fderiv ℝ (gs ∘ fs) x).det ≠ 0 := hz'_reg_comp x hxΩ hgfx
    have hchain : fderiv ℝ (gs ∘ fs) x = (fderiv ℝ gs (fs x)).comp (fderiv ℝ fs x) :=
      fderiv_comp x ((hgs_cd.differentiable (by simp)).differentiableAt)
        ((hfs_cd.differentiable (by simp)).differentiableAt)
    have hdet_mul : ((fderiv ℝ gs (fs x)).comp (fderiv ℝ fs x)).det =
        (fderiv ℝ gs (fs x)).det * (fderiv ℝ fs x).det :=
      LinearMap.det_comp (fderiv ℝ gs (fs x)).toLinearMap (fderiv ℝ fs x).toLinearMap
    rw [hchain, hdet_mul] at hdet_comp
    exact right_ne_zero_of_mul hdet_comp
  -- Rewrite LHS as sum over y ∈ Y
  have hLHS_sumY :
      regularDegree (gs ∘ fs) Ω z' =
        ∑ y ∈ Y, detSign (fderiv ℝ gs y) * brouwerDegree fs Ω y := by
    rw [regularDegree_eq_sum hX_fin]
    change ∑ x ∈ X, detSign (fderiv ℝ (gs ∘ fs) x) = _
    rw [← Finset.sum_fiberwise_of_maps_to (g := fs) (t := Y)
      (fun x hx => Finset.mem_image_of_mem fs hx)]
    refine Finset.sum_congr rfl fun y hyY => ?_
    have hfin_y : (Ω ∩ fs ⁻¹' {y}).Finite :=
      finite_preimage_inter_of_isRegularValue hΩ_open hΩ_bdd hfs_cont.continuousOn
        (hfs_cd.of_le (by simp)).contDiffOn (hy_not_fs_fr y (hY_sub_U y hyY)) (hY_reg y hyY)
    have hfib_eq : X.filter (fun x => fs x = y) = hfin_y.toFinset := by
      ext x
      simp only [Finset.mem_filter, X, Set.Finite.mem_toFinset, mem_inter_iff, mem_preimage,
        mem_singleton_iff, Function.comp]
      constructor
      · rintro ⟨⟨hxΩ, _⟩, hfx⟩; exact ⟨hxΩ, hfx⟩
      · rintro ⟨hxΩ, hfx⟩
        obtain ⟨x₀, hx₀X, rfl⟩ := Finset.mem_image.mp hyY
        have hx₀ : x₀ ∈ Ω ∧ gs (fs x₀) = z' := by
          simpa [X, Set.Finite.mem_toFinset] using hx₀X
        exact ⟨⟨hxΩ, by rw [hfx, hx₀.2]⟩, hfx⟩
    rw [hfib_eq]
    have hterm : ∀ x ∈ hfin_y.toFinset,
        detSign (fderiv ℝ (gs ∘ fs) x) = detSign (fderiv ℝ gs y) * detSign (fderiv ℝ fs x) := by
      intro x hx
      have hfx : fs x = y := (hfin_y.mem_toFinset.mp hx).2
      have hchain : fderiv ℝ (gs ∘ fs) x = (fderiv ℝ gs (fs x)).comp (fderiv ℝ fs x) :=
        fderiv_comp x ((hgs_cd.differentiable (by simp)).differentiableAt)
          ((hfs_cd.differentiable (by simp)).differentiableAt)
      rw [hchain, hfx, detSign_comp]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← regularDegree_eq_sum hfin_y]
    rw [brouwerDegree_eq_regularDegree hΩ_open hΩ_bdd hfs_cont.continuousOn
      (hfs_cd.of_le (by simp)).contDiffOn (hy_not_fs_fr y (hY_sub_U y hyY)) (hY_reg y hyY)]
  -- For each C ∈ S, finite preimage Y_C = C_η C ∩ gs⁻¹({z'})
  have hYC_fin : ∀ C ∈ S, (C_η C ∩ gs ⁻¹' {z'}).Finite := fun C hC =>
    finite_preimage_inter_of_isRegularValue (hCη_open C hC) (hCη_bdd C hC) hgs_cont.continuousOn
      (hgs_cd.of_le (by simp)).contDiffOn (hball_disj_gsCη C hC hz'_ball)
      (fun y hy hgy => hz'_reg_gs y (mem_biUnion hC hy) hgy)
  -- Express RHS as double sum over C ∈ S and y ∈ (hYC_fin C hC).toFinset
  have hRHS_eq :
      ∑ C ∈ S, brouwerDegree g C z * brouwerDegree f Ω (rep C) =
        ∑ C ∈ S, ∑ y ∈ (if hC : C ∈ S then (hYC_fin C hC).toFinset else ∅),
          detSign (fderiv ℝ gs y) * brouwerDegree fs Ω y := by
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [dite_eq_left_of_eq_true (eq_true hC), hRHS_reg C hC,
      regularDegree_eq_sum (hYC_fin C hC), Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyCη : y ∈ C_η C := ((hYC_fin C hC).mem_toFinset.mp hy).1
    obtain ⟨y₀, hy₀U, hCeq⟩ := hS_comp C hC
    have hyC : y ∈ connectedComponentIn U y₀ := hCeq ▸ hyCη.1
    have hyU : y ∈ U := connectedComponentIn_subset U y₀ hyC
    have hrepC : rep C ∈ connectedComponentIn U y₀ := hCeq ▸ hrep C hC
    have hdeg_eq : brouwerDegree fs Ω y = brouwerDegree f Ω (rep C) := by
      rw [hdeg_fs_eq_f y ⟨hyU, hyCη.2⟩]
      have h1 := brouwerDegree_eq_on_connectedComponentIn hΩ_open hΩ_bdd hf_cont hy₀U hyC
      have h2 := brouwerDegree_eq_on_connectedComponentIn hΩ_open hΩ_bdd hf_cont hy₀U hrepC
      linarith
    rw [hdeg_eq]
  -- Pairwise disjointness of C_η C for distinct C ∈ S
  have hYC_disj : (S : Set _).PairwiseDisjoint
      (fun C => if hC : C ∈ S then (hYC_fin C hC).toFinset else ∅) := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [Finset.mem_coe] at hC₁ hC₂
    rw [dite_eq_left_of_eq_true (eq_true hC₁), Set.Finite.mem_toFinset] at hy₁
    rw [dite_eq_left_of_eq_true (eq_true hC₂), Set.Finite.mem_toFinset] at hy₂
    obtain ⟨y₁, _, hC₁eq⟩ := hS_comp C₁ hC₁
    obtain ⟨y₂, _, hC₂eq⟩ := hS_comp C₂ hC₂
    have hdisj := disjoint_connectedComponentIn_of_ne (U := U) (y₁ := y₁) (y₂ := y₂) (by
      rw [← hC₁eq, ← hC₂eq]; exact hne)
    rw [← hC₁eq, ← hC₂eq] at hdisj
    exact Set.disjoint_left.mp hdisj hy₁.1.1 hy₂.1.1
  let Z : Finset (EuclideanSpace ℝ (Fin n)) :=
    S.biUnion (fun C => if hC : C ∈ S then (hYC_fin C hC).toFinset else ∅)
  have hRHS_sumZ :
      ∑ C ∈ S, brouwerDegree g C z * brouwerDegree f Ω (rep C) =
        ∑ y ∈ Z, detSign (fderiv ℝ gs y) * brouwerDegree fs Ω y := by
    rw [hRHS_eq]
    exact (Finset.sum_biUnion (s := S)
      (t := fun C => if hC : C ∈ S then (hYC_fin C hC).toFinset else ∅)
      (f := fun y => detSign (fderiv ℝ gs y) * brouwerDegree fs Ω y) hYC_disj).symm
  -- Compare ∑ y ∈ Y and ∑ y ∈ Z: their symmetric difference has brouwerDegree fs Ω y = 0!
  rw [hLHS_reg, hLHS_sumY, hRHS_sumZ]
  refine Finset.sum_subset_zero_on_sdiff (s₁ := Y ∩ Z) (s₂ := Y) Finset.inter_subset_left ?_ (fun _ _ => rfl) |>.symm.trans ?_
  · intro y hy
    have hyY : y ∈ Y := (Finset.mem_sdiff.mp hy).1
    have hyNotZ : y ∉ Z := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mpr ⟨hyY, h⟩)
    obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hyY
    obtain ⟨C, hCS_all, hfsxC, hfsxA⟩ := hfs_mem_S_all x hxX
    have hx : x ∈ Ω ∧ gs (fs x) = z' := by simpa [X, Set.Finite.mem_toFinset] using hxX
    have hC_not_S : C ∉ S := by
      intro hCS
      apply hyNotZ
      refine Finset.mem_biUnion.mpr ⟨C, hCS, ?_⟩
      rw [dite_eq_left_of_eq_true (eq_true hCS), Set.Finite.mem_toFinset]
      exact ⟨⟨hfsxC, hfsxA⟩, hx.2⟩
    have hC_unbdd : ¬ IsBounded C := by
      rcases Finset.mem_union.mp hCS_all with hCS | hCu
      · exact (hC_not_S hCS).elim
      · exact (Finset.mem_filter.mp hCu).2
    obtain ⟨y₀, hy₀U, hCeq⟩ := hS_all_comp C hCS_all
    have hyU : fs x ∈ U := by rw [hCeq] at hfsxC; exact connectedComponentIn_subset U y₀ hfsxC
    have hdeg0 : brouwerDegree fs Ω (fs x) = 0 := by
      rw [hdeg_fs_eq_f (fs x) ⟨hyU, hfsxA⟩]
      have hcomp_eq : connectedComponentIn U (fs x) = C := by
        rw [hCeq] at hfsxC ⊢; exact (connectedComponentIn_eq hfsxC).symm
      exact brouwerDegree_eq_zero_of_unbounded_component hΩ_open hΩ_bdd hf_cont hyU
        (by rwa [hcomp_eq])
    rw [hdeg0, mul_zero]
  · refine Finset.sum_subset_zero_on_sdiff (s₁ := Y ∩ Z) (s₂ := Z) Finset.inter_subset_right ?_ (fun _ _ => rfl)
    intro y hy
    have hyZ : y ∈ Z := (Finset.mem_sdiff.mp hy).1
    have hyNotY : y ∉ Y := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mpr ⟨h, hyZ⟩)
    obtain ⟨C, hCS, hyC⟩ := Finset.mem_biUnion.mp hyZ
    rw [dite_eq_left_of_eq_true (eq_true hCS), Set.Finite.mem_toFinset] at hyC
    obtain ⟨y₀, _, hCeq⟩ := hS_comp C hCS
    have hyU : y ∈ U := by
      have h := hyC.1.1; rw [hCeq] at h; exact connectedComponentIn_subset U y₀ h
    have hy_not_img : y ∉ fs '' Ω := by
      rintro ⟨x, hxΩ, rfl⟩
      apply hyNotY
      refine Finset.mem_image_of_mem fs ?_
      rw [Set.Finite.mem_toFinset]
      exact ⟨hxΩ, hyC.2⟩
    have hdeg0 : brouwerDegree fs Ω y = 0 :=
      brouwerDegree_eq_zero_of_not_mem_image hΩ_open hΩ_bdd hfs_cont.continuousOn
        (hy_not_fs_fr y ⟨hyU, hyC.1.2⟩) hy_not_img
    rw [hdeg0, mul_zero]

/-- **Leray's Product (Multiplication) Theorem** for `g` continuous on `f '' closure Ω`
(equivalently `closure (f '' Ω)`): for bounded open `Ω ⊆ ℝⁿ`, `f` continuous on `closure Ω`,
`g` continuous on `f '' closure Ω`, and `z ∉ (g ∘ f) '' frontier Ω`, if `S` is any finite
collection of bounded connected components of `(f '' frontier Ω)ᶜ` covering every bounded
component that meets `g ⁻¹' {z} ∩ f '' closure Ω`, and `rep C ∈ C` for each `C ∈ S`, then
`brouwerDegree (g ∘ f) Ω z = ∑ C ∈ S, brouwerDegree g C z * brouwerDegree f Ω (rep C)`. -/
theorem brouwerDegree_comp {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hg_cont : ContinuousOn g (f '' closure Ω))
    (hz : z ∉ (g ∘ f) '' frontier Ω)
    (S : Finset (Set (EuclideanSpace ℝ (Fin n))))
    (hS_comp : ∀ C ∈ S, ∃ y ∈ (f '' frontier Ω)ᶜ, C = connectedComponentIn (f '' frontier Ω)ᶜ y)
    (hS_bdd : ∀ C ∈ S, IsBounded C)
    (hS_cover : ∀ y ∈ f '' closure Ω, g y = z →
      IsBounded (connectedComponentIn (f '' frontier Ω)ᶜ y) → ∃ C ∈ S, y ∈ C)
    (rep : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (hrep : ∀ C ∈ S, rep C ∈ C) :
    brouwerDegree (g ∘ f) Ω z =
      ∑ C ∈ S, brouwerDegree g C z * brouwerDegree f Ω (rep C) := by
  have hf_clΩ_compact : IsCompact (f '' closure Ω) :=
    hΩ_bdd.isCompact_closure.image_of_continuousOn hf_cont
  obtain ⟨G, hG_cont, hG_eq⟩ :=
    exists_continuous_eqOn_of_isClosed hf_clΩ_compact.isClosed hg_cont
  have hGf_eq : EqOn (G ∘ f) (g ∘ f) (frontier Ω) := fun x hx =>
    hG_eq ⟨x, frontier_subset_closure hx, rfl⟩
  have hzG : z ∉ (G ∘ f) '' frontier Ω := by
    rintro ⟨x, hxfr, hGfx⟩
    exact hz ⟨x, hxfr, by rw [← hGf_eq hxfr]; exact hGfx⟩
  have hdeg_LHS : brouwerDegree (g ∘ f) Ω z = brouwerDegree (G ∘ f) Ω z :=
    brouwerDegree_eq_of_eqOn_frontier hΩ_open hΩ_bdd
      (hg_cont.comp hf_cont (mapsTo_image f (closure Ω)))
      (hG_cont.comp_continuousOn hf_cont) hz (fun x hx => (hGf_eq hx).symm)
  have hS_cover_G : ∀ y ∈ f '' closure Ω, G y = z →
      IsBounded (connectedComponentIn (f '' frontier Ω)ᶜ y) → ∃ C ∈ S, y ∈ C := by
    intro y hy hGy hbdd
    exact hS_cover y hy (by rw [← hG_eq hy]; exact hGy) hbdd
  rw [hdeg_LHS, brouwerDegree_comp_of_continuous hΩ_open hΩ_bdd hf_cont hG_cont hzG
    S hS_comp hS_bdd hS_cover_G rep hrep]
  refine Finset.sum_congr rfl fun C hC => ?_
  by_cases hdeg0 : brouwerDegree f Ω (rep C) = 0
  · simp [hdeg0]
  · obtain ⟨y₀, hy₀U, hCeq⟩ := hS_comp C hC
    let rC := rep C
    have hdeg0' : brouwerDegree f Ω rC ≠ 0 := hdeg0
    have hrC_mem : rC ∈ connectedComponentIn (f '' frontier Ω)ᶜ y₀ := hCeq ▸ hrep C hC
    have hC_sub_img : C ⊆ f '' Ω := by
      have hcomp : C = connectedComponentIn (f '' frontier Ω)ᶜ rC := by
        rw [hCeq, connectedComponentIn_eq hrC_mem]
      rw [hcomp]
      exact connectedComponentIn_subset_image_of_brouwerDegree_ne_zero hΩ_open hΩ_bdd hf_cont
        (connectedComponentIn_subset _ y₀ hrC_mem) hdeg0'
    have hclC_sub : closure C ⊆ f '' closure Ω := by
      calc closure C ⊆ closure (f '' Ω) := closure_mono hC_sub_img
        _ ⊆ closure (f '' closure Ω) := closure_mono (image_mono subset_closure)
        _ = f '' closure Ω := hf_clΩ_compact.isClosed.closure_eq
    have hC_open : IsOpen C := by
      rw [hCeq]
      exact ((hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure).image_of_continuousOn
        (hf_cont.mono frontier_subset_closure)).isClosed.isOpen_compl.connectedComponentIn
    have hz_not_GfrC : z ∉ G '' frontier C := by
      rintro ⟨y, hyfr, hGy⟩
      have hy_ffr : y ∈ f '' frontier Ω := by
        rw [hCeq] at hyfr
        exact frontier_connectedComponentIn_compl_subset
          ((hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure).image_of_continuousOn
            (hf_cont.mono frontier_subset_closure)).isClosed y₀ hyfr
      obtain ⟨x, hxfr, rfl⟩ := hy_ffr
      exact hzG ⟨x, hxfr, hGy⟩
    have hdeg_C : brouwerDegree G C z = brouwerDegree g C z :=
      brouwerDegree_eq_of_eqOn_frontier hC_open (hS_bdd C hC) hG_cont.continuousOn
        (hg_cont.mono hclC_sub) hz_not_GfrC
        (fun y hy => hG_eq (hclC_sub (frontier_subset_closure hy)))
    rw [hdeg_C]

/-- Existence form of Leray's product theorem: there exists a finite collection `S` of bounded
connected components of `(f '' frontier Ω)ᶜ` (with representatives `rep C ∈ C`) for which the
product formula holds. -/
theorem exists_finset_components_brouwerDegree_comp {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hg_cont : ContinuousOn g (f '' closure Ω))
    (hz : z ∉ (g ∘ f) '' frontier Ω) :
    ∃ (S : Finset (Set (EuclideanSpace ℝ (Fin n))))
      (rep : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)),
      (∀ C ∈ S, ∃ y ∈ (f '' frontier Ω)ᶜ, C = connectedComponentIn (f '' frontier Ω)ᶜ y) ∧
      (∀ C ∈ S, IsBounded C) ∧
      (∀ C ∈ S, rep C ∈ C) ∧
      brouwerDegree (g ∘ f) Ω z =
        ∑ C ∈ S, brouwerDegree g C z * brouwerDegree f Ω (rep C) := by
  classical
  have hclΩ_compact : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hf_frΩ_compact : IsCompact (f '' frontier Ω) :=
    (hclΩ_compact.of_isClosed_subset isClosed_frontier frontier_subset_closure).image_of_continuousOn
      (hf_cont.mono frontier_subset_closure)
  have hf_clΩ_compact : IsCompact (f '' closure Ω) :=
    hclΩ_compact.image_of_continuousOn hf_cont
  let U : Set (EuclideanSpace ℝ (Fin n)) := (f '' frontier Ω)ᶜ
  have hU_open : IsOpen U := hf_frΩ_compact.isClosed.isOpen_compl
  obtain ⟨G, hG_cont, hG_eq⟩ :=
    exists_continuous_eqOn_of_isClosed hf_clΩ_compact.isClosed hg_cont
  let K : Set (EuclideanSpace ℝ (Fin n)) := G ⁻¹' {z} ∩ f '' closure Ω
  have hK_compact : IsCompact K :=
    hf_clΩ_compact.of_isClosed_subset ((isClosed_singleton.preimage hG_cont).inter hf_clΩ_compact.isClosed)
      inter_subset_right
  have hK_sub_U : K ⊆ U := by
    rintro y ⟨hGy, hycl⟩ ⟨x, hxfr, rfl⟩
    exact hz ⟨x, hxfr, by rw [Function.comp, ← hG_eq hycl]; exact hGy⟩
  obtain ⟨T, hT_comp, hT_cover⟩ := exists_finset_connectedComponents_cover hU_open hK_compact hK_sub_U
  let S := T.filter IsBounded
  have hS_comp : ∀ C ∈ S, ∃ y ∈ U, C = connectedComponentIn U y :=
    fun C hC => hT_comp C (Finset.mem_filter.mp hC).1
  have hS_bdd : ∀ C ∈ S, IsBounded C := fun C hC => (Finset.mem_filter.mp hC).2
  have hS_ne : ∀ C ∈ S, C.Nonempty := by
    intro C hC
    obtain ⟨y, hyU, rfl⟩ := hS_comp C hC
    exact ⟨y, mem_connectedComponentIn hyU⟩
  let rep : Set (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) :=
    fun C => if h : C.Nonempty then h.some else 0
  have hrep : ∀ C ∈ S, rep C ∈ C := by
    intro C hC
    have hne := hS_ne C hC
    simpa [rep, dite_eq_left_of_eq_true (eq_true hne)] using hne.some_mem
  have hS_cover : ∀ y ∈ f '' closure Ω, g y = z →
      IsBounded (connectedComponentIn U y) → ∃ C ∈ S, y ∈ C := by
    intro y hycl hgy hbdd
    have hyK : y ∈ K := ⟨by simp [hG_eq hycl, hgy], hycl⟩
    obtain ⟨C, hCT, hyC⟩ := mem_iUnion₂.mp (hT_cover hyK)
    obtain ⟨y₀, _, hCeq⟩ := hT_comp C hCT
    have hCeq' : C = connectedComponentIn U y := by
      rw [hCeq] at hyC ⊢; exact connectedComponentIn_eq hyC
    exact ⟨C, Finset.mem_filter.mpr ⟨hCT, by rwa [hCeq']⟩, hyC⟩
  exact ⟨S, rep, hS_comp, hS_bdd, hrep,
    brouwerDegree_comp hΩ_open hΩ_bdd hf_cont hg_cont hz S hS_comp hS_bdd hS_cover rep hrep⟩

/-- Zero-component specialization of Leray's product theorem: if no bounded connected component of
`(f '' frontier Ω)ᶜ` meets `g ⁻¹' {z} ∩ f '' closure Ω`, then `brouwerDegree (g ∘ f) Ω z = 0`. -/
theorem brouwerDegree_comp_eq_zero_of_no_bounded_component {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {z : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hg_cont : Continuous g)
    (hz : z ∉ (g ∘ f) '' frontier Ω)
    (hno : ∀ y ∈ f '' closure Ω, g y = z →
      ¬ IsBounded (connectedComponentIn (f '' frontier Ω)ᶜ y)) :
    brouwerDegree (g ∘ f) Ω z = 0 := by
  have h := brouwerDegree_comp_of_continuous hΩ_open hΩ_bdd hf_cont hg_cont hz
    ∅ (by simp) (by simp) (fun y hy hgy hbdd => (hno y hy hgy hbdd).elim) (fun _ => 0) (by simp)
  simpa using h

/-- Single-component specialization of Leray's product theorem: if `C` is a bounded connected
component of `(f '' frontier Ω)ᶜ` with `y₀ ∈ C` and every bounded component meeting
`g ⁻¹' {z} ∩ f '' closure Ω` equals `C`, then
`brouwerDegree (g ∘ f) Ω z = brouwerDegree g C z * brouwerDegree f Ω y₀`. -/
theorem brouwerDegree_comp_of_single_component {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω C : Set (EuclideanSpace ℝ (Fin n))} {z y₀ : EuclideanSpace ℝ (Fin n)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω)
    (hf_cont : ContinuousOn f (closure Ω))
    (hg_cont : Continuous g)
    (hz : z ∉ (g ∘ f) '' frontier Ω)
    (hC_comp : ∃ y ∈ (f '' frontier Ω)ᶜ, C = connectedComponentIn (f '' frontier Ω)ᶜ y)
    (hC_bdd : IsBounded C)
    (hy₀ : y₀ ∈ C)
    (hC_cover : ∀ y ∈ f '' closure Ω, g y = z →
      IsBounded (connectedComponentIn (f '' frontier Ω)ᶜ y) → y ∈ C) :
    brouwerDegree (g ∘ f) Ω z = brouwerDegree g C z * brouwerDegree f Ω y₀ := by
  have h := brouwerDegree_comp_of_continuous hΩ_open hΩ_bdd hf_cont hg_cont hz
    {C} (by simpa using hC_comp) (by simpa using hC_bdd)
    (fun y hy hgy hbdd => ⟨C, Finset.mem_singleton_self C, hC_cover y hy hgy hbdd⟩)
    (fun _ => y₀) (by simpa using hy₀)
  simpa using h

end TruthMines.Core.Topology.InvarianceOfDomain
