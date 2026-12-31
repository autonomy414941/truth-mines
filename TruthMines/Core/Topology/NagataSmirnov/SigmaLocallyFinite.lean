/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Separation.Regular
import Mathlib.Data.Nat.Pairing
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Topology.Metrizable.Uniformity

set_option autoImplicit false

@[expose] public section

open Set Filter TopologicalSpace
open scoped Topology

namespace TruthMines.Core.Topology.NagataSmirnov

/-!
# $\sigma$-Locally Finite and $\sigma$-Discrete Bases

This module defines discrete families of sets, $\sigma$-locally finite bases, and
$\sigma$-discrete bases, and proves the two structural ingredients underlying the
Nagata–Smirnov and Bing metrization theorems:

1. Every regular space with a $\sigma$-locally finite basis is normal and has every open set
   equal to a countable union of closed sets ($F_\sigma$).
2. Every open cover of a pseudometric space admits a $\sigma$-discrete open refinement (Bing's
   well-ordering construction), and consequently every pseudometrizable (and every metrizable)
   space has a $\sigma$-discrete basis.

## References

- R. H. Bing, "Metrization of topological spaces," *Canadian Journal of Mathematics* 3 (1951),
  175–186.
- J. Nagata, "On a necessary and sufficient condition of metrizability," *Journal of the
  Institute of Polytechnics, Osaka City University* 1 (1950), 93–100.
- Yu. M. Smirnov, "A necessary and sufficient condition for metrizability of a topological space,"
  *Doklady Akademii Nauk SSSR* 77 (1951), 197–200.
- J. R. Munkres, *Topology* (2nd ed., Prentice Hall, 2000), §40, Lemma 40.1 & Theorem 40.3.
- R. Engelking, *General Topology* (rev. ed., Heldermann, 1989), §4.4, Theorem 4.4.1.
-/

/-- A family of sets `f : ι → Set X` is *discrete* if every point of `X` has a neighborhood
meeting at most one member of the family. -/
def IsDiscreteFamily {ι X : Type*} [TopologicalSpace X] (f : ι → Set X) : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, ({i : ι | (f i ∩ U).Nonempty}).Subsingleton

/-- Every discrete family of sets is locally finite. -/
theorem IsDiscreteFamily.locallyFinite {ι X : Type*} [TopologicalSpace X] {f : ι → Set X}
    (hf : IsDiscreteFamily f) : LocallyFinite f := by
  intro x
  obtain ⟨U, hU, hsub⟩ := hf x
  exact ⟨U, hU, hsub.finite⟩

/-- Passing from an indexed discrete family to its range preserves discreteness. -/
theorem IsDiscreteFamily.on_range {ι X : Type*} [TopologicalSpace X] {f : ι → Set X}
    (hf : IsDiscreteFamily f) : IsDiscreteFamily (fun s : Set.range f => (s : Set X)) := by
  intro x
  obtain ⟨U, hU, hsub⟩ := hf x
  refine ⟨U, hU, ?_⟩
  rintro ⟨s₁, i₁, rfl⟩ hs₁ ⟨s₂, i₂, rfl⟩ hs₂
  have hi : i₁ = i₂ := hsub hs₁ hs₂
  subst hi
  rfl

/-- A topological space has a *$\sigma$-locally finite basis* if it has a topological basis
expressible as a countable union of locally finite families. -/
def HasSigmaLocallyFiniteBasis (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ B : ℕ → Set (Set X),
    (∀ n, LocallyFinite (fun s : B n => (s : Set X))) ∧
    TopologicalSpace.IsTopologicalBasis (⋃ n, B n)

/-- A topological space has a *$\sigma$-discrete basis* if it has a topological basis
expressible as a countable union of discrete families. -/
def HasSigmaDiscreteBasis (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ B : ℕ → Set (Set X),
    (∀ n, IsDiscreteFamily (fun s : B n => (s : Set X))) ∧
    TopologicalSpace.IsTopologicalBasis (⋃ n, B n)

/-- Every space with a $\sigma$-discrete basis has a $\sigma$-locally finite basis. -/
theorem HasSigmaDiscreteBasis.hasSigmaLocallyFiniteBasis {X : Type*} [TopologicalSpace X]
    (h : HasSigmaDiscreteBasis X) : HasSigmaLocallyFiniteBasis X := by
  obtain ⟨B, hdisc, hbasis⟩ := h
  exact ⟨B, fun n => (hdisc n).locallyFinite, hbasis⟩

/-- In a regular space with a $\sigma$-locally finite basis, every open set `U` is a countable
union of open sets whose closures are contained in `U`. -/
theorem exists_open_iUnion_closure_subset_of_sigmaLocallyFiniteBasis
    {X : Type*} [TopologicalSpace X] [RegularSpace X]
    (hB : HasSigmaLocallyFiniteBasis X) {U : Set X} (hU : IsOpen U) :
    ∃ V : ℕ → Set X, (∀ n, IsOpen (V n)) ∧ (∀ n, closure (V n) ⊆ U) ∧ U = ⋃ n, V n := by
  obtain ⟨B, hLF, hbasis⟩ := hB
  let V : ℕ → Set X := fun n =>
    ⋃ s : {s : B n // closure (s : Set X) ⊆ U}, (s.1 : Set X)
  refine ⟨V, ?_, ?_, ?_⟩
  · intro n
    refine isOpen_iUnion fun s => hbasis.isOpen ?_
    exact mem_iUnion.mpr ⟨n, s.1.2⟩
  · intro n
    have hlf_sub : LocallyFinite (fun s : {s : B n // closure (s : Set X) ⊆ U} => (s.1 : Set X)) :=
      (hLF n).comp_injective Subtype.val_injective
    rw [hlf_sub.closure_iUnion]
    exact iUnion_subset fun s => s.2
  · apply Subset.antisymm
    · intro x hx
      have hU_nhds : U ∈ 𝓝 x := hU.mem_nhds hx
      obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hCU⟩ := (closed_nhds_basis x).mem_iff.mp hU_nhds
      obtain ⟨W, hW_mem, hxW, hWC⟩ := hbasis.mem_nhds_iff.mp hC_nhds
      obtain ⟨n, hW_Bn⟩ := mem_iUnion.mp hW_mem
      have hcl : closure W ⊆ U := (closure_minimal hWC hC_closed).trans hCU
      exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨⟨W, hW_Bn⟩, hcl⟩, hxW⟩⟩
    · refine iUnion_subset fun n => iUnion_subset fun s => ?_
      exact subset_closure.trans s.2

/-- In a regular space with a $\sigma$-locally finite basis, every open set is an $F_\sigma$ set
(a countable union of closed sets). -/
theorem isFsigma_of_isOpen_of_sigmaLocallyFiniteBasis
    {X : Type*} [TopologicalSpace X] [RegularSpace X]
    (hB : HasSigmaLocallyFiniteBasis X) {U : Set X} (hU : IsOpen U) :
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ U = ⋃ n, F n := by
  obtain ⟨V, _, hcl, hcov⟩ :=
    exists_open_iUnion_closure_subset_of_sigmaLocallyFiniteBasis hB hU
  refine ⟨fun n => closure (V n), fun _ => isClosed_closure, ?_⟩
  apply Subset.antisymm
  · rw [hcov]
    exact iUnion_mono fun _ => subset_closure
  · exact iUnion_subset hcl

/-- Every regular space with a $\sigma$-locally finite basis is normal (Munkres Lemma 40.1). -/
theorem normalSpace_of_sigmaLocallyFiniteBasis
    {X : Type*} [TopologicalSpace X] [RegularSpace X]
    (hB : HasSigmaLocallyFiniteBasis X) : NormalSpace X := by
  refine ⟨fun A C hA hC hAC => ?_⟩
  obtain ⟨U, hUo, hUcl, hUcov⟩ :=
    exists_open_iUnion_closure_subset_of_sigmaLocallyFiniteBasis hB hC.isOpen_compl
  obtain ⟨V, hVo, hVcl, hVcov⟩ :=
    exists_open_iUnion_closure_subset_of_sigmaLocallyFiniteBasis hB hA.isOpen_compl
  let U' : ℕ → Set X := fun n => U n \ ⋃ k ≤ n, closure (V k)
  let V' : ℕ → Set X := fun n => V n \ ⋃ k ≤ n, closure (U k)
  have hU'_open : ∀ n, IsOpen (U' n) := fun n =>
    (hUo n).sdiff <| (finite_le_nat n).isClosed_biUnion fun _ _ => isClosed_closure
  have hV'_open : ∀ n, IsOpen (V' n) := fun n =>
    (hVo n).sdiff <| (finite_le_nat n).isClosed_biUnion fun _ _ => isClosed_closure
  refine ⟨⋃ n, U' n, ⋃ n, V' n, isOpen_iUnion hU'_open, isOpen_iUnion hV'_open, ?_, ?_, ?_⟩
  · intro x hxA
    have hxCc : x ∈ Cᶜ := fun hxC => hAC.le_bot ⟨hxA, hxC⟩
    rw [hUcov] at hxCc
    obtain ⟨n, hxn⟩ := mem_iUnion.mp hxCc
    refine mem_iUnion.mpr ⟨n, hxn, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro k _ hxk
    exact hVcl k hxk hxA
  · intro x hxC
    have hxAc : x ∈ Aᶜ := fun hxA => hAC.le_bot ⟨hxA, hxC⟩
    rw [hVcov] at hxAc
    obtain ⟨n, hxn⟩ := mem_iUnion.mp hxAc
    refine mem_iUnion.mpr ⟨n, hxn, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro k _ hxk
    exact hUcl k hxk hxC
  · rw [disjoint_left]
    intro x hxU hxV
    obtain ⟨m, hxm⟩ := mem_iUnion.mp hxU
    obtain ⟨n, hxn⟩ := mem_iUnion.mp hxV
    rcases le_total m n with hmn | hnm
    · exact hxn.2 (mem_biUnion hmn (subset_closure hxm.1))
    · exact hxm.2 (mem_biUnion hnm (subset_closure hxn.1))

/-- **Bing's / Stone's $\sigma$-discrete refinement theorem**: every open cover of a pseudometric
space admits a $\sigma$-discrete open refinement (Engelking Theorem 4.4.1). -/
theorem exists_sigmaDiscrete_open_refinement_of_pseudoMetricSpace
    {X ι : Type*} [PseudoMetricSpace X]
    (U : ι → Set X) (hUo : ∀ i, IsOpen (U i)) (hUcov : ⋃ i, U i = univ) :
    ∃ V : ℕ → ι → Set X,
      (∀ n i, IsOpen (V n i)) ∧
      (∀ n i, V n i ⊆ U i) ∧
      (∀ n, IsDiscreteFamily (V n)) ∧
      (⋃ n, ⋃ i, V n i) = univ := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT ι
  let r : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hr_pos : ∀ n, 0 < r n := fun n => by positivity
  let C : ℕ → ι → Set X := fun n i =>
    {x : X | Metric.ball x (3 * r n) ⊆ U i ∧ ∀ j : ι, j < i → x ∉ U j}
  let V : ℕ → ι → Set X := fun n i =>
    ⋃ x ∈ C n i, Metric.ball x (r n)
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro n i
    exact isOpen_biUnion fun _ _ => Metric.isOpen_ball
  · intro n i z hz
    obtain ⟨x, hxC, hzx⟩ := mem_iUnion₂.mp hz
    apply hxC.1
    rw [Metric.mem_ball] at hzx ⊢
    linarith [hr_pos n]
  · intro n w
    refine ⟨Metric.ball w (r (n + 1)), Metric.ball_mem_nhds w (hr_pos (n + 1)), ?_⟩
    have hnotlt : ∀ {a b : ι}, a < b →
        ¬ ((V n a ∩ Metric.ball w (r (n + 1))).Nonempty ∧
           (V n b ∩ Metric.ball w (r (n + 1))).Nonempty) := by
      intro a b hab ⟨⟨z₁, hz₁V, hz₁w⟩, ⟨z₂, hz₂V, hz₂w⟩⟩
      obtain ⟨x₁, hx₁C, hzx₁⟩ := mem_iUnion₂.mp hz₁V
      obtain ⟨x₂, hx₂C, hzx₂⟩ := mem_iUnion₂.mp hz₂V
      rw [Metric.mem_ball] at hz₁w hz₂w hzx₁ hzx₂
      have hdist : dist x₂ x₁ < 3 * r n := by
        have h1 : dist x₂ x₁ ≤ dist x₂ z₂ + dist z₂ w + dist w z₁ + dist z₁ x₁ := by
          linarith [dist_triangle x₂ z₂ x₁, dist_triangle z₂ w x₁, dist_triangle w z₁ x₁]
        have hr_step : r (n + 1) + r (n + 1) = r n := by
          change (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n
          ring
        rw [dist_comm x₂ z₂, dist_comm w z₁] at h1
        linarith
      exact hx₂C.2 a hab (hx₁C.1 (by rwa [Metric.mem_ball]))
    intro i hi j hj
    by_contra hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hnotlt hlt ⟨hi, hj⟩
    · exact hnotlt hgt ⟨hj, hi⟩
  · refine eq_univ_of_forall fun x => ?_
    have hS : {i : ι | x ∈ U i}.Nonempty := by
      have hx : x ∈ ⋃ i, U i := by rw [hUcov]; trivial
      exact mem_iUnion.mp hx
    let i := (wellFounded_lt (α := ι)).min {i : ι | x ∈ U i} hS
    have hi_mem : x ∈ U i := (wellFounded_lt (α := ι)).min_mem {i : ι | x ∈ U i} hS
    have hi_min : ∀ j : ι, j < i → x ∉ U j := fun j hj hxj =>
      (wellFounded_lt (α := ι)).not_lt_min {i : ι | x ∈ U i} hxj hj
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hUo i) x hi_mem
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 3 by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
    have hxC : x ∈ C n i := by
      refine ⟨fun y hy => hball ?_, hi_min⟩
      rw [Metric.mem_ball] at hy ⊢
      change dist y x < 3 * (1 / 2 : ℝ) ^ n at hy
      linarith
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨x, hxC, Metric.mem_ball_self (hr_pos n)⟩⟩⟩

/-- Every pseudometrizable space has a $\sigma$-discrete basis (Bing 1951). -/
theorem hasSigmaDiscreteBasis_of_pseudoMetrizableSpace
    (X : Type*) [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] :
    HasSigmaDiscreteBasis X := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have hcov : ∀ k : ℕ, ⋃ a : X, Metric.ball a ((1 / 2 : ℝ) ^ k) = univ := fun k =>
    eq_univ_of_forall fun x =>
      mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩
  choose V hVo hVsub hVdisc hVcov using fun k : ℕ =>
    exists_sigmaDiscrete_open_refinement_of_pseudoMetricSpace
      (fun a : X => Metric.ball a ((1 / 2 : ℝ) ^ k))
      (fun _ => Metric.isOpen_ball) (hcov k)
  let B : ℕ → Set (Set X) := fun m => Set.range (V (Nat.unpair m).1 (Nat.unpair m).2)
  refine ⟨B, fun m => (hVdisc (Nat.unpair m).1 (Nat.unpair m).2).on_range, ?_⟩
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro u hu
    obtain ⟨m, a, rfl⟩ := mem_iUnion.mp hu
    exact hVo _ _ _
  · intro x O hxO hOo
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOo x hxO
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
    have hx_cov : x ∈ ⋃ n, ⋃ a, V k n a := by rw [hVcov k]; trivial
    obtain ⟨n, hx_n⟩ := mem_iUnion.mp hx_cov
    obtain ⟨a, hx_a⟩ := mem_iUnion.mp hx_n
    refine ⟨V k n a, ?_, hx_a, ?_⟩
    · refine mem_iUnion.mpr ⟨Nat.pair k n, ?_⟩
      change V k n a ∈ Set.range (V (Nat.unpair (Nat.pair k n)).1 (Nat.unpair (Nat.pair k n)).2)
      rw [Nat.unpair_pair]
      exact ⟨a, rfl⟩
    · intro y hy
      apply hball
      have hxa : dist x a < (1 / 2 : ℝ) ^ k := Metric.mem_ball.mp (hVsub k n a hx_a)
      have hya : dist y a < (1 / 2 : ℝ) ^ k := Metric.mem_ball.mp (hVsub k n a hy)
      rw [Metric.mem_ball]
      calc
        dist y x ≤ dist y a + dist a x := dist_triangle y a x
        _ = dist y a + dist x a := by rw [dist_comm a x]
        _ < (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k := add_lt_add hya hxa
        _ < ε := by linarith

/-- Every metrizable space has a $\sigma$-discrete basis (Bing 1951). -/
theorem hasSigmaDiscreteBasis_of_metrizableSpace
    (X : Type*) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    HasSigmaDiscreteBasis X :=
  hasSigmaDiscreteBasis_of_pseudoMetrizableSpace X

/-- Every metrizable space has a $\sigma$-locally finite basis. -/
theorem hasSigmaLocallyFiniteBasis_of_metrizableSpace
    (X : Type*) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] :
    HasSigmaLocallyFiniteBasis X :=
  (hasSigmaDiscreteBasis_of_metrizableSpace X).hasSigmaLocallyFiniteBasis

end TruthMines.Core.Topology.NagataSmirnov
