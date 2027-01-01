/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Sequences

/-! # One subsequence for the countable compact kernel bank

Different indices may have different compact domains. In particular a
winding kernel on a particular torus need not be identified with any
infinite-lattice translation class. The sequence converges in the
actual supremum metric on each bounded continuous function space.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.TerminalPrecompactness

open Set Filter
open scoped Topology BoundedContinuousFunction

variable {I : Type*} {X : I → Type*} [∀ i, TopologicalSpace (X i)]

/-- The kernels are actual continuous bounded functions on their own domains. -/
abbrev KernelBank (X : I → Type*) [∀ i, TopologicalSpace (X i)] :=
  (i : I) → X i →ᵇ ℝ

variable [Countable I] [∀ i, CompactSpace (X i)]

/-- Countable Arzelà–Ascoli, via compactness and first countability of the
product of the compact closures. This chooses one strict subsequence for
every kernel, including every independently indexed winding term. -/
theorem exists_common_kernel_subseq (K : ℕ → KernelBank X)
    (hb : ∀ i, ∃ M : ℝ, ∀ n, ‖K n i‖ ≤ M)
    (he : ∀ i, Equicontinuous
      ((↑) : (range (fun n => K n i)) → X i → ℝ)) :
    ∃ (φ : ℕ → ℕ) (Klim : KernelBank X), StrictMono φ ∧
      (∀ i, Klim i ∈ closure (range (fun n => K n i))) ∧
      ∀ i, Tendsto (fun n => K (φ n) i) atTop (𝓝 (Klim i)) := by
  classical
  let S (i : I) := closure (range (fun n => K n i))
  have hS (i : I) : IsCompact (S i) := by
    obtain ⟨M,hM⟩ := hb i
    refine BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall 0 M) (isCompact_closedBall 0 M) _ ?_ (he i)
    intro F x hF
    obtain ⟨n,rfl⟩ := hF
    simpa [Metric.mem_closedBall, dist_eq_norm] using
      (BoundedContinuousFunction.norm_coe_le_norm (K n i) x).trans (hM n)
  have hCS : IsCompact (Set.pi Set.univ S) := isCompact_univ_pi hS
  have hK (n : ℕ) : K n ∈ Set.pi Set.univ S := fun i _ =>
    subset_closure (mem_range_self n)
  obtain ⟨Klim,hlim0,φ,hφ,hlim⟩ := hCS.tendsto_subseq hK
  refine ⟨φ,Klim,hφ,fun i => hlim0 i (mem_univ i),fun i => ?_⟩
  exact (tendsto_pi_nhds.mp hlim) i

omit [Countable I] [∀ i, CompactSpace (X i)] in
/-- Preservation of every closed kernel constraint, such as a common norm
bound or a gauge, translation, or hypercubic symmetry equation. -/
theorem common_kernel_subseq_closed {K : ℕ → KernelBank X} {Klim : KernelBank X}
    (h : ∀ i, Klim i ∈ closure (range (fun n => K n i)))
    (C : (i : I) → Set (X i →ᵇ ℝ)) (hc : ∀ i, IsClosed (C i))
    (hK : ∀ n i, K n i ∈ C i) : ∀ i, Klim i ∈ C i := by
  intro i
  exact closure_minimal (range_subset_iff.mpr fun n => hK n i) (hc i) (h i)

omit [Countable I] [∀ i, CompactSpace (X i)] in
/-- Norm bounds on every individual kernel pass to the extracted limit. -/
theorem kernel_limit_norm_bound {K : ℕ → KernelBank X} {Klim : KernelBank X}
    (hlim : ∀ i, Tendsto (fun n => K n i) atTop (𝓝 (Klim i)))
    (M : I → ℝ) (hb : ∀ n i, ‖K n i‖ ≤ M i) :
    ∀ i, ‖Klim i‖ ≤ M i :=
  fun i => le_of_tendsto' (hlim i).norm (fun n => hb n i)

omit [Countable I] [∀ i, CompactSpace (X i)] in
/-- Every pointwise symmetry identity, even one relating two different
kernel domains, passes to the same limit. The argument uses actual
uniform limits of the functions, not a symmetry on the index set alone. -/
theorem kernel_limit_symmetry {K : ℕ → KernelBank X} {Klim : KernelBank X}
    (hlim : ∀ i, Tendsto (fun n => K n i) atTop (𝓝 (Klim i)))
    (i j : I) (g : X i → X j) (hs : ∀ n x, K n i x = K n j (g x)) :
    ∀ x, Klim i x = Klim j (g x) := by
  intro x
  have hi := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hlim i)).tendsto_at x
  have hj := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hlim j)).tendsto_at (g x)
  exact tendsto_nhds_unique hi (by simpa only [hs] using hj)

end TruthMines.Results.YangMills4DMassGap.TerminalPrecompactness
