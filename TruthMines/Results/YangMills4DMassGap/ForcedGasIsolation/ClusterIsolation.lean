/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation.CoveredSplit
public import TruthMines.Core.Probability.StatMech.ClusterExpansion.Convergence

/-! # The actual deleted-cluster exponential and bad factor

All cluster coefficients are the native Ursell coefficients. KP provides
the real logarithm of the unconstrained partition. The signed mandatory
cover is not logged: it factors as that positive unconstrained partition
times a finite sum of core weights and exponentials of deleted cluster
sums.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation

open Finset Set
open scoped BigOperators Nat
open TruthMines.Results.YangMills4DMassGap.MandatoryCover
open TruthMines.Core.Probability.StatMech

variable {P X : Type*} [DecidableEq X]

abbrev Cluster (P : Type*) := Σ n : ℕ, Fin n → P

/-- The real part of the actual complex Ursell cluster weight, for a
real activity. In this case its imaginary part vanishes identically. -/
def clusterReal (support : P → Finset X) (K : P → ℝ) (c : Cluster P) : ℝ :=
  (polymerClusterWeight (supportGraph support) (fun p => (K p : ℂ)) c).re

omit [DecidableEq X] in
theorem clusterReal_cast (support : P → Finset X) (K : P → ℝ) (c : Cluster P) :
    (clusterReal support K c : ℂ) =
      polymerClusterWeight (supportGraph support) (fun p => (K p : ℂ)) c := by
  let v : ℝ := (ursell (incompatibilityGraph (supportGraph support) c.2) : ℝ) /
    (c.1 ! : ℝ) * ∏ i, K (c.2 i)
  have hv : (v : ℂ) = polymerClusterWeight (supportGraph support) (fun p => (K p : ℂ)) c := by
    simp [v, polymerClusterWeight, Complex.ofReal_prod]
  rw [clusterReal, ← hv, Complex.ofReal_re]

/-- A cluster touches a physical set of sites if some actual member
polymer has support meeting the set. -/
def touches (support : P → Finset X) (U : Finset X) (c : Cluster P) : Prop :=
  ∃ i, ¬Disjoint (support (c.2 i)) U

/-- Extend the finite-volume cluster series by zero outside its actual
polymer family, retaining the native Ursell weights. -/
def clusterOn (polymers : Finset P) (support : P → Finset X) (K : P → ℝ) :
    Cluster P → ℝ :=
  (clustersIn (polymers : Set P)).indicator (clusterReal support K)

/-- Actual real cluster log on a finite polymer volume. -/
def clusterLog (polymers : Finset P) (support : P → Finset X) (K : P → ℝ) : ℝ :=
  ∑' c, clusterOn polymers support K c

/-- Sum of exactly those finite-volume cluster weights deleted by
removing every polymer that touches the site set U. -/
def deletedLog (polymers : Finset P) (support : P → Finset X)
    (K : P → ℝ) (U : Finset X) : ℝ :=
  ∑' c, ({c : Cluster P | touches support U c} : Set (Cluster P)).indicator
    (clusterOn polymers support K) c

omit [DecidableEq X] in
theorem complex_kp_of_real {support : P → Finset X} {K a : P → ℝ}
    (h : KoteckyPreissCondition (supportGraph support) K a) :
    KoteckyPreissCondition (supportGraph support) (fun p => (K p : ℂ)) a := by
  simpa [KoteckyPreissCondition, Complex.norm_real, Real.norm_eq_abs] using h

omit [DecidableEq X] in
theorem clusterOn_summable (polymers : Finset P) (support : P → Finset X) {K a : P → ℝ}
    (h : KoteckyPreissCondition (supportGraph support) K a) :
    Summable (clusterOn polymers support K) := by
  have hs := ((complex_kp_of_real h).finite_volume polymers).2.1
  have hs' := hs.of_norm
  have hr := (Complex.hasSum_re hs'.hasSum).summable
  exact summable_subtype_iff_indicator.mp hr

omit [DecidableEq X] in
theorem exp_clusterLog_eq_partition (polymers : Finset P) (support : P → Finset X)
    {K a : P → ℝ} (h : KoteckyPreissCondition (supportGraph support) K a) :
    Real.exp (clusterLog polymers support K) =
      polymerPartition (supportGraph support) polymers K := by
  have hc := (complex_kp_of_real h).finite_volume polymers
  have he := hc.2.2
  have hcast : (clusterLog polymers support K : ℂ) =
      ∑' c : clustersIn (polymers : Set P),
        polymerClusterWeight (supportGraph support) (fun p => (K p : ℂ)) c := by
    rw [clusterLog, clusterOn, ← _root_.tsum_subtype, Complex.ofReal_tsum]
    simp_rw [clusterReal_cast]
  have hpart := map_polymerPartition (G := supportGraph support) Complex.ofRealHom polymers K
  change ((polymerPartition (supportGraph support) polymers K : ℝ) : ℂ) =
    polymerPartition (supportGraph support) polymers (fun p => (K p : ℂ)) at hpart
  apply Complex.ofReal_injective
  rw [Complex.ofReal_exp, hcast, he, ← hpart]

/-- The exact finite-volume split of cluster weights into the residual
support family and clusters meeting the deleted union. -/
theorem clusterOn_split (polymers : Finset P) (support : P → Finset X)
    (K : P → ℝ) (F : Finset P) (c : Cluster P) :
    clusterOn polymers support K c =
      clusterOn (available polymers support F) support K c +
        ({c : Cluster P | touches support (covered support F) c} : Set (Cluster P)).indicator
          (clusterOn polymers support K) c := by
  classical
  have hmem :
      c ∈ clustersIn (available polymers support F : Set P) ↔
        c ∈ clustersIn (polymers : Set P) ∧ ¬touches support (covered support F) c := by
    simp only [clustersIn, Set.mem_ofPred_eq, Finset.mem_coe,available,mem_filter,touches]
    push Not
    exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,
      fun h i => ⟨h.1 i,h.2 i⟩⟩
  by_cases hc : c ∈ clustersIn (polymers : Set P) <;>
    by_cases ht : touches support (covered support F) c <;>
      simp [clusterOn,hmem,hc,ht]

theorem clusterLog_split (polymers : Finset P) (support : P → Finset X) {K a : P → ℝ}
    (h : KoteckyPreissCondition (supportGraph support) K a) (F : Finset P) :
    clusterLog polymers support K =
      clusterLog (available polymers support F) support K +
        deletedLog polymers support K (covered support F) := by
  unfold clusterLog deletedLog
  rw [← (clusterOn_summable _ _ h).tsum_add
    ((clusterOn_summable polymers support h).indicator _)]
  exact tsum_congr (clusterOn_split polymers support K F)

theorem residual_partition_eq (polymers : Finset P) (support : P → Finset X)
    {K a : P → ℝ} (h : KoteckyPreissCondition (supportGraph support) K a) (F : Finset P) :
    polymerPartition (supportGraph support) (available polymers support F) K =
      Real.exp (clusterLog polymers support K) *
        Real.exp (-deletedLog polymers support K (covered support F)) := by
  rw [← exp_clusterLog_eq_partition _ _ h, ← Real.exp_add]
  congr 1
  linarith [clusterLog_split polymers support h F]

/-- The literal signed bad factor. No logarithm of this quantity is taken. -/
def badFactor (polymers : Finset P) (support : P → Finset X)
    (K : P → ℝ) (bad : Finset X) : ℝ :=
  ∑ F ∈ forcedCores polymers support bad,
    (∏ p ∈ F, K p) * Real.exp (-deletedLog polymers support K (covered support F))

theorem mandatoryGas_factorization (polymers : Finset P) (support : P → Finset X)
    (bad : Finset X) {K a : P → ℝ} (hn : ∀ p, (support p).Nonempty)
    (hKP : KoteckyPreissCondition (supportGraph support) K a) :
    mandatoryGas polymers support bad K =
      Real.exp (clusterLog polymers support K) * badFactor polymers support K bad := by
  classical
  rw [mandatoryGas_split _ _ _ _ hn, badFactor, mul_sum]
  refine sum_congr rfl fun F _ => ?_
  rw [residual_partition_eq _ _ hKP]
  ring

/-- Pointwise factorization of the original action-weighted density.
Here W = -clusterLog, a real number, and badFactor need not be positive. -/
theorem action_weighted_factorization (polymers : Finset P) (support : P → Finset X)
    (bad : Finset X) {K a : P → ℝ} (A : ℝ) (hn : ∀ p, (support p).Nonempty)
    (hKP : KoteckyPreissCondition (supportGraph support) K a) :
    Real.exp (-A) * mandatoryGas polymers support bad K =
      Real.exp (-A - (-clusterLog polymers support K)) * badFactor polymers support K bad := by
  rw [mandatoryGas_factorization _ _ _ hn hKP, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

omit [DecidableEq X] in
theorem deletedLog_empty (polymers : Finset P) (support : P → Finset X) (K : P → ℝ) :
    deletedLog polymers support K ∅ = 0 := by
  simp [deletedLog,touches]

theorem forcedCores_empty (polymers : Finset P) (support : P → Finset X) :
    forcedCores polymers support ∅ = {∅} := by
  classical
  ext F
  rw [mem_forcedCores,mem_coverFamilies,Finset.mem_singleton]
  constructor
  · rintro ⟨_,h⟩
    exact eq_empty_iff_forall_notMem.mpr (fun p hp => h p hp (disjoint_empty_right _))
  · rintro rfl
    simp [covered]

theorem badFactor_empty (polymers : Finset P) (support : P → Finset X) (K : P → ℝ) :
    badFactor polymers support K ∅ = 1 := by
  classical
  rw [badFactor,forcedCores_empty]
  simp [covered,deletedLog_empty]

end TruthMines.Results.YangMills4DMassGap.ForcedGasIsolation
