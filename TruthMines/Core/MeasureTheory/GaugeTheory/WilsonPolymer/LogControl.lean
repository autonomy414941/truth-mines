module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.Convergence
public import TruthMines.Core.Probability.StatMech.ClusterExpansion.Correlations

/-! # Uniform boundary and bulk estimates for the Wilson logarithm

Removing actual faces from a finite volume changes its analytic
logarithm by at most the number removed. This counts connected
clusters through the removed plaquettes, including clusters with
repeated polymers. The estimate is uniform on the entire strong
coupling disk and does not compare complex Gibbs probabilities.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Finset SimpleGraph MeasureTheory
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex
open TruthMines.Core.Probability.StatMech
namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {L : Fin 4→ℕ} [∀ μ,NeZero (L μ)]

private def logDomain (A : Finset (Plaquette4D L)) : Set (WilsonCluster L) :=
  clustersIn (polymersIn (faceGraph L) A : Set (FacePolymer L))

private theorem mem_logDomain {A : Finset (Plaquette4D L)} {c : WilsonCluster L} :
    c∈logDomain A ↔ ∀ i,(c.2 i).val⊆A := by
  simp [logDomain,clustersIn,polymersIn]

private theorem logDomain_mono {A B : Finset (Plaquette4D L)} (h : A⊆B) :
    logDomain A⊆logDomain B := fun _ hc=>mem_logDomain.mpr fun i=>
      (mem_logDomain.mp hc i).trans h

private def rootedWeight (N : ℕ) (β : ℂ) (p : Plaquette4D L) : WilsonCluster L→ℝ :=
  {c | clusterContainsFace c p}.indicator
    (fun c=>‖wilsonClusterWeight N β c‖*Real.exp (clusterSize c:ℝ))

private theorem rootedWeight_nonneg (N : ℕ) (β : ℂ) (p : Plaquette4D L) (c : WilsonCluster L) :
    0≤rootedWeight N β p c :=
  Set.indicator_nonneg (fun _ _=>by positivity) _

private theorem rootedWeight_bound {N : ℕ} (β : ℂ) (aRate : ℝ)
    (hk : KoteckyPreissCondition (incompatGraph (faceGraph L))
      (fun P : FacePolymer L=>‖occupiedActivity N β P.val‖*Real.exp (P.val.card:ℝ))
      (fun P=>aRate*(P.val.card:ℝ))) (p : Plaquette4D L) :
    Summable (rootedWeight N β p) ∧ ∑' c,rootedWeight N β p c≤aRate := by
  obtain ⟨hs,hm⟩ := touching_cluster_weighted_bound_of_condition β aRate hk p
  exact ⟨summable_subtype_iff_indicator.mp hs,by
    rw [rootedWeight,←_root_.tsum_subtype]
    exact hm⟩

private theorem weight_le_rooted {N : ℕ} (β : ℂ) (p : Plaquette4D L) (c : WilsonCluster L)
    (hp : clusterContainsFace c p) : ‖wilsonClusterWeight N β c‖≤rootedWeight N β p c := by
  rw [rootedWeight,Set.indicator_of_mem
    (show c ∈ {c' : WilsonCluster L | clusterContainsFace c' p} from hp)]
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (Nat.cast_nonneg _))

private theorem summable_domain {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : ‖β‖≤strongCouplingRadius) (A : Finset (Plaquette4D L)) :
    Summable ((logDomain A).indicator (wilsonClusterWeight N β)) := by
  apply Summable.of_norm
  rw [show (fun c=>‖(logDomain A).indicator (wilsonClusterWeight N β) c‖)=
    (logDomain A).indicator (fun c=>‖wilsonClusterWeight N β c‖) by
      funext c; exact norm_indicator_eq_indicator_norm _ _]
  exact summable_subtype_iff_indicator.mp (wilsonClusterLog_correct hN β hβ A).2.1

/-- The actual boundary deletion estimate, at any complex coupling in
the common closed strong-coupling disk. -/
theorem norm_log_sub_log_le_deleted_of_condition {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : ‖β‖≤strongCouplingRadius) (aRate : ℝ)
    (hk : KoteckyPreissCondition (incompatGraph (faceGraph L))
      (fun P : FacePolymer L=>‖occupiedActivity N β P.val‖*Real.exp (P.val.card:ℝ))
      (fun P=>aRate*(P.val.card:ℝ)))
    {A B : Finset (Plaquette4D L)} (hAB : A⊆B) :
    ‖wilsonClusterLog N β B-wilsonClusterLog N β A‖≤aRate*((B\A).card:ℝ) := by
  classical
  let D := B\A
  have hs (p : Plaquette4D L) := (rootedWeight_bound β aRate hk p).1
  have hb (p : Plaquette4D L) := (rootedWeight_bound β aRate hk p).2
  have hsum : Summable (fun c=>∑ p∈D,rootedWeight N β p c) :=
    summable_sum fun p _=>hs p
  have heq (Q : Finset (Plaquette4D L)) :
      wilsonClusterLog N β Q=∑' c,(logDomain Q).indicator (wilsonClusterWeight N β) c :=
    _root_.tsum_subtype _ _
  rw [heq B,heq A,←(summable_domain hN β hβ B).tsum_sub (summable_domain hN β hβ A)]
  refine (tsum_of_norm_bounded hsum.hasSum (fun c=>?_)).trans ?_
  · have hnonneg := Finset.sum_nonneg (s:=D) (fun p _=>rootedWeight_nonneg N β p c)
    by_cases hB : c∈logDomain B
    · rw [Set.indicator_of_mem hB]
      by_cases hA : c∈logDomain A
      · simpa only [Set.indicator_of_mem hA,sub_self,norm_zero] using hnonneg
      · rw [Set.indicator_of_notMem hA,sub_zero]
        obtain ⟨i,hi⟩ := not_forall.mp (fun hh=>hA (mem_logDomain.mpr hh))
        obtain ⟨p,hp,hpA⟩ := Finset.not_subset.mp hi
        have hpD : p∈D := Finset.mem_sdiff.mpr ⟨mem_logDomain.mp hB i hp,hpA⟩
        exact (weight_le_rooted β p c ⟨i,hp⟩).trans
          (Finset.single_le_sum (fun q _=>rootedWeight_nonneg N β q c) hpD)
    · rw [Set.indicator_of_notMem hB,Set.indicator_of_notMem
        (fun hA=>hB (logDomain_mono hAB hA)),sub_self,norm_zero]
      exact hnonneg
  · rw [Summable.tsum_finsetSum fun p _=>hs p]
    simpa [D,nsmul_eq_mul,mul_comm] using Finset.sum_le_sum (s:=D) (fun p _=>hb p)

/-- The original common-disk boundary deletion bound. -/
theorem norm_log_sub_log_le_deleted {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : ‖β‖≤strongCouplingRadius) {A B : Finset (Plaquette4D L)} (hAB : A⊆B) :
    ‖wilsonClusterLog N β B-wilsonClusterLog N β A‖≤((B\A).card:ℝ) := by
  simpa only [one_mul] using norm_log_sub_log_le_deleted_of_condition hN β hβ 1
    (by simpa only [one_mul] using wilson_weighted_kp_condition (L:=L) hN β hβ) hAB

/-- The normalized analytic branch has its free-coupling value zero. -/
theorem wilsonClusterLog_zero (N : ℕ) (A : Finset (Plaquette4D L)) :
    wilsonClusterLog N 0 A=0 := by
  classical
  unfold wilsonClusterLog
  calc
    _ = ∑' _ : clustersIn (polymersIn (faceGraph L) A : Set (FacePolymer L)),(0:ℂ) := by
      apply tsum_congr
      intro c
      by_contra h
      obtain ⟨i⟩ := (connected_of_polymerClusterWeight_ne_zero h).nonempty
      have hP : (c.val.2 i).val.Nonempty := by
        obtain ⟨p⟩ := (c.val.2 i).property.nonempty
        exact ⟨p.val,p.property⟩
      obtain ⟨p,hp⟩ := hP
      have hA : occupiedActivity N 0 (c.val.2 i).val=0 := by
        unfold occupiedActivity occupiedProduct
        have hz (U : GaugeConfig N L) :
            ∏ q∈(c.val.2 i).val,activePlaquette 0 U q=0 :=
          Finset.prod_eq_zero hp (by simp [activePlaquette])
        simp only [hz,integral_zero]
      apply h
      unfold wilsonClusterWeight polymerClusterWeight
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hA,mul_zero]
    _ = 0 := tsum_zero

/-- No faces means the canonical logarithm is identically zero. -/
theorem wilsonClusterLog_empty (N : ℕ) (β : ℂ) :
    wilsonClusterLog N β (∅ : Finset (Plaquette4D L))=0 := by
  classical
  unfold wilsonClusterLog
  calc
    _ = ∑' _ : clustersIn (polymersIn (faceGraph L) (∅ : Finset (Plaquette4D L)) :
        Set (FacePolymer L)),(0:ℂ) := by
      apply tsum_congr
      intro c
      by_contra h
      obtain ⟨i⟩ := (connected_of_polymerClusterWeight_ne_zero h).nonempty
      have hc := mem_logDomain.mp (show c.val∈logDomain ∅ from c.property) i
      obtain ⟨p⟩ := (c.val.2 i).property.nonempty
      exact Finset.notMem_empty _ (hc p.property)
    _ = 0 := tsum_zero

theorem norm_wilsonClusterLog_le {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : ‖β‖≤strongCouplingRadius) (A : Finset (Plaquette4D L)) :
    ‖wilsonClusterLog N β A‖≤(A.card:ℝ) := by
  simpa [wilsonClusterLog_empty] using
    norm_log_sub_log_le_deleted hN β hβ (Finset.empty_subset A)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
