module

public import TruthMines.Core.Probability.StatMech.CorrelationInequalities
public import TruthMines.Core.Probability.StatMech.Percolation.Sharpness

/-!
# Independence of the base point

On a connected, locally finite graph, Harris' inequality bounds the percolation probabilities of
two vertices `x` and `y` by each other: if the graph distance is `n`, then
`p ^ n θ_x(p) ≤ θ_y(p)`. Hence for `p > 0` both are positive or both vanish, and the critical
probability does not depend on the vertex. No symmetry of the graph is needed.

Reference: T. E. Harris, *Proc. Cambridge Philos. Soc.* 56 (1960) 13–20.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open MeasureTheory ProbabilityTheory unitInterval

variable {V : Type*} {G : SimpleGraph V}

/-- The edges of a finite set are all open with probability `p ^ |F|`. -/
theorem measureReal_forall_mem {F : Finset (Sym2 V)} (hF : ↑F ⊆ G.edgeSet) (p : I) :
    setBer(G.edgeSet, p).real {ω | ∀ e ∈ F, e ∈ ω} = (p : ℝ) ^ F.card := by
  have h : {ω : Set (Sym2 V) | ∀ e ∈ F, e ∈ ω} = {ω | ∀ e ∈ F, e ∈ ω ↔ e ∈ F} := by
    ext ω
    exact forall₂_congr fun e he ↦ by simp [he]
  rw [h, measureReal_trace hF, traceWeight, Finset.prod_congr rfl fun e he ↦ by rw [ite_eq_left he],
    Finset.prod_const]

theorem isUpperSet_infinite_cluster (x : V) : IsUpperSet {ω | (cluster G ω x).Infinite} :=
  fun _ _ h hω ↦ hω.mono fun _ hy ↦
    mem_cluster_iff.2 ((mem_cluster_iff.1 hy).mono h subset_rfl)

variable [G.LocallyFinite]

/-- Percolation probabilities of two vertices at distance `n` differ at most by a factor `p ^ n`. -/
theorem pow_dist_mul_theta_le (hconn : G.Connected) (x y : V) (p : I) :
    (p : ℝ) ^ G.dist x y * theta G x p ≤ theta G y p := by
  classical
  obtain ⟨w, hw⟩ := (hconn x y).exists_walk_length_eq_dist
  let F := w.edges.toFinset
  let O : Set (Set (Sym2 V)) := {ω | ∀ e ∈ F, e ∈ ω}
  have hF : ↑F ⊆ G.edgeSet := fun e he ↦ w.edges_subset_edgeSet (List.mem_toFinset.1 he)
  have hO : MeasurableSet O := measurableSet_of_dependsOn (F := F)
    (dependsOn_coordEvent_iff.2 fun ω ω' H ↦ forall₂_congr fun e he ↦ H e he)
  have hsub : O ∩ {ω | (cluster G ω x).Infinite} ⊆ {ω | (cluster G ω y).Infinite} := by
    rintro ω ⟨hω, hx⟩
    have hxy : (openGraph G ω).Reachable x y := ⟨w.transfer _ fun e he ↦ by
      have h₁ := w.edges_subset_edgeSet he
      have h₂ := hω e (List.mem_toFinset.2 he)
      induction e
      exact openGraph_adj.2 ⟨h₁, h₂⟩⟩
    exact hx.mono fun z hz ↦ hxy.symm.trans hz
  calc (p : ℝ) ^ G.dist x y * theta G x p
      ≤ setBer(G.edgeSet, p).real O * theta G x p := by
        refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
        rw [measureReal_forall_mem hF, ← hw, ← w.length_edges]
        exact pow_le_pow_of_le_one p.2.1 p.2.2 w.edges.toFinset_card_le
    _ ≤ setBer(G.edgeSet, p).real (O ∩ {ω | (cluster G ω x).Infinite}) :=
        harris_fkg hO (measurableSet_infinite_cluster x) (fun _ _ h hω e he ↦ h (hω e he))
          (isUpperSet_infinite_cluster x) p
    _ ≤ theta G y p := measureReal_mono hsub

theorem theta_zero (x : V) : theta G x 0 = 0 := by
  have h : (cluster G ∅ x).Finite := by
    refine (Set.finite_singleton x).subset fun y hy ↦ ?_
    obtain ⟨-, h⟩ := connectedIn_iff.1 (mem_cluster_iff.1 hy)
    induction h with
    | refl => rfl
    | tail _ h _ => exact absurd (openGraph_adj.1 h.1).2 (Set.notMem_empty _)
  rw [theta, setBernoulli_zero, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_infinite_cluster x)]
  simp [h]

/-- On a connected graph, the percolation probabilities of all vertices vanish or none does. -/
theorem theta_eq_zero_iff (hconn : G.Connected) (x y : V) (p : I) :
    theta G x p = 0 ↔ theta G y p = 0 := by
  rcases p.2.1.eq_or_lt with hp | hp
  · obtain rfl : p = 0 := Subtype.ext hp.symm
    simp [theta_zero]
  · have h (x y : V) (hy : theta G y p = 0) : theta G x p = 0 := by
      have h := pow_dist_mul_theta_le hconn x y p
      rw [hy] at h
      exact le_antisymm (nonpos_of_mul_nonpos_right h (pow_pos hp _)) measureReal_nonneg
    exact ⟨h y x, h x y⟩

/-- The critical probability of a connected, locally finite graph does not depend on the vertex. -/
theorem criticalProbability_eq_of_connected (hconn : G.Connected) (x y : V) :
    criticalProbability G x = criticalProbability G y := by
  simp only [criticalProbability, theta_eq_zero_iff hconn x y]

end TruthMines.Core.Probability.StatMech
