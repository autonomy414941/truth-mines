module

public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.PushUp

/-!
# Chronological and causal futures, interiors, closures and boundaries

For every subset of a smooth time-oriented Lorentzian manifold, the
chronological future and past are exactly the interiors of their causal
counterparts, and the closures coincide. Their common boundaries admit no
chronologically related pair. This completes the standard push-up and
chronological topology package (Kunzinger–Steinbauer, Propositions
3.1.8, 3.1.14 and 3.1.17) on the genuine manifold.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.TimeOrientation
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem chronologicalFuture_subset_causalFuture {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (A : Set M) :
    T.chronologicalFuture A ⊆ T.causalFuture A := by
  rintro q ⟨p,hp,h⟩
  exact ⟨p,hp,h.causal⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem chronologicalPast_subset_causalPast {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (A : Set M) :
    T.chronologicalPast A ⊆ T.causalPast A := by
  rintro p ⟨q,hq,h⟩
  exact ⟨q,hq,h.causal⟩

/-- The entire chronological future is the interior of the causal future. -/
theorem chronologicalFuture_eq_interior_causalFuture {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (A : Set M) :
    T.chronologicalFuture A = interior (T.causalFuture A) := by
  apply Subset.antisymm (interior_maximal (T.chronologicalFuture_subset_causalFuture A)
    (T.isOpen_chronologicalFuture A))
  intro q hq
  obtain ⟨z,hz,hzq⟩ := mem_closure_iff_nhds.1 (T.self_mem_closure_chronological q).2 _
    (isOpen_interior.mem_nhds hq)
  obtain ⟨p,hp,hpz⟩ := interior_subset hz
  exact ⟨p,hp,hpz.trans_chronological hzq⟩

/-- The entire chronological past is the interior of the causal past. -/
theorem chronologicalPast_eq_interior_causalPast {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (A : Set M) :
    T.chronologicalPast A = interior (T.causalPast A) := by
  apply Subset.antisymm (interior_maximal (T.chronologicalPast_subset_causalPast A)
    (T.isOpen_chronologicalPast A))
  intro p hp
  obtain ⟨z,hz,hpz⟩ := mem_closure_iff_nhds.1 (T.self_mem_closure_chronological p).1 _
    (isOpen_interior.mem_nhds hp)
  obtain ⟨q,hq,hzq⟩ := interior_subset hz
  exact ⟨q,hq,hpz.trans_causal hzq⟩

/-- Every causal endpoint lies in the closure of the chronological future. -/
theorem causalFuture_subset_closure_chronologicalFuture {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (A : Set M) :
    T.causalFuture A ⊆ closure (T.chronologicalFuture A) := by
  rintro q ⟨p,hp,hpq⟩
  have sub : {z | T.Chronological q z} ⊆ T.chronologicalFuture A :=
    fun z hz => ⟨p,hp,hpq.trans_chronological hz⟩
  exact closure_mono sub (T.self_mem_closure_chronological q).1

/-- Every causal endpoint lies in the closure of the chronological past. -/
theorem causalPast_subset_closure_chronologicalPast {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (A : Set M) :
    T.causalPast A ⊆ closure (T.chronologicalPast A) := by
  rintro p ⟨q,hq,hpq⟩
  have sub : {z | T.Chronological z p} ⊆ T.chronologicalPast A :=
    fun z hz => ⟨q,hq,hz.trans_causal hpq⟩
  exact closure_mono sub (T.self_mem_closure_chronological p).2

theorem closure_chronologicalFuture_eq_closure_causalFuture {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (A : Set M) :
    closure (T.chronologicalFuture A) = closure (T.causalFuture A) :=
  Subset.antisymm (closure_mono (T.chronologicalFuture_subset_causalFuture A))
    (closure_minimal (T.causalFuture_subset_closure_chronologicalFuture A) isClosed_closure)

theorem closure_chronologicalPast_eq_closure_causalPast {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (A : Set M) :
    closure (T.chronologicalPast A) = closure (T.causalPast A) :=
  Subset.antisymm (closure_mono (T.chronologicalPast_subset_causalPast A))
    (closure_minimal (T.causalPast_subset_closure_chronologicalPast A) isClosed_closure)

theorem frontier_chronologicalFuture_eq_frontier_causalFuture {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (A : Set M) :
    frontier (T.chronologicalFuture A) = frontier (T.causalFuture A) := by
  unfold frontier
  rw [T.closure_chronologicalFuture_eq_closure_causalFuture,
    (T.isOpen_chronologicalFuture A).interior_eq,T.chronologicalFuture_eq_interior_causalFuture]

theorem frontier_chronologicalPast_eq_frontier_causalPast {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (A : Set M) :
    frontier (T.chronologicalPast A) = frontier (T.causalPast A) := by
  unfold frontier
  rw [T.closure_chronologicalPast_eq_closure_causalPast,
    (T.isOpen_chronologicalPast A).interior_eq,T.chronologicalPast_eq_interior_causalPast]

/-- The common chronological/causal future boundary is achronal, including
in spacetimes for which the causal future need not be closed. -/
theorem frontier_chronologicalFuture_achronal {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (A : Set M)
    {p q : M} (hp : p ∈ frontier (T.chronologicalFuture A))
    (hq : q ∈ frontier (T.chronologicalFuture A)) : ¬ T.Chronological p q := by
  intro h
  have pc : p ∈ closure (T.chronologicalFuture A) := frontier_subset_closure hp
  have qn : q ∉ T.chronologicalFuture A := by
    rw [←(T.isOpen_chronologicalFuture A).interior_eq]
    exact hq.2
  obtain ⟨z,hzq,hz⟩ := mem_closure_iff_nhds.1 pc _ h.eventually_left
  obtain ⟨w,hw,hwz⟩ := hz
  exact qn ⟨w,hw,hwz.trans hzq⟩

/-- The common chronological/causal past boundary is achronal. -/
theorem frontier_chronologicalPast_achronal {G : LorentzianMetric I₀ M} (T : TimeOrientation G) (A : Set M)
    {p q : M} (hp : p ∈ frontier (T.chronologicalPast A))
    (hq : q ∈ frontier (T.chronologicalPast A)) : ¬ T.Chronological p q := by
  intro h
  have qc : q ∈ closure (T.chronologicalPast A) := frontier_subset_closure hq
  have pn : p ∉ T.chronologicalPast A := by
    rw [←(T.isOpen_chronologicalPast A).interior_eq]
    exact hp.2
  obtain ⟨z,hpz,hz⟩ := mem_closure_iff_nhds.1 qc _ h.eventually_right
  obtain ⟨w,hw,hzw⟩ := hz
  exact pn ⟨w,hw,hpz.trans hzw⟩

end TruthMines.Core.Geometry.Lorentzian.TimeOrientation
