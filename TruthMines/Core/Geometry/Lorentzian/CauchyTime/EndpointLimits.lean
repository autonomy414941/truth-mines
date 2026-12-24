module

public import TruthMines.Core.Geometry.Lorentzian.CauchyTime.NonImprisonment
public import TruthMines.Core.Geometry.Lorentzian.CauchyTime.DistanceTime
public import Mathlib.Topology.Order.IntermediateValue

/-! # Cauchy endpoint limits and crossing

Strong causality and compact diamonds force endpoint-free causal
families to leave each fixed event's causal past or future.
The distance time therefore tends to both infinities. For a continuous
strictly causal curve on any nonempty interval this gives exactly one
crossing of every level.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff ENNReal
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}
variable (strong : T.StronglyCausal)
variable (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
variable {u : ℕ → M} (dense : DenseRange u)
include strong compact dense

/-- The actual Cauchy time tends to both infinities along every
monotonically causal family with no endpoint at either end. -/
theorem distanceTime_endpoint_limits {ι : Type*} [LinearOrder ι] [Nonempty ι] {γ : ι → M}
    (mono : ∀ {a b : ι}, a ≤ b → T.Causal (γ a) (γ b))
    (pastFree : ∀ x, ¬ Tendsto γ atBot (𝓝 x))
    (futureFree : ∀ x, ¬ Tendsto γ atTop (𝓝 x)) :
    Tendsto (fun t => distanceTime T u (γ t)) atBot atBot ∧
      Tendsto (fun t => distanceTime T u (γ t)) atTop atTop := by
  let s : ι := Classical.choice inferInstance
  refine ⟨distanceTime_tendsto_atBot strong compact dense
    ((eventually_le_atBot s).mono fun _ h => mono h)
    (pastDistanceMass_tendsto_zero (fun n => past_escape strong compact mono pastFree (u n))),
    distanceTime_tendsto_atTop strong compact dense
    ((eventually_ge_atTop s).mono fun _ h => mono h)
    (futureDistanceMass_tendsto_zero (fun n => future_escape strong compact mono futureFree (u n)))⟩

/-- On any continuous curve that moves strictly forwards in the native
causal relation, absence of both endpoints implies divergence of time
at both ends and exactly one parameter at every real time level. -/
theorem distanceTime_causal_curve {J : Set ℝ} (ne : J.Nonempty) (ord : J.OrdConnected)
    {γ : ℝ → M} (cont : ContinuousOn γ J)
    (forward : ∀ s ∈ J, ∀ t ∈ J, s < t → T.Causal (γ s) (γ t) ∧ γ s ≠ γ t)
    (free : EndpointFreeOn γ J univ) :
    Tendsto (fun t : J => distanceTime T u (γ t.1)) atBot atBot ∧
      Tendsto (fun t : J => distanceTime T u (γ t.1)) atTop atTop ∧
      ∀ b : ℝ, ∃! t, t ∈ J ∧ distanceTime T u (γ t) = b := by
  let _ : Nonempty J := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  let g : J → M := fun t => γ t.1
  have mono {s t : J} (h : s ≤ t) : T.Causal (g s) (g t) := by
    rcases h.eq_or_lt with eq | lt
    · subst t
      exact Relation.ReflTransGen.refl
    · exact (forward s.1 s.2 t.1 t.2 lt).1
  have pastFree x : ¬ Tendsto g atBot (𝓝 x) := (free x (mem_univ x)).1
  have futureFree x : ¬ Tendsto g atTop (𝓝 x) := (free x (mem_univ x)).2
  have ⟨lo,hi⟩ := distanceTime_endpoint_limits strong compact dense mono pastFree futureFree
  refine ⟨lo,hi,?_⟩
  intro b
  obtain ⟨s,hs⟩ := (tendsto_atBot.1 lo (b-1)).exists
  obtain ⟨t,ht⟩ := (tendsto_atTop.1 hi (b+1)).exists
  have hst : s < t := by
    by_contra h
    rcases (le_of_not_gt h).eq_or_lt with eq | lt
    · subst t
      linarith
    · have h := forward t.1 t.2 s.1 s.2 lt
      have strict := distanceTime_strict strong compact dense h.2 h.1
      change distanceTime T u (γ s.1) ≤ b-1 at hs
      change b+1 ≤ distanceTime T u (γ t.1) at ht
      linarith
  have sub : Icc s.1 t.1 ⊆ J := ord.out s.2 t.2
  have cf : ContinuousOn (fun r => distanceTime T u (γ r)) (Icc s.1 t.1) :=
    (distanceTime_continuous strong compact dense).continuousOn.comp (cont.mono sub)
      (fun _ _ => mem_univ _)
  have val : b ∈ Icc (distanceTime T u (γ s.1)) (distanceTime T u (γ t.1)) := by
    change distanceTime T u (γ s.1) ≤ b-1 at hs
    change b+1 ≤ distanceTime T u (γ t.1) at ht
    exact ⟨by linarith,by linarith⟩
  obtain ⟨r,hr,eq⟩ := intermediate_value_Icc hst.le cf val
  refine ⟨r,⟨sub hr,eq⟩,?_⟩
  intro v hv
  rcases lt_trichotomy v r with lt | eq' | gt
  · have h := forward v hv.1 r (sub hr) lt
    have strict := distanceTime_strict strong compact dense h.2 h.1
    linarith only [strict,hv.2,eq]
  · exact eq'
  · have h := forward r (sub hr) v hv.1 gt
    have strict := distanceTime_strict strong compact dense h.2 h.1
    linarith only [strict,hv.2,eq]

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
