module

public import TruthMines.Core.Geometry.Lorentzian.ManifoldFlow.FundamentalTheorem
import Mathlib.Topology.ClusterPt

/-! # The escape lemma for genuine maximal manifold flows

At a finite time outside the actual maximal domain, the flow
trajectory cannot have an accumulation point in the manifold.
If it did, openness of the phase flow domain near zero at that
point and the exact composition law would extend the trajectory
to the supposedly missing time. In particular every compact
set is eventually escaped at a finite missing time.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {X : (p : M) → TangentSpace 𝓘(ℝ,E) p}
variable (F : NativeMaximalFlow X)

namespace NativeMaximalFlow

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- A cluster point of the actual phase trajectory at a finite time
in the closure of its domain forces extension to that time. -/
theorem mem_domain_of_cluster {p q : M} {b : ℝ}
    (h : MapClusterPt q (𝓝[{t : ℝ | (t,p) ∈ F.domain}] b) (fun t => F.flow t p)) :
    (b,p) ∈ F.domain := by
  let J := {t : ℝ | (t,p) ∈ F.domain}
  have hn : F.domain ∈ 𝓝 ((0:ℝ),q) := F.open_domain.mem_nhds (F.zero_mem q)
  rw [nhds_prod_eq] at hn
  obtain ⟨U,hU,V,hV,sub⟩ := Filter.mem_prod_iff.1 hn
  have freq : ∃ᶠ t in 𝓝[J] b, F.flow t p ∈ V := mapClusterPt_iff_frequently.1 h V hV
  have time : ∀ᶠ t in 𝓝[J] b, b-t ∈ U := by
    have con : ContinuousAt (fun t : ℝ => b-t) b := (continuous_const.sub continuous_id).continuousAt
    have lim : Tendsto (fun t : ℝ => b-t) (𝓝[J] b) (𝓝 (0:ℝ)) := by
      simpa only [sub_self] using con.tendsto.mono_left nhdsWithin_le_nhds
    exact lim.eventually hU
  obtain ⟨t,htV,htU,htJ⟩ := (freq.and_eventually (time.and self_mem_nhdsWithin)).exists
  have hdom : (b-t,F.flow t p) ∈ F.domain := sub ⟨htU,htV⟩
  have ext := (F.add_domain htJ).1 hdom
  rwa [show t+(b-t)=b by ring] at ext

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The compact escape criterion for every actual maximal flow;
the domain is not assumed to have either finite endpoint. -/
theorem eventually_escape_compact {p : M} {b : ℝ} (hb : (b,p) ∉ F.domain)
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ t in 𝓝[{t : ℝ | (t,p) ∈ F.domain}] b, F.flow t p ∉ K := by
  by_contra! h
  obtain ⟨q,_,cluster⟩ := hK.exists_mapClusterPt_of_frequently h
  exact hb (F.mem_domain_of_cluster cluster)

end NativeMaximalFlow
end TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
