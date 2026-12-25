module

public import TruthMines.Core.Geometry.Lorentzian.CauchyTime.EndpointLimits
public import TruthMines.Core.Geometry.Lorentzian.CauchyTime.Surjectivity
public import TruthMines.Core.Geometry.Lorentzian.AchronalBoundary.Hypersurface

/-! # Geroch's continuous Cauchy time theorem

Minguzzi--Sánchez, The causal hierarchy of spacetimes (2008),
Theorem 3.75(i), in the native finite piecewise smooth regular
causal convention. The true Lorentzian distance gives a continuous,
surjective time strictly increasing on all distinct causal pairs.
Every endpoint-free continuous strictly causal parametrized curve
crosses each level exactly once; the levels are closed acausal
Cauchy hypersurfaces with actual local Lipschitz charts.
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

/-- Every level is Cauchy in the original native smooth timelike
Cauchy-surface definition. The stronger continuous causal crossing
theorem supplies this directly. -/
theorem distanceTime_level_cauchy (b : ℝ) :
    T.IsCauchyOn {p | distanceTime T u p = b} univ := by
  refine ⟨subset_univ _,?_⟩
  intro J ne oJ ord γ timelike _ free
  have forward (s : ℝ) (hs : s ∈ J) (t : ℝ) (ht : t ∈ J) (st : s < t) :
      T.Causal (γ s) (γ t) ∧ γ s ≠ γ t := by
    let c : SmoothCurvePiece 𝓘(ℝ,E) (γ s) (γ t) :=
      ⟨s,t,st,γ,rfl,rfl,fun _ h => timelike.1.contMDiffAt (oJ.mem_nhds (ord.out hs ht h))⟩
    have hc : c.IsFutureTimelike T := timelike.mono (ord.out hs ht)
    have h : T.Chronological (γ s) (γ t) := Relation.TransGen.single ⟨c,hc⟩
    exact ⟨h.causal,stronglyCausal_chronological_ne strong h⟩
  exact (distanceTime_causal_curve strong compact dense ne ord timelike.1.continuousOn forward free).2.2 b

/-- The time level is precisely the boundary of its open chronological
future side. This identifies the whole local hypersurface, not only
a contained graph. -/
theorem distanceTime_level_frontier (b : ℝ) :
    frontier {p | b < distanceTime T u p} = {p | distanceTime T u p = b} := by
  let F : Set M := {p | b < distanceTime T u p}
  have cont := distanceTime_continuous strong compact dense
  have oF : IsOpen F := isOpen_lt continuous_const cont
  change frontier F = _
  ext x
  constructor
  · intro hx
    have lower : b ≤ distanceTime T u x := closure_minimal
      (show F ⊆ {p | b ≤ distanceTime T u p} from fun p h => show b ≤ distanceTime T u p from (show b < distanceTime T u p from h).le)
      (isClosed_le continuous_const cont) hx.1
    have upper : distanceTime T u x ≤ b := by
      apply le_of_not_gt
      intro h
      exact hx.2 (oF.interior_eq.symm ▸ h)
    exact le_antisymm upper lower
  · intro h
    have sub : {q | T.Chronological x q} ⊆ F := by
      intro q hq
      change b < distanceTime T u q
      exact (show distanceTime T u x = b from h) ▸
        distanceTime_strict strong compact dense (stronglyCausal_chronological_ne strong hq) hq.causal
    refine ⟨closure_mono sub (T.self_mem_closure_chronological x).1,?_⟩
    rw [oF.interior_eq]
    exact not_lt_of_ge (show distanceTime T u x = b from h).le

/-- All levels have the actual local Lipschitz hypersurface charts of
achronal boundaries, are closed, and contain no distinct causal pair. -/
theorem distanceTime_level_geometry (b : ℝ) :
    IsClosed {p | distanceTime T u p = b} ∧
      (∀ p ∈ {x | distanceTime T u x = b}, ∀ q ∈ {x | distanceTime T u x = b}, T.Causal p q → p = q) ∧
      ∀ p ∈ {x | distanceTime T u x = b},
        Nonempty (LipschitzHypersurfaceChart (E := E) {x | distanceTime T u x = b} p) := by
  refine ⟨isClosed_eq (distanceTime_continuous strong compact dense) continuous_const,?_,?_⟩
  · intro p hp q hq causal
    by_contra neq
    have h := distanceTime_strict strong compact dense neq causal
    exact (not_lt_of_ge (le_of_eq ((show distanceTime T u q = b from hq).trans
      (show distanceTime T u p = b from hp).symm))) h
  · let F : Set M := {p | b < distanceTime T u p}
    have future : T.IsFutureSet F := by
      rintro q ⟨p,hp,hpq⟩
      exact hp.trans (distanceTime_strict strong compact dense (stronglyCausal_chronological_ne strong hpq) hpq.causal)
    have eq : frontier F = {p | distanceTime T u p = b} :=
      distanceTime_level_frontier strong compact dense b
    intro p hp
    rw [←eq] at hp ⊢
    exact future.lipschitz_boundary hp

variable [Nonempty M] [SecondCountableTopology M]

omit dense in
/-- **Geroch Cauchy time existence (Minguzzi--Sánchez 3.75(i)).**
Traditional global hyperbolicity gives an actual continuous, surjective,
strict causal time on the whole manifold. Both ends of every continuous
strictly causal endpoint-free interval curve have infinite time limits;
every time level is closed, acausal, Cauchy and locally a genuine
Lipschitz hypersurface. The native smooth timelike Cauchy definition is
also satisfied by every level. -/
theorem globallyHyperbolic_exists_cauchy_time :
    ∃ τ : M → ℝ, Continuous τ ∧ Function.Surjective τ ∧
      (∀ p q : M, p ≠ q → T.Causal p q → τ p < τ q) ∧
      (∀ (J : Set ℝ), J.Nonempty → J.OrdConnected → ∀ γ : ℝ → M, ContinuousOn γ J →
        (∀ s ∈ J, ∀ t ∈ J, s < t → T.Causal (γ s) (γ t) ∧ γ s ≠ γ t) →
        EndpointFreeOn γ J univ →
        Tendsto (fun t : J => τ (γ t.1)) atBot atBot ∧
        Tendsto (fun t : J => τ (γ t.1)) atTop atTop ∧
          ∀ b : ℝ, ∃! t, t ∈ J ∧ τ (γ t) = b) ∧
      ∀ b : ℝ, IsClosed {p | τ p = b} ∧
        (∀ p ∈ {x | τ x = b}, ∀ q ∈ {x | τ x = b}, T.Causal p q → p = q) ∧
        T.IsCauchyOn {p | τ p = b} univ ∧
        ∀ p ∈ {x | τ x = b}, Nonempty (LipschitzHypersurfaceChart (E := E) {x | τ x = b} p) := by
  obtain ⟨v,hv⟩ := TopologicalSpace.exists_dense_seq M
  refine ⟨distanceTime T v,distanceTime_continuous strong compact hv,
    distanceTime_surjective strong compact hv,fun _ _ => distanceTime_strict strong compact hv,
    ?_,?_⟩
  · intro J ne ord γ cont forward free
    exact distanceTime_causal_curve strong compact hv ne ord cont forward free
  · intro b
    have h := distanceTime_level_geometry strong compact hv b
    exact ⟨h.1,h.2.1,distanceTime_level_cauchy strong compact hv b,h.2.2⟩

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
