module

public import TruthMines.Core.Geometry.Lorentzian.CauchySplitting.TimeLevels

/-! # Geroch topological splitting

Minguzzi--Sánchez, The causal hierarchy of spacetimes (2008),
Theorem 3.75(ii). For the native smooth time-oriented globally
hyperbolic spacetime, the previously constructed continuous Cauchy
time and actual timelike maximal flow now yield the topological
splitting and homeomorphism of arbitrary native achronal Cauchy
hypersurfaces. Completeness of the smooth field is not assumed.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.CauchySplitting
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open GeodesicExponential

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [Nonempty M] [SecondCountableTopology M]
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}

/-- A genuine continuous Cauchy time together with the actual
timelike maximal flow exists on every traditional globally hyperbolic
spacetime. The smooth timelike field is constructed from the original
continuous time orientation. -/
theorem exists_cauchy_time_flow (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q)) :
    Nonempty (CauchyTimeFlow T) := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨F⟩ := exists_timelike_maximal_flow T
  obtain ⟨τ,cont,onto,strict,_,levels⟩ := globallyHyperbolic_exists_cauchy_time strong compact
  exact ⟨⟨F,strong,τ,cont,onto,strict,(fun b => (levels b).2.2.1),fun b => (levels b).2.2.2⟩⟩

/-- **Geroch topological splitting, Theorem 3.75(ii).** All native
achronal Cauchy hypersurfaces are mutually homeomorphic. The manifold
is homeomorphic to the real line times every such section, and the
same continuous surjective strict Cauchy time is the real coordinate
of all these homeomorphisms. In particular the zero level of the
time gives an actual closed acausal Cauchy hypersurface and its
product splitting. -/
theorem globallyHyperbolic_topological_splitting (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q)) :
    ∃ τ : M → ℝ, Continuous τ ∧ Function.Surjective τ ∧
      (∀ p q : M, p ≠ q → T.Causal p q → τ p < τ q) ∧
      IsClosed {p | τ p = 0} ∧ Achronal T {p | τ p = 0} ∧
      (∀ p ∈ {x | τ x = 0}, ∀ q ∈ {x | τ x = 0}, T.Causal p q → p = q) ∧
      T.IsCauchyOn {p | τ p = 0} univ ∧
      (∀ p ∈ {x | τ x = 0}, Nonempty (LipschitzHypersurfaceChart (E := E) {x | τ x = 0} p)) ∧
      (∃ e : (ℝ × {p | τ p = 0}) ≃ₜ M, ∀ z, τ (e z) = z.1) ∧
      (∀ A : Set M, T.IsCauchyOn A univ → Achronal T A →
        ∃ e : (ℝ × A) ≃ₜ M, ∀ z, τ (e z) = z.1) ∧
      ∀ A B : Set M, T.IsCauchyOn A univ → Achronal T A →
        T.IsCauchyOn B univ → Achronal T B → Nonempty (A ≃ₜ B) := by
  obtain ⟨C⟩ := exists_cauchy_time_flow strong compact
  refine ⟨C.time,C.continuous,C.onto,C.strict,isClosed_eq C.continuous continuous_const,
    C.level_achronal 0,C.level_acausal 0,C.levels 0,C.levelCharts 0,?_,?_,?_⟩
  · exact ⟨C.productHomeomorph (C.levels 0) (C.level_achronal 0),
      C.time_productHomeomorph (C.levels 0) (C.level_achronal 0)⟩
  · intro A hA achA
    exact ⟨C.productHomeomorph hA achA,C.time_productHomeomorph hA achA⟩
  · intro A B hA achA hB achB
    exact ⟨C.orbit.sectionHomeomorph C.strong hA hB achA achB⟩

end TruthMines.Core.Geometry.Lorentzian.CauchySplitting
