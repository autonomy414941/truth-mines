module

public import TruthMines.Core.Geometry.Lorentzian.ManifoldFlow.SmoothDomain

/-! # Fundamental theorem on flows on smooth manifolds

Lee, Introduction to Smooth Manifolds (2nd ed.), Theorem 9.12.
The actual maximal flow of an arbitrary smooth native tangent vector
field has an open domain in time and space, is jointly smooth, and
has the exact group and translated-domain laws. Every actual time
slice is a smooth partial diffeomorphism with inverse the opposite
time. Unique maximality is extensional on the genuine domain.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Iₚ" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E))
variable (X : (p : M) → TangentSpace 𝓘(ℝ,E) p)

/-- An intrinsic maximal smooth manifold flow. The total map outside
the actual open domain has no mathematical meaning. -/
structure NativeMaximalFlow where
  domain : Set (ℝ × M)
  flow : ℝ → M → M
  open_domain : IsOpen domain
  zero_mem : ∀ p, (0,p) ∈ domain
  interval : ∀ p, {t : ℝ | (t,p) ∈ domain}.OrdConnected
  initial : ∀ p, flow 0 p = p
  integral : ∀ p, IsMIntegralCurveOn (fun t => flow t p) X {t : ℝ | (t,p) ∈ domain}
  smooth : ContMDiffOn Iₚ I₀ ∞ (fun z : ℝ × M => flow z.1 z.2) domain
  maximal : ∀ {p : M} {J : Set ℝ} {γ : ℝ → M},
    IsOpen J → J.OrdConnected → 0 ∈ J → γ 0 = p → IsMIntegralCurveOn γ X J →
      J ⊆ {t : ℝ | (t,p) ∈ domain} ∧ EqOn (fun t => flow t p) γ J
  add_domain : ∀ {p : M} {s t : ℝ}, (s,p) ∈ domain →
    ((t,flow s p) ∈ domain ↔ (s+t,p) ∈ domain)
  add_value : ∀ {p : M} {s t : ℝ}, (s,p) ∈ domain → (t,flow s p) ∈ domain →
    flow (s+t) p = flow t (flow s p)

variable {X}

namespace NativeMaximalFlow

variable (F : NativeMaximalFlow X)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The infinitesimal generator of the actual flow is the prescribed
native vector field. -/
theorem generator (p : M) :
    (curveVelocity (I := I₀) (fun t => F.flow t p) 0 : E) = X p := by
  have openTime : IsOpen {t : ℝ | (t,p) ∈ F.domain} :=
    F.open_domain.preimage (continuous_id.prodMk continuous_const)
  have d := (F.integral p 0 (F.zero_mem p)).hasMFDerivAt (openTime.mem_nhds (F.zero_mem p))
  change mfderiv 𝓘(ℝ,ℝ) I₀ (fun t => F.flow t p) 0 (1:ℝ) = X p
  rw [d.mfderiv]
  change (1:ℝ) • (X (F.flow 0 p) : E) = X p
  rw [one_smul,F.initial]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Each native maximal integral curve is smooth throughout its
genuine maximal time interval. -/
theorem trajectory_smooth (p : M) :
    ContMDiffOn 𝓘(ℝ,ℝ) I₀ ∞ (fun t => F.flow t p) {t : ℝ | (t,p) ∈ F.domain} :=
  F.smooth.comp (contMDiff_id.contMDiffOn.prodMk contMDiff_const.contMDiffOn) (fun _ h => h)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The time slice and its inverse really exist on the corresponding
open domains. -/
theorem inverse_value {t : ℝ} {p : M} (ht : (t,p) ∈ F.domain) :
    (-t,F.flow t p) ∈ F.domain ∧ F.flow (-t) (F.flow t p) = p := by
  have h : (t + -t,p) ∈ F.domain := by simpa using F.zero_mem p
  have inv := (F.add_domain ht).2 h
  have eq := F.add_value ht inv
  rw [add_neg_cancel,F.initial] at eq
  exact ⟨inv,eq.symm⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem open_slice (t : ℝ) : IsOpen {p : M | (t,p) ∈ F.domain} :=
  F.open_domain.preimage (continuous_const.prodMk continuous_id)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem smooth_slice (t : ℝ) : ContMDiffOn I₀ I₀ ∞ (F.flow t) {p : M | (t,p) ∈ F.domain} :=
  F.smooth.comp (contMDiff_const.contMDiffOn.prodMk contMDiff_id.contMDiffOn) (fun _ h => h)

/-- The time slice as an actual Mathlib open partial homeomorphism.
The next theorem supplies smoothness in both directions. -/
def timeSlice (t : ℝ) : OpenPartialHomeomorph M M where
  toFun := F.flow t
  invFun := F.flow (-t)
  source := {p : M | (t,p) ∈ F.domain}
  target := {p : M | (-t,p) ∈ F.domain}
  map_source' := fun _ hp => (F.inverse_value hp).1
  map_target' := fun p hp => by
    change (t,F.flow (-t) p) ∈ F.domain
    simpa only [neg_neg] using (F.inverse_value hp).1
  left_inv' := fun _ hp => (F.inverse_value hp).2
  right_inv' := fun _ hp => by simpa only [neg_neg] using (F.inverse_value hp).2
  continuousOn_toFun := (F.smooth_slice t).continuousOn
  continuousOn_invFun := (F.smooth_slice (-t)).continuousOn
  open_source := F.open_slice t
  open_target := F.open_slice (-t)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The maximal flow time slices are genuine smooth partial
diffeomorphisms, with precisely the actual time and opposite-time
domains, not assumed globally defined diffeomorphisms. -/
theorem timeSlice_smooth (t : ℝ) :
    ContMDiffOn I₀ I₀ ∞ (F.timeSlice t : M → M) (F.timeSlice t).source ∧
      ContMDiffOn I₀ I₀ ∞ ((F.timeSlice t).symm : M → M) (F.timeSlice t).target :=
  ⟨F.smooth_slice t,F.smooth_slice (-t)⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Uniqueness of maximal flows is equality of the genuine domains
and of the maps everywhere on those domains. -/
theorem unique_domain_and_values (F' : NativeMaximalFlow X) :
    F.domain = F'.domain ∧ EqOn (fun z : ℝ × M => F.flow z.1 z.2)
      (fun z : ℝ × M => F'.flow z.1 z.2) F.domain := by
  have compare (A B : NativeMaximalFlow X) (p : M) :=
    B.maximal (A.open_domain.preimage (continuous_id.prodMk continuous_const))
      (A.interval p) (A.zero_mem p) (A.initial p) (A.integral p)
  refine ⟨Subset.antisymm ?_ ?_,?_⟩
  · rintro ⟨t,p⟩ h
    exact (compare F F' p).1 h
  · rintro ⟨t,p⟩ h
    exact (compare F' F p).1 h
  · rintro ⟨t,p⟩ h
    exact ((compare F F' p).2 h).symm

end NativeMaximalFlow

variable (hX : ContMDiff 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞ (fun p => TotalSpace.mk' E p (X p)))

/-- **Lee's Fundamental Theorem on Flows, Theorem 9.12.** Every smooth
tangent vector field on the actual smooth finite-dimensional real
Hausdorff manifold without boundary has the intrinsic unique maximal
jointly smooth flow. The open domains and time-slice smooth inverses
are supplied by the native maximal-flow interface. -/
def fundamental_theorem_on_flows : NativeMaximalFlow X where
  domain := maximalFlowDomain X
  flow := maximalFlow X
  open_domain := maximalFlowDomain_isOpen hX
  zero_mem := zero_mem_timeDomain hX
  interval := timeDomain_ordConnected
  initial := flow_zero hX
  integral := flow_integral hX
  smooth := maximalFlow_smooth hX
  maximal := flow_maximal hX
  add_domain := flow_add_domain_iff hX
  add_value := fun hs ht => (flow_add_forward hX hs ht).2

include hX

/-- The constructed maximal flow exists and any other genuine maximal
smooth flow agrees on the entire domain. -/
theorem exists_unique_maximal_flow :
    ∃ F : NativeMaximalFlow X,
      (∀ p : M, (curveVelocity (I := I₀) (fun t => F.flow t p) 0 : E) = X p) ∧
      (∀ p : M, ContMDiffOn 𝓘(ℝ,ℝ) I₀ ∞ (fun t => F.flow t p) {t : ℝ | (t,p) ∈ F.domain}) ∧
      (∀ t : ℝ, ContMDiffOn I₀ I₀ ∞ (F.timeSlice t : M → M) (F.timeSlice t).source ∧
        ContMDiffOn I₀ I₀ ∞ ((F.timeSlice t).symm : M → M) (F.timeSlice t).target) ∧
      ∀ H : NativeMaximalFlow X,
        F.domain = H.domain ∧ EqOn (fun z : ℝ × M => F.flow z.1 z.2)
          (fun z : ℝ × M => H.flow z.1 z.2) F.domain := by
  let F := fundamental_theorem_on_flows hX
  exact ⟨F,F.generator,F.trajectory_smooth,F.timeSlice_smooth,F.unique_domain_and_values⟩

end TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
