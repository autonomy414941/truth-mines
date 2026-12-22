module

public import TruthMines.Core.Geometry.Lorentzian.CausalCone
public import TruthMines.Core.Geometry.Lorentzian.CausalCurveParameter
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
/-!
# Smooth, time-oriented Cauchy hypersurfaces

All smooth timelike curves and their endpoints are tested on actual tangent
spaces; a cover of local Cauchy regions supplies an intersection with the marking.
-/
@[expose] public section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian
noncomputable section
set_option autoImplicit false
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : LorentzianMetric I M}

/-- A time orientation is represented by a continuous genuinely timelike
tangent field, not by independent choices of cones at unrelated points. -/
structure TimeOrientation (G : LorentzianMetric I M) where
  field : (x : M) → TangentSpace I x
  continuous : Continuous (fun x => TotalSpace.mk' E x (field x))
  timelike : ∀ x, G.form x (field x) (field x) < 0

/-- Actual manifold derivative along the increasing real parameter. -/
def curveVelocity (γ : ℝ → M) (t : ℝ) : TangentSpace I (γ t) :=
  mfderiv 𝓘(ℝ,ℝ) I γ t (1 : ℝ)

/-- On an open parameter interval every condition is local to the interval: the
values of the total representative outside it do not affect the unrestricted derivative. -/
def TimeOrientation.IsFutureTimelikeCurveOn (T : TimeOrientation G) (J : Set ℝ) (γ : ℝ → M) : Prop :=
  ContMDiffOn 𝓘(ℝ,ℝ) I ∞ γ J ∧ ∀ t ∈ J,
    G.form (γ t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t) < 0 ∧
    G.form (γ t) (T.field (γ t)) (curveVelocity (I := I) γ t) < 0

theorem TimeOrientation.IsFutureTimelikeCurveOn.mono {T : TimeOrientation G}
    {D J : Set ℝ} {γ : ℝ → M} (h : T.IsFutureTimelikeCurveOn J γ) (sub : D ⊆ J) :
    T.IsFutureTimelikeCurveOn D γ := ⟨h.1.mono sub, fun t ht => h.2 t (sub ht)⟩

/-- Relative inextendibility at both ends of the ordered parameter interval.
This uses absence of geometric endpoints, not divergence of a coordinate or
a prior choice of parameter speed. -/
def EndpointFreeOn {X : Type*} [TopologicalSpace X] (γ : ℝ → X) (J : Set ℝ) (U : Set X) : Prop :=
  ∀ y ∈ U, (¬ Tendsto (fun t : J => γ t.1) atBot (𝓝 y)) ∧
    (¬ Tendsto (fun t : J => γ t.1) atTop (𝓝 y))

/-- Smooth timelike Cauchy-surface convention of Fewster--Verch, §2:
every inextendible future timelike curve in the indicated region intersects
the marking at exactly one parameter. Bounded and unbounded intervals are
both quantified; no predetermined family of flow lines is used. -/
def TimeOrientation.IsCauchyOn (T : TimeOrientation G) (A U : Set M) : Prop :=
  A ⊆ U ∧ ∀ (J : Set ℝ), J.Nonempty → IsOpen J → OrdConnected J → ∀ γ : ℝ → M,
    T.IsFutureTimelikeCurveOn J γ → MapsTo γ J U → EndpointFreeOn γ J U →
      ∃! r, r ∈ J ∧ γ r ∈ A

/-- Covering a region by open pieces in which the local slices are Cauchy
guarantees existence of a marked crossing, without assuming the entire union
is globally hyperbolic or the full marking already achronal. -/
theorem TimeOrientation.exists_hit_of_cauchy_cover [T2Space M] (T : TimeOrientation G)
    {ι : Type*} (U : ι → Set M) (oU : ∀ i, IsOpen (U i)) (A : Set M)
    (cauchy : ∀ i, T.IsCauchyOn (A ∩ U i) (U i))
    {J : Set ℝ} (nj : J.Nonempty) (oj : IsOpen J) (ord : OrdConnected J)
    {γ : ℝ → M} (future : T.IsFutureTimelikeCurveOn J γ) (into : MapsTo γ J (⋃ i,U i))
    (free : EndpointFreeOn γ J (⋃ i,U i)) : ∃ r ∈ J, γ r ∈ A := by
  obtain ⟨t,ht⟩ := nj
  obtain ⟨i,hi⟩ := mem_iUnion.1 (into ht)
  let D := J ∩ γ ⁻¹' U i
  have td : t ∈ D := ⟨ht,hi⟩
  let C := connectedComponentIn D t
  have tc : t ∈ C := mem_connectedComponentIn td
  have inclusion : C ⊆ D := connectedComponentIn_subset D t
  have cj : C ⊆ J := fun s hs => (inclusion hs).1
  have oc : IsOpen C := (future.1.continuousOn.isOpen_inter_preimage oj (oU i)).connectedComponentIn
  have cfree : EndpointFreeOn γ C (U i) :=
    CausalCurve.no_endpoints_component oj ord future.1.continuousOn (oU i) (subset_iUnion U i) free td
  obtain ⟨r,rr,_⟩ := (cauchy i).2 C ⟨t,tc⟩ oc isPreconnected_connectedComponentIn.ordConnected γ
    (future.mono cj) (fun s hs => (inclusion hs).2) cfree
  exact ⟨r,cj rr.1,rr.2.1⟩
end
end TruthMines.Core.Geometry.Lorentzian
