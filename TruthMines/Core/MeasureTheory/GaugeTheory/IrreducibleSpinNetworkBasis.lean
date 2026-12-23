module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphWordExpansion
public import TruthMines.Core.MeasureTheory.GaugeTheory.SpinTensorInner
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The irreducible spin-network Hilbert basis of a finite graph

For a finite oriented graph over a compact matrix group, choose one
irreducible unitary representation class per edge and one orthonormal
invariant tensor per vertex. The resulting actual spin-network states
form a Hilbert basis of the Gauss-fixed product-Haar Hilbert space.
This is the finite-graph orthonormal-basis assertion of Baez,
*Spin Networks in Gauge Theory*, Section 2, Lemma 3.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

variable {E V G : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
  [Measure.IsMulRightInvariant μ]
variable (s t : E → V)

abbrev LocalBasisIndex (a : E → IrrepClass G) (s t : E → V) (v : V) :=
  Fin (Module.finrank ℂ (vertexInvariantSpace a s t v))

def vertexInvariantBasis (a : E → IrrepClass G) (v : V) :
    OrthonormalBasis (LocalBasisIndex a s t v) ℂ (vertexInvariantSpace a s t v) :=
  stdOrthonormalBasis ℂ ↥(vertexInvariantSpace a s t v)

abbrev IrreducibleSpinIndex (s t : E → V) :=
  Σ a : E → IrrepClass G, ∀ v : V, LocalBasisIndex a s t v

def irreducibleSpinNetwork (i : IrreducibleSpinIndex (G := G) s t) :
    graphGaugeFixed μ s t :=
  spinTensorL2 i.1 s t μ (fun v => (vertexInvariantBasis s t i.1 v (i.2 v)).1)
    (fun v => (vertexInvariantBasis s t i.1 v (i.2 v)).2)

theorem orthonormal_irreducibleSpinNetwork :
    Orthonormal ℂ (irreducibleSpinNetwork μ s t) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨a,p⟩ ⟨b,q⟩
  unfold irreducibleSpinNetwork
  by_cases h : a = b
  · subst b
    rw [spinTensorL2_inner_same]
    have hLocal (v : V) :
        ⟪(vertexInvariantBasis s t a v (p v)).1, (vertexInvariantBasis s t a v (q v)).1⟫_ℂ =
          if p v = q v then 1 else 0 :=
      orthonormal_iff_ite.mp (vertexInvariantBasis s t a v).orthonormal (p v) (q v)
    simp_rw [hLocal]
    by_cases hpq : p = q
    · subst q
      simp
    · obtain ⟨v,hv⟩ := Function.ne_iff.mp hpq
      have hneq : (⟨a,p⟩ : IrreducibleSpinIndex (G := G) s t) ≠ ⟨a,q⟩ := by
        simpa using hpq
      rw [ite_eq_right hneq]
      exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)
  · rw [spinTensorL2_inner_ne μ s t h]
    simp [h]

def irreducibleSpinSpan : Submodule ℂ (graphGaugeFixed μ s t) :=
  Submodule.span ℂ (Set.range (irreducibleSpinNetwork μ s t))

theorem spinTensorL2_mem_irreducibleSpinSpan (a : E → IrrepClass G)
    (X : ∀ v, vertexInvariantSpace a s t v) :
    spinTensorL2 a s t μ (fun v => (X v).1) (fun v => (X v).2) ∈
      irreducibleSpinSpan μ s t := by
  classical
  let B (v : V) := vertexInvariantBasis s t a v
  let c (v : V) := (B v).repr (X v)
  let Y (q : ∀ v, LocalBasisIndex a s t v) (v : V) := (B v (q v)).1
  let z (q : ∀ v, LocalBasisIndex a s t v) : ℂ := ∏ v, c v (q v)
  have hCoord (v : V) (j : VertexSlot a s t v) :
      (X v).1 j = ∑ k, c v k * (B v k).1 j := by
    let ev : (VertexSlot a s t v → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj j
    let e := (WithLp.linearEquiv 2 ℂ (VertexSlot a s t v → ℂ)).toLinearMap
    let L := (ev.comp e).comp (vertexInvariantSpace a s t v).subtype
    calc
      _ = L (∑ k, c v k • B v k) := congrArg L ((B v).sum_repr (X v)).symm
      _ = _ := by rw [map_sum]; simp only [map_smul, smul_eq_mul]; rfl
  have hWeight (p : GraphIndex a) :
      tensorWeight a s t (fun v => (X v).1) p =
        ∑ q : ∀ v, LocalBasisIndex a s t v, z q * tensorWeight a s t (Y q) p := by
    simp only [tensorWeight]
    simp_rw [hCoord]
    rw [Fintype.prod_sum]
    simp only [z, Y, Finset.prod_mul_distrib]
  have hS : spinTensorObservable a s t (fun v => (X v).1) =
      ∑ q : ∀ v, LocalBasisIndex a s t v, z q • spinTensorObservable a s t (Y q) := by
    ext u
    simp only [spinTensorObservable_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    simp_rw [hWeight, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hVec : spinTensorL2 a s t μ (fun v => (X v).1) (fun v => (X v).2) =
      ∑ q : ∀ v, LocalBasisIndex a s t v, z q • irreducibleSpinNetwork μ s t ⟨a, q⟩ := by
    apply Subtype.ext
    change graphToL2 μ (spinTensorObservable a s t (fun v => (X v).1)) = _
    simp only [Submodule.coe_sum, Submodule.coe_smul, irreducibleSpinNetwork, spinTensorL2]
    rw [hS, map_sum]
    simp only [map_smul]
    rfl
  rw [hVec]
  apply Submodule.sum_mem _ fun q _ => ?_
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨⟨a, q⟩, rfl⟩

theorem projected_graphCoefficient_mem_irreducibleSpinSpan (a : E → IrrepClass G) (p : GraphIndex a) :
    (graphGaugeFixed μ s t).orthogonalProjectionOnto (graphToL2 μ (graphCoefficient a p)) ∈
      irreducibleSpinSpan μ s t := by
  rw [projected_graphCoefficient_eq_spinTensorL2]
  exact spinTensorL2_mem_irreducibleSpinSpan μ s t a (fun v =>
    ⟨vertexTensorAverage a s t v μ (EuclideanSpace.basisFun (VertexSlot a s t v) ℂ
      (endpointSlotEquiv a s t p v)), vertexTensorAverage_mem a s t v μ _⟩)

theorem dense_irreducibleSpinSpan [T2Space G] {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) (hfaithful : Function.Injective ρ) :
    Dense (irreducibleSpinSpan μ s t : Set (graphGaugeFixed μ s t)) := by
  let Q : C(E → G, ℂ) →ₗ[ℂ] graphGaugeFixed μ s t :=
    ((graphGaugeFixed μ s t).orthogonalProjectionOnto.comp (graphToL2 μ)).toLinearMap
  have hCoeffs : graphIrrepCoefficientSpan ≤ (irreducibleSpinSpan μ s t).comap Q := by
    apply Submodule.span_le.2
    rintro _ ⟨⟨a,p⟩, rfl⟩
    exact projected_graphCoefficient_mem_irreducibleSpinSpan μ s t a p
  refine (dense_span_graphSpinNetworks μ ρ hρ hfaithful s t).mono ?_
  apply Submodule.span_le.2
  rintro _ ⟨n,w,rfl⟩
  exact hCoeffs (linkCoefficientWord_mem_graphIrrepCoefficientSpan ρ hρ w)

def irreducibleSpinNetworkHilbertBasis [T2Space G] {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) (hfaithful : Function.Injective ρ) :
    HilbertBasis (IrreducibleSpinIndex (G := G) s t) ℂ (graphGaugeFixed μ s t) :=
  HilbertBasis.mk (orthonormal_irreducibleSpinNetwork μ s t) (by
    have hd := dense_irreducibleSpinSpan μ s t ρ hρ hfaithful
    have hcl : (irreducibleSpinSpan μ s t).topologicalClosure = ⊤ := by
      apply SetLike.coe_injective
      rw [Submodule.topologicalClosure_coe, Submodule.top_coe]
      exact dense_iff_closure_eq.mp hd
    exact le_of_eq hcl.symm)

theorem irreducibleSpinNetworkHilbertBasis_apply [T2Space G] {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) (hfaithful : Function.Injective ρ)
    (i : IrreducibleSpinIndex (G := G) s t) :
    irreducibleSpinNetworkHilbertBasis μ s t ρ hρ hfaithful i =
      irreducibleSpinNetwork μ s t i := by
  unfold irreducibleSpinNetworkHilbertBasis
  exact congrFun (HilbertBasis.coe_mk (orthonormal_irreducibleSpinNetwork μ s t) _) i

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
