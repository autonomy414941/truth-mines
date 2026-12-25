module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.Conjugacy
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.TraceIntegration
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Weyl integration on SU(N)

The compact image of the power trace coordinates models the class quotient:
its fibers are actual conjugacy classes. Stone-Weierstrass identifies the
closure of the trace algebra on this image with all continuous functions.
The two continuous means agree on that algebra by the radial argument.

Reference: D. Bump, *Lie Groups*, 2nd ed., Springer GTM 225, Chapter 17,
"The Weyl Integration Formula", pp. 123–128, specialized to SU(N) and
the symmetric group with Weyl denominator the Vandermonde determinant.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset MeasureTheory Topology
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration

variable {N : ℕ}

private def traceCoordinates (N : ℕ) (g : SUN N) (n : ℕ) : ℂ :=
  tracePower (n:ℤ) g

private theorem continuous_traceCoordinates (N : ℕ) :
    Continuous (traceCoordinates N) :=
  continuous_pi fun n => (tracePower (N := N) (n:ℤ)).continuous

private abbrev TraceImage (N : ℕ) := Set.range (traceCoordinates N)

private instance (N : ℕ) : CompactSpace (TraceImage N) :=
  isCompact_iff_compactSpace.mp (isCompact_range (continuous_traceCoordinates N))

private def traceImageMap (N : ℕ) : C(SUN N,TraceImage N) :=
  ⟨fun g => ⟨traceCoordinates N g,⟨g,rfl⟩⟩,
    (continuous_traceCoordinates N).subtype_mk _⟩

private theorem traceImageMap_surj (N : ℕ) : Function.Surjective (traceImageMap N) := by
  rintro ⟨x,⟨g,rfl⟩⟩
  exact ⟨g,rfl⟩

private abbrev tracePull (N : ℕ) : C(TraceImage N,ℂ) →ₐ[ℂ] C(SUN N,ℂ) :=
  ContinuousMap.compRightAlgHom ℂ ℂ (traceImageMap N)

/-- The actual traces generate the dense star algebra on the compact
image, as witnessed by a common finite-degree filtration on the group. -/
private def traceImageAlgebra (N : ℕ) : StarSubalgebra ℂ C(TraceImage N,ℂ) where
  carrier := {f | ∃ d, tracePull N f ∈ traceSpan N d}
  zero_mem' := ⟨0,by rw [map_zero]; exact Submodule.zero_mem _⟩
  one_mem' := ⟨0,by rw [map_one]; exact one_mem_traceSpan⟩
  add_mem' := by
    rintro f g ⟨d,hd⟩ ⟨e,he⟩
    refine ⟨max d e,?_⟩
    rw [map_add]
    exact Submodule.add_mem _ (traceSpan_mono (le_max_left _ _) hd)
      (traceSpan_mono (le_max_right _ _) he)
  mul_mem' := by
    rintro f g ⟨d,hd⟩ ⟨e,he⟩
    exact ⟨d+e,by rw [map_mul]; exact traceSpan_mul hd he⟩
  algebraMap_mem' := by
    intro c
    refine ⟨0,?_⟩
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ one_mem_traceSpan
  star_mem' := by
    rintro f ⟨d,hd⟩
    exact ⟨d,traceSpan_star hd⟩

private def imageCoordinate (N n : ℕ) : C(TraceImage N,ℂ) :=
  ⟨fun x => x.val n, (continuous_apply n).comp continuous_subtype_val⟩

private theorem imageCoordinate_mem (N n : ℕ) :
    imageCoordinate N n ∈ traceImageAlgebra N :=
  ⟨(n:ℤ).natAbs,tracePower_mem_traceSpan (n:ℤ)⟩

private theorem imageAlgebra_separates (N : ℕ) : (traceImageAlgebra N).SeparatesPoints := by
  intro x y hxy
  have hn : ∃ n : ℕ, x.val n ≠ y.val n := by
    by_contra! hn
    exact hxy (Subtype.ext (funext hn))
  obtain ⟨n,hn⟩ := hn
  exact ⟨_,⟨imageCoordinate N n,imageCoordinate_mem N n,rfl⟩,hn⟩

/-- The signed trace-polynomial filtration is dense among all
continuous class functions on the actual group. -/
theorem class_mem_closure_traceSpan (hN : 0 < N) (f : C(SUN N,ℂ))
    (hf : CompactHarmonic.IsCentral f) :
    f ∈ closure {g : C(SUN N,ℂ) | ∃ d, g ∈ traceSpan N d} := by
  let q := traceImageMap N
  have hq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous
    (traceImageMap_surj N) q.continuous
  have hfac : Function.FactorsThrough f q := by
    intro g h he
    have ht (n : ℕ) : tracePower (n:ℤ) g = tracePower (n:ℤ) h :=
      congrFun (congrArg Subtype.val he) n
    exact class_eq_of_trace_eq hN f hf g h ht
  let F := hq.lift f hfac
  have hdense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (traceImageAlgebra N) (imageAlgebra_separates N)
  have hF : F ∈ closure (traceImageAlgebra N : Set C(TraceImage N,ℂ)) := by
    change F ∈ (traceImageAlgebra N).topologicalClosure
    rw [hdense]
    exact Set.mem_univ F
  have hcont := ContinuousMap.compRightAlgHom_continuous ℂ ℂ q
  have him := mem_closure_image hcont.continuousAt hF
  have hsub : (tracePull N) '' (traceImageAlgebra N : Set C(TraceImage N,ℂ)) ⊆
      {g : C(SUN N,ℂ) | ∃ d, g ∈ traceSpan N d} := by
    rintro _ ⟨u,hu,rfl⟩
    exact hu
  have h := closure_mono hsub him
  change F.comp q ∈ _ at h
  rw [hq.lift_comp f hfac] at h
  exact h

/-- The normalized Haar and weighted means agree for every continuous
class function on the actual group SU(N). -/
theorem class_means_eq (hN : 0 < N) (f : C(SUN N,ℂ)) (hf : CompactHarmonic.IsCentral f) :
    groupMean N f = torusMean N f := by
  let E : Set C(SUN N,ℂ) := {u | groupMean N u = torusMean N u}
  have hclosed : IsClosed E := isClosed_eq (groupMean N).continuous (torusMean N).continuous
  have hsub : {g : C(SUN N,ℂ) | ∃ d, g ∈ traceSpan N d} ⊆ E := by
    rintro u ⟨d,hd⟩
    exact traceSpan_means_eq hN d ⟨u,hd⟩
  exact closure_minimal hsub hclosed (class_mem_closure_traceSpan hN f hf)

/-- **Weyl integration formula for SU(N).** For every positive rank and
every continuous class function on the native special unitary group,
its normalized Haar integral is the normalized maximal-torus Haar
integral against the squared absolute Weyl denominator, divided by
the Weyl group order N!. This includes all eigenvalue multiplicities. -/
theorem weyl_class_integration (hN : 0 < N) (f : C(SUN N,ℂ)) (hf : CompactHarmonic.IsCentral f) :
    (∫ g, f g ∂sunHaar N) =
      (N.factorial:ℂ)⁻¹ * ∫ t, weylWeight N t * f t.val ∂torusHaar N :=
  class_means_eq hN f hf

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration
