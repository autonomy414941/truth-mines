module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphHaar
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.Topology.Metrizable.Urysohn

/-!
# Tensor-word spin networks on a finite oriented graph

This is the spanning part of the finite-graph decomposition of
J. C. Baez, *Spin Networks in Gauge Theory*, Section 2, Lemma 3
(arXiv:gr-qc/9411007), in a tensor-word realization for a compact matrix
group. Stone-Weierstrass gives density of the actual link-coordinate
polynomials. The Gauss projection factorizes into vertex Haar
contractions of outgoing and incoming legs, and the resulting spin
networks have dense linear span in the physical Hilbert space.
No irreducible classification or orthonormal-basis claim is made.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal BigOperators InnerProductSpace

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

noncomputable section

variable {E V I G : Type*} [Fintype I] [DecidableEq I] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

/-- An actual matrix entry on one link in the unmodified configuration space. -/
def linkCoefficient (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ)
    (e : E) (i j : I) : C(E → G, ℂ) :=
  ⟨fun u => (ρ (u e) : Matrix I I ℂ) i j,
    ((continuous_apply j).comp (continuous_apply i)).comp
      (continuous_subtype_val.comp (hρ.comp (continuous_apply e)))⟩

def coefficientPolynomials (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) :
    StarSubalgebra ℂ C(E → G, ℂ) :=
  StarAlgebra.adjoin ℂ (Set.range fun t : E × I × I => linkCoefficient ρ hρ t.1 t.2.1 t.2.2)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem coefficientPolynomials_separatesPoints
    (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ)
    (hfaithful : Function.Injective ρ) :
    (coefficientPolynomials (E := E) ρ hρ).SeparatesPoints := by
  intro u w huw
  classical
  obtain ⟨e, he⟩ : ∃ e, u e ≠ w e := Function.ne_iff.mp huw
  have hm : (ρ (u e) : Matrix I I ℂ) ≠ (ρ (w e) : Matrix I I ℂ) :=
    fun h => he (hfaithful (Subtype.ext h))
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  let F := linkCoefficient ρ hρ e i j
  refine ⟨F, ⟨F, ?_, rfl⟩, hj⟩
  exact StarAlgebra.subset_adjoin ℂ _ ⟨(e,i,j), rfl⟩

omit [IsTopologicalGroup G] in
/-- The coefficient algebra is dense for any actual faithful embedding into
a finite-dimensional compact unitary matrix group. -/
theorem coefficientPolynomials_dense
    (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ)
    (hfaithful : Function.Injective ρ) :
    (coefficientPolynomials (E := E) ρ hρ).topologicalClosure = ⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    (coefficientPolynomials_separatesPoints ρ hρ hfaithful)

section GaugeAverage

variable [Fintype E] [Fintype V] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable (μ : Measure G) [IsProbabilityMeasure μ]
local notation "GaugeHaar" => Measure.pi (fun _ : V => μ)

section PhysicalFixedSpace
variable [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
local notation "LinkHaar" => Measure.pi (fun _ : E => μ)

/-- Vertex-averaged matrix-coordinate polynomials are dense in the true
Gauss-invariant Hilbert space on the finite oriented graph. -/
theorem dense_vertexAveragedCoeffPolynomials (s t : E → V)
    (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ) (hfaithful : Function.Injective ρ) :
    DenseRange (fun p : coefficientPolynomials (E := E) ρ hρ =>
      (⟨graphToL2 μ (vertexAverage μ s t p.1), by
        rw [← vertexAverage_eq_graphProjection]
        exact ((graphGaugeFixed μ s t).orthogonalProjectionOnto (graphToL2 μ p.1)).2⟩ :
          graphGaugeFixed μ s t)) := by
  let P := graphGaugeFixed μ s t
  let Q := P.orthogonalProjectionOnto
  have hQ : Function.Surjective Q := fun f => ⟨f.1, P.orthogonalProjectionOnto_mem_subspace_eq_self f⟩
  have h₁ : DenseRange (graphToL2 (E := E) μ) :=
    ContinuousMap.toLp_denseRange ℂ LinkHaar ℂ (by norm_num)
  let B := coefficientPolynomials (E := E) ρ hρ
  let i : B → C(E → G, ℂ) := Subtype.val
  have h₂ : DenseRange i := by
    have hi : Set.range i = (B : Set C(E → G, ℂ)) := by
      ext f
      constructor
      · rintro ⟨q, rfl⟩
        exact q.2
      · intro hf
        exact ⟨⟨f, hf⟩, rfl⟩
    have hB : B.topologicalClosure = ⊤ := coefficientPolynomials_dense (E := E) ρ hρ hfaithful
    rw [DenseRange, dense_iff_closure_eq, hi, ← StarSubalgebra.topologicalClosure_coe, hB]
    rfl
  have h := hQ.denseRange.comp (h₁.comp h₂ (graphToL2 μ).continuous) Q.continuous
  convert h using 1
  funext p
  apply Subtype.ext
  exact (vertexAverage_eq_graphProjection μ s t p.1).symm

end PhysicalFixedSpace

section SpinWords

/-- One factor of a tensor word in the original link matrices and their
complex conjugates. The bit selects the defining or conjugate factor. -/
structure CoefficientLetter (E I : Type*) where
  edge : E
  row : I
  col : I
  antilinear : Bool

def coefficientTwist (b : Bool) : ℂ →+* ℂ :=
  if b then starRingEnd ℂ else RingHom.id ℂ

theorem continuous_coefficientTwist (b : Bool) : Continuous (coefficientTwist b) := by
  cases b
  · exact continuous_id
  · exact continuous_star

def linkCoefficientWord {k : ℕ} (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ)
    (w : Fin k → CoefficientLetter E I) : C(E → G, ℂ) :=
  ⟨fun u => ∏ a, coefficientTwist (w a).antilinear ((ρ (u (w a).edge) : Matrix I I ℂ)
    (w a).row (w a).col),
    continuous_finsetProd _ fun a _ => (continuous_coefficientTwist _).comp
      ((linkCoefficient ρ hρ (w a).edge (w a).row (w a).col).continuous)⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem three_unitary_entries (ρ : G →* Matrix.unitaryGroup I ℂ)
    (g x h : G) (i j : I) :
    (ρ (g*x*h⁻¹) : Matrix I I ℂ) i j =
      ∑ b : I × I, ((ρ g : Matrix I I ℂ) i b.2) *
        ((ρ x : Matrix I I ℂ) b.2 b.1) * ((ρ h⁻¹ : Matrix I I ℂ) b.1 j) := by
  rw [map_mul, map_mul]
  change (((ρ g : Matrix I I ℂ) * (ρ x : Matrix I I ℂ)) * (ρ h⁻¹ : Matrix I I ℂ)) i j = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.sum_mul]

variable {k : ℕ} (ρ : G →* Matrix.unitaryGroup I ℂ)

def middleWord (w : Fin k → CoefficientLetter E I)
    (a : Fin k → I × I) (u : E → G) : ℂ :=
  ∏ q, coefficientTwist (w q).antilinear
    ((ρ (u (w q).edge) : Matrix I I ℂ) (a q).2 (a q).1)

private def outgoingLeg (w : Fin k → CoefficientLetter E I)
    (a : Fin k → I × I) (q : Fin k) (g : G) : ℂ :=
  coefficientTwist (w q).antilinear ((ρ g : Matrix I I ℂ) (w q).row (a q).2)

private def incomingLeg (w : Fin k → CoefficientLetter E I)
    (a : Fin k → I × I) (q : Fin k) (g : G) : ℂ :=
  coefficientTwist (w q).antilinear ((ρ g⁻¹ : Matrix I I ℂ) (a q).1 (w q).col)

/-- A local Haar tensor at a vertex. Each loop has an outgoing and an
incoming leg. The inverse makes the incoming action contragredient. -/
@[no_expose] def vertexTensorEntry (s t : E → V) (w : Fin k → CoefficientLetter E I)
    (a : Fin k → I × I) (v : V) (g : G) : ℂ := by
  classical
  exact (∏ q, if v = s (w q).edge then outgoingLeg ρ w a q g else 1) *
    (∏ q, if v = t (w q).edge then incomingLeg ρ w a q g else 1)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [Fintype E] [Fintype V] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- Expose the local tensor in ordinary matrix entries. A loop contributes
in both products using the very same vertex variable `g`; the incoming
entry is from the inverse (conjugate transpose) matrix. -/
theorem vertexTensorEntry_apply (s t : E → V) (w : Fin k → CoefficientLetter E I)
    (a : Fin k → I × I) (v : V) (g : G) :
    vertexTensorEntry ρ s t w a v g = (by
      classical
      exact (∏ q, if v = s (w q).edge then
          coefficientTwist (w q).antilinear ((ρ g : Matrix I I ℂ) (w q).row (a q).2)
          else 1) *
        (∏ q, if v = t (w q).edge then
          coefficientTwist (w q).antilinear ((ρ g⁻¹ : Matrix I I ℂ) (a q).1 (w q).col)
          else 1)) := by
  classical
  rfl

private theorem product_by_vertex {Q W R : Type*} [Fintype Q] [Fintype W] [DecidableEq W]
    [CommMonoid R] (c : Q → W) (f : Q → W → R) :
    (∏ v, ∏ q, if v = c q then f q v else 1) = ∏ q, f q (c q) := by
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun q _ => ?_
  simp

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Fintype E]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem transformed_word_eq_contraction (hρ : Continuous ρ)
    (s t : E → V) (w : Fin k → CoefficientLetter E I) (g : V → G) (u : E → G) :
    linkCoefficientWord ρ hρ w (edgeAction s t g u) =
      ∑ a : Fin k → I × I, middleWord ρ w a u *
        (∏ v, vertexTensorEntry ρ s t w a v (g v)) := by
  classical
  change (∏ q, coefficientTwist (w q).antilinear
    ((ρ (g (s (w q).edge) * u (w q).edge * (g (t (w q).edge))⁻¹) : Matrix I I ℂ)
      (w q).row (w q).col)) = _
  simp_rw [three_unitary_entries, map_sum, map_mul]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hout := product_by_vertex (fun q => s (w q).edge)
    (fun q v => outgoingLeg ρ w a q (g v))
  have hin := product_by_vertex (fun q => t (w q).edge)
    (fun q v => incomingLeg ρ w a q (g v))
  simp only [vertexTensorEntry, Finset.prod_mul_distrib]
  rw [hout, hin]
  simp only [outgoingLeg, incomingLeg, middleWord]
  ring

omit [CompactSpace G] [T2Space G] [Fintype E] [Fintype V] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem continuous_vertexTensorEntry (hρ : Continuous ρ)
    (s t : E → V) (w : Fin k → CoefficientLetter E I)
    (a : Fin k → I × I) (v : V) :
    Continuous (vertexTensorEntry ρ s t w a v) := by
  classical
  have hM : Continuous (fun g : G => (ρ g : Matrix I I ℂ)) := continuous_subtype_val.comp hρ
  have hEntry (i j : I) : Continuous (fun g => (ρ g : Matrix I I ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hM)
  rw [funext (fun g => vertexTensorEntry_apply ρ s t w a v g)]
  apply Continuous.mul
  · refine continuous_finsetProd _ fun q _ => ?_
    by_cases h : v = s (w q).edge
    · simp only [h, ite_true]
      exact (continuous_coefficientTwist _).comp (hEntry _ _)
    · simp only [h, ite_false]
      exact continuous_const
  · refine continuous_finsetProd _ fun q _ => ?_
    by_cases h : v = t (w q).edge
    · simp only [h, ite_true]
      exact (continuous_coefficientTwist _).comp ((hEntry _ _).comp continuous_inv)
    · simp only [h, ite_false]
      exact continuous_const

/-- Vertex Haar projection is exactly the spin-network contraction: after
expanding the oriented edge matrices, each vertex integral is independent. -/
theorem vertexAverage_word_eq_spinNetwork (hρ : Continuous ρ)
    (s t : E → V) (w : Fin k → CoefficientLetter E I) (u : E → G) :
    vertexAverage μ s t (linkCoefficientWord ρ hρ w) u =
      ∑ a : Fin k → I × I, middleWord ρ w a u *
        ∏ v, (∫ g, vertexTensorEntry ρ s t w a v g ∂μ) := by
  classical
  rw [vertexAverage_apply]
  simp_rw [transformed_word_eq_contraction ρ hρ s t w]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, integral_fintype_prod_eq_prod]
  · intro a _
    have hC : Continuous fun g : V → G =>
        middleWord ρ w a u * ∏ v, vertexTensorEntry ρ s t w a v (g v) :=
      continuous_const.mul (continuous_finsetProd _ fun v _ =>
        (continuous_vertexTensorEntry ρ hρ s t w a v).comp (continuous_apply v))
    exact hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def coefficientWordMonoid (hρ : Continuous ρ) : Submonoid C(E → G, ℂ) where
  carrier := {F | ∃ (n : ℕ) (w : Fin n → CoefficientLetter E I), F = linkCoefficientWord ρ hρ w}
  one_mem' := by
    refine ⟨0, Fin.elim0, ?_⟩
    ext u
    simp [linkCoefficientWord]
  mul_mem' := by
    rintro F H ⟨m, w, rfl⟩ ⟨n, q, rfl⟩
    refine ⟨m+n, Fin.append w q, ?_⟩
    ext u
    simp only [ContinuousMap.mul_apply, linkCoefficientWord, ContinuousMap.coe_mk]
    rw [Fin.prod_univ_add]
    simp

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Fintype E]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem coefficientWord_eq_prod (hρ : Continuous ρ)
    (n : ℕ) (w : Fin n → CoefficientLetter E I) :
    linkCoefficientWord ρ hρ w = ∏ a, (if (w a).antilinear then
      star (linkCoefficient ρ hρ (w a).edge (w a).row (w a).col) else
      linkCoefficient ρ hρ (w a).edge (w a).row (w a).col) := by
  ext u
  simp only [linkCoefficientWord, ContinuousMap.coe_mk, ContinuousMap.prod_apply]
  apply Finset.prod_congr rfl
  intro a _

  cases (w a).antilinear <;>
    simp [coefficientTwist, linkCoefficient, ContinuousMap.star_apply]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Fintype E]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem coefficientPolynomials_eq_span_words (hρ : Continuous ρ) :
    (coefficientPolynomials (E := E) ρ hρ).toSubmodule =
      Submodule.span ℂ (coefficientWordMonoid (E := E) ρ hρ : Set C(E → G, ℂ)) := by
  let S := Set.range fun t : E × I × I => linkCoefficient ρ hρ t.1 t.2.1 t.2.2
  let M := coefficientWordMonoid (E := E) ρ hρ
  have hM : Submonoid.closure (S ∪ star S) = M := by
    apply le_antisymm
    · apply Submonoid.closure_le.mpr
      intro F hF
      rcases hF with hF | hF
      · obtain ⟨⟨e,i,j⟩, rfl⟩ := hF
        refine ⟨1, fun _ => ⟨e,i,j,false⟩, ?_⟩
        ext u
        simp [linkCoefficientWord, coefficientTwist, linkCoefficient]
      · change star F ∈ S at hF
        obtain ⟨⟨e,i,j⟩, he⟩ := hF
        have h' : F = star (linkCoefficient ρ hρ e i j) := by
          simpa only [star_star] using (congrArg star he).symm
        refine ⟨1, fun _ => ⟨e,i,j,true⟩, ?_⟩
        rw [h']
        ext u
        simp [linkCoefficientWord, coefficientTwist, linkCoefficient]
    · rintro F ⟨n, w, rfl⟩
      rw [coefficientWord_eq_prod]
      apply Submonoid.prod_mem
      intro a _
      apply Submonoid.subset_closure
      cases (w a).antilinear
      · exact Or.inl ⟨((w a).edge, (w a).row, (w a).col), rfl⟩
      · right
        change star (star (linkCoefficient ρ hρ (w a).edge (w a).row (w a).col)) ∈ S
        rw [star_star]
        exact ⟨((w a).edge, (w a).row, (w a).col), rfl⟩
  change (Algebra.adjoin ℂ (S ∪ star S)).toSubmodule = _
  rw [Algebra.adjoin_eq_span, hM]

section SpinNetworkDensity

variable [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]

/-- The physical vector obtained by contracting the tensor word with
the local vertex Haar intertwiners. Its pointwise formula is
`vertexAverage_word_eq_spinNetwork`. -/
def graphSpinNetworkVector (hρ : Continuous ρ) (s t : E → V)
    (w : Fin k → CoefficientLetter E I) : graphGaugeFixed μ s t :=
  (graphGaugeFixed μ s t).orthogonalProjectionOnto (graphToL2 μ (linkCoefficientWord ρ hρ w))

omit [T2Space G] in
theorem graphSpinNetworkVector_coe (hρ : Continuous ρ) (s t : E → V)
    (w : Fin k → CoefficientLetter E I) :
    (graphSpinNetworkVector μ ρ hρ s t w : GraphLinkL2 μ) =
      graphToL2 μ (vertexAverage μ s t (linkCoefficientWord ρ hρ w)) :=
  vertexAverage_eq_graphProjection μ s t (linkCoefficientWord ρ hρ w)

/-- Finite-graph spin-network spanning in the actual Gauss-fixed Haar
space. Tensor-word labels suffice for compact matrix groups with a
faithful defining representation; no classification of irreducibles
or separate kinematical Hilbert-space model is used. -/
theorem dense_span_graphSpinNetworks
    (hρ : Continuous ρ) (hfaithful : Function.Injective ρ) (s t : E → V) :
    Dense (Submodule.span ℂ {f : graphGaugeFixed μ s t |
      ∃ (n : ℕ) (w : Fin n → CoefficientLetter E I), f = graphSpinNetworkVector μ ρ hρ s t w} :
        Set (graphGaugeFixed μ s t)) := by
  let P := graphGaugeFixed μ s t
  let B := coefficientPolynomials (E := E) ρ hρ
  let A : C(E → G, ℂ) →ₗ[ℂ] P :=
    (P.orthogonalProjectionOnto.comp (graphToL2 μ)).toLinearMap
  have hM : (B.toSubmodule.map A : Set P) =
      Set.range fun p : B => A p.1 := by
    ext f
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, p.2, rfl⟩
  have hD : Dense (B.toSubmodule.map A : Set P) := by
    rw [hM]
    have h := dense_vertexAveragedCoeffPolynomials μ s t ρ hρ hfaithful
    rw [DenseRange] at h
    convert h using 2
    funext p
    apply Subtype.ext
    exact vertexAverage_eq_graphProjection μ s t p.1
  have hS : {f : P | ∃ (n : ℕ) (w : Fin n → CoefficientLetter E I),
      f = graphSpinNetworkVector μ ρ hρ s t w} =
      A '' (coefficientWordMonoid (E := E) ρ hρ : Set C(E → G, ℂ)) := by
    ext f
    constructor
    · rintro ⟨n,w,rfl⟩
      exact ⟨linkCoefficientWord ρ hρ w, ⟨n,w,rfl⟩, rfl⟩
    · rintro ⟨p, ⟨n,w,rfl⟩, rfl⟩
      exact ⟨n,w,rfl⟩
  change Dense (↑(Submodule.span ℂ {f : P | ∃ (n : ℕ) (w : Fin n → CoefficientLetter E I),
    f = graphSpinNetworkVector μ ρ hρ s t w}) : Set P)
  rw [hS, ← Submodule.map_span, ← coefficientPolynomials_eq_span_words]
  exact hD

end SpinNetworkDensity

end SpinWords

end GaugeAverage

end
end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
