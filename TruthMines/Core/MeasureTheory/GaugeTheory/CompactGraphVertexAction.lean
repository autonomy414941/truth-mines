module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphVertexTensor

/-!
# Edge Fourier coefficients under the vertex gauge action

The action is the original source-first action on configurations. On
the Fourier coefficient indices the transformed columns carry the inverse
vertex tensor action. Both incidences of loops are included.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

variable {E V G : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [Group G] [TopologicalSpace G]

omit [DecidableEq E] in
private theorem endpointFiber_prod (d : E → V) (f : E → ℂ) :
    (∏ v, ∏ e : {e : E // d e = v}, f e.1) = ∏ e, f e := by
  rw [← Fintype.prod_sigma']
  exact (Equiv.sigmaFiberEquiv d).prod_comp f

omit [DecidableEq E] in
/-- Regroup all tensor entries by oriented strand, preserving both halves of a loop. -/
theorem endpointTensor_product (a : E → IrrepClass G) (s t : E → V)
    (g : V → G) (p q : GraphIndex a) :
    (∏ v, vertexTensorMatrix a s t v ((g v)⁻¹)
      (endpointSlotEquiv a s t q v) (endpointSlotEquiv a s t p v)) =
      ∏ e, ((a e).representative.matrices ((g (t e))⁻¹)).1 (q e).2 (p e).2 *
        ((a e).representative.matrices (g (s e))).1 (p e).1 (q e).1 := by
  let L (v : V) (e : E) := ((a e).representative.matrices ((g v)⁻¹)).1 (q e).2 (p e).2
  let R (v : V) (e : E) := star (((a e).representative.matrices ((g v)⁻¹)).1 (q e).1 (p e).1)
  simp_rw [vertexTensorMatrix, Fintype.prod_sum_type]
  change (∏ v, (∏ e : {e : E // t e = v}, L v e.1) *
    (∏ e : {e : E // s e = v}, R v e.1)) = _
  have hL (v : V) : (∏ e : {e : E // t e = v}, L v e.1) =
      ∏ e : {e : E // t e = v}, L (t e.1) e.1 := by
    apply Finset.prod_congr rfl
    intro e _
    rw [e.prop]
  have hR (v : V) : (∏ e : {e : E // s e = v}, R v e.1) =
      ∏ e : {e : E // s e = v}, R (s e.1) e.1 := by
    apply Finset.prod_congr rfl
    intro e _
    rw [e.prop]
  have hEnd (e : E) : R (s e) e =
      ((a e).representative.matrices (g (s e))).1 (p e).1 (q e).1 := by
    unfold R
    rw [map_inv]
    exact star_star _
  simp_rw [hL, hR]
  rw [Finset.prod_mul_distrib, endpointFiber_prod t (fun e => L (t e) e),
    endpointFiber_prod s (fun e => R (s e) e), ← Finset.prod_mul_distrib]
  simp only [hEnd, L]

omit [TopologicalSpace G] in
private theorem orientedEntry_expand {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : G →* Matrix.unitaryGroup I ℂ) (g x h : G) (i j : I) :
    (ρ (g*x*h⁻¹)).1 i j =
      ∑ p : I × I, (ρ x).1 p.1 p.2 * ((ρ h⁻¹).1 p.2 j * (ρ g).1 i p.1) := by
  rw [map_mul, map_mul]
  change ((((ρ g).1 : Matrix I I ℂ) * (ρ x).1) * (ρ h⁻¹).1) i j = _
  rw [Matrix.mul_assoc, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl fun k _ => ?_
  apply Finset.sum_congr rfl fun l _ => ?_
  ring

theorem graphCoefficient_apply_edgeAction (a : E → IrrepClass G) (s t : E → V)
    (g : V → G) (p : GraphIndex a) (u : E → G) :
    graphCoefficient a p (edgeAction s t g u) =
      ∑ q : GraphIndex a, graphCoefficient a q u *
        ∏ v, vertexTensorMatrix a s t v ((g v)⁻¹)
          (endpointSlotEquiv a s t q v) (endpointSlotEquiv a s t p v) := by
  classical
  simp only [graphCoefficient, ContinuousMap.coe_mk, normalizedCoefficient_apply, edgeAction]
  simp_rw [orientedEntry_expand, Finset.mul_sum]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl fun q _ => ?_
  rw [endpointTensor_product a s t g p q, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl fun e _ => ?_
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
