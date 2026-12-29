module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.FundamentalTraceGraph
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.SiteLocal

/-! # Exact squared norm of a graph of fundamental invariant tensors

The edge contractions use one shared magnetic index on each edge.
The invariant coordinates are taken in the existing actual unitary
representation's orthonormal intertwiner basis. Expanding their norm
square and then their Haar projectors yields the relative trace integral
on the graph. This is the projector identity before any estimate.
-/

@[expose] public section

noncomputable section
open Finset _root_.MeasureTheory
open scoped BigOperators Matrix InnerProductSpace
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}
variable (s t : E→Fin n)

abbrev turnSpin : E→IrrepClass (SUN 2) := fun _ => spinDualEquiv 1
abbrev TurnColor := E → Fin (spinDualEquiv 1).dimension

/-- One actual shared color for the two ends of every graph edge. -/
def turnSlot (x : TurnColor (E:=E)) (v : Fin n) :
    VertexSlot (turnSpin (E:=E)) s t v :=
  endpointSlotEquiv turnSpin s t (fun e => (x e,x e)) v

/-- Tensor coefficient indexed by the actual invariant labels at all vertices. -/
def turnTensorComponent (k : ∀ v,LocalBasisIndex turnSpin s t v) : ℂ :=
  ∑ x : TurnColor (E:=E),∏ v,
    (vertexInvariantBasis s t turnSpin v (k v)).1 (turnSlot s t x v)

def turnTensorNormSquared : ℂ :=
  ∑ k : ∀ v,LocalBasisIndex turnSpin s t v,
    turnTensorComponent s t k * star (turnTensorComponent s t k)

theorem turnTensorNormSquared_eq_projectors : turnTensorNormSquared s t =
    ∑ x : TurnColor (E:=E), ∑ y : TurnColor (E:=E), ∏ v,
      invariantProjectorEntry turnSpin s t v (turnSlot s t x v) (turnSlot s t y v) := by
  classical
  unfold turnTensorNormSquared turnTensorComponent
  simp only [star_sum,star_prod,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [← Finset.prod_mul_distrib]
  simp_rw [SiteLocal.projector_eq_basis]
  rw [Fintype.prod_sum]

omit [DecidableEq E] in
private theorem turnVertexProduct (x y : TurnColor (E:=E)) (u : Fin n→SUN 2) :
    (∏ v,vertexTensorMatrix turnSpin s t v (u v) (turnSlot s t x v) (turnSlot s t y v)) =
      ∏ e : E, (((spinDualEquiv 1).representative.matrices (u (t e))).1 (x e) (y e)) *
        (((spinDualEquiv 1).representative.matrices ((u (s e))⁻¹)).1 (y e) (x e)) := by
  simpa only [inv_inv,turnSlot] using
    endpointTensor_product (turnSpin (E:=E)) s t (fun v => (u v)⁻¹)
      (fun e => (y e,y e)) (fun e => (x e,x e))

private theorem turnEdgeTrace (g h : SUN 2) :
    (∑ i : Fin (spinDualEquiv 1).dimension, ∑ j : Fin (spinDualEquiv 1).dimension,
      (((spinDualEquiv 1).representative.matrices g).1 i j) *
        (((spinDualEquiv 1).representative.matrices h⁻¹).1 j i)) =
      (relativeTrace g h : ℂ) := by
  rw [relativeTrace,← spinCharacter_one,← genuine_spin_trace,map_mul,Submonoid.coe_mul]
  rfl

theorem turnProjectorProduct (u : Fin n→SUN 2) :
    (∑ x : TurnColor (E:=E),∑ y : TurnColor (E:=E),∏ v,
      vertexTensorMatrix turnSpin s t v (u v) (turnSlot s t x v) (turnSlot s t y v)) =
      (relativeTraceGraphProduct s t u : ℂ) := by
  classical
  simp_rw [turnVertexProduct]
  let f (e : E) (i j : Fin (spinDualEquiv 1).dimension) : ℂ :=
    ((spinDualEquiv 1).representative.matrices (u (t e))).1 i j *
      ((spinDualEquiv 1).representative.matrices ((u (s e))⁻¹)).1 j i
  change (∑ x : TurnColor (E:=E),∑ y : TurnColor (E:=E),∏ e,f e (x e) (y e)) = _
  calc
    _ = ∑ x : TurnColor (E:=E),∏ e,∑ j,f e (x e) j := by
      apply sum_congr rfl
      intro x _
      exact (Fintype.prod_sum (fun e j => f e (x e) j)).symm
    _ = ∏ e,∑ i,∑ j,f e i j :=
      (Fintype.prod_sum (fun e i => ∑ j,f e i j)).symm
    _ = _ := by
      simp only [relativeTraceGraphProduct,Complex.ofReal_prod]
      apply prod_congr rfl
      intro e _
      dsimp [f]
      rw [turnEdgeTrace,relativeTrace_symm]

/-- Squaring the actual invariant tensor network and expanding each
orthogonal projector produces precisely the original Haar graph moment. -/
theorem turnTensorNormSquared_eq_traceMoment :
    turnTensorNormSquared s t = (relativeTraceGraphMoment s t : ℂ) := by
  classical
  rw [turnTensorNormSquared_eq_projectors,relativeTraceGraphMoment,← integral_complex_ofReal]
  simp_rw [← turnProjectorProduct]
  have hc (x y : TurnColor (E:=E)) (v : Fin n) :
      Continuous (fun g : SUN 2 => vertexTensorMatrix turnSpin s t v g
        (turnSlot s t x v) (turnSlot s t y v)) :=
    (finiteMatrixEntry (vertexTensorRep turnSpin s t v)
      (continuous_vertexTensorRep _ _ _ _) _ _).continuous
  have hp (x y : TurnColor (E:=E)) :
      Continuous (fun u : Fin n→SUN 2 => ∏ v,
        vertexTensorMatrix turnSpin s t v (u v) (turnSlot s t x v) (turnSlot s t y v)) :=
    continuous_finsetProd _ (fun v _ => (hc x y v).comp (continuous_apply v))
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro x _
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro y _
      let T (v : Fin n) (g : SUN 2) : ℂ :=
        vertexTensorMatrix turnSpin s t v g (turnSlot s t x v) (turnSlot s t y v)
      change _ = ∫ u : Fin n→SUN 2,∏ v,T v (u v) ∂Measure.pi (fun _ => sunHaar 2)
      rw [integral_fintype_prod_eq_prod T]
      apply prod_congr rfl
      intro v _
      exact (integral_vertexTensorMatrix _ _ _ _ _ _ _).symm
    · intro y _
      exact (hp x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro x _
    exact (continuous_finsetSum _ fun y _ => hp x y).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
