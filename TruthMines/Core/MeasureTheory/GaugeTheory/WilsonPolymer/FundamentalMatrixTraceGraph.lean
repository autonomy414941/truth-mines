module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.FundamentalTraceGraph

/-! # Exact contraction in edge-multiplicity coordinates

The finite multigraph integral admits a convenient exact recursion in
its nonnegative integer adjacency multiplicities. This representation
retains loops and parallel edges. An ordered port inventory is checked
against the actual multiplicities at the eliminated vertex.
-/

@[expose] public section

noncomputable section
open Finset _root_.MeasureTheory
open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {n k : ℕ}

/-- Trace product with prescribed actual multiplicities of oriented
edges. No restriction on self loops or repeated edges. -/
def matrixTraceGraphProduct (m : Fin n → Fin n → ℕ) (u : Fin n → SUN 2) : ℝ :=
  ∏ i,∏ j,relativeTrace (u i) (u j)^(m i j)

/-- Integral on the original product of independent vertex Haar laws. -/
def matrixTraceGraphMoment (m : Fin n → Fin n → ℕ) : ℝ :=
  ∫ u,matrixTraceGraphProduct m u ∂Measure.pi (fun _ : Fin n => sunHaar 2)

/-- One distinct label for every copy of every edge. -/
abbrev MatrixGraphEdge (m : Fin n → Fin n → ℕ) :=
  Σ i : Fin n,Σ j : Fin n,Fin (m i j)

def matrixGraphSrc (m : Fin n → Fin n → ℕ) : MatrixGraphEdge m → Fin n := Sigma.fst
def matrixGraphDst (m : Fin n → Fin n → ℕ) : MatrixGraphEdge m → Fin n := fun e => e.2.1

theorem matrixTraceGraphProduct_eq_edges (m : Fin n → Fin n → ℕ) (u : Fin n → SUN 2) :
    matrixTraceGraphProduct m u =
      relativeTraceGraphProduct (matrixGraphSrc m) (matrixGraphDst m) u := by
  simp [matrixTraceGraphProduct,relativeTraceGraphProduct,matrixGraphSrc,matrixGraphDst,
    Fintype.prod_sigma,prod_const]

/-- Actual fiber size of a finite port function. -/
def portMultiplicity {I J : Type*} [Fintype I] [DecidableEq J] (f : I → J) (j : J) : ℕ :=
  (univ.filter (fun i => f i=j)).card

private theorem prod_eq_pow_portMultiplicity {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (f : I → J) (w : J → ℝ) :
    (∏ i,w (f i)) = ∏ j,w j^(portMultiplicity f j) := by
  classical
  calc
    _ = ∏ j : J,∏ i ∈ univ.filter (fun i : I => f i=j),w (f i) :=
      (prod_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
    _ = _ := by
      apply prod_congr rfl
      intro j _
      rw [portMultiplicity,← prod_const]
      apply prod_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]

def removeZero (m : Fin (n+1) → Fin (n+1) → ℕ) : Fin n → Fin n → ℕ :=
  fun i j => m i.succ j.succ

/-- Actual number of nonloop ports joining the eliminated vertex
to the given surviving vertex, regardless of edge orientation. -/
def zeroPortCount (m : Fin (n+1) → Fin (n+1) → ℕ) (i : Fin n) : ℕ :=
  m 0 i.succ+m i.succ 0

/-- Edge multiplicities after joining the two halves of an ordered
pairing of the original nonloop ports. -/
def matrixGraphContracted (m : Fin (n+1) → Fin (n+1) → ℕ)
    (v : Fin (k+k) → Fin n) (σ : Equiv.Perm (Fin (k+k))) : Fin n → Fin n → ℕ :=
  fun i j => removeZero m i j+
    portMultiplicity (fun e : Fin k => (v (σ (Fin.castAdd k e)),v (σ (Fin.natAdd k e)))) (i,j)

theorem matrixGraphContracted_eq_product (m : Fin (n+1) → Fin (n+1) → ℕ)
    (v : Fin (k+k) → Fin n) (σ : Equiv.Perm (Fin (k+k))) (u : Fin n→SUN 2) :
    matrixTraceGraphProduct (matrixGraphContracted m v σ) u =
      relativeTraceGraphProduct (contractedSrc (matrixGraphSrc (removeZero m)) v σ)
        (contractedDst (matrixGraphDst (removeZero m)) v σ) u := by
  classical
  unfold matrixTraceGraphProduct matrixGraphContracted relativeTraceGraphProduct contractedSrc contractedDst
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,pow_add,prod_mul_distrib]
  have hold := (matrixTraceGraphProduct_eq_edges (removeZero m) u).symm
  unfold relativeTraceGraphProduct at hold
  rw [hold]
  rw [prod_eq_pow_portMultiplicity
    (fun e : Fin k => (v (σ (Fin.castAdd k e)),v (σ (Fin.natAdd k e))))
    (fun p => relativeTrace (u p.1) (u p.2))]
  rw [Fintype.prod_prod_type]
  simp [matrixTraceGraphProduct]

theorem matrixTraceGraphProduct_eq_star (m : Fin (n+1) → Fin (n+1) → ℕ)
    (v : Fin (k+k) → Fin n) (hv : ∀ i,portMultiplicity v i=zeroPortCount m i)
    (u : Fin (n+1)→SUN 2) :
    matrixTraceGraphProduct m u =
      (2:ℝ)^(m 0 0)*relativeTraceGraphProduct (starSrc (matrixGraphSrc (removeZero m)) v)
        (starDst (matrixGraphDst (removeZero m)) (k:=k)) u := by
  classical
  unfold relativeTraceGraphProduct starSrc starDst
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  have hold := (matrixTraceGraphProduct_eq_edges (removeZero m)
    (fun i : Fin n => u i.succ)).symm
  unfold relativeTraceGraphProduct at hold
  rw [hold]
  rw [prod_eq_pow_portMultiplicity v (fun i => relativeTrace (u i.succ) (u 0))]
  simp_rw [hv]
  unfold matrixTraceGraphProduct
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
  simp only [Fin.prod_univ_succ,relativeTrace_self,prod_mul_distrib,removeZero]
  simp_rw [relativeTrace_symm (u 0)]
  have hcombine : (∏ i : Fin n,relativeTrace (u i.succ) (u 0)^(m 0 i.succ))*
      (∏ i : Fin n,relativeTrace (u i.succ) (u 0)^(m i.succ 0)) =
        ∏ i : Fin n,relativeTrace (u i.succ) (u 0)^(zeroPortCount m i) := by
    rw [← prod_mul_distrib]
    simp [zeroPortCount,pow_add]
  rw [← hcombine]
  ring

/-- Exact local rational elimination in actual multiplicity coordinates.
The supplied port list is certified by its multiplicities; in
particular it cannot discard an actual incident edge. -/
theorem matrixTraceGraphMoment_eliminate (m : Fin (n+1) → Fin (n+1) → ℕ)
    (v : Fin (k+k) → Fin n) (hv : ∀ i,portMultiplicity v i=zeroPortCount m i) :
    matrixTraceGraphMoment m =
      (2:ℝ)^(m 0 0)*(1/((2:ℝ)^k*(k.factorial:ℝ)*((k+1).factorial:ℝ)))*
        ∑ σ : Equiv.Perm (Fin (k+k)),matrixTraceGraphMoment (matrixGraphContracted m v σ) := by
  calc
    _ = (2:ℝ)^(m 0 0)*relativeTraceGraphMoment (starSrc (matrixGraphSrc (removeZero m)) v)
      (starDst (matrixGraphDst (removeZero m)) (k:=k)) := by
      unfold matrixTraceGraphMoment relativeTraceGraphMoment
      simp_rw [matrixTraceGraphProduct_eq_star m v hv]
      rw [integral_const_mul]
    _ = _ := by
      rw [relativeTraceGraphMoment_star_eliminate_rational]
      simp only [matrixTraceGraphMoment,relativeTraceGraphMoment,
        matrixGraphContracted_eq_product]
      ring

@[simp] theorem matrixTraceGraphMoment_empty (m : Fin 0 → Fin 0 → ℕ) :
    matrixTraceGraphMoment m=1 := by
  simp [matrixTraceGraphMoment,matrixTraceGraphProduct]

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
