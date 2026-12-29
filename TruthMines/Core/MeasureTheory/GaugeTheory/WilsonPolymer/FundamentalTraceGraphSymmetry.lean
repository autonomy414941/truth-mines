module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.FundamentalMatrixTraceGraph

/-! Exact graph relabeling and undirected orientation normalization
for the native SU(2) trace integral. These identities permit
certificate sharing across canonical multigraph isomorphism classes. -/

@[expose] public section

open Finset _root_.MeasureTheory
open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {n : ℕ}

/-- Normalize each edge's orientation without discarding any parallel
multiplicity. In particular diagonal loop counts are unchanged. -/
def normalizedEdge (p : Fin n × Fin n) : Fin n × Fin n :=
  (min p.1 p.2,max p.1 p.2)

def normalizeTraceGraph (m : Fin n→Fin n→ℕ) : Fin n→Fin n→ℕ :=
  fun i j => ∑ p ∈ univ.filter (fun p : Fin n × Fin n => normalizedEdge p=(i,j)), m p.1 p.2

private theorem trace_normalizedEdge (p : Fin n × Fin n) (u : Fin n→SUN 2) :
    relativeTrace (u (normalizedEdge p).1) (u (normalizedEdge p).2) =
      relativeTrace (u p.1) (u p.2) := by
  rcases le_total p.1 p.2 with h|h
  · simp [normalizedEdge,min_eq_left h,max_eq_right h]
  · simp [normalizedEdge,min_eq_right h,max_eq_left h,relativeTrace_symm (u p.2) (u p.1)]

theorem matrixTraceGraphProduct_normalize (m : Fin n→Fin n→ℕ) (u : Fin n→SUN 2) :
    matrixTraceGraphProduct (normalizeTraceGraph m) u=matrixTraceGraphProduct m u := by
  classical
  have hprod (a : Fin n→Fin n→ℕ) : matrixTraceGraphProduct a u =
      ∏ p : Fin n × Fin n, relativeTrace (u p.1) (u p.2)^(a p.1 p.2) := by
    exact (Fintype.prod_prod_type (fun p : Fin n × Fin n =>
      relativeTrace (u p.1) (u p.2)^(a p.1 p.2))).symm
  rw [hprod,hprod]
  calc
    _ = ∏ q : Fin n × Fin n, ∏ p ∈ univ.filter (fun p : Fin n × Fin n =>
        normalizedEdge p=q), relativeTrace (u q.1) (u q.2)^(m p.1 p.2) := by
      apply prod_congr rfl
      intro q _
      simp only [normalizeTraceGraph]
      rw [Finset.prod_pow_eq_pow_sum]
    _ = ∏ q : Fin n × Fin n, ∏ p ∈ univ.filter (fun p : Fin n × Fin n =>
        normalizedEdge p=q), relativeTrace (u p.1) (u p.2)^(m p.1 p.2) := by
      apply prod_congr rfl
      intro q _
      apply prod_congr rfl
      intro p hp
      have he := (mem_filter.mp hp).2
      rw [← he,trace_normalizedEdge]
    _ = _ := prod_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

theorem matrixTraceGraphMoment_normalize (m : Fin n→Fin n→ℕ) :
    matrixTraceGraphMoment (normalizeTraceGraph m)=matrixTraceGraphMoment m := by
  unfold matrixTraceGraphMoment
  simp_rw [matrixTraceGraphProduct_normalize]

/-- Relabel the finite vertices by a genuine permutation. -/
def relabelTraceGraph (m : Fin n→Fin n→ℕ) (σ : Equiv.Perm (Fin n)) : Fin n→Fin n→ℕ :=
  fun i j => m (σ i) (σ j)

theorem matrixTraceGraphProduct_relabel (m : Fin n→Fin n→ℕ) (σ : Equiv.Perm (Fin n))
    (u : Fin n→SUN 2) :
    matrixTraceGraphProduct (relabelTraceGraph m σ) u =
      matrixTraceGraphProduct m (fun i => u (σ.symm i)) := by
  unfold matrixTraceGraphProduct relabelTraceGraph
  symm
  rw [← Equiv.prod_comp (σ : Fin n ≃ Fin n)]
  apply prod_congr rfl
  intro i _
  rw [← Equiv.prod_comp (σ : Fin n ≃ Fin n)]
  simp

theorem matrixTraceGraphMoment_relabel (m : Fin n→Fin n→ℕ) (σ : Equiv.Perm (Fin n)) :
    matrixTraceGraphMoment (relabelTraceGraph m σ)=matrixTraceGraphMoment m := by
  unfold matrixTraceGraphMoment
  simp_rw [matrixTraceGraphProduct_relabel]
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => SUN 2) σ
  have hfun (u : Fin n → SUN 2) : e u = fun i => u (σ.symm i) := by
    funext i
    simpa [e] using (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin n => SUN 2) σ u (σ.symm i))
  simp_rw [← hfun]
  exact (measurePreserving_piCongrLeft (fun _ : Fin n => sunHaar 2) (σ : Fin n ≃ Fin n)).integral_comp'
    (matrixTraceGraphProduct m)

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
