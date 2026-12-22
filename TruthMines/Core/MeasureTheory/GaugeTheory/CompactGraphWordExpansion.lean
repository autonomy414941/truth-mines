module

public import TruthMines.Core.MeasureTheory.GaugeTheory.IrreducibleCoefficientAlgebra
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Expansion of compact-graph products into irreducible coefficients

The graph Haar coefficients are indexed by one irreducible label per
edge. Products of functions in the single-edge irreducible coefficient
span expand into this graph span by a finite dependent product of sums.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

variable {E G : Type*} [Fintype E] [Group G] [TopologicalSpace G]

def graphIrrepCoefficientSpan : Submodule ℂ C(E → G, ℂ) :=
  Submodule.span ℂ (Set.range fun p : Σ a : E → IrrepClass G, GraphIndex a =>
    graphCoefficient p.1 p.2)

def graphProduct (f : E → C(G, ℂ)) : C(E → G, ℂ) :=
  ⟨fun u => ∏ e, f e (u e),
    continuous_finsetProd _ fun e _ => (f e).continuous.comp (continuous_apply e)⟩

private abbrev EdgeIndex (G : Type*) [Group G] [TopologicalSpace G] :=
  Σ a : IrrepClass G, Fin a.dimension × Fin a.dimension

private def edgeCoeff (i : EdgeIndex G) : C(G, ℂ) :=
  normalizedCoefficient i.1 i.2.1 i.2.2

theorem graphProduct_mem_graphIrrepCoefficientSpan (f : E → C(G, ℂ))
    (hf : ∀ e, f e ∈ irrepCoefficientSpan) :
    graphProduct f ∈ graphIrrepCoefficientSpan := by
  classical
  have h (e : E) : ∃ c : EdgeIndex G →₀ ℂ, (c.sum fun i z => z • edgeCoeff i) = f e :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp (hf e)
  choose c hc using h
  let S (e : E) := ↥((c e).support)
  let a (r : ∀ e, S e) (e : E) := (r e).1.1
  let ij (r : ∀ e, S e) : GraphIndex (a r) := fun e => (r e).1.2
  have hApply (e : E) (g : G) :
      f e g = ∑ i : S e, c e i.1 * edgeCoeff i.1 g := by
    calc
      _ = ((c e).sum fun i z => z • edgeCoeff i) g :=
        congrArg (fun f' : C(G, ℂ) => f' g) (hc e).symm
      _ = ∑ i ∈ (c e).support, c e i * edgeCoeff i g := by
        simp [Finsupp.sum, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
      _ = _ := by
        change _ = ∑ i ∈ (c e).support.attach, c e i.1 * edgeCoeff i.1 g
        exact (Finset.sum_attach (c e).support (fun i => c e i * edgeCoeff i g)).symm
  have hSum : graphProduct f =
      ∑ r : ∀ e, S e, (∏ e, c e (r e).1) • graphCoefficient (a r) (ij r) := by
    ext u
    change (∏ e, f e (u e)) = _
    simp_rw [hApply]
    rw [Fintype.prod_sum]
    simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib, graphCoefficient, ContinuousMap.coe_mk, edgeCoeff, a, ij]
  rw [hSum]
  apply Submodule.sum_mem _ fun r _ => ?_
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨⟨a r, ij r⟩, rfl⟩

section OriginalWord

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (ρ : G →* Matrix.unitaryGroup I ℂ) (hρ : Continuous ρ)

private def letterOnGroup (q : CoefficientLetter E I) : C(G, ℂ) :=
  if q.antilinear then star (finiteMatrixEntry ρ hρ q.row q.col)
  else finiteMatrixEntry ρ hρ q.row q.col

omit [Fintype E] in
private theorem letterOnGroup_mem (q : CoefficientLetter E I) :
    letterOnGroup ρ hρ q ∈ irrepCoefficientSpan := by
  unfold letterOnGroup
  split
  · exact star_finiteMatrixEntry_mem_irrepSpan ρ hρ _ _
  · exact finiteMatrixEntry_mem_irrepSpan ρ hρ _ _

omit [Fintype E] in
private theorem letterOnGroup_apply (q : CoefficientLetter E I) (g : G) :
    letterOnGroup ρ hρ q g =
      coefficientTwist q.antilinear ((ρ g).1 q.row q.col) := by
  cases h : q.antilinear <;> simp [letterOnGroup, h, coefficientTwist, finiteMatrixEntry]

private def edgeWord {n : ℕ} (w : Fin n → CoefficientLetter E I) (e : E) : C(G, ℂ) := by
  classical
  exact ∏ q, if e = (w q).edge then letterOnGroup ρ hρ (w q) else 1

omit [Fintype E] in
private theorem edgeWord_mem {n : ℕ} (w : Fin n → CoefficientLetter E I) (e : E) :
    edgeWord ρ hρ w e ∈ irrepCoefficientSpan := by
  classical
  let S : Submonoid C(G, ℂ) :=
    { carrier := (irrepCoefficientSpan (G := G) : Set C(G, ℂ))
      one_mem' := one_mem_irrepCoefficientSpan
      mul_mem' := mul_mem_irrepCoefficientSpan }
  change edgeWord ρ hρ w e ∈ S
  unfold edgeWord
  apply Submonoid.prod_mem S
  intro q _
  by_cases h : e = (w q).edge
  · simp only [h, ite_true]
    exact letterOnGroup_mem ρ hρ (w q)
  · simp only [h, ite_false]
    exact S.one_mem

omit [Fintype E] in
private theorem edgeWord_apply {n : ℕ} (w : Fin n → CoefficientLetter E I) (e : E) (g : G) :
    edgeWord ρ hρ w e g =
      (by classical exact ∏ q, if e = (w q).edge then letterOnGroup ρ hρ (w q) g else 1) := by
  classical
  unfold edgeWord
  rw [ContinuousMap.prod_apply]
  apply Finset.prod_congr rfl
  intro q _
  by_cases h : e = (w q).edge <;> simp [h]

private theorem linkCoefficientWord_eq_graphProduct {n : ℕ} (w : Fin n → CoefficientLetter E I) :
    linkCoefficientWord ρ hρ w = graphProduct (edgeWord ρ hρ w) := by
  classical
  ext u
  change (∏ q, coefficientTwist (w q).antilinear ((ρ (u (w q).edge)).1 (w q).row (w q).col)) =
    ∏ e, edgeWord ρ hρ w e (u e)
  simp_rw [edgeWord_apply]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro q _
  rw [← letterOnGroup_apply ρ hρ]
  simp

theorem linkCoefficientWord_mem_graphIrrepCoefficientSpan {n : ℕ}
    (w : Fin n → CoefficientLetter E I) :
    linkCoefficientWord ρ hρ w ∈ graphIrrepCoefficientSpan := by
  rw [linkCoefficientWord_eq_graphProduct]
  exact graphProduct_mem_graphIrrepCoefficientSpan _ (edgeWord_mem ρ hρ w)

end OriginalWord

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
