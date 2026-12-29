module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphForest
public import TruthMines.Core.Probability.FreeProbability.ClassicalCumulantFactorization

/-! # Forest-cut cumulants of gauge-invariant functions

For the true product Haar measure on a finite oriented graph, a
bipartition whose two families share only a forest has factorizing
mixed submoments. Consequently its ordinary joint cumulant is zero.
The theorem applies to class functions of plaquette or loop holonomies,
and uses the native finite partition Möbius sum.
-/

@[expose] public section

noncomputable section
open MeasureTheory Finset
open scoped BigOperators
open TruthMines.Core.Probability.FreeProbability

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

variable {E V G I : Type*} [Fintype E] [DecidableEq E] [DecidableEq I] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]
  [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]

local notation "GraphHaar" => Measure.pi (fun _ : E => μ)

/-- Ordinary complex Haar moment functional on bounded continuous
functions of the actual independent link variables. -/
def graphHaarMoment : C(E → G, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ u, f u ∂GraphHaar
  map_add' f g := integral_add (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' c f := integral_smul c f

omit [DecidableEq E] [Group G] [IsTopologicalGroup G] [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ] in
@[simp] theorem graphHaarMoment_apply (f : C(E → G, ℂ)) :
    graphHaarMoment μ f = ∫ u, f u ∂GraphHaar := rfl

omit [DecidableEq E] [Group G] [IsTopologicalGroup G] [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ] in
@[simp] theorem graphHaarMoment_one :
    graphHaarMoment (E:=E) μ 1 = 1 := by simp

/-- All mixed submoments factor across two families whose actual common
link set is a forest. No assumption about independence of the original
overlapping functions is made. -/
theorem forest_cut_submoments (src dst : E → V) (S T : Finset I)
    (support : I → Finset E) (x : I → C(E → G, ℂ))
    (hloop : ∀ e ∈ S.biUnion support ∩ T.biUnion support, src e ≠ dst e)
    (hinj : Set.InjOn (fun e => s(src e,dst e))
      ((S.biUnion support ∩ T.biUnion support : Finset E) : Set E))
    (hforest : (linkGraph src dst (S.biUnion support ∩ T.biUnion support)).IsAcyclic)
    (hSupport : ∀ i ∈ S ∪ T, DependsOn (x i) (support i : Set E))
    (hInv : ∀ i ∈ S ∪ T, ∀ a u, x i (edgeAction src dst a u) = x i u)
    {B C : Finset I} (hB : B ⊆ S) (hC : C ⊆ T) :
    graphHaarMoment μ ((∏ i ∈ B,x i) * (∏ i ∈ C,x i)) =
      graphHaarMoment μ (∏ i ∈ B,x i) * graphHaarMoment μ (∏ i ∈ C,x i) := by
  let f := ∏ i ∈ B,x i
  let g := ∏ i ∈ C,x i
  have hfS : DependsOn f (S.biUnion support : Set E) := by
    intro u v huv
    simp only [f,ContinuousMap.prod_apply]
    apply prod_congr rfl
    intro i hi
    exact hSupport i (mem_union_left _ (hB hi)) (fun e he =>
      huv e (mem_biUnion.mpr ⟨i,hB hi,he⟩))
  have hgT : DependsOn g (T.biUnion support : Set E) := by
    intro u v huv
    simp only [g,ContinuousMap.prod_apply]
    apply prod_congr rfl
    intro i hi
    exact hSupport i (mem_union_right _ (hC hi)) (fun e he =>
      huv e (mem_biUnion.mpr ⟨i,hC hi,he⟩))
  have hfInv (a : V → G) (u : E → G) : f (edgeAction src dst a u) = f u := by
    simp only [f,ContinuousMap.prod_apply]
    exact prod_congr rfl fun i hi => hInv i (mem_union_left _ (hB hi)) a u
  have hgInv (a : V → G) (u : E → G) : g (edgeAction src dst a u) = g u := by
    simp only [g,ContinuousMap.prod_apply]
    exact prod_congr rfl fun i hi => hInv i (mem_union_right _ (hC hi)) a u
  exact integral_mul_of_forest_inter μ src dst (S.biUnion support) (T.biUnion support)
    hloop hinj hforest f g f.continuous.measurable g.continuous.measurable
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((f*g).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hfS hgT hfInv hgInv

/-- Theorem 65.1(1), on an arbitrary finite oriented link graph: the
ordinary joint Haar cumulant vanishes across a nontrivial forest cut. -/
theorem forest_cut_cumulant_zero (src dst : E → V) (S T : Finset I)
    (support : I → Finset E) (x : I → C(E → G, ℂ))
    (hS : S.Nonempty) (hT : T.Nonempty) (hd : Disjoint S T)
    (hloop : ∀ e ∈ S.biUnion support ∩ T.biUnion support, src e ≠ dst e)
    (hinj : Set.InjOn (fun e => s(src e,dst e))
      ((S.biUnion support ∩ T.biUnion support : Finset E) : Set E))
    (hforest : (linkGraph src dst (S.biUnion support ∩ T.biUnion support)).IsAcyclic)
    (hSupport : ∀ i ∈ S ∪ T, DependsOn (x i) (support i : Set E))
    (hInv : ∀ i ∈ S ∪ T, ∀ a u, x i (edgeAction src dst a u) = x i u) :
    classicalCumulant (graphHaarMoment μ) x (S ∪ T) = 0 := by
  apply classicalCumulant_eq_zero_of_bipartition _ (graphHaarMoment_one μ) x S T hS hT hd
  intro B hB
  have he : B = (B ∩ S) ∪ (B ∩ T) := by
    ext i
    constructor
    · intro hi
      rcases mem_union.mp (hB hi) with hs | ht
      · exact mem_union_left _ (mem_inter.mpr ⟨hi,hs⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hi,ht⟩)
    · simp only [mem_union,mem_inter]
      exact fun h => h.elim And.left And.left
  have he' : Disjoint (B ∩ S) (B ∩ T) :=
    Disjoint.mono inter_subset_right inter_subset_right hd
  have hm : (∏ i ∈ B,x i) = (∏ i ∈ B ∩ S,x i)*(∏ i ∈ B ∩ T,x i) :=
    calc
      _ = ∏ i ∈ (B ∩ S) ∪ (B ∩ T),x i := congrArg (fun C => ∏ i ∈ C,x i) he
      _ = _ := prod_union he'
  rw [hm]
  exact forest_cut_submoments μ src dst S T support x hloop hinj hforest hSupport hInv
    inter_subset_right inter_subset_right

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
