module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraphHaar
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Logic.Function.DependsOn

/-! # Forest gauge fixing and factorization under product Haar

A finite family of distinct unoriented, nonloop edges of a finite graph
can be set to the identity by one vertex gauge transformation whenever
its underlying simple graph is acyclic. Gauge-invariant observables
therefore have constant conditional Haar integrals on the shared forest.
This uses the actual source-first compact graph action and product Haar
measure, not independence of intersecting edge coordinates.
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset SimpleGraph
open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph

variable {E V G : Type*} [DecidableEq E] [Group G]

/-- The underlying simple graph of a family of oriented links. Parallel
and loop edges must be ruled out separately for a forest of links. -/
def linkGraph (src dst : E → V) (F : Finset E) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet ((fun e => s(src e,dst e)) '' (F : Set E))

omit [DecidableEq E] in
theorem linkGraph_mono (src dst : E → V) {F F' : Finset E} (h : F ⊆ F') :
    linkGraph src dst F ≤ linkGraph src dst F' :=
  SimpleGraph.fromEdgeSet_mono (Set.image_mono h)

omit [DecidableEq E] in
theorem linkGraph_adj (src dst : E → V) {F : Finset E} {e : E}
    (he : e ∈ F) (hn : src e ≠ dst e) :
    (linkGraph src dst F).Adj (src e) (dst e) := by
  rw [linkGraph, SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨e,he,rfl⟩,hn⟩

/-- Maximal-tree gauge fixing, including any forest of prescribed edges
and arbitrary initial orientations. -/
theorem exists_edgeAction_eq_one_of_acyclic (src dst : E → V) (F : Finset E)
    (hloop : ∀ e ∈ F, src e ≠ dst e)
    (hinj : Set.InjOn (fun e => s(src e,dst e)) (F : Set E))
    (hforest : (linkGraph src dst F).IsAcyclic) (u : E → G) :
    ∃ g : V → G, ∀ e ∈ F, edgeAction src dst g u e = 1 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert a F ha ih =>
    have hsub : F ⊆ insert a F := Finset.subset_insert _ _
    have hsmall := hforest.anti (linkGraph_mono src dst hsub)
    obtain ⟨g,hg⟩ := ih (fun e he => hloop e (hsub he))
      (hinj.mono hsub) hsmall
    have hbridge : (linkGraph src dst (insert a F)).IsBridge s(src a,dst a) :=
      SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hforest
        (linkGraph_adj src dst (mem_insert_self _ _) (hloop a (mem_insert_self _ _)))
    have hdel : linkGraph src dst F ≤
        (linkGraph src dst (insert a F)).deleteEdges {s(src a,dst a)} := by
      simp only [linkGraph,SimpleGraph.deleteEdges_fromEdgeSet]
      apply SimpleGraph.fromEdgeSet_mono
      rintro z ⟨e,he,rfl⟩
      refine ⟨⟨e,hsub he,rfl⟩,?_⟩
      intro hz
      exact ha (hinj (hsub he) (mem_insert_self _ _) (Set.mem_singleton_iff.mp hz) ▸ he)
    have hnot : ¬ (linkGraph src dst F).Reachable (src a) (dst a) :=
      fun hr => (SimpleGraph.isBridge_iff.mp hbridge) (hr.mono hdel)
    let r : G := edgeAction src dst g u a
    let h : V → G := fun v => if (linkGraph src dst F).Reachable (dst a) v then r else 1
    have hsrc : h (src a) = 1 := by
      exact ite_eq_right (fun hr => hnot hr.symm)
    have hdst : h (dst a) = r := ite_eq_left SimpleGraph.Reachable.rfl
    refine ⟨h*g,?_⟩
    intro e he
    rw [edgeAction_mul]
    rcases mem_insert.mp he with rfl | he
    · simp [edgeAction,hsrc,hdst,r]
    · have hadj := linkGraph_adj src dst he (hloop e (hsub he))
      have hh : h (src e) = h (dst e) := by
        have hp : (linkGraph src dst F).Reachable (dst a) (src e) ↔
            (linkGraph src dst F).Reachable (dst a) (dst e) :=
          ⟨fun hr => hr.trans hadj.reachable,fun hr => hr.trans hadj.symm.reachable⟩
        simp [h,hp]
      rw [edgeAction,hg e he,hh,mul_one,mul_inv_cancel]


section HaarIntegral

variable [Fintype E] [Fintype V] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
  [Measure.IsMulRightInvariant μ]

local notation "Haar" => Measure.pi (fun _ : E => μ)

private def forestSplit (F : Finset E) :
    (E → G) ≃ᵐ (F → G) × ({e : E // e ∉ F} → G) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => G) (· ∈ F)

omit [Group G] [Fintype E] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
private theorem forestSplit_pos (F : Finset E)
    (w : F → G) (v : {e : E // e ∉ F} → G) {a : E} (ha : a ∈ F) :
    (forestSplit F).symm (w,v) a = w ⟨a,ha⟩ :=
  by
    change (if h : a ∈ F then w ⟨a,h⟩ else v ⟨a,h⟩) = _
    simp [ha]

omit [Group G] [Fintype E] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
private theorem forestSplit_neg (F : Finset E)
    (w : F → G) (v : {e : E // e ∉ F} → G) {a : E} (ha : a ∉ F) :
    (forestSplit F).symm (w,v) a = v ⟨a,ha⟩ :=
  by
    change (if h : a ∈ F then w ⟨a,h⟩ else v ⟨a,h⟩) = _
    simp [ha]

private def gaugeRestEquiv (src dst : E → V) (F : Finset E) (g : V → G) :
    ({e : E // e ∉ F} → G) ≃ᵐ ({e : E // e ∉ F} → G) :=
  MeasurableEquiv.piCongrRight (fun e =>
    (MeasurableEquiv.mulLeft (g (src e))).trans
      (MeasurableEquiv.mulRight (g (dst e))⁻¹))

omit [DecidableEq E] [Fintype E] [Fintype V] [CompactSpace G] [SecondCountableTopology G] in
private theorem gaugeRestEquiv_apply (src dst : E → V) (F : Finset E)
    (g : V → G) (v : {e : E // e ∉ F} → G) (a : {e : E // e ∉ F}) :
    gaugeRestEquiv src dst F g v a = g (src a) * v a * (g (dst a))⁻¹ := rfl

omit [Fintype V] [CompactSpace G] in
/-- The Haar average of a gauge-invariant function conditional on the
prescribed forest links equals the average with those links fixed to one.
The function must be integrable to make the original Haar integral a
genuine moment. No choice of the gauge fixing needs to be measurable. -/
theorem integral_eq_forest_fixed (src dst : E → V) (F : Finset E)
    (hloop : ∀ e ∈ F, src e ≠ dst e)
    (hinj : Set.InjOn (fun e => s(src e,dst e)) (F : Set E))
    (hforest : (linkGraph src dst F).IsAcyclic)
    (f : (E → G) → ℂ) (hf : Integrable f Haar)
    (hInv : ∀ g u, f (edgeAction src dst g u) = f u) :
    (∫ u, f u ∂Haar) =
      ∫ v : {e : E // e ∉ F} → G,
        f ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => G) (· ∈ F)).symm (1,v))
          ∂Measure.pi (fun _ => μ) := by
  let split := forestSplit (G:=G) F
  let μF := Measure.pi (fun _ : F => μ)
  let μR := Measure.pi (fun _ : {e : E // e ∉ F} => μ)
  have hp : MeasurePreserving split Haar (μF.prod μR) :=
    by
      unfold split forestSplit μF μR
      convert measurePreserving_piEquivPiSubtypeProd (fun _ : E => μ) (· ∈ F) using 1
      congr 2; exact Subsingleton.elim _ _
  have hi : Integrable (fun z => f (split.symm z)) (μF.prod μR) :=
    (hp.symm.integrable_comp_emb split.symm.measurableEmbedding).mpr hf
  calc
    _ = ∫ z, f (split.symm z) ∂(μF.prod μR) := (hp.symm.integral_comp' f).symm
    _ = ∫ w, ∫ v, f (split.symm (w,v)) ∂μR ∂μF := integral_prod _ hi
    _ = ∫ v, f (split.symm (1,v)) ∂μR := by
      have hc (w : F → G) :
          (∫ v, f (split.symm (w,v)) ∂μR) =
            ∫ v, f (split.symm (1,v)) ∂μR := by
        obtain ⟨g,hg⟩ := exists_edgeAction_eq_one_of_acyclic src dst F hloop hinj hforest
          (split.symm (w,1))
        let eta := gaugeRestEquiv src dst F g
        have hpeta : MeasurePreserving eta μR μR :=
          measurePreserving_edgeAction μ (fun a : {e : E // e ∉ F} => src a)
            (fun a => dst a) g
        have heq (v : {e : E // e ∉ F} → G) :
            edgeAction src dst g (split.symm (w,v)) = split.symm (1,eta v) := by
          funext a
          change edgeAction src dst g ((forestSplit F).symm (w,v)) a =
            (forestSplit F).symm (1,eta v) a
          by_cases ha : a ∈ F
          · have hga := hg a ha
            change edgeAction src dst g ((forestSplit F).symm (w,1)) a = 1 at hga
            rw [edgeAction,forestSplit_pos F w v ha,forestSplit_pos F 1 (eta v) ha]
            rw [edgeAction,forestSplit_pos F w 1 ha] at hga
            exact hga
          · rw [edgeAction,forestSplit_neg F w v ha,forestSplit_neg F 1 (eta v) ha]
            exact (gaugeRestEquiv_apply src dst F g v ⟨a,ha⟩).symm
        calc
          _ = ∫ v, f (edgeAction src dst g (split.symm (w,v))) ∂μR := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall (fun v => (hInv _ _).symm)
          _ = ∫ v, f (split.symm (1,eta v)) ∂μR := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall (fun v => congrArg f (heq v))
          _ = _ := hpeta.integral_comp' (fun v => f (split.symm (1,v)))
      simp_rw [hc]
      simp

omit [Fintype V] [CompactSpace G] in
/-- Two functions supported on link sets with forest intersection have
factorizing Haar moments. The assumptions are gauge invariance and
integrability of the three actual functions on the full configurations,
not independence of shared link variables. -/
theorem integral_mul_of_forest_inter (src dst : E → V) (S T : Finset E)
    (hloop : ∀ e ∈ S ∩ T, src e ≠ dst e)
    (hinj : Set.InjOn (fun e => s(src e,dst e)) ((S ∩ T : Finset E) : Set E))
    (hforest : (linkGraph src dst (S ∩ T)).IsAcyclic)
    (f g : (E → G) → ℂ) (hfm : Measurable f) (hgm : Measurable g)
    (hf : Integrable f Haar) (hg : Integrable g Haar)
    (hfg : Integrable (fun u => f u*g u) Haar)
    (hfS : DependsOn f (S : Set E))
    (hgT : DependsOn g (T : Set E))
    (hfInv : ∀ a u, f (edgeAction src dst a u) = f u)
    (hgInv : ∀ a u, g (edgeAction src dst a u) = g u) :
    (∫ u, f u*g u ∂Haar) = (∫ u, f u ∂Haar)*(∫ u, g u ∂Haar) := by
  classical
  let F := S ∩ T
  let R := {e : E // e ∉ F}
  let μR := Measure.pi (fun _ : R => μ)
  let C : (R → G) → E → G := fun v => (forestSplit F).symm (1,v)
  have hC : Measurable C := (forestSplit F).symm.measurable.comp
    (measurable_const.prodMk measurable_id)
  let f' := f ∘ C
  let g' := g ∘ C
  have hfm' : Measurable f' := hfm.comp hC
  have hgm' : Measurable g' := hgm.comp hC
  have hfi : (∫ u, f u ∂Haar) = ∫ v, f' v ∂μR :=
    integral_eq_forest_fixed μ src dst F hloop hinj hforest f hf hfInv
  have hgi : (∫ u, g u ∂Haar) = ∫ v, g' v ∂μR :=
    integral_eq_forest_fixed μ src dst F hloop hinj hforest g hg hgInv
  have hfgInv (a : V → G) (u : E → G) :
      f (edgeAction src dst a u)*g (edgeAction src dst a u) = f u*g u :=
    by rw [hfInv,hgInv]
  have hfgi : (∫ u, f u*g u ∂Haar) = ∫ v, f' v*g' v ∂μR :=
    integral_eq_forest_fixed μ src dst F hloop hinj hforest _ hfg hfgInv
  rw [hfi,hgi,hfgi]
  let S' : Finset R := Finset.univ.filter fun e => e.val ∈ S
  let T' : Finset R := Finset.univ.filter fun e => e.val ∈ T
  have hdisj : Disjoint S' T' := by
    rw [Finset.disjoint_left]
    intro e heS heT
    exact e.property (mem_inter.mpr ⟨(mem_filter.mp heS).2,(mem_filter.mp heT).2⟩)
  have hdepF : DependsOn f' (S' : Set R) := by
    intro u v huv
    apply hfS
    intro e he
    have heS : e ∈ S := he
    by_cases heF : e ∈ F
    · simp only [C,forestSplit_pos F 1 u heF,forestSplit_pos F 1 v heF]
    · rw [show C u e = u ⟨e,heF⟩ from forestSplit_neg F 1 u heF,
        show C v e = v ⟨e,heF⟩ from forestSplit_neg F 1 v heF]
      exact huv ⟨e,heF⟩ (mem_filter.mpr ⟨mem_univ _,heS⟩)
  have hdepG : DependsOn g' (T' : Set R) := by
    intro u v huv
    apply hgT
    intro e he
    have heT : e ∈ T := he
    by_cases heF : e ∈ F
    · simp only [C,forestSplit_pos F 1 u heF,forestSplit_pos F 1 v heF]
    · rw [show C u e = u ⟨e,heF⟩ from forestSplit_neg F 1 u heF,
        show C v e = v ⟨e,heF⟩ from forestSplit_neg F 1 v heF]
      exact huv ⟨e,heF⟩ (mem_filter.mpr ⟨mem_univ _,heT⟩)
  let extend (K : Finset R) (u : K → G) : R → G :=
    fun e => if he : e ∈ K then u ⟨e,he⟩ else 1
  have hExt (K : Finset R) : Measurable (extend K) := by
    apply Measurable.of_eval
    intro e
    by_cases he : e ∈ K
    · simpa [extend,he] using (measurable_pi_apply (⟨e,he⟩ : K))
    · simp [extend,he]
  have hcompF : f' = (f' ∘ extend S') ∘ (fun u (e : S') => u e) := by
    funext u
    apply hdepF
    intro e he
    change e ∈ S' at he
    simp [extend,he]
  have hcompG : g' = (g' ∘ extend T') ∘ (fun u (e : T') => u e) := by
    funext u
    apply hdepG
    intro e he
    change e ∈ T' at he
    simp [extend,he]
  have hPi : iIndepFun (fun e (u : R → G) => u e) μR :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hInd := hPi.indepFun_finset S' T' hdisj (fun e => measurable_pi_apply e)
  have hInd' := hInd.comp (φ := f' ∘ extend S') (ψ := g' ∘ extend T')
    (hfm'.comp (hExt S')) (hgm'.comp (hExt T'))
  rw [← hcompF,← hcompG] at hInd'
  exact hInd'.integral_fun_mul_eq_mul_integral hfm'.aestronglyMeasurable hgm'.aestronglyMeasurable

end HaarIntegral

end TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
