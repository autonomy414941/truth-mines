
module
public import TruthMines.Core.Geometry.Lorentzian.Ernst.CircularRicci
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Lifting smooth orbit coordinates to the same spacetime atlas
-/

@[expose] public section

open Set
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
noncomputable section
set_option backward.isDefEq.respectTransparency false
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)

/-- Lift an orbit-plane change of coordinates while fixing both cyclic slots. -/
def liftOrbitChart (e : OpenPartialHomeomorph OrbitPlane OrbitPlane) : OpenPartialHomeomorph SpacetimeModel SpacetimeModel :=
  chartProduct.toHomeomorph.toOpenPartialHomeomorph.trans
    ((e.prod (OpenPartialHomeomorph.refl OrbitPlane)).trans chartProduct.symm.toHomeomorph.toOpenPartialHomeomorph)

theorem liftOrbitChart_source (e : OpenPartialHomeomorph OrbitPlane OrbitPlane) (x : SpacetimeModel) :
    x ∈ (liftOrbitChart e).source ↔ proj x ∈ e.source := by
  change x ∈ (liftOrbitChart e).source ↔ (chartProduct x).1 ∈ e.source
  simp [liftOrbitChart]

private theorem liftOrbitChart_target (e : OpenPartialHomeomorph OrbitPlane OrbitPlane) (x : SpacetimeModel) :
    x ∈ (liftOrbitChart e).target ↔ (chartProduct x).1 ∈ e.target := by
  simp [liftOrbitChart]

theorem liftOrbitChart_proj (e : OpenPartialHomeomorph OrbitPlane OrbitPlane) (x : SpacetimeModel) :
    proj (liftOrbitChart e x) = e (proj x) := by
  change (chartProduct (chartProduct.symm (e (chartProduct x).1,(chartProduct x).2))).1 =
    e (chartProduct x).1
  rw [chartProduct.apply_symm_apply]

theorem liftOrbitChart_sample (e : OpenPartialHomeomorph OrbitPlane OrbitPlane) (a b : ℝ) (y : OrbitPlane) :
    liftOrbitChart e (sample a b y) = sample a b (e y) := by
  change chartProduct.symm ((e (chartProduct (chartProduct.symm (y,(a,b)))).1),
      (chartProduct (chartProduct.symm (y,(a,b)))).2) = _
  rw [chartProduct.apply_symm_apply]
  rfl

private theorem liftOrbitChart_smooth (e : OpenPartialHomeomorph OrbitPlane OrbitPlane)
    (he : ContDiffOn ℝ ∞ e e.source) {x : SpacetimeModel} (hx : x ∈ (liftOrbitChart e).source) :
    ContMDiffAt I₀ I₀ ∞ (liftOrbitChart e) x := by
  have h : (chartProduct x).1 ∈ e.source := (liftOrbitChart_source e x).mp hx
  have hAt := (he _ h).contDiffAt (e.open_source.mem_nhds h)
  have hh : ContDiffAt ℝ ∞ (fun v : OrbitPlane × OrbitPlane => (e v.1,v.2)) (chartProduct x) :=
    (hAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd
  apply ContDiffAt.contMDiffAt
  exact chartProduct.symm.contDiff.contDiffAt.comp x (hh.comp x chartProduct.contDiff.contDiffAt)

private theorem liftOrbitChart_inverse_smooth (e : OpenPartialHomeomorph OrbitPlane OrbitPlane)
    (he : ContDiffOn ℝ ∞ e.symm e.target) {x : SpacetimeModel} (hx : x ∈ (liftOrbitChart e).target) :
    ContMDiffAt I₀ I₀ ∞ (liftOrbitChart e).symm x := by
  have h : (chartProduct x).1 ∈ e.target := (liftOrbitChart_target e x).mp hx
  have hAt := (he _ h).contDiffAt (e.open_target.mem_nhds h)
  have hh : ContDiffAt ℝ ∞ (fun v : OrbitPlane × OrbitPlane => (e.symm v.1,v.2)) (chartProduct x) :=
    (hAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd
  apply ContDiffAt.contMDiffAt
  exact chartProduct.symm.contDiff.contDiffAt.comp x (hh.comp x chartProduct.contDiff.contDiffAt)

/-- A smooth orbit change gives a genuine chart in the original four-dimensional
maximal atlas, not an atlas obtained by moving the metric to a different model. -/
theorem liftOrbitChart_mem_maximalAtlas {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X]
    [IsManifold I₀ ∞ X] (c : OpenPartialHomeomorph X SpacetimeModel) (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X)
    (e : OpenPartialHomeomorph OrbitPlane OrbitPlane) (he : ContDiffOn ℝ ∞ e e.source)
    (hei : ContDiffOn ℝ ∞ e.symm e.target) :
    c.trans (liftOrbitChart e) ∈ IsManifold.maximalAtlas I₀ ∞ X := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro p hp
    rw [OpenPartialHomeomorph.trans_source] at hp
    exact ((liftOrbitChart_smooth e he hp.2).comp p (contMDiffAt_of_mem_maximalAtlas hc hp.1)).contMDiffWithinAt
  · intro x hx
    rw [OpenPartialHomeomorph.trans_target] at hx
    exact ((contMDiffAt_symm_of_mem_maximalAtlas hc hx.2).comp x
      (liftOrbitChart_inverse_smooth e hei hx.1)).contMDiffWithinAt


private def liftOrbitDerivative (L : OrbitPlane →L[ℝ] OrbitPlane) : SpacetimeModel →L[ℝ] SpacetimeModel :=
  let P := ContinuousLinearMap.fst ℝ OrbitPlane OrbitPlane
  let Q := ContinuousLinearMap.snd ℝ OrbitPlane OrbitPlane
  chartProduct.symm.toContinuousLinearMap.comp (((L.comp P).prod Q).comp chartProduct.toContinuousLinearMap)

private theorem liftOrbitChart_hasFDerivAt (e : OpenPartialHomeomorph OrbitPlane OrbitPlane)
    {L : OrbitPlane →L[ℝ] OrbitPlane} {x : SpacetimeModel} (he : HasFDerivAt e L (chartProduct x).1) :
    HasFDerivAt (liftOrbitChart e) (liftOrbitDerivative L) x := by
  let P := ContinuousLinearMap.fst ℝ OrbitPlane OrbitPlane
  let Q := ContinuousLinearMap.snd ℝ OrbitPlane OrbitPlane
  have hPQ : HasFDerivAt (fun v : OrbitPlane × OrbitPlane => (e v.1,v.2)) ((L.comp P).prod Q) (chartProduct x) :=
    (he.comp (chartProduct x) P.hasFDerivAt).prodMk Q.hasFDerivAt
  exact chartProduct.symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hPQ.comp x chartProduct.toContinuousLinearMap.hasFDerivAt)

private def planeEntries (x : OrbitPlane) : OrbitSlot → ℝ := ![x.1,x.2]

private theorem chartProduct_base (v : SpacetimeModel) (i : OrbitSlot) :
    planeEntries (chartProduct v).1 i = v (chartIndex (.inl i)) := by
  fin_cases i <;> rfl

private theorem chartProduct_cycle (v : SpacetimeModel) (i : OrbitSlot) :
    planeEntries (chartProduct v).2 i = v (chartIndex (.inr i)) := by
  fin_cases i <;> rfl

private theorem chartProduct_direction (i : CircularSlot) :
    chartProduct (chartDirection i) =
      match i with
      | .inl a => (planarBasis a,0)
      | .inr a => (0,planarBasis a) := by
  cases i <;> rename_i a <;> fin_cases a <;> rfl

private theorem liftOrbitDerivative_direction (L : OrbitPlane →L[ℝ] OrbitPlane) (i : CircularSlot) :
    chartProduct (liftOrbitDerivative L (chartDirection i)) =
      match i with
      | .inl a => (L (planarBasis a),0)
      | .inr a => (0,planarBasis a) := by
  change chartProduct (chartProduct.symm
    (L (chartProduct (chartDirection i)).1,(chartProduct (chartDirection i)).2)) = _
  rw [chartProduct.apply_symm_apply,chartProduct_direction]
  cases i <;> simp

private def modelGramBilinear (A : Matrix CircularSlot CircularSlot ℝ) : SpacetimeModel →L[ℝ] SpacetimeModel →L[ℝ] ℝ :=
  (Matrix.toBilin chartModelBasis A).toContinuousBilinearMap

private theorem modelGramBilinear_basis (A : Matrix CircularSlot CircularSlot ℝ) (i j : CircularSlot) :
    modelGramBilinear A (chartDirection i) (chartDirection j) = A i j := by
  change Matrix.toBilin chartModelBasis A (chartDirection i) (chartDirection j) = _
  have h := congrArg (fun B : Matrix CircularSlot CircularSlot ℝ => B i j)
    ((Matrix.toBilin chartModelBasis).symm_apply_apply A)
  simpa only [Matrix.toBilin_symm,LinearMap.BilinForm.toMatrix_apply,chartModelBasis_apply] using h

private theorem normBlock_eval (ℓ : ℝ) (G : OrbitMatrix) (u v : SpacetimeModel) :
    modelGramBilinear (Matrix.fromBlocks (ℓ • (1 : OrbitMatrix)) 0 0 G) u v =
      ℓ * ((chartProduct u).1.1*(chartProduct v).1.1 + (chartProduct u).1.2*(chartProduct v).1.2) +
      Matrix.toBilin' G (planeEntries (chartProduct u).2) (planeEntries (chartProduct v).2) := by
  change Matrix.toBilin chartModelBasis _ u v = _
  rw [Matrix.toBilin_apply,Matrix.toBilin'_apply]
  simp only [chartModelBasis_repr,← chartProduct_base,← chartProduct_cycle,Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,zero_add]
  simp [Fin.sum_univ_two,Matrix.one_apply,planeEntries]
  ring

private theorem orbitLift_block_bilinear_basis (ℓ : ℝ) (q G : OrbitMatrix) (L : OrbitPlane →L[ℝ] OrbitPlane)
    (hq : ∀ i j : OrbitSlot, q i j = ℓ * ((L (planarBasis i)).1*(L (planarBasis j)).1 +
      (L (planarBasis i)).2*(L (planarBasis j)).2)) (i j : CircularSlot) :
    Matrix.fromBlocks q 0 0 G i j =
      modelGramBilinear (Matrix.fromBlocks (ℓ • (1 : OrbitMatrix)) 0 0 G)
        (liftOrbitDerivative L (chartDirection i)) (liftOrbitDerivative L (chartDirection j)) := by
  rw [normBlock_eval,liftOrbitDerivative_direction,liftOrbitDerivative_direction]
  have hvec (a : OrbitSlot) : planeEntries (planarBasis a) = Pi.single a (1 : ℝ) := by
    funext b
    fin_cases a <;> fin_cases b <;> simp [planeEntries,planarBasis]
  have hzero : planeEntries (0 : OrbitPlane) = 0 := by
    funext a
    fin_cases a <;> rfl
  cases i <;> cases j <;> simp [hzero,hvec,hq]

/-- The new actual spacetime chart has the conformal orbit block and the
unchanged cyclic block. The hypothesis on q is the orbit-plane identity
supplied by the local Weyl construction. -/
theorem blockMetric_liftOrbitChart {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]
    (g : PseudoRiemannianMetric I₀ X) (c : OpenPartialHomeomorph X SpacetimeModel)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ X) {p : X} (hp : p ∈ c.source)
    (e : OpenPartialHomeomorph OrbitPlane OrbitPlane)
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (heSrc : (chartProduct (c p)).1 ∈ e.source)
    {L : OrbitPlane →L[ℝ] OrbitPlane} (hL : HasFDerivAt e L (chartProduct (c p)).1)
    (ℓ : ℝ) (q G : OrbitMatrix) (hMetric : blockMetric g c (c p) = Matrix.fromBlocks q 0 0 G)
    (hq : ∀ i j : OrbitSlot, q i j = ℓ * ((L (planarBasis i)).1*(L (planarBasis j)).1 +
      (L (planarBasis i)).2*(L (planarBasis j)).2)) :
    let d := c.trans (liftOrbitChart e)
    blockMetric g d (d p) = Matrix.fromBlocks (ℓ • (1 : OrbitMatrix)) 0 0 G := by
  intro d
  have hp' : p ∈ d.source := by
    change p ∈ (c.trans (liftOrbitChart e)).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hp,(liftOrbitChart_source e (c p)).mpr heSrc⟩
  have hd : d ∈ IsManifold.maximalAtlas I₀ ∞ X := liftOrbitChart_mem_maximalAtlas c hc e he hei
  have hD : mvfderiv I₀ d p = (liftOrbitDerivative L).comp (mvfderiv I₀ c p) := by
    change mvfderiv I₀ (liftOrbitChart e ∘ c) p = _
    have hh := liftOrbitChart_hasFDerivAt e hL
    have hhc := (contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp)
    rw [mvfderiv_comp p hh.differentiableAt.mdifferentiableAt hhc,mvfderiv_eq_fderiv,hh.fderiv]
    rfl
  let T := mvfderiv I₀ d p
  let A := Matrix.fromBlocks (ℓ • (1 : OrbitMatrix)) 0 0 G
  let B := modelGramBilinear A
  obtain ⟨b,hb,_⟩ := native_chart_basis c hc hp
  have hform : g.form p = B.bilinearComp T T := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro i
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro j
    change g.form p (b i) (b j) = B (T (b i)) (T (b j))
    have hT (i : CircularSlot) : T (b i) = liftOrbitDerivative L (chartDirection i) := by
      change mvfderiv I₀ d p (b i) = _
      have hPush : mvfderiv I₀ c p (coordinateField c i p) = chartDirection i :=
        AtlasChart.push_field c hc (chartDirection i) hp
      rw [hD,ContinuousLinearMap.comp_apply,hb i,hPush]
    rw [hT i,hT j,hb i,hb j]
    have h := congrArg (fun M : Matrix CircularSlot CircularSlot ℝ => M i j) hMetric
    change g.form (c.symm (c p)) (coordinateField c i (c.symm (c p)))
      (coordinateField c j (c.symm (c p))) = _ at h
    rw [c.left_inv hp] at h
    exact h.trans (orbitLift_block_bilinear_basis ℓ q G L hq i j)
  ext i j
  change g.form (d.symm (d p)) (coordinateField d i (d.symm (d p))) (coordinateField d j (d.symm (d p))) = _
  rw [d.left_inv hp',hform]
  change B (T (coordinateField d i p)) (T (coordinateField d j p)) = _
  unfold T
  have hPush (k : CircularSlot) : mvfderiv I₀ d p (coordinateField d k p) = chartDirection k :=
    AtlasChart.push_field d hd (chartDirection k) hp'
  rw [hPush i,hPush j]
  exact modelGramBilinear_basis A i j

end
end TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
