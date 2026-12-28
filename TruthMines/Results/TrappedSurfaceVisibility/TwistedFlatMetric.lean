module

public import TruthMines.Results.TrappedSurfaceVisibility.TwistedFlatAtlas
import all TruthMines.Results.TrappedSurfaceVisibility.TwistedFlatAtlas
public import TruthMines.Core.Geometry.Lorentzian.ChartCurvature
public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection

/-!
# Flat Lorentzian metric on the free glide quotient

In its actual covering atlas the changes of coordinates have constant
linear parts diag(1, ±1, 1, 1). The constant Minkowski bilinear form and
positive time direction therefore descend. The intrinsic Levi–Civita
connection has zero coefficients in every one of these charts, so the
quotient is vacuum, including the one-sided totally geodesic source.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.TrappedSurfaceVisibility.TwistedFlat

local notation "I₄" => 𝓘(ℝ,V₄)
local notation "coverProj" => TruthMines.Results.TrappedSurfaceVisibility.TwistedFlat.π
local notation "axis" => (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 4))

/-- The linear part of a global affine deck transformation. -/
def deckLinear (g : Deck) : V₄ →L[ℝ] V₄ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (if i=1 then deckSign g else 1) • axis i)

theorem deckLinear_eval (g : Deck) (u : V₄) (i : Fin 4) :
    deckLinear g u i = (if i=1 then deckSign g else 1) * u i := by
  rfl

theorem deckLinear_sq (g : Deck) (u : V₄) :
    deckLinear g (deckLinear g u) = u := by
  ext i
  rw [deckLinear_eval,deckLinear_eval]
  by_cases h : i=1
  · simp only [h,ite_true]
    rw [← mul_assoc, ← pow_two, deckSign_sq, one_mul]
  · simp [h]

theorem act_affine (g : Deck) (p : V₄) :
    act g p = deckLinear g p + act g 0 := by
  ext i; fin_cases i <;> simp [deckLinear_eval,act]

theorem act_hasFDerivAt (g : Deck) (p : V₄) :
    HasFDerivAt (act g) (deckLinear g) p := by
  rw [show act g = (fun x => deckLinear g x + act g 0) from funext (act_affine g)]
  exact (deckLinear g).hasFDerivAt.add_const _

/-- A preferred tangent trivialization of the actual smooth quotient is
one of the linear deck transformations. -/
theorem tangent_triv (p q : Spacetime) (hq : q ∈ (chartAt V₄ p).source) :
    ∃ g : Deck,
      (trivializationAt V₄ (TangentSpace I₄) p).continuousLinearMapAt ℝ q = deckLinear g := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hq,
    tangentBundleCore_coordChange_achart]
  let e := chartAt V₄ q
  let f := chartAt V₄ p
  have hq' : e q ∈ (e.symm.trans f).source := by
    refine ⟨e.map_source (mem_chart_source V₄ q),?_⟩
    change e.symm (e q) ∈ f.source
    rw [e.left_inv (mem_chart_source V₄ q)]
    exact hq
  obtain ⟨g,hg⟩ := localTransition e f (chart_mem_atlas V₄ q) (chart_mem_atlas V₄ p) hq'
  refine ⟨g,?_⟩
  simp only [extChartAt,OpenPartialHomeomorph.extend,modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl,ModelWithCorners.Boundaryless.range_eq_univ,fderivWithin_univ]
  change fderiv ℝ (f ∘ e.symm) (e q) = deckLinear g
  exact ((act_hasFDerivAt g (e q)).congr_of_eventuallyEq hg).fderiv

theorem tangent_triv_inv (p q : Spacetime) (hq : q ∈ (chartAt V₄ p).source) :
    ∃ g : Deck,
      (trivializationAt V₄ (TangentSpace I₄) p).symmL ℝ q = deckLinear g := by
  obtain ⟨g,hg⟩ := tangent_triv p q hq
  refine ⟨g,?_⟩
  let tr := trivializationAt V₄ (TangentSpace I₄) p
  have hbase : q ∈ tr.baseSet := by simpa [tr,TangentBundle.trivializationAt_baseSet] using hq
  ext v
  have h := tr.continuousLinearMapAt_symmL (R:=ℝ) hbase v
  change tr.continuousLinearMapAt ℝ q (tr.symmL ℝ q v) = v at h
  rw [hg] at h
  let w : V₄ := tr.symmL ℝ q v
  change deckLinear g w = v at h
  change w = deckLinear g v
  exact (deckLinear_sq g w).symm.trans (congrArg (deckLinear g) h)

theorem projection_mfderiv (p : V₄) :
    ∃ g : Deck, mfderiv I₄ I₄ coverProj p = deckLinear g := by
  let e := chartAt V₄ (coverProj p)
  let U := coverProj ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage π_covering.continuous
  have hp : p ∈ U := mem_chart_source V₄ (coverProj p)
  have heq : ∀ z ∈ U, coverProj ((e ∘ coverProj) z) = coverProj (id z) := by
    intro z hz
    change coverProj (e (coverProj z)) = coverProj z
    rw [← congrFun (chart_inverse (coverProj p)) (e (coverProj z)), e.left_inv hz]
  obtain ⟨g,hg⟩ := localLift_eq_deck hU
    (e.continuousOn.comp π_covering.continuous.continuousOn (fun _ hz => hz))
    continuous_id.continuousOn heq hp
  refine ⟨g, HasMFDerivAt.mfderiv ?_⟩
  refine ⟨π_covering.continuous.continuousAt,?_⟩
  simp only [writtenInExtChartAt,extChartAt,OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv,PartialEquiv.trans_refl,
    ModelWithCorners.Boundaryless.range_eq_univ]
  exact ((act_hasFDerivAt g p).congr_of_eventuallyEq hg).hasFDerivWithinAt

/-- The usual Minkowski pairing, with signature (-,+,+,+). -/
def flatPair : V₄ →L[ℝ] V₄ →L[ℝ] ℝ :=
  -(axis 0).smulRight (axis 0) +
    ∑ i : Fin 3, (axis i.succ).smulRight (axis i.succ)

theorem flatPair_eval (u v : V₄) :
    flatPair u v = -(u 0*v 0) + ∑ i : Fin 3,u i.succ*v i.succ := by
  simp [flatPair, _root_.sum_apply, _root_.neg_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply]

theorem deck_preserves_pair (g : Deck) (u v : V₄) :
    flatPair (deckLinear g u) (deckLinear g v) = flatPair u v := by
  rw [flatPair_eval,flatPair_eval]
  simp only [deckLinear_eval]
  norm_num only [Fin.zero_eta, Fin.reduceEq, ite_false, one_mul]
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  norm_num
  have h : deckSign g * u 1 * (deckSign g * v 1) = u 1 * v 1 := by
    calc
      _ = deckSign g ^ 2 * (u 1 * v 1) := by ring
      _ = _ := by rw [deckSign_sq,one_mul]
  rw [h]

/-- The native geometric Lorentzian metric on the quotient. -/
def metric : LorentzianMetric I₄ Spacetime where
  form _ := flatPair
  smooth_form := by
    intro p
    rw [contMDiffAt_section p]
    refine (contMDiffAt_const (c := flatPair)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt V₄ p).open_source.mem_nhds (mem_chart_source V₄ p)] with q hq
    have hbase : q ∈ (trivializationAt V₄ (TangentSpace I₄) p).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet] using hq
    have hb : q ∈ (trivializationAt (V₄ →L[ℝ] ℝ)
        (fun x : Spacetime => TangentSpace I₄ x →L[ℝ] ℝ) p).baseSet := ⟨hbase,mem_univ _⟩
    obtain ⟨g,hg⟩ := tangent_triv_inv p q hq
    ext u v
    change (ContinuousLinearMap.inCoordinates V₄ (TangentSpace I₄)
      (V₄ →L[ℝ] ℝ) (fun x : Spacetime => TangentSpace I₄ x →L[ℝ] ℝ) p q p q flatPair) u v = _
    simp only [ContinuousLinearMap.inCoordinates,ContinuousLinearMap.comp_apply,
      Trivialization.continuousLinearMapAt_apply,Trivialization.linearMapAt_apply,
      hb, hom_trivializationAt_apply,ite_true]
    simp
    change flatPair ((trivializationAt V₄ (TangentSpace I₄) p).symmL ℝ q u)
      ((trivializationAt V₄ (TangentSpace I₄) p).symmL ℝ q v) = flatPair u v
    rw [hg]
    exact deck_preserves_pair g u v
  symmetric p u v := by
    change flatPair (u : V₄) (v : V₄) = flatPair (v : V₄) (u : V₄)
    rw [flatPair_eval,flatPair_eval]
    simp only [mul_comm]
  nondegenerate p := by
    intro u v h
    let u' : V₄ := u
    let v' : V₄ := v
    have h' : flatPair u' = flatPair v' := h
    have eq (i : Fin 4) : u' i = v' i := by
      have e := congrArg (fun L : V₄ →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) h'
      rw [flatPair_eval,flatPair_eval] at e
      fin_cases i <;> simpa [Fin.sum_univ_three,PiLp.single_apply] using e
    change u' = v'
    ext i
    exact eq i

  index_one p := by
    refine ⟨EuclideanSpace.single 0 1, ?_,?_⟩
    · change flatPair (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = -1
      rw [flatPair_eval]
      norm_num [Fin.sum_univ_three,PiLp.single_apply]
    · intro v hv hn
      change flatPair (EuclideanSpace.single 0 1) (v : V₄) = 0 at hv
      change (v : V₄) ≠ 0 at hn
      let w : V₄ := v
      change flatPair (EuclideanSpace.single 0 1) w = 0 at hv
      rw [flatPair_eval] at hv
      have ht : w 0 = 0 := by simpa [Fin.sum_univ_three,PiLp.single_apply] using hv
      change 0 < flatPair w w
      rw [flatPair_eval,ht,zero_mul,neg_zero,zero_add]
      have exists_nonzero : ∃ i : Fin 3, w i.succ ≠ 0 := by
        by_contra! h
        apply hn
        change w = 0
        ext i; exact Fin.cases ht h i
      obtain ⟨i,hi⟩ := exists_nonzero
      exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

theorem deckLinear_time (g : Deck) :
    deckLinear g (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  ext i
  change (deckLinear g (EuclideanSpace.single 0 1)) i =
    (EuclideanSpace.single (0:Fin 4) (1:ℝ)) i
  rw [deckLinear_eval]
  fin_cases i <;> simp [PiLp.single_apply]

/-- The globally descending future unit time direction. -/
def orientation : TimeOrientation metric where
  field _ := EuclideanSpace.single 0 1
  continuous := by
    rw [continuous_iff_continuousAt]
    intro p
    rw [FiberBundle.continuousAt_section V₄ p]
    refine (continuousAt_const (y := (EuclideanSpace.single (0 : Fin 4) (1:ℝ)))).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt V₄ p).open_source.mem_nhds (mem_chart_source V₄ p)] with q hq
    obtain ⟨g,hg⟩ := tangent_triv p q hq
    have hb : q ∈ (trivializationAt V₄ (TangentSpace I₄) p).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet] using hq
    rw [← (trivializationAt V₄ (TangentSpace I₄) p).continuousLinearMapAt_apply_of_mem (R := ℝ) hb,hg]
    exact deckLinear_time g
  timelike _ := by
    change flatPair (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) < 0
    rw [flatPair_eval]
    norm_num [Fin.sum_univ_three,PiLp.single_apply]

theorem futureCausal_iff (p : Spacetime) (v : V₄) :
    metric.FutureCausalAt (orientation.field p) v ↔ flatPair v v ≤ 0 ∧ 0 ≤ v 0 := by
  change flatPair v v ≤ 0 ∧ flatPair (EuclideanSpace.single 0 1) v ≤ 0 ↔ _
  rw [flatPair_eval (EuclideanSpace.single 0 1) v]
  simp [Fin.sum_univ_three,PiLp.single_apply]

/-- The projection is a local Minkowski isometry in the actual tangent
bundle, not merely an identity between pointwise component matrices. -/
theorem projection_isometry (p u v : V₄) :
    metric.form (coverProj p) (mfderiv I₄ I₄ coverProj p u) (mfderiv I₄ I₄ coverProj p v) = flatPair u v := by
  obtain ⟨g,hg⟩ := projection_mfderiv p
  change flatPair (mfderiv I₄ I₄ coverProj p u) (mfderiv I₄ I₄ coverProj p v) = _
  rw [hg]
  exact deck_preserves_pair g u v

private theorem chartPair_const (p q : Spacetime) (hq : q ∈ (chartAt V₄ p).source)
    (u v : V₄) :
    metric.form q (AtlasChart.field (chartAt V₄ p) u q)
      (AtlasChart.field (chartAt V₄ p) v q) = flatPair u v := by
  obtain ⟨g,hg⟩ := tangent_triv p q hq
  have he (w : V₄) : AtlasChart.field (chartAt V₄ p) w q = deckLinear g w := by
    have h := AtlasChart.push_field (chartAt V₄ p) (IsManifold.chart_mem_maximalAtlas p) w hq
    change mvfderiv I₄ (chartAt V₄ p) q _ = w at h
    rw [AtlasConnection.mvfderiv_chart_trivialization p q hq,hg] at h
    let z : V₄ := AtlasChart.field (chartAt V₄ p) w q
    change deckLinear g z = w at h
    change z = deckLinear g w
    exact (deckLinear_sq g z).symm.trans (congrArg (deckLinear g) h)
  change flatPair (AtlasChart.field (chartAt V₄ p) u q)
    (AtlasChart.field (chartAt V₄ p) v q) = flatPair u v
  rw [he u, he v]
  exact deck_preserves_pair g u v

/-- A compatible torsion-free connection supplied by the intrinsic metric
connection construction. -/
def connection : CovariantDerivative I₄ V₄ (TangentSpace I₄ : Spacetime → Type) :=
  (AtlasConnection.existsCompatibleTorsionFree metric.toPseudoRiemannianMetric).choose

theorem connection_compatible : metric.toPseudoRiemannianMetric.Compatible connection :=
  (AtlasConnection.existsCompatibleTorsionFree metric.toPseudoRiemannianMetric).choose_spec.1

theorem connection_torsion : connection.torsion = 0 :=
  (AtlasConnection.existsCompatibleTorsionFree metric.toPseudoRiemannianMetric).choose_spec.2

theorem connection_smooth :
    ∀ U : Set Spacetime, IsOpen U → ContMDiffCovariantDerivativeOn V₄ ∞ connection.toFun U :=
  PseudoRiemannianMetric.compatible_torsionFree_smooth metric.toPseudoRiemannianMetric connection
    connection_compatible connection_torsion

/-- In every preferred chart all actual Christoffel symbols vanish.
This uses the geometric Koszul identity and the constant chart pairings. -/
theorem chart_connection_zero (p q : Spacetime) (hq : q ∈ (chartAt V₄ p).source)
    (u v : V₄) :
    connection (AtlasChart.field (chartAt V₄ p) u) q
      (AtlasChart.field (chartAt V₄ p) v q) = 0 := by
  let c := chartAt V₄ p
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ Spacetime := IsManifold.chart_mem_maximalAtlas p
  have hr (a b d : V₄) : metric.toPseudoRiemannianMetric.metricRate
      (AtlasChart.field c a) (AtlasChart.field c b) (AtlasChart.field c d) q = 0 := by
    unfold PseudoRiemannianMetric.metricRate PseudoRiemannianMetric.pairField
    rw [AtlasChart.rate c hc hq]
    have he : (fun y : V₄ => metric.form (c.symm y)
       (AtlasChart.field c b (c.symm y)) (AtlasChart.field c d (c.symm y))) =ᶠ[𝓝 (c q)]
        (fun _ => flatPair b d) := by
      filter_upwards [c.open_target.mem_nhds (c.map_source hq)] with y hy
      exact chartPair_const p (c.symm y) (c.map_target hy) b d
    rw [he.fderiv_eq]
    have h : fderiv ℝ (fun _ : V₄ => flatPair b d) (c q) = 0 := by simp
    rw [h,zero_apply]
  apply metric.toPseudoRiemannianMetric.nondegenerate q
  ext w
  have hframe := AtlasConnection.frame_velocity c hc q hq w
  have h := AtlasChart.koszul c hc metric.toPseudoRiemannianMetric connection
    connection_compatible connection_torsion hq v u (mvfderiv I₄ c q w)
  rw [hr,hr,hr,hframe] at h
  change metric.form q (connection (AtlasChart.field c u) q (AtlasChart.field c v q)) w = metric.form q 0 w
  rw [map_zero,zero_apply]
  linarith

private theorem chart_symbol_zero (p q : Spacetime) (hq : q ∈ (chartAt V₄ p).source) (u v : V₄) :
    AtlasChart.connectionSymbol (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (chartAt V₄ p) connection q u v = 0 := by
  rw [AtlasChart.connectionSymbol_apply _ _ (IsManifold.chart_mem_maximalAtlas p)
    connection hq,chart_connection_zero p q hq,map_zero]

theorem curvature_zero (p : Spacetime) (u v w : TangentSpace I₄ p) :
    CurvatureOperator.curvatureTensor connection connection_smooth connection_torsion p u v w = 0 := by
  let c := chartAt V₄ p
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ Spacetime := IsManifold.chart_mem_maximalAtlas p
  have hp := mem_chart_source V₄ p
  have hframe (a : TangentSpace I₄ p) := AtlasConnection.frame_velocity c hc p hp a
  obtain ⟨e,he⟩ := AtlasConnection.mvfderiv_chart_isInvertible c hc hp
  apply e.injective
  change e.toContinuousLinearMap _ = e.toContinuousLinearMap 0
  rw [he,map_zero]
  conv_lhs => rw [← hframe u,← hframe v,← hframe w]
  rw [AtlasChart.curvatureTensor_chart b c hc connection connection_smooth connection_torsion hp]
  have hd (a d : V₄) :
      fderiv ℝ (fun y => AtlasChart.connectionSymbol b c connection (c.symm y) a d) (c p) = 0 := by
    have h : (fun y => AtlasChart.connectionSymbol b c connection (c.symm y) a d) =ᶠ[𝓝 (c p)]
        (fun _ => (0 : V₄)) := by
      filter_upwards [c.open_target.mem_nhds (c.map_source hp)] with y hy
      exact chart_symbol_zero p (c.symm y) (c.map_target hy) a d
    rw [h.fderiv_eq]
    simp
  have hz (a d : V₄) : AtlasChart.connectionSymbol b c connection p a d = 0 := chart_symbol_zero p p hp a d
  simp [hd,hz]

theorem isVacuum : metric.IsVacuum := by
  refine ⟨connection,connection_compatible,connection_torsion,connection_smooth,fun p => ?_⟩
  ext u v
  unfold CurvatureOperator.ricciTensor
  have he : (((CurvatureOperator.curvatureTensor connection connection_smooth connection_torsion p).flip v).flip u).toLinearMap = 0 := by
    ext w
    exact curvature_zero p w v u
  change LinearMap.trace ℝ (TangentSpace I₄ p)
    (((CurvatureOperator.curvatureTensor connection connection_smooth connection_torsion p).flip v).flip u).toLinearMap = 0
  rw [he,map_zero]

end TruthMines.Results.TrappedSurfaceVisibility.TwistedFlat
