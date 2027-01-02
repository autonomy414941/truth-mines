/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessReferenceConnection
public import TruthMines.Core.Geometry.Lorentzian.ConnectionRegularity
import Mathlib.Tactic

/-! # Native connection regularity in genuine boundaryless charts

The existing chart-connection proof is carried out with the original
native model I. The genuine extended chart differential is the native
tangent trivialization; comparison on a smooth frame is justified by
tensoriality of the difference of actual covariant derivatives.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Function ContinuousLinearMap
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessChart
namespace TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessConnection
variable {E H M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] (I:ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "IE" => 𝓘(ℝ,E)

section PreferredCoordinates
omit [CompleteSpace E] in
theorem coordinateVelocity_smooth (c : OpenPartialHomeomorph M E)
    (hc : IsSmoothChart I c) {p : M} (hp : p ∈ c.source)
    (Y : PseudoRiemannianMetric.TangentField I M) (hY : ContMDiffAt I I.tangent ∞ (fun q => TotalSpace.mk' E q (Y q)) p) :
    ContMDiffAt I IE ∞ (coordinateVelocity I c Y) p := by
  let X : TangentBundle I M := TotalSpace.mk' E p (Y p)
  have hT : ContMDiffAt I.tangent (𝓘(ℝ,E)).tangent ∞ (tangentMap I IE c) X :=
    (NativeBoundarylessChart.smoothAt I hc hp).contMDiffAt_tangentMap (by simp)
  have h2 := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) E IE).contMDiffAt
    (x := tangentMap I IE c X)
  let sec := fun q => TotalSpace.mk' E q (Y q)
  exact h2.comp (f := (tangentMap I IE c) ∘ sec) p (hT.comp (f := sec) p hY)

variable [I.Boundaryless]

omit [CompleteSpace E] in
/-- In the preferred chart the actual chart map on each tangent space is
precisely Mathlib's underlying tangent bundle trivialization. -/
theorem mvfderiv_chart_trivialization (p q : M) (hq : q ∈ (nativeChartAt I p).source) :
    mvfderiv I (nativeChartAt I p) q = (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ q := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := I)
    (nativeChartAt_source I p ▸ hq)]
  rfl

omit [CompleteSpace E] [I.Boundaryless] in
theorem derivative_in_preferred_coordinates (F : M → E) (p q : M) :
    inTangentCoordinates I IE id F (mfderiv I IE F) p q =
      (mvfderiv I F q).comp ((trivializationAt E (TangentSpace I) p).symmL ℝ q) := by
  unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
  rw [TangentBundle.continuousLinearMapAt_model_space]
  rfl

omit [CompleteSpace E] in
/-- In preferred coordinates the derivative terms carry exactly their
ordinary coordinates with no hidden Hessian or connection transformation. -/
theorem connection_in_preferred_coordinates (p q : M) (hq : q ∈ (nativeChartAt I p).source)
    (Γ : M → E →L[ℝ] E →L[ℝ] E) (Y : PseudoRiemannianMetric.TangentField I M) :
    inCoordinates E (TangentSpace I) E (TangentSpace I) p q p q
      (connectionFromCoefficients I (nativeChartAt I p) Γ Y q) =
    inTangentCoordinates I IE id (coordinateVelocity I (nativeChartAt I p) Y)
      (mfderiv I IE (coordinateVelocity I (nativeChartAt I p) Y)) p q +
    Γ q (coordinateVelocity I (nativeChartAt I p) Y q) := by
  let t := trivializationAt E (TangentSpace I) p
  have htq : q ∈ t.baseSet := by
    change q ∈ (chartAt H p).source
    exact nativeChartAt_source I p ▸ hq
  let e := t.continuousLinearEquivAt ℝ q htq
  have hj : mvfderiv I (nativeChartAt I p) q = e.toContinuousLinearMap :=
    (mvfderiv_chart_trivialization I p q hq).trans (t.coe_continuousLinearEquivAt_eq' htq).symm
  rw [inCoordinates_eq htq htq,derivative_in_preferred_coordinates]
  change e.toContinuousLinearMap.comp ((connectionFromCoefficients I _ Γ Y q).comp e.symm.toContinuousLinearMap) = _
  have hv : t.symmL ℝ q = e.symm.toContinuousLinearMap := (t.symm_continuousLinearEquivAt_eq' htq).symm
  ext1 v
  unfold connectionFromCoefficients
  rw [hj,ContinuousLinearMap.inverse_equiv]
  simp only [ContinuousLinearMap.comp_apply,add_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [show (trivializationAt E (TangentSpace I) p).symmL ℝ q = e.symm.toContinuousLinearMap from hv]
  rfl

omit [CompleteSpace E] in
/-- A smooth coefficient field gives a smooth genuine endomorphism-valued
section when applied to a smooth tangent field, in the chart centered at p. -/
theorem connectionFromCoefficients_smooth_at (p : M) (Γ : M → E →L[ℝ] E →L[ℝ] E)
    (hΓ : ContMDiffAt I 𝓘(ℝ,E →L[ℝ] E →L[ℝ] E) ∞ Γ p)
    (Y : PseudoRiemannianMetric.TangentField I M) (hY : ContMDiffAt I I.tangent ∞ (fun q => TotalSpace.mk' E q (Y q)) p) :
    ContMDiffAt I (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞ (fun q =>
      TotalSpace.mk' (E →L[ℝ] E) (E := fun r : M => TangentSpace I r →L[ℝ] TangentSpace I r) q
        (connectionFromCoefficients I (nativeChartAt I p) Γ Y q)) p := by
  let c := nativeChartAt I p
  have hV := coordinateVelocity_smooth I c (nativeChartAt_smooth I p) (nativeChartAt_mem I p) Y hY
  have hR := (hV.mfderiv_const (m := ∞) (by simp)).add (hΓ.clm_apply hV)
  apply (contMDiffAt_hom_bundle (IB := I) (IM := I) _).mpr
  refine ⟨contMDiffAt_id,?_⟩
  apply hR.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds (nativeChartAt_mem I p)] with q hq
  exact connection_in_preferred_coordinates I p q hq Γ Y

end PreferredCoordinates

section Symbols
variable [FiniteDimensional ℝ E]
omit [CompleteSpace E] [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
theorem chartAction_frame (c : OpenPartialHomeomorph M E) (hc : IsSmoothChart I c)
    (Γ : M → E →L[ℝ] E →L[ℝ] E) (p : M) (hp : p ∈ c.source) (u v : E) :
    mvfderiv I c p (connectionFromCoefficients I c Γ (field I c u) p (field I c v p)) = Γ p u v := by
  have h := coordinateVelocity_frame_derivative I c hc p hp u
  have hu : coordinateVelocity I c (field I c u) p = u := push_field I c hc u hp
  unfold connectionFromCoefficients
  rw [h,zero_add,hu]
  simp only [ContinuousLinearMap.comp_apply]
  rw [(mvfderiv_chart_isInvertible I c hc hp).self_apply_inverse,
    show mvfderiv I c p (field I c v p) = v from push_field I c hc v hp]

omit [CompleteSpace E] in
/-- The difference of two actual local covariant derivatives is tensorial:
at a point it suffices to compare their entries in a differentiable frame. -/
theorem operation_eq_of_frame {p : M} {U : Set M} (hp : p ∈ U)
    (A B : PseudoRiemannianMetric.TangentField I M → (q : M) → TangentSpace I q →L[ℝ] TangentSpace I q)
    (hA : IsCovariantDerivativeOn E A U) (hB : IsCovariantDerivativeOn E B U)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (TangentSpace I p))
    (s : ι → PseudoRiemannianMetric.TangentField I M) (hb : ∀ i, b i = s i p)
    (hs : ∀ i, MDiffAt (T% (s i)) p) (h : ∀ i j, A (s j) p (s i p) = B (s j) p (s i p))
    (Y : PseudoRiemannianMetric.TangentField I M) (hY : MDiffAt (T% Y) p) : A Y p = B Y p := by
  classical
  let δ := hA.difference hB p
  have onBasis (j i : ι) : δ (b j) (b i) = 0 := by
    rw [hb i,hb j]
    change (hA.difference hB p (s j p)) (s i p) = _
    rw [IsCovariantDerivativeOn.difference_apply hA hB hp (hs j)]
    exact sub_eq_zero.mpr (h i j)
  have row (j : ι) : (δ (b j)).toLinearMap = 0 := b.ext (onBasis j)
  have zero : δ.toLinearMap = 0 :=
    b.ext fun j => ContinuousLinearMap.ext fun v => DFunLike.congr_fun (row j) v
  have hd : δ (Y p) = 0 := DFunLike.congr_fun zero (Y p)
  apply sub_eq_zero.mp
  exact (IsCovariantDerivativeOn.difference_apply hA hB hp hY).symm.trans hd

variable {ι:Type*}[Fintype ι] (b:Module.Basis ι ℝ E)
omit [CompleteSpace E] [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- The chart frame is the pullback of the supplied model basis by the
actual chart differential. -/
theorem tangentBasis_of_chart (c : OpenPartialHomeomorph M E)
    (hc : IsSmoothChart I c) {p : M} (hp : p ∈ c.source) :
    ∃ bt : Module.Basis ι ℝ (TangentSpace I p),
      (∀ i, bt i = field I c (b i) p) ∧
        ∀ v i, bt.equivFun v i = b.repr (mvfderiv I c p v) i := by
  obtain ⟨e,he⟩ := mvfderiv_chart_isInvertible I c hc hp
  let bt := b.map e.symm.toLinearEquiv
  refine ⟨bt,?_,?_⟩
  · intro i
    apply e.injective
    change e (e.symm (b i)) = e.toContinuousLinearMap (field I c (b i) p)
    rw [e.apply_symm_apply,he]
    exact (push_field I c hc (b i) hp).symm
  · intro v i
    rw [Module.Basis.equivFun_apply]
    change b.repr (e v) i = _
    exact congrArg (fun w : E => b.repr w i) (DFunLike.congr_fun he v)

/-- The existing linear basis constructor assembles the projected actual
connection action. This is not a second definition of a connection. -/
def connectionSymbol (c : OpenPartialHomeomorph M E)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _)) (p : M) : E →L[ℝ] E →L[ℝ] E :=
  (b.constr ℝ (fun j => (b.constr ℝ (fun i =>
    mvfderiv I c p (D (field I c (b j)) p (field I c (b i) p)))).toContinuousLinearMap)).toContinuousLinearMap

omit [CompleteSpace E] [Fintype ι] in
theorem connectionSymbol_basis (c : OpenPartialHomeomorph M E)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _)) (p : M) (i j : ι) :
    connectionSymbol I b c D p (b j) (b i) =
      mvfderiv I c p (D (field I c (b j)) p (field I c (b i) p)) := by
  let coeff (j : ι) : E →L[ℝ] E :=
    (b.constr ℝ (fun i =>
      mvfderiv I c p (D (field I c (b j)) p (field I c (b i) p)))).toContinuousLinearMap
  change (b.constr ℝ coeff) (b j) (b i) = _
  rw [Module.Basis.constr_basis]
  change (b.constr ℝ (fun k =>
    mvfderiv I c p (D (field I c (b j)) p (field I c (b k) p)))) (b i) = _
  rw [Module.Basis.constr_basis]

theorem connection_eq_chart_symbol (c : OpenPartialHomeomorph M E)
    (hc : IsSmoothChart I c)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    {p : M} (hp : p ∈ c.source)
    (Y : PseudoRiemannianMetric.TangentField I M) (hy : MDifferentiableAt I I.tangent (fun q => TotalSpace.mk' E q (Y q)) p) :
    D Y p = connectionFromCoefficients I c (connectionSymbol I b c D) Y p := by
  obtain ⟨bt,hb,_⟩ := tangentBasis_of_chart I b c hc hp
  refine operation_eq_of_frame I hp D _ D.isCovariantDerivativeOn
    (connectionFromCoefficients_isCovariant I c _ hc) bt (fun i => field I c (b i)) hb
    (fun i => field_mdifferentiable I c hc _ hp) ?_ Y hy
  intro i j
  obtain ⟨e,he⟩ := mvfderiv_chart_isInvertible I c hc hp
  apply e.injective
  change e.toContinuousLinearMap _ = e.toContinuousLinearMap _
  rw [he,chartAction_frame I c hc _ p hp]
  exact (connectionSymbol_basis I b c D p i j).symm

/-- Project the action of the actual covariant derivative on any tangent
direction to the model space. Both the ordinary derivative and the
bilinear symbol are in the same atlas chart. -/
theorem projected_covariant_action_vec (c : OpenPartialHomeomorph M E)
    (hc : IsSmoothChart I c)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    {p : M} (hp : p ∈ c.source)
    (Y : PseudoRiemannianMetric.TangentField I M) (hy : MDifferentiableAt I I.tangent (fun q => TotalSpace.mk' E q (Y q)) p)
    (v : TangentSpace I p) :
    mvfderiv I c p (D Y p v) =
      mvfderiv I (coordinateVelocity I c Y) p v +
        connectionSymbol I b c D p (coordinateVelocity I c Y p) (mvfderiv I c p v) := by
  rw [connection_eq_chart_symbol I b c hc D hp Y hy]
  unfold connectionFromCoefficients
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply]
  rw [(mvfderiv_chart_isInvertible I c hc hp).self_apply_inverse]

/-- The bilinear symbol evaluated on arbitrary chart vectors is the actual
projected covariant derivative of the two chart fields. -/
theorem connectionSymbol_apply (c : OpenPartialHomeomorph M E)
    (hc : IsSmoothChart I c) (D : CovariantDerivative I E (TangentSpace I : M → Type _)) {p : M} (hp : p ∈ c.source)
    (u v : E) :
    connectionSymbol I b c D p u v =
      mvfderiv I c p (D (field I c u) p (field I c v p)) := by
  have e := projected_covariant_action_vec I b c hc D hp (field I c u)
    (field_mdifferentiable I c hc _ hp) (field I c v p)
  rw [coordinateVelocity_frame_derivative I c hc p hp u,
    zero_apply,zero_add] at e
  change mvfderiv I c p (D (field I c u) p (field I c v p)) =
    connectionSymbol I b c D p (mvfderiv I c p (field I c u p))
      (mvfderiv I c p (field I c v p)) at e
  rw [show mvfderiv I c p (field I c u p) = u from push_field I c hc u hp,
    show mvfderiv I c p (field I c v p) = v from push_field I c hc v hp] at e
  exact e.symm


end Symbols

end TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessConnection
