/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessChartFrame
public import TruthMines.Core.Geometry.Lorentzian.MetricConnection
import Mathlib.Tactic

/-! # Genuine reference and compatible torsion-free connections

Extend the existing Core AtlasReference argument to a boundaryless
native model without identifying its chart model with its vector
space. Actual smooth charts give true connection addition and Leibniz
laws in each chart. Choosing the flat operation at each base point
yields a torsion-free reference, and the existing generic metric
adjustment yields a compatible torsion-free covariant derivative.
Smoothness of this adjusted derivative remains a separate theorem. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Function
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessChart
namespace TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessConnection

variable {E H M:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][TopologicalSpace H]
    (I:ModelWithCorners ℝ E H)[TopologicalSpace M][ChartedSpace H M][IsManifold I ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- Native vector-space components of an actual tangent field. -/
def coordinateVelocity (c:OpenPartialHomeomorph M E)
    (Y:PseudoRiemannianMetric.TangentField I M)(p:M):E:=
  mvfderiv I c p (Y p)

omit [IsManifold I ∞ M] in
theorem mvfderiv_chart_isInvertible (c:OpenPartialHomeomorph M E)
    (hc:IsSmoothChart I c){p:M}(hp:p∈c.source):(mvfderiv I c p).IsInvertible:=by
  exact ContinuousLinearMap.isInvertible_equiv.comp (deriv_invertible I c hc hp)

theorem coordinateVelocity_mdifferentiable (c:OpenPartialHomeomorph M E)
    (hc:IsSmoothChart I c){p:M}(hp:p∈c.source)
    (Y:PseudoRiemannianMetric.TangentField I M)
    (hY:MDifferentiableAt I I.tangent (fun q=>TotalSpace.mk' E q (Y q)) p):
    MDifferentiableAt I IE (coordinateVelocity I c Y) p:=by
  let X:TangentBundle I M:=TotalSpace.mk' E p (Y p)
  have ht:ContMDiffAt I.tangent (𝓘(ℝ,E)).tangent 1 (tangentMap I IE c) X:=
    (smoothAt I hc hp).contMDiffAt_tangentMap (by simp)
  have ho:=(contMDiff_snd_tangentBundle_modelSpace (n:=1) E IE).contMDiffAt
    (x:=tangentMap I IE c X)
  let sec:=fun q=>TotalSpace.mk' E q (Y q)
  have hmid:MDifferentiableAt I (𝓘(ℝ,E)).tangent ((tangentMap I IE c) ∘ sec) p:=
    (ht.mdifferentiableAt one_ne_zero).comp (f:=sec) p hY
  have hfin:=(ho.mdifferentiableAt one_ne_zero).comp (f:=(tangentMap I IE c) ∘ sec) p hmid
  exact hfin

/-- Ordinary chart differentiation plus the actual coefficient action. -/
def connectionFromCoefficients (c:OpenPartialHomeomorph M E)(Γ:M→E→L[ℝ]E→L[ℝ]E)
    (Y:PseudoRiemannianMetric.TangentField I M)(p:M):TangentSpace I p→L[ℝ]TangentSpace I p:=
  (mvfderiv I c p).inverse.comp (mvfderiv I (coordinateVelocity I c Y) p+
    (Γ p (coordinateVelocity I c Y p)).comp (mvfderiv I c p))

omit [IsManifold I ∞ M] in
theorem coordinateVelocity_add (c:OpenPartialHomeomorph M E)
    (Y Z:PseudoRiemannianMetric.TangentField I M):
    coordinateVelocity I c (Y+Z)=coordinateVelocity I c Y+coordinateVelocity I c Z:=
  funext fun _=>map_add _ _ _

omit [IsManifold I ∞ M] in
theorem coordinateVelocity_smul (c:OpenPartialHomeomorph M E)(s:M→ℝ)
    (Y:PseudoRiemannianMetric.TangentField I M):
    coordinateVelocity I c (s • Y)=s • coordinateVelocity I c Y:=
  funext fun q=>by
    change mvfderiv I c q (s q • Y q)=s q • mvfderiv I c q (Y q)
    exact map_smul (mvfderiv I c q) (s q) (Y q)

theorem connectionFromCoefficients_isCovariant (c:OpenPartialHomeomorph M E)
    (Γ:M→E→L[ℝ]E→L[ℝ]E)(hc:IsSmoothChart I c):
    IsCovariantDerivativeOn E (connectionFromCoefficients I c Γ) c.source:=by
  constructor
  · intro Y Z p hY hZ hp
    have hder:mvfderiv I (coordinateVelocity I c (Y+Z)) p=
        mvfderiv I (coordinateVelocity I c Y) p+mvfderiv I (coordinateVelocity I c Z) p:=by
      rw [coordinateVelocity_add]
      exact mvfderiv_add (coordinateVelocity_mdifferentiable I c hc hp Y hY)
        (coordinateVelocity_mdifferentiable I c hc hp Z hZ)
    ext1 v
    unfold connectionFromCoefficients
    rw [hder]
    simp only [coordinateVelocity_add,ContinuousLinearMap.comp_apply,add_apply,Pi.add_apply,map_add]
    abel
  · intro Y s p hY hs hp
    have hj:(mvfderiv I c p).inverse (coordinateVelocity I c Y p)=Y p:=
      (mvfderiv_chart_isInvertible I c hc hp).inverse_apply_self _
    have hder:mvfderiv I (coordinateVelocity I c (s • Y)) p=
        s p • mvfderiv I (coordinateVelocity I c Y) p+(mvfderiv I s p).smulRight (coordinateVelocity I c Y p):=by
      rw [coordinateVelocity_smul]
      exact mvfderiv_smul hs (coordinateVelocity_mdifferentiable I c hc hp Y hY)
    have hvp:coordinateVelocity I c (s • Y) p=s p • coordinateVelocity I c Y p:=by
      unfold coordinateVelocity
      exact map_smul (mvfderiv I c p) (s p) (Y p)
    ext1 v
    unfold connectionFromCoefficients
    rw [hder,hvp]
    simp only [ContinuousLinearMap.comp_apply,add_apply,smul_apply,
      ContinuousLinearMap.smulRight_apply,map_add,map_smul,hj,smul_add]
    abel

omit [IsManifold I ∞ M] in
theorem frame_velocity (c:OpenPartialHomeomorph M E)(hc:IsSmoothChart I c)
    (p:M)(hp:p∈c.source)(u:TangentSpace I p):
    field I c (mvfderiv I c p u) p=u:=
  (mvfderiv_chart_isInvertible I c hc hp).inverse_apply_self _

omit [IsManifold I ∞ M] in
theorem coordinateVelocity_frame_derivative (c:OpenPartialHomeomorph M E)(hc:IsSmoothChart I c)
    (p:M)(hp:p∈c.source)(u:E):
    mvfderiv I (coordinateVelocity I c (field I c u)) p=0:=by
  have eq:coordinateVelocity I c (field I c u)=ᶠ[𝓝 p] fun _=>u:=by
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    exact push_field I c hc u hq
  trans mvfderiv I (fun _:M=>u) p
  · unfold mvfderiv
    rw [eq.mfderiv_eq (I:=I) (I':=IE)]
    rfl
  · exact mvfderiv_const u

omit [IsManifold I ∞ M] in
theorem chartFlat_frame (c:OpenPartialHomeomorph M E)(hc:IsSmoothChart I c)
    (p:M)(hp:p∈c.source)(u:E):
    connectionFromCoefficients I c 0 (field I c u) p=0:=by
  simp [connectionFromCoefficients,coordinateVelocity_frame_derivative I c hc p hp u]

variable [I.Boundaryless][CompleteSpace E]

/-- Pointwise flat reference chosen in the actual native extended
chart of the base point. No smoothness of this choice is postulated. -/
def chosenFlat:CovariantDerivative I E (TangentSpace I : M→Type _) where
  toFun Y p:=connectionFromCoefficients I (nativeChartAt I p) 0 Y p
  isCovariantDerivativeOnUniv:=by
    constructor
    · intro Y Z p hY hZ _
      exact (connectionFromCoefficients_isCovariant I _ 0 (nativeChartAt_smooth I p)).add
        hY hZ (nativeChartAt_mem I p)
    · intro Y s p hY hs _
      exact (connectionFromCoefficients_isCovariant I _ 0 (nativeChartAt_smooth I p)).leibniz
        hY hs (nativeChartAt_mem I p)

variable [FiniteDimensional ℝ E]

theorem chosenFlat_torsion:(chosenFlat (M:=M) I).torsion=0:=by
  ext p u v
  let c:=nativeChartAt I p
  have hc:IsSmoothChart I c:=nativeChartAt_smooth I p
  have hp:p∈c.source:=nativeChartAt_mem I p
  let a:=mvfderiv I c p u
  let b:=mvfderiv I c p v
  have ea:field I c a p=u:=frame_velocity I c hc p hp u
  have eb:field I c b p=v:=frame_velocity I c hc p hp v
  calc
    (chosenFlat I).torsion p u v=(chosenFlat I).torsion p (field I c a p) (field I c b p):=by rw [ea,eb]
    _=0:=by
      rw [CovariantDerivative.torsion_apply _ (field_mdifferentiable I c hc a hp) (field_mdifferentiable I c hc b hp)]
      have hb:(chosenFlat I) (field I c b) p=0:=chartFlat_frame I c hc p hp b
      have ha:(chosenFlat I) (field I c a) p=0:=chartFlat_frame I c hc p hp a
      rw [hb,ha,field_bracket I c hc a b hp]
      simp

/-- A genuine algebraic compatible torsion-free covariant derivative
on the original boundaryless native model. Smoothness is not assumed
or asserted by this theorem. -/
theorem existsCompatibleTorsionFree (g:PseudoRiemannianMetric I M):
    ∃D:CovariantDerivative I E (TangentSpace I : M→Type _),g.Compatible D∧D.torsion=0:=
  ⟨g.adjusted (chosenFlat I),g.adjusted_compatible (chosenFlat I),
    g.adjusted_torsion_free (chosenFlat I) (chosenFlat_torsion I)⟩

end TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessConnection
