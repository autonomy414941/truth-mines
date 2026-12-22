module

public import TruthMines.Core.Geometry.Lorentzian.ChartFrame
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Tactic.Abel

/-!
# Chartwise reference covariant derivatives

A chart and an actual bilinear coefficient field give a connection operation on
its source. Choosing the zero-coefficient operation only at each base point
gives a torsion-free algebraic reference connection. No differentiability of
that choice as the point varies is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped ContDiff Manifold
namespace TruthMines.Core.Geometry.Lorentzian.AtlasConnection
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
/-- The coordinate components of a tangent field on an arbitrary atlas chart. -/
def coordinateVelocity (c : OpenPartialHomeomorph M E) (Y : PseudoRiemannianMetric.TangentField I₀ M)
    (p : M) : E := mvfderiv I₀ c p (Y p)

theorem mvfderiv_chart_isInvertible (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) {p : M} (hp : p ∈ c.source) :
    (mvfderiv I₀ c p).IsInvertible := by
  exact ContinuousLinearMap.isInvertible_equiv.comp (AtlasChart.deriv_invertible c hc hp)

theorem coordinateVelocity_mdifferentiable (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) {p : M} (hp : p ∈ c.source)
    (Y : PseudoRiemannianMetric.TangentField I₀ M) (hY : MDifferentiableAt I₀ (𝓘(ℝ,E)).tangent (fun q => TotalSpace.mk' E q (Y q)) p) :
    MDifferentiableAt I₀ I₀ (coordinateVelocity c Y) p := by
  let X : TangentBundle I₀ M := TotalSpace.mk' E p (Y p)
  have ht : ContMDiffAt (𝓘(ℝ,E)).tangent (𝓘(ℝ,E)).tangent 1 (tangentMap I₀ I₀ c) X :=
    (contMDiffAt_of_mem_maximalAtlas hc hp).contMDiffAt_tangentMap (by simp)
  have ho := (contMDiff_snd_tangentBundle_modelSpace (n := 1) E I₀).contMDiffAt
    (x := tangentMap I₀ I₀ c X)
  let sec := fun q => TotalSpace.mk' E q (Y q)
  have hmid : MDifferentiableAt I₀ (𝓘(ℝ,E)).tangent ((tangentMap I₀ I₀ c) ∘ sec) p :=
    (ht.mdifferentiableAt one_ne_zero).comp (f := sec) p hY
  have hfin := (ho.mdifferentiableAt one_ne_zero).comp (f := (tangentMap I₀ I₀ c) ∘ sec) p hmid
  exact hfin

/-- The chart derivative plus the bilinear coefficient action; the first coefficient slot is the differentiated field. -/
def connectionFromCoefficients (c : OpenPartialHomeomorph M E) (Γ : M → E →L[ℝ] E →L[ℝ] E)
    (Y : PseudoRiemannianMetric.TangentField I₀ M) (p : M) : TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p :=
  (mvfderiv I₀ c p).inverse.comp (mvfderiv I₀ (coordinateVelocity c Y) p +
    (Γ p (coordinateVelocity c Y p)).comp (mvfderiv I₀ c p))

theorem coordinateVelocity_add (c : OpenPartialHomeomorph M E) (Y Z : PseudoRiemannianMetric.TangentField I₀ M) :
    coordinateVelocity c (Y + Z) = coordinateVelocity c Y + coordinateVelocity c Z :=
  funext fun q => map_add _ _ _

theorem coordinateVelocity_smul (c : OpenPartialHomeomorph M E) (s : M → ℝ) (Y : PseudoRiemannianMetric.TangentField I₀ M) :
    coordinateVelocity c (s • Y) = s • coordinateVelocity c Y :=
  funext fun q => by
    change mvfderiv I₀ c q (s q • Y q) = s q • mvfderiv I₀ c q (Y q)
    exact map_smul (mvfderiv I₀ c q) (s q) (Y q)

/-- The chart formula really satisfies the connection addition and Leibniz
laws on this chart; its definition did not postulate either law. -/
theorem connectionFromCoefficients_isCovariant (c : OpenPartialHomeomorph M E) (Γ : M → E →L[ℝ] E →L[ℝ] E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) : IsCovariantDerivativeOn E (connectionFromCoefficients c Γ) c.source := by
  constructor
  · intro Y Z p hY hZ hp
    have hder : mvfderiv I₀ (coordinateVelocity c (Y + Z)) p =
        mvfderiv I₀ (coordinateVelocity c Y) p + mvfderiv I₀ (coordinateVelocity c Z) p := by
      rw [coordinateVelocity_add]
      exact mvfderiv_add (coordinateVelocity_mdifferentiable c hc hp Y hY) (coordinateVelocity_mdifferentiable c hc hp Z hZ)
    ext1 v
    unfold connectionFromCoefficients
    rw [hder]
    simp only [coordinateVelocity_add,
      ContinuousLinearMap.comp_apply,add_apply,Pi.add_apply,map_add]
    abel
  · intro Y s p hY hs hp
    have hj : (mvfderiv I₀ c p).inverse (coordinateVelocity c Y p) = Y p :=
      (mvfderiv_chart_isInvertible c hc hp).inverse_apply_self _
    have hder : mvfderiv I₀ (coordinateVelocity c (s • Y)) p =
        s p • mvfderiv I₀ (coordinateVelocity c Y) p + (mvfderiv I₀ s p).smulRight (coordinateVelocity c Y p) := by
      rw [coordinateVelocity_smul]
      exact mvfderiv_smul hs (coordinateVelocity_mdifferentiable c hc hp Y hY)
    have hvp : coordinateVelocity c (s • Y) p = s p • coordinateVelocity c Y p := by
      unfold coordinateVelocity
      exact map_smul (mvfderiv I₀ c p) (s p) (Y p)
    ext1 v
    unfold connectionFromCoefficients
    rw [hder,hvp]
    simp only [ContinuousLinearMap.comp_apply,
      add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
      Pi.smul_apply,map_add,map_smul,hj,smul_add]
    abel

end TruthMines.Core.Geometry.Lorentzian.AtlasConnection

open Set Bundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.AtlasConnection
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable (c : OpenPartialHomeomorph M E)
theorem frame_velocity (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (p : M) (hp : p ∈ c.source) (u : TangentSpace I₀ p) :
    AtlasChart.field c (mvfderiv I₀ c p u) p = u :=
  (AtlasChart.deriv_invertible c hc hp).inverse_apply_self u

theorem coordinateVelocity_frame_derivative (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M)
    (p : M) (hp : p ∈ c.source) (u : E) :
    mvfderiv I₀ (coordinateVelocity c (AtlasChart.field c u)) p = 0 := by
  have eq : coordinateVelocity c (AtlasChart.field c u) =ᶠ[𝓝 p] fun _ => u := by
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    exact AtlasChart.push_field c hc u hq
  trans mvfderiv I₀ (fun _ : M => u) p
  · unfold mvfderiv
    rw [eq.mfderiv_eq (I := I₀) (I' := I₀)]
    rfl
  · exact mvfderiv_const u

theorem chartFlat_frame (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (p : M) (hp : p ∈ c.source) (u : E) :
    connectionFromCoefficients c 0 (AtlasChart.field c u) p = 0 := by
  simp [connectionFromCoefficients,coordinateVelocity_frame_derivative c hc p hp u]

/-- A pointwise torsion-free reference connection. No regularity of this
choice as one changes the base point is asserted or needed. -/
def chosenFlat : CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _) where
  toFun Y p := connectionFromCoefficients (chartAt E p) 0 Y p
  isCovariantDerivativeOnUniv := by
    constructor
    · intro Y Z p hY hZ _
      exact (connectionFromCoefficients_isCovariant _ 0 (IsManifold.chart_mem_maximalAtlas p)).add hY hZ (mem_chart_source E p)
    · intro Y s p hY hs _
      exact (connectionFromCoefficients_isCovariant _ 0 (IsManifold.chart_mem_maximalAtlas p)).leibniz hY hs (mem_chart_source E p)
theorem chosenFlat_torsion : (chosenFlat (E := E) (M := M)).torsion = 0 := by
  ext p u v
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source E p
  let a := mvfderiv I₀ c p u
  let b := mvfderiv I₀ c p v
  have ea : AtlasChart.field c a p = u := frame_velocity c hc p hp u
  have eb : AtlasChart.field c b p = v := frame_velocity c hc p hp v
  calc
    chosenFlat.torsion p u v = chosenFlat.torsion p (AtlasChart.field c a p) (AtlasChart.field c b p) := by rw [ea,eb]
    _ = _ := by
      rw [CovariantDerivative.torsion_apply _ (AtlasChart.field_mdifferentiable c hc a hp) (AtlasChart.field_mdifferentiable c hc b hp)]
      have hb : chosenFlat (AtlasChart.field c b) p = 0 := chartFlat_frame c hc p hp b
      have ha : chosenFlat (AtlasChart.field c a) p = 0 := chartFlat_frame c hc p hp a
      rw [hb,ha,AtlasChart.field_bracket c hc a b hp]
      simp
end TruthMines.Core.Geometry.Lorentzian.AtlasConnection
