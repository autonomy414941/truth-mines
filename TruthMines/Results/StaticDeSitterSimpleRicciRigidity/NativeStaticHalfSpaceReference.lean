/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticChart
public import TruthMines.Core.Geometry.Lorentzian.MetricConnection
import TruthMines.Core.Geometry.Lorentzian.AtlasReference

/-! # Torsion-free native reference connection on the actual half-space atlas

The chartwise flat reference construction is the same coordinate
derivative as the boundaryless construction in Core, evaluated on
actual manifold derivatives of the extended half-space charts. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M] [IsManifold I3 ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M
local notation "I₀" => 𝓘(ℝ,Euc3)

def halfSpaceChartVelocity (e : OpenPartialHomeomorph M HalfSpace3) (Y : Fld) (p : M) : Euc3 :=
  mfderiv I3 I₀ (e.extend I3) p (Y p)

theorem halfSpaceChartVelocity_mdifferentiable (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e∈IsManifold.maximalAtlas I3 ∞ M) {p : M} (hp : p∈e.source) (Y : Fld)
    (hY : MDifferentiableAt I3 I3.tangent (T% Y) p) :
    MDifferentiableAt I3 I₀ (halfSpaceChartVelocity e Y) p := by
  have hF := e.contMDiffAt_extend he hp
  have htm := hF.contMDiffAt_tangentMap (X := ⟨p,Y p⟩) (by simp : (1 : ℕ∞ω)+1≤∞)
  exact ((contMDiff_snd_tangentBundle_modelSpace (n:=1) Euc3 I₀).contMDiffAt.mdifferentiableAt
    (by simp)).comp p ((htm.mdifferentiableAt (by simp)).comp p hY)

def halfSpaceChartFlat (e : OpenPartialHomeomorph M HalfSpace3) (Y : Fld) (p : M) :
    TangentSpace I3 p →L[ℝ] TangentSpace I3 p :=
  (mfderiv I3 I₀ (e.extend I3) p).inverse.comp (mvfderiv I3 (halfSpaceChartVelocity e Y) p)

theorem halfSpaceChartFlat_covariant (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e∈IsManifold.maximalAtlas I3 ∞ M) :
    IsCovariantDerivativeOn Euc3 (halfSpaceChartFlat e) e.source := by
  constructor
  · intro Y Z p hY hZ hp
    have hvel : halfSpaceChartVelocity e (Y+Z) =
        halfSpaceChartVelocity e Y+halfSpaceChartVelocity e Z :=
      funext fun q=>map_add _ _ _
    have hd : mvfderiv I3 (halfSpaceChartVelocity e (Y+Z)) p =
        mvfderiv I3 (halfSpaceChartVelocity e Y) p +
        mvfderiv I3 (halfSpaceChartVelocity e Z) p := by
      rw [hvel]
      exact mvfderiv_add (halfSpaceChartVelocity_mdifferentiable e he hp Y hY)
        (halfSpaceChartVelocity_mdifferentiable e he hp Z hZ)
    ext1 u
    simp only [halfSpaceChartFlat,hd,ContinuousLinearMap.comp_apply,add_apply,map_add]
  · intro Y f p hY hf hp
    have hvel : halfSpaceChartVelocity e (f • Y) = f • halfSpaceChartVelocity e Y :=
      funext fun q=>by
        change mfderiv I3 I₀ (e.extend I3) q (f q • Y q)=f q • halfSpaceChartVelocity e Y q
        exact map_smul _ _ _
    have hd : mvfderiv I3 (halfSpaceChartVelocity e (f • Y)) p =
        f p • mvfderiv I3 (halfSpaceChartVelocity e Y) p +
          (mvfderiv I3 f p).smulRight (halfSpaceChartVelocity e Y p) := by
      rw [hvel]
      exact mvfderiv_smul hf (halfSpaceChartVelocity_mdifferentiable e he hp Y hY)
    have hj : (mfderiv I3 I₀ (e.extend I3) p).inverse (halfSpaceChartVelocity e Y p)=Y p :=
      (isInvertible_mfderiv_extend (IsManifold.maximalAtlas_subset_of_le (by simp) he) hp).inverse_apply_self _
    ext1 u
    simp only [halfSpaceChartFlat,hd,ContinuousLinearMap.comp_apply,add_apply,smul_apply,
      map_add,map_smul]
    congr 1
    change (mfderiv I3 I₀ (e.extend I3) p).inverse
      (mvfderiv I3 f p u • halfSpaceChartVelocity e Y p) = mvfderiv I3 f p u • Y p
    rw [map_smul,hj]

omit [IsManifold I3 ∞ M] in
theorem halfSpaceChartFlat_frame (e : OpenPartialHomeomorph M HalfSpace3)
    (he : e∈IsManifold.maximalAtlas I3 ∞ M) (v : Euc3) {p : M} (hp : p∈e.source) :
    halfSpaceChartFlat e (staticChartField e v) p=0 := by
  have hev : halfSpaceChartVelocity e (staticChartField e v) =ᶠ[𝓝 p] fun _=>v := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    exact staticChartField_push e he v hq
  have hd : mvfderiv I3 (halfSpaceChartVelocity e (staticChartField e v)) p=0 := by
    unfold mvfderiv
    rw [hev.mfderiv_eq,mfderiv_const,ContinuousLinearMap.comp_zero,ContinuousLinearMap.comp_zero]
  simp [halfSpaceChartFlat,hd]

/-- A pointwise chosen chart-flat torsion-free reference, with no
unjustified smoothness assertion for the choice of chart. -/
def halfSpaceChosenFlat : CovariantDerivative I3 Euc3 (TangentSpace I3 : M→Type _) where
  toFun Y p := halfSpaceChartFlat (chartAt HalfSpace3 p) Y p
  isCovariantDerivativeOnUniv := by
    constructor
    · intro Y Z p hY hZ _
      exact (halfSpaceChartFlat_covariant _ (IsManifold.chart_mem_maximalAtlas p)).add hY hZ
        (mem_chart_source HalfSpace3 p)
    · intro Y f p hY hf _
      exact (halfSpaceChartFlat_covariant _ (IsManifold.chart_mem_maximalAtlas p)).leibniz hY hf
        (mem_chart_source HalfSpace3 p)

theorem halfSpaceChosenFlat_torsion : (halfSpaceChosenFlat (M:=M)).torsion=0 := by
  ext p u v
  let e := chartAt HalfSpace3 p
  have he : e∈IsManifold.maximalAtlas I3 ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p∈e.source := mem_chart_source _ _
  let a := mfderiv I3 I₀ (e.extend I3) p u
  let b := mfderiv I3 I₀ (e.extend I3) p v
  have ha : staticChartField e a p=u := staticChartField_rev e he hp u
  have hb : staticChartField e b p=v := staticChartField_rev e he hp v
  calc
    halfSpaceChosenFlat.torsion p u v = halfSpaceChosenFlat.torsion p
        (staticChartField e a p) (staticChartField e b p) := by rw [ha,hb]
    _ = _ := by
      rw [CovariantDerivative.torsion_apply _
        ((staticChartField_smooth e he a hp).mdifferentiableAt (by simp))
        ((staticChartField_smooth e he b hp).mdifferentiableAt (by simp))]
      have h1 : halfSpaceChosenFlat (staticChartField e a) p=0 :=
        halfSpaceChartFlat_frame e he a hp
      have h2 : halfSpaceChosenFlat (staticChartField e b) p=0 :=
        halfSpaceChartFlat_frame e he b hp
      rw [h1,h2,staticChartField_bracket e he a b hp]
      simp

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
