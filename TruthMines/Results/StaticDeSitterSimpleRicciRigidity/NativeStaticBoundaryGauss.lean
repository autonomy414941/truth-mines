/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticTotallyGeodesicBoundary
import TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
import Mathlib.Tactic.Ring

/-! # Gauss curvature of the actual two-dimensional horizon

The induced connection is already proved to agree with the ambient
connection on genuinely related tangent germs. Apply that identity
twice to the actual coordinate fields to obtain the true Gauss equation.
The established repeated Weyl spectrum then determines the entire
intrinsic curvature tensor of the boundary.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Euc2" => StaticBoundaryEuc
local notation "I2" => StaticBoundaryModel
local notation "H" => StaticBoundary M
local notation "AF" => PseudoRiemannianMetric.TangentField I3 M
local notation "BF" => PseudoRiemannianMetric.TangentField I2 H

/-- The actual Riemann tensor of the genuine induced Levi-Civita connection. -/
def staticBoundaryCurvature (S : CompactOrientedStaticDeSitterTriple M) (p : H) :
    TangentSpace I2 p →L[ℝ] TangentSpace I2 p →L[ℝ] TangentSpace I2 p →L[ℝ] TangentSpace I2 p :=
  curvatureTensor (staticBoundaryCov S) (staticBoundaryCov_smooth S) (staticBoundaryCov_torsionFree S) p

private theorem staticBoundaryFrame_curvature (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (a b c : Euc2) :
    staticBoundaryDifferential p (staticBoundaryCurvature S p
      (staticBoundaryFrame p a p) (staticBoundaryFrame p b p) (staticBoundaryFrame p c p)) =
      curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p.1
        (staticBoundaryAmbientFrame p a p.1) (staticBoundaryAmbientFrame p b p.1)
        (staticBoundaryAmbientFrame p c p.1) := by
  let e := chartAt HalfSpace3 p.1
  let d := staticBoundaryChart p
  have hp : p ∈ d.source := staticBoundaryChart_mem p
  have hp' : p.1 ∈ e.source := hp
  let A := staticBoundaryAmbientFrame p
  let B := staticBoundaryFrame p
  have hA (x : Euc2) : ContMDiffOn I3 I3.tangent ∞ (T% (A x)) e.source :=
    fun q hq => (staticBoundaryAmbientFrame_smooth p x hq).contMDiffWithinAt
  have hB (x : Euc2) : ContMDiffOn I2 StaticBoundaryModel.tangent ∞ (T% (B x)) d.source :=
    fun q hq => (staticBoundaryFrame_smooth p x hq).contMDiffWithinAt
  let D := S.cov
  let C := staticBoundaryCov S
  have hDA (x y : Euc2) :
      MDifferentiableAt I3 I3.tangent (T% (along D (A x) (A y))) p.1 :=
    ((CurvatureHessian.along_contMDiffOn D S.cov_smooth e.open_source _ _ (hA x) (hA y)
      p.1 hp').contMDiffAt (e.open_source.mem_nhds hp')).mdifferentiableAt (by simp)
  have hCB (x y : Euc2) :
      MDifferentiableAt I2 StaticBoundaryModel.tangent (T% (along C (B x) (B y))) p :=
    ((CurvatureHessian.along_contMDiffOn C (staticBoundaryCov_smooth S) d.open_source _ _ (hB x) (hB y)
      p hp).contMDiffAt (d.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hrel (x y : Euc2) : ∀ᶠ q in 𝓝 p,
      staticBoundaryDifferential q (along C (B x) (B y) q) =
        along D (A x) (A y) q.1 := by
    filter_upwards [d.open_source.mem_nhds hp] with q hq
    exact staticBoundaryFrame_connection S p x y hq
  have conn (x y z : Euc2) :
      staticBoundaryDifferential p (C (along C (B y) (B z)) p (B x p)) =
        D (along D (A y) (A z)) p.1 (A x p.1) := by
    have h := staticBoundaryCov_related S p _ _ (hDA y z) (hCB y z) (hrel y z) (B x p)
    rw [show staticBoundaryDifferential p (B x p) = A x p.1 from staticBoundaryFrame_push p x hp] at h
    exact h
  have hbrA : VectorField.mlieBracket I3 (A a) (A b) p.1 = 0 :=
    staticChartField_bracket e (IsManifold.chart_mem_maximalAtlas p.1) _ _ hp'
  have hbrB : VectorField.mlieBracket I2 (B a) (B b) p = 0 :=
    AtlasChart.field_bracket d (IsManifold.chart_mem_maximalAtlas p) a b hp
  change staticBoundaryDifferential p (curvatureTensor C (staticBoundaryCov_smooth S)
    (staticBoundaryCov_torsionFree S) p (B a p) (B b p) (B c p)) =
    curvatureTensor D S.cov_smooth S.cov_torsionFree p.1 (A a p.1) (A b p.1) (A c p.1)
  rw [curvatureTensor_apply C (staticBoundaryCov_smooth S) (staticBoundaryCov_torsionFree S)
    d.open_source hp _ _ _ (hB a) (hB b) (hB c),
    curvatureTensor_apply D S.cov_smooth S.cov_torsionFree e.open_source hp' _ _ _ (hA a) (hA b) (hA c)]
  change staticBoundaryDifferential p
      (C (along C (B b) (B c)) p (B a p) - C (along C (B a) (B c)) p (B b p) -
        C (B c) p (VectorField.mlieBracket I2 (B a) (B b) p)) =
    D (along D (A b) (A c)) p.1 (A a p.1) - D (along D (A a) (A c)) p.1 (A b p.1) -
      D (A c) p.1 (VectorField.mlieBracket I3 (A a) (A b) p.1)
  rw [hbrA,hbrB,map_zero,map_zero,sub_zero,sub_zero,map_sub,conn a b c,conn b a c]

/-- The genuine totally-geodesic Gauss equation on the actual horizon. -/
theorem staticBoundaryCurvature_inclusion (S : CompactOrientedStaticDeSitterTriple M)
    (p : H) (u v w : TangentSpace I2 p) :
    staticBoundaryDifferential p (staticBoundaryCurvature S p u v w) =
      curvatureTensor S.cov S.cov_smooth S.cov_torsionFree p.1
        (staticBoundaryDifferential p u) (staticBoundaryDifferential p v) (staticBoundaryDifferential p w) := by
  have hp := staticBoundaryChart_mem p
  obtain ⟨a,rfl⟩ := staticBoundaryFrame_spans p hp u
  obtain ⟨b,rfl⟩ := staticBoundaryFrame_spans p hp v
  obtain ⟨c,rfl⟩ := staticBoundaryFrame_spans p hp w
  rw [staticBoundaryFrame_push p a hp,staticBoundaryFrame_push p b hp,staticBoundaryFrame_push p c hp]
  exact staticBoundaryFrame_curvature S p a b c

section Repeated
variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- Literal expression for the Gaussian curvature; the next theorem
identifies it with the actual intrinsic tensor. -/
def staticBoundaryGaussScale (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) : ℝ :=
  S.Λ/3+(staticWeylScale S hgap p.1)^3

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
theorem staticBoundaryGaussScale_positive (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) :
    0 < staticBoundaryGaussScale S hgap p :=
  add_pos (div_pos S.hΛ (by norm_num)) (pow_pos (staticWeylScale_pos S hgap p.1) 3)

/-- The full intrinsic curvature tensor, not just an assumed
sectional curvature formula, has the indicated Gaussian curvature. -/
theorem staticBoundaryCurvature_pair (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : H) (u v w z : TangentSpace I2 p) :
    let g := (staticBoundaryMetric S).form p
    g (staticBoundaryCurvature S p u v w) z =
      staticBoundaryGaussScale S hgap p * (g v w*g u z-g u w*g v z) := by
  obtain ⟨U,nu,_,hp,_,he⟩ := staticWeyl_exists_local_unit_eigenline S hgap p.1
  let F := staticBoundaryDifferential p
  have hU (t : TangentSpace I2 p) : S.g.form p.1 (nu p.1) (F t)=0 :=
    staticBoundaryDifferential_eigen_orthogonal S hgap p (nu p.1) (he p.1 hp).1 (he p.1 hp).2 t
  have hR (t s : TangentSpace I2 p) : S.ricci p.1 (F t) (F s) =
      (2*S.Λ/3+staticWeylLargest S hgap p.1/2)*S.g.form p.1 (F t) (F s) :=
    staticRepeated_transverse_ricci S hgap p.1 (nu p.1) _ _ (he p.1 hp).1 (he p.1 hp).2 (hU t)
  change (staticBoundaryMetric S).form p (staticBoundaryCurvature S p u v w) z = _
  rw [staticBoundaryMetric_pair,staticBoundaryCurvature_inclusion,staticSchouten]
  change _ = staticBoundaryGaussScale S hgap p *
    (S.g.form p.1 (F v) (F w)*S.g.form p.1 (F u) (F z) -
      S.g.form p.1 (F u) (F w)*S.g.form p.1 (F v) (F z))
  rw [hR v w,hR u w,hR u z,hR v z,staticBoundaryGaussScale,staticWeylScale_cube]
  ring

end Repeated
end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
