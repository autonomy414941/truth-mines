module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVCanonicalComparison
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVCentralSymmetric
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVCentralPositiveResidual
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAtiyahPullComparison
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeProductAssembly
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVThetaRelation
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVScalarMixed
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVBivectorGenerator

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeWedge
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVChartConnection
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAtiyahProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAmbientAtiyah
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVMatrixProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeExtComparison
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTwoTermComplex
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernTraceGluing
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernTraceLocal
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernConnectionLocal

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeMatrixBridge
import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.DeRhamAveraging

import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVWeakSemiregularity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Set Filter Complex TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodgeRiemann
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra Matrix.Norms.Operator
open scoped TruthMines.Core.AlgebraicGeometry.Hodge.TorusHochschildShortcuts
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false






section GlobalSymmetric

variable {g : ℕ} (hg : 3≤g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "X" => ComplexTorus L₀
local notation "E" => ppavWitnessBundle g hg
local notation "Q" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₀)))
local notation "A" => ppavCocycle10 hg
local notation "B" => ppavCocycle6 hg
local notation "d" => bundleEndDolbeaultD L₀ E
local notation "wedge" => rawEndWedge L₀ E
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
local instance : ChartedSpace PV X := torusChartedSpace L₀
local instance : IsManifold 𝓘(ℝ,PV) ∞ X := torus_isRealManifold L₀
local instance : T2Space X := (ppavPeriodData g).fiberT2 0
local instance : CompactSpace X := (ppavPeriodData g).fiberCompact 0
local instance : IsManifold 𝓘(ℂ,PV) ∞ X :=
  haveI : IsManifold 𝓘(ℂ,PV) (⊤ : ℕ∞ω) X := torus_isManifold L₀
  IsManifold.of_le le_top
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E 𝓘(ℂ,PV) := ppavWitnessBundle_isHolomorphic g hg
local instance : VectorBundle ℝ (Fin 4→ℂ) E := nativeVectorBundleRealification (F:=Fin 4→ℂ) (V:=E)
local instance : ContMDiffVectorBundle ∞ (Fin 4→ℂ) E 𝓘(ℝ,PV) :=
  nativeSmoothBundleRealification («E»:=PV) (F:=Fin 4→ℂ) (V:=E)
local instance (x : X) : AddCommGroup (E x) := inferInstanceAs (AddCommGroup (Fin 4→ℂ))
local instance (x : X) : Module ℂ (E x) := inferInstanceAs (Module ℂ (Fin 4→ℂ))
local instance (k : ℕ) : AddCommGroup (RawEndForm L₀ E k) := Pi.addCommGroup
local instance (k : ℕ) : Module ℂ (RawEndForm L₀ E k) := Pi.module _ _ _

local notation "pr" => ppavCoverProj g hg
local notation "pad" => ppavSlicePad g

private theorem ttMixedTheta_pull (u v : PV) :
    ttMixedTotal hg (ttThetaContraction hg u) (ttTheta_contraction_pure hg u) v=
    ttPullTotal hg 1 (ttMixedTotal (g:=3) le_rfl (ttThetaContraction (g:=3) le_rfl (pr u))
      (ttTheta_contraction_pure (g:=3) le_rfl (pr u)) (pr v)) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change (0:ttSections A B 3)=ttPullAB hg 3 0
    rw [map_zero]
  · apply Subtype.ext
    change ttWedge11 (ttScalar 10 (ttThetaContraction hg u)) (ttAtA hg v)=
      ttPull pr (ttWedge11 (ttScalar 10 (ttThetaContraction (g:=3) le_rfl (pr u))) (ttAtA (g:=3) le_rfl (pr v)))
    apply ttForm_ext
    intro z w
    have hw : w=![w 0,w 1] := by funext j;fin_cases j <;> rfl
    rw [hw,ttPull_eval,show pr ∘ ![w 0,w 1]=![pr (w 0),pr (w 1)] by funext j;fin_cases j <;> rfl]
    simp only [ttWedge11_eval,ttScalar_eval,ttAtA_diag_eval,ttTheta_eval_pull hg,ttUntwisted_eval,ttCoord_pull hg]
  · apply Subtype.ext
    change ttWedge11 (ttScalar 6 (ttThetaContraction hg u)) (ttAtB hg v)=
      ttPull pr (ttWedge11 (ttScalar 6 (ttThetaContraction (g:=3) le_rfl (pr u))) (ttAtB (g:=3) le_rfl (pr v)))
    apply ttForm_ext
    intro z w
    have hw : w=![w 0,w 1] := by funext j;fin_cases j <;> rfl
    rw [hw,ttPull_eval,show pr ∘ ![w 0,w 1]=![pr (w 0),pr (w 1)] by funext j;fin_cases j <;> rfl]
    simp only [ttWedge11_eval,ttScalar_eval,ttAtB_diag_eval,ttTheta_eval_pull hg]
  · apply Subtype.ext
    change ttRight (ttScalar 6 (ttThetaContraction hg u)) (ttAtV hg v)=
      ttPull pr (ttRight (ttScalar 6 (ttThetaContraction (g:=3) le_rfl (pr u))) (ttAtV (g:=3) le_rfl (pr v)))
    apply ttForm_ext
    intro z w
    have hw : w=![w 0] := by funext j;fin_cases j; rfl
    rw [hw,ttPull_eval,show pr ∘ ![w 0]=![pr (w 0)] by funext j;fin_cases j; rfl]
    simp only [ttEval_right,ttScalar_eval,ttTheta_eval_pull hg,Matrix.smul_mul,Matrix.one_mul]
    ext r i
    simp only [Matrix.smul_apply,ttAtV_axis_mul,ttCoord_pull hg,ttG,d5CoverProj_three]

private theorem ttSymTotal_pull (u v : PV) :
    ttSymTotal hg u v=ttPullTotal hg 1 (ttSymTotal (g:=3) le_rfl (pr u) (pr v)) := by
  unfold ttSymTotal
  rw [ttMixedTheta_pull hg u v,ttMixedTheta_pull hg v u,map_add]

private theorem ttCentralSymTotal_exact (i j : Fin 3) :
    ∃ u : ttTotal (g:=3) le_rfl 0, ttTotalD (g:=3) le_rfl 0 u=
      ttSymTotal (g:=3) le_rfl (ttNormalizedBasis i) (ttNormalizedBasis j) := by
  obtain ⟨u,V,hV,hu⟩ := ttSymTotal_middle_remove i j
  obtain ⟨w,hw⟩ := ttPosResidual_total_exact V hV
  exact ⟨u+w,by rw [map_add,hw,←hu]⟩

private theorem ttSymTotal_basis_exact (i j : Fin 3) :
    ∃ u : ttTotal hg 0,ttTotalD hg 0 u=ttSymTotal hg (pad (ttNormalizedBasis i)) (pad (ttNormalizedBasis j)) := by
  obtain ⟨u,hu⟩ := ttCentralSymTotal_exact i j
  refine ⟨ttPullTotal hg 0 u,?_⟩
  rw [ttPullTotal_D,hu,ttSymTotal_pull hg (pad (ttNormalizedBasis i)) (pad (ttNormalizedBasis j)),
    ppavCoverProj_comp_slicePad,ppavCoverProj_comp_slicePad]

private def ttThetaLM : PV→ₗ[ℂ]torusPureCovectors («E»:=PV) 0 1 where
  toFun := d4ThetaInterior hg
  map_add' x y := by
    apply Subtype.ext
    exact holomorphicInterior_add_vec x y (ppavPulledThetaCovector hg)
  map_smul' a x := by
    apply Subtype.ext
    exact holomorphicInterior_smul_vec a x (ppavPulledThetaCovector hg)

private def ttSymEval {ι : Type} [Fintype ι] [DecidableEq ι] (c : d4WitnessCharts hg ι) (x : PV) :
    PV→ₗ[ℂ]BundleDolbeaultExt L₀ E 2 :=
  (canonicalAtiyahHKR L₀ E c).comp (d4MixedLinearZ (g:=g) (d4ThetaInterior hg x))+
    (canonicalAtiyahHKR L₀ E c).comp ((d4MixedLinearB (g:=g) x).comp (ttThetaLM hg))

private theorem ttSymEval_comm {ι : Type} [Fintype ι] [DecidableEq ι] (c : d4WitnessCharts hg ι) (x y : PV) :
    ttSymEval hg c x y=ttSymEval hg c y x := by
  change canonicalAtiyahHKR L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg x) y)+
    canonicalAtiyahHKR L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg y) x)=_
  exact add_comm _ _

private theorem ttSymBoundaryAlgebra {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (D : M→ₗ[ℂ]N) (a b φ : M) (aa bb xx yy : N)
    (ha : aa-xx=D a) (hb : bb-yy=D b) (hφ : xx+yy=D φ) :
    aa+bb=D (a+b+φ) := by
  rw [map_add,map_add,←ha,←hb,←hφ]
  abel

set_option maxHeartbeats 550000 in
private theorem ttSymTotal_retract_eq (u v : PV) :
    ttRawRetract₂ hg (ttSymTotal hg u v)=
      ttMixedRaw hg (d4ThetaInterior hg u) v+ttMixedRaw hg (d4ThetaInterior hg v) u := by
  simp only [ttSymTotal,map_add,ttMixedRaw_theta hg u v,ttMixedRaw_theta hg v u]

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 650000 in
private theorem ttSymRawBoundary {ι : Type} [Fintype ι] [DecidableEq ι] (c : d4WitnessCharts hg ι)
    (u v : PV) (w : ttTotal hg 0) (hw : ttTotalD hg 0 w=ttSymTotal hg u v) :
    ∃ φ : BundleEndPureForm L₀ E 0 1,
      rawAtiyahHKREval L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg u) v)+
      rawAtiyahHKREval L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg v) u)=d 0 1 φ := by
  obtain ⟨φ,hφ⟩ := ttRawRetract₂_boundary hg w
  rw [hw,ttSymTotal_retract_eq] at hφ
  obtain ⟨a,ha'⟩ := ttActualMixedRaw_compare hg c (d4ThetaInterior hg u) v
  obtain ⟨b,hb'⟩ := ttActualMixedRaw_compare hg c (d4ThetaInterior hg v) u
  have hAlg := ttSymBoundaryAlgebra (M:=↥(BundleEndPureForm L₀ E 0 1))
    (N:=RawEndForm L₀ E 2) (d 0 1) a b φ
    (rawAtiyahHKREval L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg u) v))
    (rawAtiyahHKREval L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg v) u))
    (ttMixedRaw hg (d4ThetaInterior hg u) v) (ttMixedRaw hg (d4ThetaInterior hg v) u) ha' hb' hφ
  exact ⟨a+b+φ,hAlg⟩

private theorem ttSymEval_apply {ι : Type} [Fintype ι] [DecidableEq ι] (c : d4WitnessCharts hg ι)
    (u v : PV) : ttSymEval hg c u v =
      canonicalAtiyahHKR L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg u) v)+
      canonicalAtiyahHKR L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg v) u) := rfl

set_option maxHeartbeats 600000 in
private theorem ttSymEval_exact {ι : Type} [Fintype ι] [DecidableEq ι] (c : d4WitnessCharts hg ι)
    (u v : PV) (w : ttTotal hg 0) (hw : ttTotalD hg 0 w=ttSymTotal hg u v) : ttSymEval hg c u v=0 := by
  obtain ⟨φ,hφ⟩ := ttSymRawBoundary hg c u v w hw
  rw [ttSymEval_apply,←map_add]
  apply ttCanonical_zero_of_boundary hg c _ φ
  rw [map_add]
  exact hφ

private theorem ttSymEval_transverse {ι : Type} [Fintype ι] [DecidableEq ι] (c : d4WitnessCharts hg ι)
    (u v : PV) (hv : pr v=0) : ttSymEval hg c u v=0 := by
  have hθ : d4ThetaInterior hg v=0 := by
    apply Subtype.ext
    rw [ttTheta_contraction_eq]
    unfold ttThetaContraction
    apply Finset.sum_eq_zero
    intro j _
    rw [ppavCoordZ_apply,hv,map_zero]
    change ((-(Complex.I)/4*0):ℂ) • ttAntiCoord hg j=0
    rw [mul_zero]
    exact zero_smul ℂ (ttAntiCoord hg j)
  change canonicalAtiyahHKR L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg u) v)+
    canonicalAtiyahHKR L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg v) u)=0
  rw [ttCanonical_transverse hg c v hv,hθ,show d4MixedGen L₀ 0 u=0 from (d4MixedLinearB (g:=g) u).map_zero,map_zero,add_zero]

private theorem ttSymEval_reduce {ι : Type} [Fintype ι] [DecidableEq ι] (c : d4WitnessCharts hg ι)
    (u v : PV) : ttSymEval hg c u v=ttSymEval hg c u (pad (pr v)) := by
  have h : pr (v-pad (pr v))=0 := by rw [map_sub,ppavCoverProj_comp_slicePad,sub_self]
  have hz := ttSymEval_transverse hg c u _ h
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

private theorem ttCanonical_symmetric {ι : Type} [Fintype ι] [DecidableEq ι] (c : d4WitnessCharts hg ι)
    (u v : PV) :
    canonicalAtiyahHKR L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg u) v)+
    canonicalAtiyahHKR L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg v) u)=0 := by
  change ttSymEval hg c u v=0
  rw [ttSymEval_reduce hg c u v,ttSymEval_comm hg c u,ttSymEval_reduce hg c (pad (pr v)) u,ttSymEval_comm hg c (pad (pr v))]
  have hfirst (i : Fin 3) : (ttSymEval hg c (pad (ttNormalizedBasis i))).comp (ppavSlicePad g).toLinearMap=0 := by
    apply ttNormalizedBasis.ext
    intro j
    obtain ⟨w,hw⟩ := ttSymTotal_basis_exact hg i j
    exact ttSymEval_exact hg c _ _ w hw
  have hsecond : (ttSymEval hg c (pad (pr u))).comp (ppavSlicePad g).toLinearMap=0 := by
    apply ttNormalizedBasis.ext
    intro j
    change ttSymEval hg c (pad (pr u)) (pad (ttNormalizedBasis j))=0
    rw [ttSymEval_comm]
    exact LinearMap.congr_fun (hfirst j) (pr u)
  exact LinearMap.congr_fun hsecond (pr v)

end GlobalSymmetric
end
end TruthMines.Results.WeakSemiregularityObstruction
