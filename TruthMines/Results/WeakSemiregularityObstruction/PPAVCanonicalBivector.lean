module
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVCanonicalComparison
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






section CanonicalBivector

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

private theorem ttMapBivectorRelation {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (f : M→ₗ[ℂ]N) (p q x y z : M)
    (h : (1/2:ℂ) • (p-q)=x-y-z) :
    (1/2:ℂ) • (f p-f q)=f x-f y-f z := by
  simpa only [map_smul,map_sub] using congrArg f h

set_option maxHeartbeats 600000 in
private theorem ttRawRetract_bivector_explicit (u v : PV) :
    (1/2:ℂ) • (ttRawRetract₂ hg (ttAtProductTotal hg u v)-ttRawRetract₂ hg (ttAtProductTotal hg v u))=
      ttRawRetract₂ hg (ttMixedTotal hg (ttThetaContraction hg u) (ttTheta_contraction_pure hg u) v)-
      ttRawRetract₂ hg (ttMixedTotal hg (ttThetaContraction hg v) (ttTheta_contraction_pure hg v) u)-
      ttRawRetract₂ hg (ttScalarTotal hg (d4ThetaPair hg u v).val
        ((mem_torusPureCovectors_iff 0 2 _).mp (d4ThetaPair hg u v).property)) :=
  ttMapBivectorRelation (M:=ttTotal hg 1) (N:=RawEndForm L₀ E 2)
    (ttRawRetract₂ hg) _ _ _ _ _ (ttTotal_bivector_relation hg u v)

set_option maxHeartbeats 650000 in
private theorem ttRawRetract_bivector (u v : PV) :
    (1/2:ℂ) • (ttRawRetract₂ hg (ttAtProductTotal hg u v)-ttRawRetract₂ hg (ttAtProductTotal hg v u))=
      ttMixedRaw hg (d4ThetaInterior hg u) v-ttMixedRaw hg (d4ThetaInterior hg v) u-ttScalarRaw hg (d4ThetaPair hg u v) := by
  let zz : RawEndForm L₀ E 2 := ttRawRetract₂ hg (ttScalarTotal hg (d4ThetaPair hg u v).val
        ((mem_torusPureCovectors_iff 0 2 _).mp (d4ThetaPair hg u v).property))
  have hz : zz = ttScalarRaw hg (d4ThetaPair hg u v) := by simp only [zz,ttScalarRaw]
  have h := ttRawRetract_bivector_explicit hg u v
  exact h.trans (congrArg₂ (fun x y : RawEndForm L₀ E 2 => x-y)
    (congrArg₂ (fun x y : RawEndForm L₀ E 2 => x-y)
      (ttMixedRaw_theta hg u v).symm (ttMixedRaw_theta hg v u).symm) hz)

private theorem ttBivectorCompareAlgebra {M : Type*} [AddCommGroup M] [Module ℂ M]
    (a b p q r s x y z : M) (h : (1/2:ℂ) • (p-q)=x-y-z) :
    (1/2:ℂ) • (a-b)-r+s+z=(1/2:ℂ) • ((a-p)-(b-q))-(r-x)+(s-y) := by
  apply sub_eq_zero.mp
  calc
    _=(1/2:ℂ) • (p-q)-x+y+z := by module
    _=0 := by rw [h]; abel

private theorem ttBivectorBoundaryAlgebra {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (D : M→ₗ[ℂ]N) (a b r s : M)
    (aa bb pp qq rr ss xx yy zz : N)
    (ha : aa-pp=D a) (hb : bb-qq=D b) (hr : rr-xx=D r) (hs : ss-yy=D s)
    (h : (1/2:ℂ) • (pp-qq)=xx-yy-zz) :
    (1/2:ℂ) • (aa-bb)-rr+ss+zz = D ((1/2:ℂ) • (a-b)-r+s) := by
  rw [map_add,map_sub,map_smul,map_sub,←ha,←hb,←hr,←hs]
  exact ttBivectorCompareAlgebra aa bb pp qq rr ss xx yy zz h

private theorem ttMapBivectorFromZero {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] (f : M→ₗ[ℂ]N) (k l m n : M)
    (h : f (k-l+m+n)=0) : f k=f l-f m-f n := by
  rw [map_add,map_add,map_sub] at h
  apply sub_eq_zero.mp
  calc
    _=f k-f l+f m+f n := by abel
    _=0 := h

private def ttBivectorRelationGen (u v : PV) : TorusHT2 L₀ :=
  d4BivectorGen L₀ ![u,v]-d4MixedGen L₀ (d4ThetaInterior hg u) v+
    d4MixedGen L₀ (d4ThetaInterior hg v) u+d4ScalarGen L₀ (d4ThetaPair hg u v)

set_option maxHeartbeats 600000 in
private theorem ttBivectorRelationRaw {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (u v : PV) :
    rawAtiyahHKREval L₀ E c (ttBivectorRelationGen hg u v) =
      (1/2:ℂ) • (wedge (ttActualAtNative hg c u).val (ttActualAtNative hg c v).val -
        wedge (ttActualAtNative hg c v).val (ttActualAtNative hg c u).val) -
      rawAtiyahHKREval L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg u) v) +
      rawAtiyahHKREval L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg v) u) +
      ttScalarRaw hg (d4ThetaPair hg u v) := by
  unfold ttBivectorRelationGen ttScalarRaw
  rw [map_add,map_add,map_sub,ttRawAtiyah_bivector,
    rawAtiyahHKREval_scalar_gen,ttNativeScalar_compare]

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1000000 in
private theorem ttBivectorRelation_boundary {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (u v : PV) :
    ∃ φ : BundleEndPureForm L₀ E 0 1,
      rawAtiyahHKREval L₀ E c (ttBivectorRelationGen hg u v)=d 0 1 φ := by
  obtain ⟨a,ha⟩ := ttActualProduct_compare hg c u v
  obtain ⟨b,hb⟩ := ttActualProduct_compare hg c v u
  obtain ⟨r,hr'⟩ := ttActualMixedRaw_compare hg c (d4ThetaInterior hg u) v
  obtain ⟨s,hs'⟩ := ttActualMixedRaw_compare hg c (d4ThetaInterior hg v) u
  have hAlg := ttBivectorBoundaryAlgebra (M:=↥(BundleEndPureForm L₀ E 0 1))
    (N:=RawEndForm L₀ E 2) (d 0 1) a b r s
    (wedge (ttActualAtNative hg c u).val (ttActualAtNative hg c v).val)
    (wedge (ttActualAtNative hg c v).val (ttActualAtNative hg c u).val)
    (ttRawRetract₂ hg (ttAtProductTotal hg u v)) (ttRawRetract₂ hg (ttAtProductTotal hg v u))
    (rawAtiyahHKREval L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg u) v))
    (rawAtiyahHKREval L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg v) u))
    (ttMixedRaw hg (d4ThetaInterior hg u) v) (ttMixedRaw hg (d4ThetaInterior hg v) u)
    (ttScalarRaw hg (d4ThetaPair hg u v)) ha hb hr' hs' (ttRawRetract_bivector hg u v)
  exact ⟨(1/2:ℂ) • (a-b)-r+s,(ttBivectorRelationRaw hg c u v).trans hAlg⟩


set_option maxHeartbeats 600000 in
private theorem ttCanonical_bivector_relation {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (u v : PV) :
    canonicalAtiyahHKR L₀ E c (d4BivectorGen L₀ ![u,v])=
      canonicalAtiyahHKR L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg u) v)-
      canonicalAtiyahHKR L₀ E c (d4MixedGen L₀ (d4ThetaInterior hg v) u)-
      canonicalAtiyahHKR L₀ E c (d4ScalarGen L₀ (d4ThetaPair hg u v)) := by
  obtain ⟨φ,hφ⟩ := ttBivectorRelation_boundary hg c u v
  have h := ttCanonical_zero_of_boundary hg c (ttBivectorRelationGen hg u v) φ hφ
  unfold ttBivectorRelationGen at h
  exact ttMapBivectorFromZero (canonicalAtiyahHKR L₀ E c) _ _ _ _ h


end CanonicalBivector
end
end TruthMines.Results.WeakSemiregularityObstruction
