module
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
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false






section CanonicalComparison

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

private theorem ttDescend_scalar {k : ℕ} (β : Alt k PV) :
    ttDescend hg (ttScalar 10 β)=rawScalarIdForm L₀ E β := by
  apply ttNativeRaw_ext hg
  intro x a b
  let y := Quotient.out x
  have hy : Q y ∈ ppavBaseSet hg x := by rw [show Q y=x from Quotient.out_eq x]; exact self_mem_ppavBaseSet hg x
  have htr : Q y ∈ (trivializationAt (Fin 4→ℂ) E x).baseSet := by
    rw [show Q y=x from Quotient.out_eq x]; exact mem_baseSet_trivializationAt _ _ _
  ext v
  rw [ttEntryDescend_eval,ttScalar_eval,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,ttAB hg x y hy,
    entryAlt_scalarId L₀ E β x a b y htr]
  by_cases h:a=b <;> simp [h]

private theorem ttNativeScalar_compare (β : torusPureCovectors («E»:=PV) 0 2) :
    ttRawRetract₂ hg (ttScalarTotal hg β.val ((mem_torusPureCovectors_iff 0 2 _).mp β.property))=
      rawScalarIdForm L₀ E β.val := by
  rw [ttRawRetract₂_apply]
  apply ttNativeRaw_ext hg
  intro x a b
  let y := Quotient.out x
  have hy : Q y ∈ ppavBaseSet hg x := by rw [show Q y=x from Quotient.out_eq x]; exact self_mem_ppavBaseSet hg x
  have htr : Q y ∈ (trivializationAt (Fin 4→ℂ) E x).baseSet := by
    rw [show Q y=x from Quotient.out_eq x]; exact mem_baseSet_trivializationAt _ _ _
  ext v
  rw [ttEntryDescend_eval,ttScalarProjected,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,ttPB hg x y hy,ttAB hg x y hy,entryAlt_scalarId L₀ E β.val x a b y htr]
  by_cases h:a=b <;> simp [h]

private def ttNativeScalar1 (β : torusPureCovectors («E»:=PV) 0 1) : BundleEndPureForm L₀ E 0 1 :=
  ⟨rawScalarIdForm L₀ E β.val,rawScalarIdForm_mem_pure L₀ E β⟩

private theorem ttNativeScalar1_closed (β : torusPureCovectors («E»:=PV) 0 1) :
    d 0 1 (ttNativeScalar1 hg β)=0 := rawScalarIdForm_D_zero L₀ E β

set_option maxHeartbeats 1200000 in
private theorem ttNativeMixed_projected (β : torusPureCovectors («E»:=PV) 0 1) (u : PV) :
    ttRawRetract₂ hg (ttMixedTotal hg β.val ((mem_torusPureCovectors_iff 0 1 _).mp β.property) u)=
      wedge (ttNativeScalar1 hg β).val (ttProjectedAtNative hg u).val := by
  let hβ := (mem_torusPureCovectors_iff 0 1 _).mp β.property
  let C := ttScalarSection A β.val hβ
  let D := ttRetract hg 0 (ttAtTotal hg u)
  have he : (ttRetract hg 1 (ttMixedTotal hg β.val hβ u)).val=ttWedge11 C.val D.val := by
    apply ttForm_ext
    intro y v
    have hv : v=![v 0,v 1] := by funext j; fin_cases j <;> rfl
    rw [hv,ttMixedProjected_two,ttWedge11_eval]
    change _=ttEval (ttScalar 10 β.val) y ![v 0]*ttEval D.val y ![v 1]-
      ttEval (ttScalar 10 β.val) y ![v 1]*ttEval D.val y ![v 0]
    rw [ttScalar_eval,ttScalar_eval,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.one_mul]
  rw [ttRawRetract₂_apply,he,←ttDescend_wedge11 hg C D (ttRetract_G_zero hg 0 _)]
  change wedge (ttDescend hg (ttScalar 10 β.val)) (ttProjectedAtNative hg u).val=_
  rw [ttDescend_scalar]
  rfl

private def ttMixedRaw (β : torusPureCovectors («E»:=PV) 0 1) (u : PV) : RawEndForm L₀ E 2 :=
  ttRawRetract₂ hg (ttMixedTotal hg β.val ((mem_torusPureCovectors_iff 0 1 _).mp β.property) u)

set_option maxHeartbeats 1200000 in
private theorem ttActualMixedRaw_compare {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (β : torusPureCovectors («E»:=PV) 0 1) (u : PV) :
    ∃ φ : BundleEndPureForm L₀ E 0 1,
      rawAtiyahHKREval L₀ E c (d4MixedGen L₀ β u)-
        ttMixedRaw hg β u=d 0 1 φ := by
  unfold ttMixedRaw
  let a := ttNativeScalar1 hg β
  let dx := ttAtDiffNative hg c u
  refine ⟨-ttNativeProduct10 hg a dx,?_⟩
  rw [map_neg,ttNativeProduct10_D hg a dx (ttNativeScalar1_closed hg β),neg_neg,
    rawAtiyahHKREval_mixed_gen,ttNativeMixed_projected]
  change wedge a.val (ttActualAtNative hg c u).val-wedge a.val (ttProjectedAtNative hg u).val=_
  rw [ttActualAtNative_compare,map_add]
  abel

set_option maxHeartbeats 1200000 in
private theorem ttCanonical_zero_of_boundary {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (κ : TorusHT2 L₀) (φ : BundleEndPureForm L₀ E 0 1)
    (he : rawAtiyahHKREval L₀ E c κ=d 0 1 φ) : canonicalAtiyahHKR L₀ E c κ=0 := by
  change (bundleEndDolbeaultExact L₀ E 0 2).mkQ ⟨⟨rawAtiyahHKREval L₀ E c κ,
    rawAtiyahHKREval_pure L₀ E c κ⟩,rawAtiyahHKREval_closed L₀ E c κ⟩=0
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  refine ⟨φ,?_⟩
  change rawEndCast L₀ E (by rfl : 1+1=2) (d 0 1 φ)=rawAtiyahHKREval L₀ E c κ
  rw [rawEndCast_refl,he]

private theorem ttMixedRaw_theta (u v : PV) : ttMixedRaw hg (d4ThetaInterior hg u) v=
    ttRawRetract₂ hg (ttMixedTotal hg (ttThetaContraction hg u) (ttTheta_contraction_pure hg u) v) := by
  let β : torusPureCovectors («E»:=PV) 0 1 := ⟨ttThetaContraction hg u,
    (mem_torusPureCovectors_iff 0 1 _).mpr (ttTheta_contraction_pure hg u)⟩
  have h : d4ThetaInterior hg u=β := Subtype.ext (ttTheta_contraction_eq hg u)
  rw [h]
  unfold ttMixedRaw β
  rfl

private def ttScalarRaw (β : torusPureCovectors («E»:=PV) 0 2) : RawEndForm L₀ E 2 :=
  ttRawRetract₂ hg (ttScalarTotal hg β.val ((mem_torusPureCovectors_iff 0 2 _).mp β.property))

private theorem ttMixed_transverse_zero (β : Alt 1 PV) (hβ : K β=weight 1 0 • β)
    (u : PV) (hu : ppavCoverProj g hg u=0) : ttMixedTotal hg β hβ u=0 := by
  have hz (j : Fin 3) : ppavCoordZ hg j u=0 := by
    rw [ppavCoordZ_apply,hu,map_zero]
    rfl
  have hθ : ttThetaContraction hg u=0 := by
    unfold ttThetaContraction
    apply Finset.sum_eq_zero
    intro j _
    rw [hz,mul_zero]
    exact zero_smul ℂ (ttAntiCoord hg j)
  have ha : ttAtA hg u=0 := by
    funext y
    apply Matrix.ext
    intro i j
    by_cases h:i=j
    · subst j
      rw [ttAtA,Matrix.diagonal_apply_eq,hθ,zero_add,ttUntwistedContraction,hz,mul_zero]
      apply ContinuousAlternatingMap.ext
      intro v
      change (0:ℂ) * ttAntiCoord hg (d5ProbeDir (d5BlockLabel i)) v = 0
      rw [zero_mul]
    · rw [ttAtA,Matrix.diagonal_apply_ne _ h]
      rfl
  have hb : ttAtB hg u=0 := by
    funext y
    ext i j
    simp [ttAtB,hθ]
  have hv : ttAtV hg u=0 := by
    funext y
    ext r i
    rw [ttAtV_axis_mul,hz,mul_zero]
    rfl
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · apply Subtype.ext
    change ttWedge11 (ttScalar 10 β) (ttAtA hg u)=0
    rw [ha]
    apply ttForm_ext
    intro y v
    have he : v=![v 0,v 1] := by funext j;fin_cases j <;> rfl
    rw [he,ttWedge11_eval,ttEval_zero,ttEval_zero,ttEval_zero,Matrix.mul_zero,Matrix.mul_zero,sub_self]
  · apply Subtype.ext
    change ttWedge11 (ttScalar 6 β) (ttAtB hg u)=0
    rw [hb]
    apply ttForm_ext
    intro y v
    have he : v=![v 0,v 1] := by funext j;fin_cases j <;> rfl
    rw [he,ttWedge11_eval,ttEval_zero,ttEval_zero,ttEval_zero,Matrix.mul_zero,Matrix.mul_zero,sub_self]
  · apply Subtype.ext
    change ttRight (ttScalar 6 β) (ttAtV hg u)=0
    rw [hv]
    apply ttForm_ext
    intro y v
    rw [ttEval_right,ttEval_zero]
    exact Matrix.mul_zero _

private theorem ttCanonical_transverse {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (u : PV) (hu : ppavCoverProj g hg u=0)
    (β : torusPureCovectors («E»:=PV) 0 1) :
    canonicalAtiyahHKR L₀ E c (d4MixedGen L₀ β u)=0 := by
  obtain ⟨φ,hφ⟩ := ttActualMixedRaw_compare hg c β u
  rw [ttMixedRaw,ttMixed_transverse_zero hg _ _ u hu,map_zero,sub_zero] at hφ
  exact ttCanonical_zero_of_boundary hg c _ φ hφ

end CanonicalComparison

end
end TruthMines.Results.WeakSemiregularityObstruction
