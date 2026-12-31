module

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





section NativeProductAssembly

variable {g : ℕ} (hg : 3≤g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "X" => ComplexTorus L₀
local notation "E" => ppavWitnessBundle g hg
local notation "Q" => (QuotientAddGroup.mk (s:=(Submodule.toAddSubgroup L₀)))
local notation "A" => ppavCocycle10 hg
local notation "B" => ppavCocycle6 hg
local notation "P" => ttP hg
local notation "d" => bundleEndDolbeaultD L₀ E
local notation "wedge" => rawEndWedge L₀ E
local notation "δ" => ttDifferential
local instance : DiscreteTopology L₀ := (ppavPeriodData g).fiberDiscrete 0
local instance : IsZLattice ℝ L₀ := (ppavPeriodData g).fiberLattice 0
local instance (x : X) : AddCommGroup (E x) := inferInstanceAs (AddCommGroup (Fin 4→ℂ))
local instance (x : X) : Module ℂ (E x) := inferInstanceAs (Module ℂ (Fin 4→ℂ))
local instance (k : ℕ) : AddCommGroup (RawEndForm L₀ E k) := Pi.addCommGroup
local instance (k : ℕ) : Module ℂ (RawEndForm L₀ E k) := Pi.module _ _ _

private theorem ttEntryDescend_eval {k : ℕ} (F : ttForm g 10 10 k) (x : X) (a b : Fin 4)
    (v : Fin k→PV) :
    entryAlt L₀ E x a b (ttDescend hg F) (Quotient.out x) v=
      (ttA hg x (Quotient.out x)*ttEval F (Quotient.out x) v*ttB hg x (Quotient.out x)) a b := by
  have he := ttNativeAt_eval hg (ttDescend hg F) x (Quotient.out x) v
  rw [show Q (Quotient.out x)=x from Quotient.out_eq x,ttDescend_center] at he
  exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ=>M a b) he

private theorem ttEntry_sub {k : ℕ} (η ξ : RawEndForm L₀ E k) (x : X) (a b : Fin 4) :
    entryAlt L₀ E x a b (η-ξ)=entryAlt L₀ E x a b η-entryAlt L₀ E x a b ξ := by
  rw [sub_eq_add_neg,←neg_one_smul ℂ ξ,entryAlt_add,entryAlt_smul]
  funext y
  ext v
  change entryAlt L₀ E x a b η y v+(-1:ℂ)*entryAlt L₀ E x a b ξ y v=
    entryAlt L₀ E x a b η y v-entryAlt L₀ E x a b ξ y v
  ring

set_option maxHeartbeats 1200000 in
private theorem ttDescend_wedge11 (C D : ttSections A A 1)
    (hD : ttGA hg A 1 D=0) :
    wedge (ttDescend hg C.val) (ttDescend hg D.val)=ttDescend hg (ttWedge11 C.val D.val) := by
  apply ttNativeRaw_ext hg
  intro x a b
  let y := Quotient.out x
  have hy : Q y ∈ ppavBaseSet hg x := by
    rw [show Q y=x from Quotient.out_eq x]
    exact self_mem_ppavBaseSet hg x
  have htr : Q y ∈ (trivializationAt (Fin 4→ℂ) E x).baseSet := by
    rw [show Q y=x from Quotient.out_eq x]
    exact mem_baseSet_trivializationAt _ _ x
  ext v
  have hv : v=![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv,entryAlt_rawEndWedge L₀ E x a b _ _ _ htr,ContinuousAlternatingMap.sum_apply]
  have hEntry (F : ttForm g 10 10 1) (a b : Fin 4) (t : Fin 1→PV) : entryAlt L₀ E x a b (ttDescend hg F) y t=
      (ttA hg x y*ttEval F y t*ttB hg x y) a b := ttEntryDescend_eval hg F x a b t
  simp only [ttWedgeScalar_eval,hEntry]
  rw [ttEntryDescend_eval,ttWedge11_eval,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply]
  have hm (u w : PV) :
      (ttA hg x y*ttEval C.val y ![u]*ttB hg x y)*
      (ttA hg x y*ttEval D.val y ![w]*ttB hg x y)=
        ttA hg x y*(ttEval C.val y ![u]*ttEval D.val y ![w])*ttB hg x y := by
    have hd : ttB hg x y*ttA hg x y*ttEval D.val y ![w]=ttEval D.val y ![w] := by
      conv_lhs=>rw [←ttSection_kernel hg D hD y ![w],←Matrix.mul_assoc,ttBAP hg x y hy,
        ttSection_kernel hg D hD y ![w]]
    calc
      _=ttA hg x y*ttEval C.val y ![u]*(ttB hg x y*ttA hg x y*ttEval D.val y ![w])*ttB hg x y := by
        simp only [Matrix.mul_assoc]
      _=_ := by rw [hd]; simp only [Matrix.mul_assoc]
  change (∑ j : Fin 4, ((ttA hg x y*ttEval C.val y ![v 0]*ttB hg x y) a j*
      (ttA hg x y*ttEval D.val y ![v 1]*ttB hg x y) j b -
      (ttA hg x y*ttEval C.val y ![v 1]*ttB hg x y) a j*
      (ttA hg x y*ttEval D.val y ![v 0]*ttB hg x y) j b))=_
  rw [Finset.sum_sub_distrib,←Matrix.mul_apply,←Matrix.mul_apply,hm,hm]

private def ttNativeRetract₂ (F : ttTotal hg 1) : BundleEndPureForm L₀ E 0 2 :=
  ttDescendPure hg (ttRetract hg 1 F) (ttRetract_G_zero hg 1 F)

private theorem ttNativeRetract₂_val (F : ttTotal hg 1) :
    (ttNativeRetract₂ hg F).val=ttDescend hg (ttRetract hg 1 F).val :=
  ttDescendPure_val hg _ _

private theorem ttNativeRetract₂_lift (F : ttTotal hg 1) :
    ttLiftNative hg 2 (ttNativeRetract₂ hg F)=ttRetract hg 1 F :=
  by
  apply Subtype.ext
  rw [ttLiftNative_val,ttNativeRetract₂_val]
  let C := ttRetract hg 1 F
  exact ttLift_descend_raw hg C.val C.property.2.2
    (ttSection_kernel hg C (ttRetract_G_zero hg 1 F))
    (ttSection_right hg C (ttRetract_P_right hg 1 F))

private theorem ttLiftNative_injective (q : ℕ) : Function.Injective (ttLiftNative hg q) := by
  intro a b hab
  have h := congrArg Subtype.val hab
  rw [ttLiftNative_val,ttLiftNative_val] at h
  apply Subtype.ext
  have he := congrArg (ttDescend hg) h
  rw [ttDescend_lift,ttDescend_lift] at he
  exact he

private def ttNativeRetract₂LM : ttTotal hg 1→ₗ[ℂ]BundleEndPureForm L₀ E 0 2 where
  toFun := ttNativeRetract₂ hg
  map_add' F H := by
    apply ttLiftNative_injective hg 2
    rw [ttNativeRetract₂_lift,map_add (ttRetract hg 1),map_add (ttLiftNative hg 2),
      ttNativeRetract₂_lift,ttNativeRetract₂_lift]
  map_smul' c F := by
    apply ttLiftNative_injective hg 2
    rw [ttNativeRetract₂_lift,map_smul (ttRetract hg 1),map_smul (ttLiftNative hg 2),
      ttNativeRetract₂_lift,RingHom.id_apply]

private def ttRawRetract₂ : ttTotal hg 1→ₗ[ℂ]RawEndForm L₀ E 2 :=
  (BundleEndPureForm L₀ E 0 2).subtype.comp (ttNativeRetract₂LM hg)

private theorem ttRawRetract₂_apply (F : ttTotal hg 1) :
    ttRawRetract₂ hg F=ttDescend hg (ttRetract hg 1 F).val := ttNativeRetract₂_val hg F

private theorem ttRawRetract₂_boundary (u : ttTotal hg 0) :
    ∃ φ : BundleEndPureForm L₀ E 0 1, ttRawRetract₂ hg (ttTotalD hg 0 u)=d 0 1 φ := by
  let C := ttRetract hg 0 u
  refine ⟨ttDescendPure hg C (ttRetract_G_zero hg 0 u),?_⟩
  rw [ttDescendPure_D hg _ _ (ttRetract_P_right hg 0 u),ttRawRetract₂_apply,ttRetract_chain]

private theorem ttNativeAtProduct_homotopy (u v : PV) :
    ttRawRetract₂ hg (ttAtProductTotal hg u v)-
      wedge (ttProjectedAtNative hg u).val (ttProjectedAtNative hg v).val =
        d 0 1 (ttDescendPure hg (ttProductHomotopy hg u v) (ttProductHomotopy_G_zero hg u v)) := by
  let C := ttRetract hg 0 (ttAtTotal hg u)
  let D := ttRetract hg 0 (ttAtTotal hg v)
  rw [ttRawRetract₂_apply,ttDescendPure_D hg _ _ (ttProductHomotopy_right hg u v)]
  rw [ttProjectedAtNative_val,ttProjectedAtNative_val]
  change ttDescend hg (ttRetract hg 1 (ttAtProductTotal hg u v)).val-
    wedge (ttDescend hg C.val) (ttDescend hg D.val)=_
  rw [ttDescend_wedge11 hg C D (ttRetract_G_zero hg 0 _)]
  apply ttNativeRaw_ext hg
  intro x a b
  let y := Quotient.out x
  have hy : Q y ∈ ppavBaseSet hg x := by
    rw [show Q y=x from Quotient.out_eq x]
    exact self_mem_ppavBaseSet hg x
  ext w
  have hw : w=![w 0,w 1] := by funext j; fin_cases j <;> rfl
  rw [hw]
  rw [ttEntry_sub,Pi.sub_apply,ContinuousAlternatingMap.sub_apply,ttEntryDescend_eval,ttEntryDescend_eval,ttEntryDescend_eval]
  rw [←Matrix.sub_apply,←Matrix.sub_mul,←Matrix.mul_sub]
  change (ttA hg x y*(ttEval (ttRetract hg 1 (ttAtProductTotal hg u v)).val y ![w 0,w 1]-
      ttEval (ttWedge11 C.val D.val) y ![w 0,w 1])*ttB hg x y) a b=_
  rw [ttAtProduct_homotopy_eval]
  change _=(ttA hg x y*ttEval (ttRight (ttD (ttProductHomotopy hg u v).val) P) y ![w 0,w 1]*ttB hg x y) a b
  rw [ttEval_right]
  have hG : ttLeft (ttG hg) (ttD (ttProductHomotopy hg u v).val)=0 := by
    have h := congrArg (δ B A 1) (ttProductHomotopy_G_zero hg u v)
    rw [ttD_GA,map_zero] at h
    exact congrArg Subtype.val h
  have hp : P y*ttEval (ttD (ttProductHomotopy hg u v).val) y ![w 0,w 1]=
      ttEval (ttD (ttProductHomotopy hg u v).val) y ![w 0,w 1] := by
    have h := congrArg (fun F : ttForm g 6 10 2=>ttEval F y ![w 0,w 1]) hG
    rw [ttEval_left,ttEval_zero] at h
    exact ppavKerProj_mul_of_ker h
  rw [hp]

private theorem ttActualProduct_compare {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : d4WitnessCharts hg ι) (u v : PV) :
    ∃ φ : BundleEndPureForm L₀ E 0 1,
      wedge (ttActualAtNative hg c u).val (ttActualAtNative hg c v).val-
        ttRawRetract₂ hg (ttAtProductTotal hg u v)=d 0 1 φ := by
  obtain ⟨ξ,hξ⟩ := ttNativeAtWedge_change hg c u v
  refine ⟨ξ-ttDescendPure hg (ttProductHomotopy hg u v) (ttProductHomotopy_G_zero hg u v),?_⟩
  rw [map_sub,←hξ,←ttNativeAtProduct_homotopy]
  abel

end NativeProductAssembly

end
end TruthMines.Results.WeakSemiregularityObstruction
