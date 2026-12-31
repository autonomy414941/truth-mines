module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceMiddleRelation
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVThetaRelation

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVCentralRawForms
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceDetectorLinear
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVIncidenceIndependent48
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVMiddleCohomology

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativePullback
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




section CentralSymmetric
local notation "PV" => AbelianCover 3
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData 3)
local notation "A" => ppavCocycle10 (g:=3) le_rfl
local notation "B" => ppavCocycle6 (g:=3) le_rfl
local notation "δ" => ttDifferential
local notation "D" => ttTotalD (g:=3) le_rfl
local notation "Δ" => (-4*Complex.I:ℂ)
local notation "b₀" => ttNormalizedBasis
local notation "G" => ttG (g:=3) le_rfl
local notation "T" => ttTotal (g:=3) le_rfl

private theorem ttG_central_coordinate (v : PV) : G (d5ZCoordInv v)=ppavG0 v := by
  simp only [ttG,d5CoverProj_three,d5ZCoord_right_inv]

private theorem ttNativeMidRelation (C : Fin 3→Fin 3→Matrix (Fin 10) (Fin 10) ℂ)
    (h : ppavMidRelation C) : ∃ u : T 0,
    (D 0 u).1=0 ∧ ttRawExtract (D 0 u).2.1.val=(fun j _=>C (j 0) (j 1)) ∧ (D 0 u).2.2.1=0 := by
  obtain ⟨U,WA,WB,hUs,hUd,hU0,hUa,hUc,hAs,hAd,hBs,hBd,hA,hB⟩ := h
  have hUr : ttRawDeck A B (ttRawOf2 U) := (ttRawDeck_AB _).mpr (fun j v l=>hUd (j 0) (j 1) v l)
  have hAr : ttRawDeck A A (ttRawOf1 WA) := (ttRawDeck_AA _).mpr (fun j l v=>hAd (j 0) v l)
  have hBr : ttRawDeck B B (ttRawOf1 WB) := (ttRawDeck_BB _).mpr (fun j l v=>hBd (j 0) v l)
  let U₀ := ttRawSection2 A B U hUs ⟨hU0,hUa⟩ hUr
  let A₀ := ttRawSection1 A A WA hAs hAr
  let B₀ := ttRawSection1 B B WB hBs hBr
  let u : T 0 := (U₀,Δ • A₀,Δ • B₀,0)
  have hA₀ : ttRawExtract (δ A A 1 (Δ • A₀)).val=ttRawD (ttRawOf1 WA) := by
    rw [map_smul]
    change ttRawExtract (Δ • ttD A₀.val)=_
    rw [ttRawExtract_D_eq A₀.val A₀.property.1,ttRawSection1_extract]
  have hB₀ : ttRawExtract (δ B B 1 (Δ • B₀)).val=ttRawD (ttRawOf1 WB) := by
    rw [map_smul]
    change ttRawExtract (Δ • ttD B₀.val)=_
    rw [ttRawExtract_D_eq B₀.val B₀.property.1,ttRawSection1_extract]
  refine ⟨u,ttRawSection2_closed A B U hUs ⟨hU0,hUa⟩ hUr hUc,?_,?_⟩
  · change ttRawExtract (δ A A 1 (Δ • A₀)+ttSign 2 • ttAG (g:=3) le_rfl A 2 U₀).val=_
    change ttRawExtract ((δ A A 1 (Δ • A₀)).val+ttSign 2 • (ttAG (g:=3) le_rfl A 2 U₀).val)=_
    rw [show ttSign 2=1 by norm_num [ttSign],one_smul,show ttRawExtract
      ((δ A A 1 (Δ • A₀)).val+(ttAG (g:=3) le_rfl A 2 U₀).val)=
        ttRawExtract (δ A A 1 (Δ • A₀)).val+ttRawExtract (ttAG (g:=3) le_rfl A 2 U₀).val from
      (ttRawExtractLM 10 10 2).map_add _ _,hA₀]
    funext j v
    change ttRawD (ttRawOf1 WA) j v+ttEval (ttRight U₀.val G) (d5ZCoordInv v) (b₀ ∘ j)=_
    rw [ttRawD_of1,ttEval_right,ttG_central_coordinate]
    change _+ttRawExtract U₀.val j v*ppavG0 v=_
    rw [ttRawSection2_extract]
    exact hA (j 0) (j 1) v
  · apply Subtype.ext
    apply ttRawExtract_injective _ _ ((D 0 u).2.2.1.property.2.1) ((0:ttSections B B 2).property.2.1)
    change ttRawExtract ((δ B B 1 (Δ • B₀)).val+ttSign 2 • (ttGA (g:=3) le_rfl B 2 U₀).val)=ttRawExtract 0
    rw [show ttSign 2=1 by norm_num [ttSign],one_smul,show ttRawExtract
      ((δ B B 1 (Δ • B₀)).val+(ttGA (g:=3) le_rfl B 2 U₀).val)=
        ttRawExtract (δ B B 1 (Δ • B₀)).val+ttRawExtract (ttGA (g:=3) le_rfl B 2 U₀).val from
      (ttRawExtractLM 6 6 2).map_add _ _,hB₀,show ttRawExtract (0:ttForm 3 6 6 2)=0 from (ttRawExtractLM 6 6 2).map_zero]
    funext j v
    change ttRawD (ttRawOf1 WB) j v+ttEval (ttLeft G U₀.val) (d5ZCoordInv v) (b₀ ∘ j)=_
    rw [ttRawD_of1,ttEval_left,ttG_central_coordinate]
    change _+ppavG0 v*ttRawExtract U₀.val j v=_
    rw [ttRawSection2_extract]
    exact hB (j 0) (j 1) v

private def ttSymTotal {g : ℕ} (hg : 3≤g) (x y : AbelianCover g) : ttTotal hg 1 :=
  ttMixedTotal hg (ttThetaContraction hg x) (ttTheta_contraction_pure hg x) y+
    ttMixedTotal hg (ttThetaContraction hg y) (ttTheta_contraction_pure hg y) x

private theorem ttSymTotal_closed {g : ℕ} (hg : 3≤g) (x y : AbelianCover g) :
    ttTotalD hg 1 (ttSymTotal hg x y)=0 := by
  unfold ttSymTotal
  rw [map_add,ttMixedTotal_closed,ttMixedTotal_closed,add_zero]

private theorem ttZ_basis (a b : Fin 3) : ppavCoordZ (g:=3) le_rfl a (b₀ b)=if a=b then 1 else 0 := by
  rw [ppavCoordZ_apply,ttNormalizedBasis_apply,d5CoverProj_three,d5ZCoord_right_inv]
  simp [Pi.single_apply,eq_comm]

private theorem ttTheta_basis (a b : Fin 3) : ttThetaContraction (g:=3) le_rfl (b₀ a) ![b₀ b]=
    -(Complex.I)/4*(if a=b then 1 else 0) := by
  unfold ttThetaContraction
  simp only [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,ttAntiCoord_eval,ttZ_basis]
  by_cases h:a=b
  · subst b
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  · have hs : ∀ i : Fin 3,(-(Complex.I)/4*(if i=a then 1 else 0:ℂ))*(starRingEnd ℂ) (if i=b then 1 else 0)=0 := by
      intro i; by_cases hi:i=a <;> simp [hi,h,eq_comm]
    rw [Finset.sum_congr rfl (fun i _=>hs i),Finset.sum_const_zero,if_neg h,mul_zero]

private theorem ttUntwisted_basis (n : Fin 6) (a b : Fin 3) : ttUntwistedContraction (g:=3) le_rfl n (b₀ a) ![b₀ b]=
    Complex.I/2*d5BlockScale n*(if d5ProbeDir n=a then 1 else 0)*(if d5ProbeDir n=b then 1 else 0) := by
  rw [ttUntwisted_eval,ttZ_basis,ttZ_basis]
  split <;> simp

private theorem ttSymTotal_B_zero (a b : Fin 3) : (ttSymTotal (g:=3) le_rfl (b₀ a) (b₀ b)).2.2.1=0 := by
  apply Subtype.ext
  apply ttForm_ext
  intro z v
  have hv : v=![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv]
  change ttEval (ttWedge11 (ttScalar 6 (ttThetaContraction le_rfl (b₀ a))) (ttAtB le_rfl (b₀ b))+
    ttWedge11 (ttScalar 6 (ttThetaContraction le_rfl (b₀ b))) (ttAtB le_rfl (b₀ a))) z ![v 0,v 1]=ttEval 0 z ![v 0,v 1]
  simp only [ttEval_add,ttWedge11_eval,ttScalar_eval,ttAtB_diag_eval,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,smul_smul,ttEval_zero]
  rw [mul_comm (ttThetaContraction le_rfl (b₀ b) ![v 0]),mul_comm (ttThetaContraction le_rfl (b₀ b) ![v 1])]
  abel

set_option maxHeartbeats 2400000 in
private theorem ttSymTotal_A_extract (a b : Fin 3) (h : a≠b) :
    ttRawExtract (ttSymTotal (g:=3) le_rfl (b₀ a) (b₀ b)).2.1.val=
      fun j _=>(1/8:ℂ) • (ppavMidWedge a b (j 0) (j 1) • ppavMidGlobalTarget a b) := by
  funext j z
  change ttEval (ttWedge11 (ttScalar 10 (ttThetaContraction le_rfl (b₀ a))) (ttAtA le_rfl (b₀ b))+
    ttWedge11 (ttScalar 10 (ttThetaContraction le_rfl (b₀ b))) (ttAtA le_rfl (b₀ a))) (d5ZCoordInv z) (b₀ ∘ j)=_
  have he : b₀ ∘ j=![b₀ (j 0),b₀ (j 1)] := by funext i; fin_cases i <;> rfl
  rw [he]
  simp only [ttEval_add,ttWedge11_eval,ttScalar_eval,ttAtA_diag_eval,Matrix.smul_mul,Matrix.one_mul,
    ttTheta_basis,ttUntwisted_basis]
  ext i k
  by_cases hk:i=k
  · subst k
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply_eq,
      ppavMidGlobalTarget,ppavMidWedge]
    generalize hj0 : j 0=c
    generalize hj1 : j 1=d
    generalize hlabel : d5ProbeDir (d5BlockLabel i)=e
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;>
      simp_all <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.diagonal_apply_ne _ hk,
      smul_zero,zero_add,sub_zero,ppavMidGlobalTarget]


private theorem ttSymTotal_A_self_zero (a : Fin 3) : (ttSymTotal (g:=3) le_rfl (b₀ a) (b₀ a)).2.1=0 := by
  apply Subtype.ext
  apply ttRawExtract_injective _ _ ((ttSymTotal (g:=3) le_rfl (b₀ a) (b₀ a)).2.1.property.2.1)
    ((0:ttSections A A 2).property.2.1)
  funext j z
  change ttEval (ttWedge11 (ttScalar 10 (ttThetaContraction le_rfl (b₀ a))) (ttAtA le_rfl (b₀ a))+
    ttWedge11 (ttScalar 10 (ttThetaContraction le_rfl (b₀ a))) (ttAtA le_rfl (b₀ a))) (d5ZCoordInv z) (b₀ ∘ j)=ttEval 0 (d5ZCoordInv z) (b₀ ∘ j)
  have he : b₀ ∘ j=![b₀ (j 0),b₀ (j 1)] := by funext i; fin_cases i <;> rfl
  rw [he]
  simp only [ttEval_add,ttWedge11_eval,ttScalar_eval,ttAtA_diag_eval,Matrix.smul_mul,Matrix.one_mul,
    ttTheta_basis,ttUntwisted_basis,ttEval_zero]
  ext i k
  by_cases hk:i=k
  · subst k
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply_eq,Matrix.zero_apply]
    generalize hj0 : j 0=c
    generalize hj1 : j 1=d
    generalize hlabel : d5ProbeDir (d5BlockLabel i)=e
    fin_cases a <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> simp_all <;> ring
  · simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.diagonal_apply_ne _ hk,smul_zero,sub_zero,add_zero,Matrix.zero_apply]

private theorem ttSymTotal_middle_remove (a b : Fin 3) :
    ∃ u : T 0, ∃ V : ttSections B A 1, δ B A 1 V=0 ∧
      ttSymTotal (g:=3) le_rfl (b₀ a) (b₀ b)=D 0 u+(0,0,0,V) := by
  let F := ttSymTotal (g:=3) le_rfl (b₀ a) (b₀ b)
  have hF := ttSymTotal_closed (g:=3) le_rfl (b₀ a) (b₀ b)
  have hU : F.1=0 := by change (0:ttSections A B 3)+0=0; rw [add_zero]
  have hB : F.2.2.1=0 := ttSymTotal_B_zero a b
  have he : ∃ u : T 0, (D 0 u).1=F.1 ∧ (D 0 u).2.1=F.2.1 ∧ (D 0 u).2.2.1=F.2.2.1 := by
    by_cases hab:a=b
    · subst b
      refine ⟨0,?_,?_,?_⟩ <;> rw [map_zero]
      · exact hU.symm
      · exact (ttSymTotal_A_self_zero a).symm
      · exact hB.symm
    · obtain ⟨u,hu,hC,hE⟩ := ttNativeMidRelation _ (ppavMidSymmetric_relation a b hab)
      refine ⟨(1/8:ℂ) • u,?_,?_,?_⟩
      · rw [map_smul,Prod.smul_fst,hu,smul_zero,hU]
      · rw [map_smul]
        apply Subtype.ext
        apply ttRawExtract_injective _ _ (((1/8:ℂ) • D 0 u).2.1.property.2.1) F.2.1.property.2.1
        change ttRawExtract ((1/8:ℂ) • (D 0 u).2.1.val)=ttRawExtract F.2.1.val
        rw [show ttRawExtract ((1/8:ℂ) • (D 0 u).2.1.val)=(1/8:ℂ) • ttRawExtract (D 0 u).2.1.val from
          (ttRawExtractLM 10 10 2).map_smul _ _,hC,ttSymTotal_A_extract a b hab]
        rfl
      · rw [map_smul,Prod.smul_snd,Prod.smul_snd,Prod.smul_fst,hE,smul_zero,hB]
  obtain ⟨u,hu,hC,hE⟩ := he
  let V := F.2.2.2-(D 0 u).2.2.2
  have hsum : F=D 0 u+(0,0,0,V) := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change F.1=(D 0 u).1+0; rw [hu,add_zero]
    · change F.2.1=(D 0 u).2.1+0; rw [hC,add_zero]
    · change F.2.2.1=(D 0 u).2.2.1+0; rw [hE,add_zero]
    · change F.2.2.2=(D 0 u).2.2.2+V; unfold V; abel
  have h := congrArg (D 1) hsum
  rw [hF,map_add,ttTotalD_squared,zero_add] at h
  have hv := congrArg (fun f : T 2=>f.2.2.2) h.symm
  change δ B A 1 V+ttSign 2 • (ttGA (g:=3) le_rfl A 2 0-ttAG (g:=3) le_rfl B 2 0)=0 at hv
  rw [map_zero,map_zero,ttSec_sub_self,smul_zero,add_zero] at hv
  exact ⟨u,V,hv,hsum⟩

end CentralSymmetric
end
end TruthMines.Results.WeakSemiregularityObstruction
