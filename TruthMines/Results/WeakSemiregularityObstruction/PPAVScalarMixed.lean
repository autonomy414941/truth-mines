module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVProductHomotopy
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





section ScalarMixedTotal

variable {g : ℕ} (hg : 3≤g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "A" => ppavCocycle10 hg
local notation "B" => ppavCocycle6 hg
local notation "G" => ttG hg
local notation "P" => ttP hg
local notation "R" => ttR hg
local notation "S" => ttGrad R
local notation "δ" => ttDifferential

private def ttScalar (m : ℕ) {k : ℕ} (β : Alt k PV) : ttForm g m m k :=
  fun _=>Matrix.diagonal (fun _=>β)

private theorem ttScalar_eval {m k : ℕ} (β : Alt k PV) (y : PV) (v : Fin k→PV) :
    ttEval (ttScalar m β) y v=β v • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  ext a b
  by_cases h:a=b <;> simp [ttEval,ttScalar,Matrix.diagonal_apply,h]

private theorem ttScalar_good {m k : ℕ} (C : HolomorphicCocycle L₀ (Fin m)) (β : Alt k PV)
    (hβ : K β=weight k 0 • β) : ttGood C C (ttScalar m β) := by
  refine ⟨?_,?_,?_⟩
  · intro a b
    exact contDiff_const
  · intro y a b
    by_cases h:a=b <;> simp [ttScalar,Matrix.diagonal_apply,h,hβ]
    ext v
    change (0:ℂ)=weight k 0*0
    rw [mul_zero]
  · intro y l v
    rw [ttScalar_eval,ttScalar_eval,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]

private def ttScalarSection {m k : ℕ} (C : HolomorphicCocycle L₀ (Fin m)) (β : Alt k PV)
    (hβ : K β=weight k 0 • β) : ttSections C C k :=
  ⟨ttScalar m β,ttScalar_good C β hβ⟩

private theorem ttScalar_D {m k : ℕ} (β : Alt k PV) : ttD (ttScalar m β)=0 := by
  funext y a b
  unfold ttD ttScalar chartDbar
  simp [fderiv_const,DerivativeTypes.minusPart]
  ext v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]

private theorem ttScalar_section_closed {m k : ℕ} (C : HolomorphicCocycle L₀ (Fin m))
    (β : Alt k PV) (hβ : K β=weight k 0 • β) : δ C C k (ttScalarSection C β hβ)=0 := by
  apply Subtype.ext
  exact ttScalar_D β

private def ttScalarTotal (β : Alt 2 PV) (hβ : K β=weight 2 0 • β) : ttTotal hg 1 :=
  (0,ttScalarSection A β hβ,ttScalarSection B β hβ,0)

private theorem ttScalarTotal_closed (β : Alt 2 PV) (hβ : K β=weight 2 0 • β) :
    ttTotalD hg 1 (ttScalarTotal hg β hβ)=0 := by
  refine Prod.ext (map_zero _) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change δ A A 2 (ttScalarSection A β hβ)+ttSign 3 • ttAG hg A 3 0=0
    rw [ttScalar_section_closed,map_zero,smul_zero,add_zero]
  · change δ B B 2 (ttScalarSection B β hβ)+ttSign 3 • ttGA hg B 3 0=0
    rw [ttScalar_section_closed,map_zero,smul_zero,add_zero]
  · change δ B A 1 0+ttSign 2 • (ttGA hg A 2 (ttScalarSection A β hβ)-
      ttAG hg B 2 (ttScalarSection B β hβ))=0
    have he : ttGA hg A 2 (ttScalarSection A β hβ)=ttAG hg B 2 (ttScalarSection B β hβ) := by
      apply Subtype.ext
      apply ttForm_ext
      intro y v
      change ttEval (ttLeft G (ttScalar 10 β)) y v=ttEval (ttRight (ttScalar 6 β) G) y v
      rw [ttEval_left,ttEval_right,ttScalar_eval,ttScalar_eval,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_one,Matrix.one_mul]
    rw [he,ttSec_sub_self,smul_zero,map_zero,add_zero]

private def ttMixedA (β : Alt 1 PV) (hβ : K β=weight 1 0 • β) (u : PV) : ttSections A A 2 :=
  ⟨ttWedge11 (ttScalar 10 β) (ttAtA hg u),ttWedge11_good A A A (ttScalar_good A β hβ) (ttAtA_good hg u)⟩

private def ttMixedB (β : Alt 1 PV) (hβ : K β=weight 1 0 • β) (u : PV) : ttSections B B 2 :=
  ⟨ttWedge11 (ttScalar 6 β) (ttAtB hg u),ttWedge11_good B B B (ttScalar_good B β hβ) (ttAtB_good hg u)⟩

private def ttMixedV (β : Alt 1 PV) (hβ : K β=weight 1 0 • β) (u : PV) : ttSections B A 1 :=
  ttRightLM B B A (ttAtV_smoothMap hg u) 1 (ttScalarSection B β hβ)

private def ttMixedTotal (β : Alt 1 PV) (hβ : K β=weight 1 0 • β) (u : PV) : ttTotal hg 1 :=
  (0,ttMixedA hg β hβ u,ttMixedB hg β hβ u,ttMixedV hg β hβ u)

private theorem ttMixedA_closed (β : Alt 1 PV) (hβ : K β=weight 1 0 • β) (u : PV) :
    δ A A 2 (ttMixedA hg β hβ u)=0 := by
  apply Subtype.ext
  exact ttWedge11_D_zero (ttScalar_good A β hβ).1 (ttScalar_good A β hβ).2.1
    (ttAtA_good hg u).1 (ttAtA_good hg u).2.1 (ttScalar_D β)
    (congrArg Subtype.val (ttAtA_closed hg u))

private theorem ttMixedB_closed (β : Alt 1 PV) (hβ : K β=weight 1 0 • β) (u : PV) :
    δ B B 2 (ttMixedB hg β hβ u)=0 := by
  apply Subtype.ext
  exact ttWedge11_D_zero (ttScalar_good B β hβ).1 (ttScalar_good B β hβ).2.1
    (ttAtB_good hg u).1 (ttAtB_good hg u).2.1 (ttScalar_D β)
    (congrArg Subtype.val (ttAtB_closed hg u))

private theorem ttMixedV_differential (β : Alt 1 PV) (hβ : K β=weight 1 0 • β) (u : PV) :
    δ B A 1 (ttMixedV hg β hβ u)=ttAG hg B 2 (ttMixedB hg β hβ u)-
      ttGA hg A 2 (ttMixedA hg β hβ u) := by
  apply Subtype.ext
  change ttD (ttRight (ttScalar 6 β) (ttAtV hg u))=
    ttRight (ttWedge11 (ttScalar 6 β) (ttAtB hg u)) G-
      ttLeft G (ttWedge11 (ttScalar 10 β) (ttAtA hg u))
  have hs : ∀ a b, Differentiable ℝ (fun y=>ttScalar 6 β y a b) :=
    fun a b=>((ttScalar_good B β hβ).1 a b).differentiable (by simp)
  rw [ttD_right_smooth _ _ hs
    (fun a b=>((ttAtV_smoothMap hg u).1 a b).differentiable (by simp)),ttScalar_D,ttAtV_grad]
  apply ttForm_ext
  intro y v
  have hv : v=![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv,ttEval_sub,ttEval_right,ttEval_zero,Matrix.zero_mul,zero_sub,ttWedge11_eval,
    ttEval_sub,ttEval_sub,ttEval_left,ttEval_right,ttEval_left,ttEval_right,ttEval_sub,ttEval_right,
    ttEval_left,ttWedge11_eval,ttWedge11_eval,ttScalar_eval,ttScalar_eval,ttScalar_eval,ttScalar_eval]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_sub,Matrix.sub_mul,
    smul_sub,Matrix.mul_assoc]
  abel

private theorem ttMixedTotal_closed (β : Alt 1 PV) (hβ : K β=weight 1 0 • β) (u : PV) :
    ttTotalD hg 1 (ttMixedTotal hg β hβ u)=0 := by
  refine Prod.ext (map_zero _) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change δ A A 2 (ttMixedA hg β hβ u)+ttSign 3 • ttAG hg A 3 0=0
    rw [ttMixedA_closed,map_zero,smul_zero,add_zero]
  · change δ B B 2 (ttMixedB hg β hβ u)+ttSign 3 • ttGA hg B 3 0=0
    rw [ttMixedB_closed,map_zero,smul_zero,add_zero]
  · change δ B A 1 (ttMixedV hg β hβ u)+ttSign 2 • (ttGA hg A 2 (ttMixedA hg β hβ u)-
      ttAG hg B 2 (ttMixedB hg β hβ u))=0
    rw [ttMixedV_differential,show ttSign 2=1 by norm_num [ttSign],one_smul]
    abel

private theorem ttMixedProjected_two (β : Alt 1 PV) (hβ : K β=weight 1 0 • β)
    (x y u v : PV) :
    ttEval (ttRetract hg 1 (ttMixedTotal hg β hβ x)).val y ![u,v]=
      β ![u] • ttEval (ttRetract hg 0 (ttAtTotal hg x)).val y ![v]-
      β ![v] • ttEval (ttRetract hg 0 (ttAtTotal hg x)).val y ![u] := by
  have hR (a b) : Differentiable ℝ (fun y=>R y a b) := ((ttR_map hg).1 a b).differentiable (by simp)
  rw [ttRetract_raw]
  change ttEval (ttRight (ttLeft P ((ttMixedA hg β hβ x).val+ttSign 2 •
    ttD (ttLeft R (ttMixedV hg β hβ x).val))) P) y ![u,v]=_
  rw [ttD_left_smooth _ _ hR (fun a b=>((ttMixedV hg β hβ x).property.1 a b).differentiable (by simp)),
    show ttSign 2=1 by norm_num [ttSign],one_smul,
    ttEval_right,ttEval_left,ttEval_add,ttEval_add,ttEval_left]
  change P y*(ttEval (ttWedge11 (ttScalar 10 β) (ttAtA hg x)) y ![u,v]+
    (ttEval (ttWedge11 S (ttMixedV hg β hβ x).val) y ![u,v]+R y*ttEval (ttD (ttMixedV hg β hβ x).val) y ![u,v]))*P y=_
  have hs : P y*ttEval (ttWedge11 S (ttMixedV hg β hβ x).val) y ![u,v]=
      ttEval (ttWedge11 S (ttMixedV hg β hβ x).val) y ![u,v] := by
    rw [ttWedge11_eval,Matrix.mul_sub,←Matrix.mul_assoc,ttGrad_R_project,
      ←Matrix.mul_assoc,ttGrad_R_project]
  rw [Matrix.mul_add,Matrix.mul_add,←Matrix.mul_assoc (P y) (R y),ttPR,Matrix.zero_mul,add_zero,hs,Matrix.add_mul,
    ttAtProjected_one,ttAtProjected_one,ttWedge11_eval,ttWedge11_eval]
  change P y*(ttEval (ttScalar 10 β) y ![u]*ttEval (ttAtA hg x) y ![v]-
    ttEval (ttScalar 10 β) y ![v]*ttEval (ttAtA hg x) y ![u])*P y+
    (ttEval S y ![u]*ttEval (ttRight (ttScalar 6 β) (ttAtV hg x)) y ![v]-
      ttEval S y ![v]*ttEval (ttRight (ttScalar 6 β) (ttAtV hg x)) y ![u])*P y=_
  rw [ttEval_right,ttEval_right,ttScalar_eval,ttScalar_eval,ttScalar_eval,ttScalar_eval]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_sub,
    Matrix.sub_mul,smul_sub,Matrix.mul_assoc]
  abel

private theorem ttScalarProjected (β : Alt 2 PV) (hβ : K β=weight 2 0 • β)
    (y : PV) (v : Fin 2→PV) :
    ttEval (ttRetract hg 1 (ttScalarTotal hg β hβ)).val y v=β v • P y := by
  have he : ttRetract hg 1 (ttScalarTotal hg β hβ)=
      ttAP hg A 2 (ttPA hg A 2 (ttScalarSection A β hβ)) := by
    change ttAP hg A 2 (ttPA hg A 2 (ttScalarSection A β hβ+ttSign 2 •
      δ A A 1 (ttRA hg A 1 0)))=_
    simp only [map_zero,smul_zero,add_zero]
  rw [he]
  change ttEval (ttRight (ttLeft P (ttScalar 10 β)) P) y v=_
  rw [ttEval_right,ttEval_left,ttScalar_eval,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,ttPP]

end ScalarMixedTotal

end
end TruthMines.Results.WeakSemiregularityObstruction
