module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAmbientAtiyah
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVMatrixProducts
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeExtComparison
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTwoTermComplex
import all TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.ChernTraceGluing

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
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false


section ActualAtiyahProducts

variable {g : ℕ} (hg : 3 ≤ g)
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)
local notation "A" => ppavCocycle10 hg
local notation "B" => ppavCocycle6 hg
local notation "G" => ttG hg
local notation "R" => ttR hg
local notation "P" => ttP hg
local notation "δ" => ttDifferential
local notation "S" => ttGrad R

private theorem ttRS (y : PV) : G y*R y=1 :=
  ppavG0_mul_rightInv (ppavCoverProj g hg y)

private theorem ttPG (y : PV) : G y*P y=0 :=
  ppavG0_mul_kerProj (ppavCoverProj g hg y)

private theorem ttPR (y : PV) : P y*R y=0 :=
  ppavKerProj_mul_rightInv (ppavCoverProj g hg y)

private theorem ttP_eq (y : PV) : P y=1-R y*G y := rfl

private theorem ttPP (y : PV) : P y*P y=P y :=
  ppavKerProj_mul_of_ker (ttPG hg y)

private theorem ttGrad_const {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℂ) :
    ttGrad (fun _ : PV=>C)=0 := by
  funext y a b
  ext v
  change DerivativeTypes.minusPart (fderiv ℝ (fun _ : PV=>C a b) y) (v 0)=0
  simp [DerivativeTypes.minusPart]

private theorem ttGrad_P :
    ttGrad P= -ttRight S G := by
  have he : P=(fun _ : PV => (1 : Matrix (Fin 10) (Fin 10) ℂ))-
      (fun y=>R y*G y) := by funext y; exact ttP_eq hg y
  have hR (a b) : Differentiable ℝ (fun y=>R y a b) :=
    ((ttR_map hg).1 a b).differentiable (by simp)
  have hG (a b) : Differentiable ℝ (fun y=>G y a b) :=
    ((ttG_map hg).1 a b).differentiable (by simp)
  have hRG (a b) : Differentiable ℝ (fun y=>(R y*G y) a b) := by
    change Differentiable ℝ (fun y=>∑ j : Fin 6,R y a j*G y j b)
    exact Differentiable.fun_sum (u:=Finset.univ) (fun j _=>(hR a j).mul (hG j b))
  have hI : ∀ a b : Fin 10,Differentiable ℝ (fun _ : PV=>(1:Matrix (Fin 10) (Fin 10) ℂ) a b) :=
    fun _ _=>differentiable_const _
  rw [he,ttGrad_sub (fun _ : PV=>(1:Matrix (Fin 10) (Fin 10) ℂ)) (fun y=>R y*G y) hI hRG,ttGrad_const,
    ttGrad_mul _ _ hR hG,ttGrad_holo _ (fun a b=>(ttG_holo hg a b).differentiable (by simp))]
  apply ttForm_ext
  intro y v
  rw [ttEval_sub,ttEval_add,ttEval_zero,ttEval_left,ttEval_zero,ttEval_right]
  change _= -ttEval (ttRight S G) y v
  rw [ttEval_right,Matrix.mul_zero,add_zero,zero_sub]

private theorem ttGrad_R_kernel : ttLeft G S=0 := by
  have hR (a b) : Differentiable ℝ (fun y=>R y a b) :=
    ((ttR_map hg).1 a b).differentiable (by simp)
  have hG (a b) : Differentiable ℝ (fun y=>G y a b) :=
    ((ttG_map hg).1 a b).differentiable (by simp)
  have he : (fun y=>G y*R y)=(fun _ : PV=>(1 : Matrix (Fin 6) (Fin 6) ℂ)) :=
    funext (ttRS hg)
  have h := ttGrad_mul G R hG hR
  rw [he,ttGrad_const,ttGrad_holo G (fun a b=>(ttG_holo hg a b).differentiable (by simp))] at h
  apply ttForm_ext
  intro y u
  have hh := congrArg (fun F : ttForm g 6 6 1=>ttEval F y u) h
  rw [ttEval_zero,ttEval_add,ttEval_right,ttEval_zero,Matrix.zero_mul,zero_add] at hh
  rw [ttEval_zero]
  exact hh.symm

private theorem ttGrad_R_project (y : PV) (v : Fin 1→PV) :
    P y*ttEval S y v=ttEval S y v := by
  have h := congrArg (fun F : ttForm g 6 6 1=>ttEval F y v) (ttGrad_R_kernel hg)
  rw [ttEval_left,ttEval_zero] at h
  exact ppavKerProj_mul_of_ker h

private theorem ttGrad_P_project (y : PV) (v : Fin 1→PV) :
    ttEval (ttGrad P) y v*P y=0 := by
  rw [ttGrad_P,show ttEval (-ttRight S G) y v= -ttEval (ttRight S G) y v by
    ext a b; rfl,ttEval_right,Matrix.neg_mul,Matrix.mul_assoc,ttPG,Matrix.mul_zero,neg_zero]

private def ttAtV (x : PV) : PV→Matrix (Fin 6) (Fin 10) ℂ :=
  fun y=>ttν • ttCovariantG hg x y

private theorem ttAtV_smoothMap (x : PV) : ttSmoothMap B A (ttAtV hg x) :=
  ⟨fun a b=>(ttCovariantG_smooth hg x a b).const_smul ttν,
    fun y l=>by
      unfold ttAtV
      rw [Matrix.smul_mul,Matrix.mul_smul,ttCovariantG_deck]⟩

private theorem ttAtV_grad (x : PV) :
    ttGrad (ttAtV hg x)=ttLeft G (ttAtA hg x)-ttRight (ttAtB hg x) G := by
  have h := congrArg Subtype.val (ttAtV_differential hg x)
  change ttD (ttAsZero (ttAtV hg x))=
    ttLeft G (ttAtA hg x)-ttRight (ttAtB hg x) G at h
  rw [ttD_AsZero (ttAtV hg x) (fun a b=>((ttAtV_smoothMap hg x).1 a b).differentiable (by simp))] at h
  exact h

private def ttAtProductA (x y : PV) : ttSections A A 2 :=
  ⟨ttWedge11 (ttAtA hg x) (ttAtA hg y),ttWedge11_good A A A (ttAtA_good hg x) (ttAtA_good hg y)⟩

private def ttAtProductB (x y : PV) : ttSections B B 2 :=
  ⟨ttWedge11 (ttAtB hg x) (ttAtB hg y),ttWedge11_good B B B (ttAtB_good hg x) (ttAtB_good hg y)⟩

private def ttAtProductV (x y : PV) : ttSections B A 1 :=
  (ttRightLM B B A (ttAtV_smoothMap hg y) 1 (ttAtSectionB hg x))-
    (ttLeftLM B A A (ttAtV_smoothMap hg x) 1 (ttAtSectionA hg y))

private def ttAtProductTotal (x y : PV) : ttTotal hg 1 :=
  (0,ttAtProductA hg x y,ttAtProductB hg x y,ttAtProductV hg x y)

private theorem ttAtProductA_closed (x y : PV) : δ A A 2 (ttAtProductA hg x y)=0 := by
  apply Subtype.ext
  exact ttWedge11_D_zero (ttAtA_good hg x).1 (ttAtA_good hg x).2.1
    (ttAtA_good hg y).1 (ttAtA_good hg y).2.1
    (congrArg Subtype.val (ttAtA_closed hg x)) (congrArg Subtype.val (ttAtA_closed hg y))

private theorem ttAtProductB_closed (x y : PV) : δ B B 2 (ttAtProductB hg x y)=0 := by
  apply Subtype.ext
  exact ttWedge11_D_zero (ttAtB_good hg x).1 (ttAtB_good hg x).2.1
    (ttAtB_good hg y).1 (ttAtB_good hg y).2.1
    (congrArg Subtype.val (ttAtB_closed hg x)) (congrArg Subtype.val (ttAtB_closed hg y))

private theorem ttAtProductV_differential (x y : PV) :
    δ B A 1 (ttAtProductV hg x y)=
      ttAG hg B 2 (ttAtProductB hg x y)-ttGA hg A 2 (ttAtProductA hg x y) := by
  unfold ttAtProductV
  rw [ttSec_map_sub]
  apply Subtype.ext
  change ttD (ttRight (ttAtB hg x) (ttAtV hg y))-
    ttD (ttLeft (ttAtV hg x) (ttAtA hg y)) =
    ttRight (ttWedge11 (ttAtB hg x) (ttAtB hg y)) G-
      ttLeft G (ttWedge11 (ttAtA hg x) (ttAtA hg y))
  rw [ttD_right_smooth _ _ (fun a b=>((ttAtB_good hg x).1 a b).differentiable (by simp))
      (fun a b=>((ttAtV_smoothMap hg y).1 a b).differentiable (by simp)),
    ttD_left_smooth _ _ (fun a b=>((ttAtV_smoothMap hg x).1 a b).differentiable (by simp))
      (fun a b=>((ttAtA_good hg y).1 a b).differentiable (by simp)),
    show ttD (ttAtB hg x)=0 from congrArg Subtype.val (ttAtB_closed hg x),
    show ttD (ttAtA hg y)=0 from congrArg Subtype.val (ttAtA_closed hg y),
    ttAtV_grad,ttAtV_grad,
    ttWedge11_sub_left,ttWedge11_sub_right,
    ←ttWedge11_mid,ttWedge11_right,ttWedge11_left]
  apply ttForm_ext
  intro z v
  simp only [ttEval_add,ttEval_sub,ttEval_left,ttEval_right,ttEval_zero,
    Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_sub]
  abel

private theorem ttAtProduct_closed (x y : PV) : ttTotalD hg 1 (ttAtProductTotal hg x y)=0 := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact map_zero _
  · change δ A A 2 (ttAtProductA hg x y)+ttSign 3 • ttAG hg A 3 0=0
    rw [ttAtProductA_closed,map_zero,smul_zero,add_zero]
  · change δ B B 2 (ttAtProductB hg x y)+ttSign 3 • ttGA hg B 3 0=0
    rw [ttAtProductB_closed,map_zero,smul_zero,add_zero]
  · change δ B A 1 (ttAtProductV hg x y)+ttSign 2 •
      (ttGA hg A 2 (ttAtProductA hg x y)-ttAG hg B 2 (ttAtProductB hg x y))=0
    rw [ttAtProductV_differential,show ttSign 2=1 by norm_num [ttSign],one_smul]
    abel

end ActualAtiyahProducts

section ActualRetractionFormula

variable {g : ℕ} (hg : 3 ≤ g)
local notation "PV" => AbelianCover g
local notation "A" => ppavCocycle10 hg
local notation "B" => ppavCocycle6 hg
local notation "G" => ttG hg
local notation "R" => ttR hg
local notation "P" => ttP hg
local notation "δ" => ttDifferential
local notation "S" => ttGrad R

private theorem ttRetract_raw (n : ℕ) (F : ttTotal hg n) :
    (ttRetract hg n F).val=ttRight (ttLeft P (F.2.1.val+ttSign (n+1) •
      ttD (ttLeft R F.2.2.2.val))) P := rfl

private theorem ttAtTotalC_val (x : PV) : (ttAtTotal hg x).2.1.val=ttAtA hg x := rfl
private theorem ttAtTotalV_val (x : PV) : (ttAtTotal hg x).2.2.2.val=ttAsZero (ttAtV hg x) := rfl
private theorem ttProductTotalC_val (x y : PV) : (ttAtProductTotal hg x y).2.1.val=
    ttWedge11 (ttAtA hg x) (ttAtA hg y) := rfl
private theorem ttProductTotalV_val (x y : PV) : (ttAtProductTotal hg x y).2.2.2.val=
    (ttAtProductV hg x y).val := rfl

private theorem ttAtProjected_one (x z u : PV) :
    ttEval (ttRetract hg 0 (ttAtTotal hg x)).val z ![u] =
      P z*ttEval (ttAtA hg x) z ![u]*P z-ttEval S z ![u]*ttAtV hg x z*P z := by
  have hr : ttLeft R (ttAsZero (ttAtV hg x)) = ttAsZero (fun y=>R y*ttAtV hg x y) := by
    apply ttForm_ext
    intro y v
    rw [ttEval_left,ttAsZero_eval,ttAsZero_eval]
  have hR (a b) : Differentiable ℝ (fun y=>R y a b) :=
    ((ttR_map hg).1 a b).differentiable (by simp)
  have hV (a b) : Differentiable ℝ (fun y=>ttAtV hg x y a b) :=
    ((ttAtV_smoothMap hg x).1 a b).differentiable (by simp)
  have hRV (a b) : Differentiable ℝ (fun y=>(R y*ttAtV hg x y) a b) := by
    change Differentiable ℝ (fun y=>∑ j : Fin 6,R y a j*ttAtV hg x y j b)
    exact Differentiable.fun_sum (u:=Finset.univ) (fun j _=>(hR a j).mul (hV j b))
  rw [ttRetract_raw,ttAtTotalC_val,ttAtTotalV_val,hr,
    ttD_AsZero (fun y=>R y*ttAtV hg x y) hRV,ttGrad_mul _ _ hR hV,
    show ttSign (0+1)= -1 by norm_num [ttSign]]
  rw [ttEval_right,ttEval_left,ttEval_add,ttEval_smul,ttEval_add,ttEval_right,ttEval_left]
  rw [neg_one_smul,←sub_eq_add_neg]
  rw [Matrix.mul_sub,Matrix.mul_add,←Matrix.mul_assoc (P z) (ttEval S z ![u]),
    ttGrad_R_project,←Matrix.mul_assoc (P z) (R z),ttPR,Matrix.zero_mul,add_zero,Matrix.sub_mul]


private theorem ttAtProjected_two (x y z u v : PV) :
    ttEval (ttRetract hg 1 (ttAtProductTotal hg x y)).val z ![u,v] =
      P z*ttEval (ttWedge11 (ttAtA hg x) (ttAtA hg y)) z ![u,v]*P z+
      ttEval (ttWedge11 S (ttAtProductV hg x y).val) z ![u,v]*P z := by
  have hR (a b) : Differentiable ℝ (fun y=>R y a b) :=
    ((ttR_map hg).1 a b).differentiable (by simp)
  rw [ttRetract_raw,ttProductTotalC_val,ttProductTotalV_val,
    ttD_left_smooth _ _ hR (fun a b=>((ttAtProductV hg x y).property.1 a b).differentiable (by simp)),
    show ttSign 2=1 by norm_num [ttSign],one_smul,
    ttEval_right,ttEval_left,ttEval_add,ttEval_add,ttEval_left]
  change P z*(ttEval (ttWedge11 (ttAtA hg x) (ttAtA hg y)) z ![u,v]+
    (ttEval (ttWedge11 S (ttAtProductV hg x y).val) z ![u,v]+R z*ttEval (ttD (ttAtProductV hg x y).val) z ![u,v]))*P z=_
  have hs : P z*ttEval (ttWedge11 S (ttAtProductV hg x y).val) z ![u,v]=
      ttEval (ttWedge11 S (ttAtProductV hg x y).val) z ![u,v] := by
    rw [ttWedge11_eval,Matrix.mul_sub,←Matrix.mul_assoc,ttGrad_R_project,
      ←Matrix.mul_assoc,ttGrad_R_project]
  rw [Matrix.mul_add,Matrix.mul_add,←Matrix.mul_assoc (P z) (R z),ttPR,Matrix.zero_mul,add_zero,hs,Matrix.add_mul]

end ActualRetractionFormula

end
end TruthMines.Results.WeakSemiregularityObstruction
