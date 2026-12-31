module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVAtiyahComparison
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





section ProductHomotopy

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

private theorem ttSmoothMap_mul {m n p : ℕ}
    (C : HolomorphicCocycle L₀ (Fin m)) (D : HolomorphicCocycle L₀ (Fin n))
    (E : HolomorphicCocycle L₀ (Fin p))
    {M : PV→Matrix (Fin m) (Fin n) ℂ} {N : PV→Matrix (Fin n) (Fin p) ℂ}
    (hM : ttSmoothMap C D M) (hN : ttSmoothMap D E N) :
    ttSmoothMap C E (fun z=>M z*N z) := by
  refine ⟨?_,?_⟩
  · intro a b
    change ContDiff ℝ ∞ (fun z=>∑ j : Fin n,M z a j*N z j b)
    exact ContDiff.sum (fun j _=>(hM.1 a j).mul (hN.1 j b))
  · intro y l
    rw [Matrix.mul_assoc,hN.2,←Matrix.mul_assoc,hM.2,Matrix.mul_assoc]

private def ttGradRSection : ttSections A B 1 :=
  δ A B 0 (ttZeroSection A B R (ttR_map hg))

private theorem ttGradRSection_val : (ttGradRSection hg).val=S := by
  exact ttD_AsZero R (fun a b=>((ttR_map hg).1 a b).differentiable (by simp))

private def ttProductHomotopyF (x : PV) : ttSections A A 1 :=
  ttRightLM A B A (ttAtV_smoothMap hg x) 1 (ttGradRSection hg)-
    ttPA hg A 1 (ttAtSectionA hg x)

private theorem ttProductHomotopyF_val (x : PV) :
    (ttProductHomotopyF hg x).val=ttRight S (ttAtV hg x)-ttLeft P (ttAtA hg x) := by
  unfold ttProductHomotopyF
  change ttRight (ttGradRSection hg).val (ttAtV hg x)-ttLeft P (ttAtA hg x)=_
  rw [ttGradRSection_val]

private def ttProductHomotopyW (y : PV) : PV→Matrix (Fin 10) (Fin 10) ℂ :=
  fun z=>R z*ttAtV hg y z

private theorem ttProductHomotopyW_map (y : PV) :
    ttSmoothMap A A (ttProductHomotopyW hg y) :=
  ttSmoothMap_mul A B A (ttR_map hg) (ttAtV_smoothMap hg y)

private def ttProductHomotopy (x y : PV) : ttSections A A 1 :=
  ttAP hg A 1 (ttRightLM A A A (ttProductHomotopyW_map hg y) 1 (ttProductHomotopyF hg x))

private theorem ttProductHomotopy_val (x y : PV) :
    (ttProductHomotopy hg x y).val=
      ttRight (ttRight (ttProductHomotopyF hg x).val (ttProductHomotopyW hg y)) P := rfl

private theorem ttProductHomotopy_G_zero (x y : PV) :
    ttGA hg A 1 (ttProductHomotopy hg x y)=0 := by
  apply Subtype.ext
  apply ttForm_ext
  intro z v
  change ttEval (ttLeft G (ttProductHomotopy hg x y).val) z v=_
  rw [ttEval_left,ttProductHomotopy_val,ttEval_right,ttEval_right,
    ttProductHomotopyF_val,ttEval_sub,ttEval_right,ttEval_left]
  have hS := congrArg (fun F : ttForm g 6 6 1=>ttEval F z v) (ttGrad_R_kernel hg)
  rw [ttEval_left,ttEval_zero] at hS
  change G z*((ttEval S z v*ttAtV hg x z-P z*ttEval (ttAtA hg x) z v)*
    ttProductHomotopyW hg y z*P z)=0
  simp only [←Matrix.mul_assoc,Matrix.mul_sub,hS,ttPG,Matrix.zero_mul,sub_self]


private theorem ttProductHomotopy_right (x y : PV) :
    ttAP hg A 1 (ttProductHomotopy hg x y)=ttProductHomotopy hg x y :=
  ttAP_idem hg A 1 _

private theorem ttProductHomotopyF_D (x : PV) :
    ttD (ttProductHomotopyF hg x).val =
      -(ttWedge11 S (ttGrad (ttAtV hg x))) -
        ttWedge11 (ttGrad P) (ttAtA hg x) := by
  have hS : ttD S=0 := ttGrad_closed R (ttR_map hg).1
  have hC : ttD (ttAtA hg x)=0 := congrArg Subtype.val (ttAtA_closed hg x)
  have hf := congrArg Subtype.val (ttSec_map_sub (δ A A 1)
    (ttRightLM A B A (ttAtV_smoothMap hg x) 1 (ttGradRSection hg))
    (ttPA hg A 1 (ttAtSectionA hg x)))
  change ttD (ttProductHomotopyF hg x).val =
    ttD (ttRight (ttGradRSection hg).val (ttAtV hg x))-
      ttD (ttLeft P (ttAtA hg x)) at hf
  have hFS : ∀ a b, Differentiable ℝ (fun z=>S z a b) := by
    rw [←ttGradRSection_val]
    exact fun a b=>((ttGradRSection hg).property.1 a b).differentiable (by simp)
  rw [hf,ttGradRSection_val,
    ttD_right_smooth _ _ hFS
      (fun a b=>((ttAtV_smoothMap hg x).1 a b).differentiable (by simp)),
    ttD_left_smooth _ _ (fun a b=>((ttP_map hg).1 a b).differentiable (by simp))
      (fun a b=>((ttAtA_good hg x).1 a b).differentiable (by simp)),
    hS,hC]
  apply ttForm_ext
  intro z v
  simp only [ttEval_sub,ttEval_add,ttEval_right,ttEval_left,ttEval_zero,Matrix.zero_mul,
    Matrix.mul_zero,zero_sub,add_zero]
  rfl

private theorem ttProductHomotopyW_grad (y : PV) :
    ttGrad (ttProductHomotopyW hg y)=ttRight S (ttAtV hg y)+ttLeft R (ttGrad (ttAtV hg y)) :=
  ttGrad_mul R (ttAtV hg y) (fun a b=>((ttR_map hg).1 a b).differentiable (by simp))
    (fun a b=>((ttAtV_smoothMap hg y).1 a b).differentiable (by simp))



private theorem ttProductRetraction_matrix_compact {m n : ℕ}
    (P₀ : Matrix (Fin m) (Fin m) ℂ) (G₀ : Matrix (Fin n) (Fin m) ℂ)
    (R₀ s t : Matrix (Fin m) (Fin n) ℂ) (c d h k : Matrix (Fin m) (Fin m) ℂ)
    (e f e' f' : Matrix (Fin n) (Fin n) ℂ) (v w : Matrix (Fin n) (Fin m) ℂ)
    (hP : P₀*P₀=P₀) (hRG : R₀*G₀=1-P₀) (hGR : G₀*R₀=1)
    (hGP : G₀*P₀=0) (hs : P₀*s=s) (ht : P₀*t=t) :
    P₀*((-(s*(G₀*d-f*G₀)-t*(G₀*c-e*G₀))-((-s*G₀)*d-(-t*G₀)*c))*(R₀*w) -
      ((s*v-P₀*c)*(t*w+R₀*(G₀*k-f'*G₀))-(t*v-P₀*d)*(s*w+R₀*(G₀*h-e'*G₀))))*P₀ =
    P₀*(c*k-d*h)*P₀+(s*(f*w-v*k)-t*(e*w-v*h))*P₀ -
      ((P₀*c*P₀-s*v*P₀)*(P₀*k*P₀-t*w*P₀)-
       (P₀*d*P₀-t*v*P₀)*(P₀*h*P₀-s*w*P₀)) := by
  rw [←ttProductRetraction_matrix P₀ G₀ R₀ s t c d h k e f e' f' v w hP hRG hGR hGP hs ht]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  abel

private theorem ttProductHomotopy_D_projected (x y z u v : PV) :
    P z*ttEval (ttD (ttProductHomotopy hg x y).val) z ![u,v]*P z=
      P z*(ttEval (ttD (ttProductHomotopyF hg x).val) z ![u,v]*ttProductHomotopyW hg y z-
        (ttEval (ttProductHomotopyF hg x).val z ![u]*ttEval (ttGrad (ttProductHomotopyW hg y)) z ![v]-
         ttEval (ttProductHomotopyF hg x).val z ![v]*ttEval (ttGrad (ttProductHomotopyW hg y)) z ![u]))*P z := by
  have hF (a b) : Differentiable ℝ (fun z=>(ttProductHomotopyF hg x).val z a b) :=
    ((ttProductHomotopyF hg x).property.1 a b).differentiable (by simp)
  have hW (a b) : Differentiable ℝ (fun z=>ttProductHomotopyW hg y z a b) :=
    ((ttProductHomotopyW_map hg y).1 a b).differentiable (by simp)
  have hP (a b) : Differentiable ℝ (fun z=>P z a b) :=
    ((ttP_map hg).1 a b).differentiable (by simp)
  have hFW (a b) : Differentiable ℝ (fun z=>ttRight (ttProductHomotopyF hg x).val (ttProductHomotopyW hg y) z a b) :=
    ((ttRight_good A A A (ttProductHomotopyW_map hg y) (ttProductHomotopyF hg x).property).1 a b).differentiable (by simp)
  rw [ttProductHomotopy_val,ttD_right_smooth _ _ hFW hP,ttD_right_smooth _ _ hF hW,
    ttEval_sub,ttEval_right,ttEval_sub,ttEval_right,ttWedge11_eval,ttWedge11_eval,
    ttEval_right,ttEval_right]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,
    ttGrad_P_project,ttPP,Matrix.mul_zero,sub_zero]

private theorem ttAtProductV_eval (x y z u : PV) :
    ttEval (ttAtProductV hg x y).val z ![u]=
      ttEval (ttAtB hg x) z ![u]*ttAtV hg y z-
        ttAtV hg x z*ttEval (ttAtA hg y) z ![u] := by
  change ttEval (ttRight (ttAtB hg x) (ttAtV hg y)-
    ttLeft (ttAtV hg x) (ttAtA hg y)) z ![u]=_
  rw [ttEval_sub,ttEval_right,ttEval_left]

private theorem ttEval_neg {m n k : ℕ} (F : ttForm g m n k) (z : PV) (v : Fin k→PV) :
    ttEval (-F) z v= -ttEval F z v := by ext a b; rfl

set_option maxHeartbeats 700000 in
private theorem ttAtProduct_homotopy_eval (x y z u v : PV) :
    ttEval (ttRetract hg 1 (ttAtProductTotal hg x y)).val z ![u,v] -
      ttEval (ttWedge11 (ttRetract hg 0 (ttAtTotal hg x)).val
        (ttRetract hg 0 (ttAtTotal hg y)).val) z ![u,v] =
      P z*ttEval (ttD (ttProductHomotopy hg x y).val) z ![u,v]*P z := by
  rw [ttProductHomotopy_D_projected,ttProductHomotopyF_D,ttProductHomotopyW_grad,
    ttAtProjected_two,ttWedge11_eval,ttWedge11_eval,ttWedge11_eval,
    ttAtProjected_one,ttAtProjected_one,ttAtProjected_one,ttAtProjected_one,
    ttAtProductV_eval,ttAtProductV_eval,
    ttProductHomotopyF_val]
  -- Expand only evaluations. Use exact cocycle and projector identities before
  -- applying the checked rectangular matrix calculation.
  simp only [ttEval_add,ttEval_sub,ttEval_right,ttEval_left,ttWedge11_eval,
    ttEval_neg,ttAtV_grad,ttGrad_P,ttProductHomotopyW]
  symm
  have hh := ttProductRetraction_matrix_compact (P z) (G z) (R z)
    (ttEval S z ![u]) (ttEval S z ![v])
    (ttEval (ttAtA hg x) z ![u]) (ttEval (ttAtA hg x) z ![v])
    (ttEval (ttAtA hg y) z ![u]) (ttEval (ttAtA hg y) z ![v])
    (ttEval (ttAtB hg x) z ![u]) (ttEval (ttAtB hg x) z ![v])
    (ttEval (ttAtB hg y) z ![u]) (ttEval (ttAtB hg y) z ![v])
    (ttAtV hg x z) (ttAtV hg y z) (ttPP hg z)
    (by rw [ttP_eq]; abel) (ttRS hg z) (ttPG hg z)
    (ttGrad_R_project hg z ![u]) (ttGrad_R_project hg z ![v])
  simpa only [Matrix.neg_mul] using hh

end ProductHomotopy

end
end TruthMines.Results.WeakSemiregularityObstruction
