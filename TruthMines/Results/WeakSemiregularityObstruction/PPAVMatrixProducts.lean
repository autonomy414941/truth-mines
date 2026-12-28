module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTwoTermComplex

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVNativeMatrixBridge
import TruthMines.Core.Geometry.Hodge.ComplexTori.DeRhamAveraging

import all TruthMines.Results.WeakSemiregularityObstruction.ThetaKernelSimplicity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVWeakSemiregularity
import all TruthMines.Results.WeakSemiregularityObstruction.PPAVSecondOrderObstruction

namespace TruthMines.Results.WeakSemiregularityObstruction

open Bundle Set Filter Complex TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodge.Spectral
open TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann
open scoped BigOperators ContDiff Manifold Matrix Topology DirectSum TensorProduct ExteriorAlgebra
noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000



section ActualBidegreeProducts

variable {g m n p r : ℕ}
local notation "PV" => AbelianCover g

private def ttWedge11 (F : ttForm g m n 1) (H : ttForm g n p 1) : ttForm g m p 2 :=
  fun y a b => ∑ j : Fin n, wedgeCovector (F y a j) (H y j b)

private theorem ttWedge11_eval (F : ttForm g m n 1) (H : ttForm g n p 1)
    (y u v : PV) :
    ttEval (ttWedge11 F H) y ![u,v] =
      ttEval F y ![u]*ttEval H y ![v]-ttEval F y ![v]*ttEval H y ![u] := by
  have he (a b : Alt 1 PV) : wedgeCovector a b ![u,v] =
      a ![u]*b ![v]-a ![v]*b ![u] := by
    have h := wedgeCovector_one_eval a b (![u,v] : Fin 2→PV)
    simpa [Fin.sum_univ_two,Function.comp_def,sub_eq_add_neg,Fin.succAbove,
      Fin.predAbove] using h
  ext a b
  simp only [ttEval,ttWedge11,Matrix.mul_apply,Matrix.sub_apply,
    ContinuousAlternatingMap.sum_apply,he,Finset.sum_sub_distrib]

private theorem ttWedge11_left (A : PV→Matrix (Fin m) (Fin n) ℂ)
    (F : ttForm g n p 1) (H : ttForm g p r 1) :
    ttWedge11 (ttLeft A F) H=ttLeft A (ttWedge11 F H) := by
  apply ttForm_ext
  intro y v
  have hv : v=![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv,ttWedge11_eval,ttEval_left,ttEval_left,ttEval_left,ttWedge11_eval,Matrix.mul_sub]
  simp only [Matrix.mul_assoc]

private theorem ttWedge11_mid (F : ttForm g m n 1)
    (A : PV→Matrix (Fin n) (Fin p) ℂ) (H : ttForm g p r 1) :
    ttWedge11 (ttRight F A) H=ttWedge11 F (ttLeft A H) := by
  apply ttForm_ext
  intro y v
  have hv : v=![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv,ttWedge11_eval,ttWedge11_eval,ttEval_right,ttEval_right,ttEval_left,ttEval_left]
  simp only [Matrix.mul_assoc]

private theorem ttWedge11_right (F : ttForm g m n 1)
    (H : ttForm g n p 1) (A : PV→Matrix (Fin p) (Fin r) ℂ) :
    ttWedge11 F (ttRight H A)=ttRight (ttWedge11 F H) A := by
  apply ttForm_ext
  intro y v
  have hv : v=![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv,ttWedge11_eval,ttEval_right,ttEval_right,ttEval_right,ttWedge11_eval,Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

private def ttGrad (A : PV→Matrix (Fin m) (Fin n) ℂ) : ttForm g m n 1 :=
  fun y a b => WeightedBundleCharts.oneCovector
    (DerivativeTypes.minusPart (fderiv ℝ (fun z=>A z a b) y))

private theorem ttGrad_eval (A : PV→Matrix (Fin m) (Fin n) ℂ)
    (y u : PV) (a : Fin m) (b : Fin n) :
    ttEval (ttGrad A) y ![u] a b =
      DerivativeTypes.minusPart (fderiv ℝ (fun z=>A z a b) y) u := rfl

private theorem ttGrad_holo (A : PV→Matrix (Fin m) (Fin n) ℂ)
    (h : ∀ a b, Differentiable ℂ (fun y=>A y a b)) : ttGrad A=0 := by
  funext y a b
  ext v
  have h' := (h a b y).hasFDerivAt.restrictScalars ℝ
  unfold ttGrad
  change DerivativeTypes.minusPart (fderiv ℝ (fun z=>A z a b) y) (v 0)=0
  rw [h'.fderiv]
  simp [DerivativeTypes.minusPart,Complex.I_mul_I,mul_assoc]

private theorem ttGrad_add (A B : PV→Matrix (Fin m) (Fin n) ℂ)
    (ha : ∀ a b, Differentiable ℝ (fun y=>A y a b))
    (hb : ∀ a b, Differentiable ℝ (fun y=>B y a b)) :
    ttGrad (A+B)=ttGrad A+ttGrad B := by
  funext y a b
  ext v
  change DerivativeTypes.minusPart (fderiv ℝ (fun z=>A z a b+B z a b) y) (v 0)=_
  rw [fderiv_add (ha a b y) (hb a b y)]
  simp [ttGrad,DerivativeTypes.minusPart,smul_add]
  abel

private theorem ttGrad_mul (A : PV→Matrix (Fin m) (Fin n) ℂ)
    (B : PV→Matrix (Fin n) (Fin p) ℂ)
    (ha : ∀ a b, Differentiable ℝ (fun y=>A y a b))
    (hb : ∀ a b, Differentiable ℝ (fun y=>B y a b)) :
    ttGrad (fun y=>A y*B y)=ttRight (ttGrad A) B+ttLeft A (ttGrad B) := by
  funext y a b
  ext v
  have hD : fderiv ℝ (fun z=>(A z*B z) a b) y =
      ∑ j : Fin n, fderiv ℝ (fun z=>A z a j*B z j b) y := by
    simp only [Matrix.mul_apply]
    exact fderiv_fun_sum (fun j _ => (ha a j y).mul (hb j b y))
  rw [ttGrad]
  change DerivativeTypes.minusPart (fderiv ℝ (fun z=>(A z*B z) a b) y) (v 0)=_
  rw [hD]
  simp only [ttGrad,ttLeft,ttRight,Pi.add_apply,Matrix.add_apply,
    ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply,smul_eq_mul,DerivativeTypes.minusPart,
    ContinuousLinearMap.comp_apply,Slots.J_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_mul (ha a j y) (hb j b y)]
  simp
  ring

private theorem ttD_left_smooth (A : PV→Matrix (Fin m) (Fin n) ℂ)
    (F : ttForm g n p 1) (ha : ∀ a b, Differentiable ℝ (fun y=>A y a b))
    (hf : ∀ a b, Differentiable ℝ (fun y=>F y a b)) :
    ttD (ttLeft A F)=ttWedge11 (ttGrad A) F+ttLeft A (ttD F) := by
  funext y a b
  ext v
  have hv : v=![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv]
  unfold ttD ttLeft
  rw [chartDbar_finset_sum _ _ (fun j _=>(ha a j y).smul (hf j b y))]
  simp only [ttLeft,ttWedge11,Pi.add_apply,Matrix.add_apply,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sum_apply,Finset.sum_add_distrib]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [chartDbar_one_apply]
  have he : fderiv ℝ (fun z=>A z a j • F z j b) y =
      A y a j • fderiv ℝ (fun z=>F z j b) y +
        (fderiv ℝ (fun z=>A z a j) y).smulRight (F y j b) :=
    fderiv_fun_smul (ha a j y) (hf j b y)
  rw [he]
  have hw := wedgeCovector_one_eval (ttGrad A y a j) (F y j b) (![v 0,v 1]:Fin 2→PV)
  simp only [Fin.sum_univ_two,Function.comp_def] at hw
  simp [ttGrad,DerivativeTypes.minusPart,smul_add,smul_smul,chartDbar_one_apply,
    hw,smul_eq_mul,Finset.sum_add_distrib]
  ring

private theorem ttD_right_smooth (F : ttForm g m n 1)
    (A : PV→Matrix (Fin n) (Fin p) ℂ)
    (hf : ∀ a b, Differentiable ℝ (fun y=>F y a b))
    (ha : ∀ a b, Differentiable ℝ (fun y=>A y a b)) :
    ttD (ttRight F A)=ttRight (ttD F) A-ttWedge11 F (ttGrad A) := by
  funext y a b
  ext v
  have hv : v=![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv]
  unfold ttD ttRight
  rw [chartDbar_finset_sum _ _ (fun j _=>(ha j b y).smul (hf a j y))]
  simp only [ttRight,ttWedge11,Pi.sub_apply,Matrix.sub_apply,ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.sum_apply]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [chartDbar_one_apply]
  have he : fderiv ℝ (fun z=>A z j b • F z a j) y =
      A y j b • fderiv ℝ (fun z=>F z a j) y +
        (fderiv ℝ (fun z=>A z j b) y).smulRight (F y a j) :=
    fderiv_fun_smul (ha j b y) (hf a j y)
  rw [he]
  have hw := wedgeCovector_one_eval (F y a j) (ttGrad A y j b) (![v 0,v 1]:Fin 2→PV)
  simp only [Fin.sum_univ_two,Function.comp_def] at hw
  simp [ttGrad,DerivativeTypes.minusPart,smul_add,smul_smul,chartDbar_one_apply,
    hw,smul_eq_mul]
  ring

private theorem ttWedge11_add_left (F G : ttForm g m n 1) (H : ttForm g n p 1) :
    ttWedge11 (F+G) H=ttWedge11 F H+ttWedge11 G H := by
  apply ttForm_ext
  intro y v
  have hv : v=![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv,ttEval_add,ttWedge11_eval,ttWedge11_eval,ttWedge11_eval,ttEval_add,ttEval_add,
    Matrix.add_mul,Matrix.add_mul]
  abel

private theorem ttWedge11_add_right (F : ttForm g m n 1) (G H : ttForm g n p 1) :
    ttWedge11 F (G+H)=ttWedge11 F G+ttWedge11 F H := by
  apply ttForm_ext
  intro y v
  have hv : v=![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv,ttEval_add,ttWedge11_eval,ttWedge11_eval,ttWedge11_eval,ttEval_add,ttEval_add,
    Matrix.mul_add,Matrix.mul_add]
  abel

private theorem ttWedge11_smul_left (c : ℂ) (F : ttForm g m n 1) (H : ttForm g n p 1) :
    ttWedge11 (c • F) H=c • ttWedge11 F H := by
  apply ttForm_ext
  intro y v
  have hv : v=![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv,ttWedge11_eval,ttEval_smul,ttEval_smul,ttEval_smul,ttWedge11_eval,
    Matrix.smul_mul,Matrix.smul_mul,smul_sub]

private theorem ttWedge11_smul_right (c : ℂ) (F : ttForm g m n 1) (H : ttForm g n p 1) :
    ttWedge11 F (c • H)=c • ttWedge11 F H := by
  apply ttForm_ext
  intro y v
  have hv : v=![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv,ttWedge11_eval,ttEval_smul,ttEval_smul,ttEval_smul,ttWedge11_eval,
    Matrix.mul_smul,Matrix.mul_smul,smul_sub]

private theorem ttWedge11_sub_left (F G : ttForm g m n 1) (H : ttForm g n p 1) :
    ttWedge11 (F-G) H=ttWedge11 F H-ttWedge11 G H := by
  rw [sub_eq_add_neg,←neg_one_smul ℂ G,ttWedge11_add_left,ttWedge11_smul_left,
    neg_one_smul,sub_eq_add_neg]

private theorem ttWedge11_sub_right (F : ttForm g m n 1) (G H : ttForm g n p 1) :
    ttWedge11 F (G-H)=ttWedge11 F G-ttWedge11 F H := by
  rw [sub_eq_add_neg,←neg_one_smul ℂ H,ttWedge11_add_right,ttWedge11_smul_right,
    neg_one_smul,sub_eq_add_neg]

private theorem ttWedge11_good
    (A : HolomorphicCocycle (ppavPeriodData g).L₀ (Fin m))
    (B : HolomorphicCocycle (ppavPeriodData g).L₀ (Fin n))
    (C : HolomorphicCocycle (ppavPeriodData g).L₀ (Fin p))
    {F : ttForm g m n 1} {H : ttForm g n p 1}
    (hF : ttGood A B F) (hH : ttGood B C H) :
    ttGood A C (ttWedge11 F H) := by
  refine ⟨?_,?_,?_⟩
  · intro a b
    exact ContDiff.sum (fun j _=> (contDiff_wedgeCovector 1 1).comp
      ((hF.1 a j).prodMk (hH.1 j b)))
  · intro y a b
    unfold ttWedge11
    rw [map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact Semiregularity.Forms.Filtered.wedge_eigen (hF.2.1 y a j) (hH.2.1 y j b)
  · intro y l v
    have hv : v=![v 0,v 1] := by funext j; fin_cases j <;> rfl
    rw [hv,ttWedge11_eval,ttWedge11_eval,Matrix.sub_mul,Matrix.mul_sub]
    simp only [Matrix.mul_assoc,hH.2.2,←Matrix.mul_assoc _ (B.J l y),hF.2.2,Matrix.mul_assoc]

private theorem ttWedge11_D_zero
    {F : ttForm g m n 1} {H : ttForm g n p 1}
    (hF : ∀ a b, ContDiff ℝ ∞ (fun y=>F y a b)) (hpF : ttPure F)
    (hH : ∀ a b, ContDiff ℝ ∞ (fun y=>H y a b)) (hpH : ttPure H)
    (hDF : ttD F=0) (hDH : ttD H=0) : ttD (ttWedge11 F H)=0 := by
  funext y a b
  unfold ttD ttWedge11
  rw [chartDbar_finset_sum _ _ (fun j _=>
    ((contDiff_wedgeCovector 1 1).comp ((hF a j).prodMk (hH j b))).differentiableAt (by simp))]
  apply Finset.sum_eq_zero
  intro j _
  rw [chartDbar_wedge _ _ isOpen_univ (Set.mem_univ y) (Nat.zero_le _) (Nat.zero_le _)
    (hF a j).contDiffOn (hH j b).contDiffOn (fun z=>hpF z a j) (fun z=>hpH z j b)]
  have hf0 : chartDbar (fun z=>F z a j) y=0 := congrArg (fun M : ttForm g m n 2=>M y a j) hDF
  have hh0 : chartDbar (fun z=>H z j b) y=0 := congrArg (fun M : ttForm g n p 2=>M y j b) hDH
  rw [hf0,hh0]
  ext u
  simp [wedgeCovector,wedgeAlt,altDomCongr]

end ActualBidegreeProducts


section ZeroCovectors

variable {g m n : ℕ}
local notation "PV" => AbelianCover g
local notation "L₀" => PolarizedPeriodData.L₀ (ppavPeriodData g)

/-- Degree zero in the actual continuous alternating-form complex. -/
private def ttAltZeroLM : ℂ→ₗ[ℂ] Alt 0 PV where
  toFun c := ContinuousAlternatingMap.constOfIsEmpty ℝ PV (Fin 0) c
  map_add' a b := by ext v; rfl
  map_smul' a b := by ext v; rfl

private def ttAltZeroCLM : ℂ→L[ℂ] Alt 0 PV :=
  ttAltZeroLM.toContinuousLinearMap

private def ttAsZero (M : PV→Matrix (Fin m) (Fin n) ℂ) : ttForm g m n 0 :=
  fun y a b=>ttAltZeroCLM (M y a b)

private theorem ttAsZero_eval (M : PV→Matrix (Fin m) (Fin n) ℂ)
    (y : PV) (v : Fin 0→PV) : ttEval (ttAsZero M) y v=M y := rfl

private theorem ttAsZero_pure (M : PV→Matrix (Fin m) (Fin n) ℂ) : ttPure (ttAsZero M) := by
  intro y a b
  apply (hodgeWeight_iff_rotationCharacter _ 0).2
  intro v t
  change M y a b=Complex.exp (t • weight 0 0)*M y a b
  simp [weight]

private theorem ttAsZero_smooth (M : PV→Matrix (Fin m) (Fin n) ℂ)
    (h : ∀ a b, ContDiff ℝ ∞ (fun y=>M y a b)) :
    ∀ a b, ContDiff ℝ ∞ (fun y=>ttAsZero M y a b) := by
  intro a b
  exact (ttAltZeroCLM.restrictScalars ℝ).contDiff.comp (h a b)

private theorem ttD_AsZero (M : PV→Matrix (Fin m) (Fin n) ℂ)
    (h : ∀ a b, Differentiable ℝ (fun y=>M y a b)) :
    ttD (ttAsZero M)=ttGrad M := by
  funext y a b
  ext v
  let L := ttAltZeroCLM (g:=g)
  have hd := ((L.restrictScalars ℝ).hasFDerivAt.comp y (h a b y).hasFDerivAt).fderiv
  have hF : fderiv ℝ (fun z=>ttAsZero M z a b) y =
      (L.restrictScalars ℝ).comp (fderiv ℝ (fun z=>M z a b) y) := hd
  unfold ttD chartDbar
  rw [hF]
  simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_one,
    Fin.val_zero,pow_zero,one_smul,DerivativeTypes.minusPart,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars',Slots.J_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.add_apply]
  rfl

private theorem ttGrad_closed (M : PV→Matrix (Fin m) (Fin n) ℂ)
    (h : ∀ a b, ContDiff ℝ ∞ (fun y=>M y a b)) : ttD (ttGrad M)=0 := by
  have hd : ttD (ttAsZero M)=ttGrad M := ttD_AsZero M (fun a b=>(h a b).differentiable (by simp))
  rw [←hd]
  funext y a b
  exact chartDbar_squared _ isOpen_univ (Set.mem_univ y) (Nat.zero_le _)
    (ttAsZero_smooth M h a b).contDiffOn (fun z=>ttAsZero_pure M z a b)

private def ttZeroSection (C : HolomorphicCocycle L₀ (Fin m))
    (B : HolomorphicCocycle L₀ (Fin n))
    (M : PV→Matrix (Fin m) (Fin n) ℂ) (h : ttSmoothMap C B M) : ttSections C B 0 :=
  ⟨ttAsZero M,ttAsZero_smooth M h.1,ttAsZero_pure M,by
    intro y l v
    rw [ttAsZero_eval,ttAsZero_eval]
    exact h.2 y l⟩

end ZeroCovectors

end
end TruthMines.Results.WeakSemiregularityObstruction
