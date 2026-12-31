module

import all TruthMines.Results.WeakSemiregularityObstruction.PPAVTwoTermComplex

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


section ActualBidegreeProducts

variable {g m n p r : ℕ}
local notation "PV" => AbelianCover g

private def ttWedge11 (F : ttForm g m n 1) (H : ttForm g n p 1) : ttForm g m p 2 :=
  fun y a b => ∑ j : Fin n, wedgeCovector (F y a j) (H y j b)

private theorem ttWedgeScalar_eval (a b : Alt 1 PV) (u v : PV) :
    wedgeCovector a b ![u,v] = a ![u]*b ![v]-a ![v]*b ![u] := by
  have h := wedgeCovector_one_eval a b (![u,v] : Fin 2→PV)
  rw [Fin.sum_univ_two] at h
  have hId : (![u,v] : Fin 2→PV) ∘ finCongr (Nat.add_comm 1 1)=![u,v] := by
    funext i; fin_cases i <;> rfl
  have h0 : (![u,v] : Fin 2→PV) ∘ (0:Fin 2).succAbove=![v] := by
    funext i; fin_cases i; rfl
  have h1 : (![u,v] : Fin 2→PV) ∘ (1:Fin 2).succAbove=![u] := by
    funext i; fin_cases i; rfl
  have hU : (fun _ : Fin 1 => u)=![u] := by funext i; fin_cases i; rfl
  have hV : (fun _ : Fin 1 => v)=![v] := by funext i; fin_cases i; rfl
  erw [hId,h0,h1] at h
  simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,Fin.val_zero,Fin.val_one,
    pow_zero,pow_one,one_mul,neg_one_mul,hU,hV,sub_eq_add_neg] using h
private theorem ttWedge11_eval (F : ttForm g m n 1) (H : ttForm g n p 1)
    (y u v : PV) :
    ttEval (ttWedge11 F H) y ![u,v] =
      ttEval F y ![u]*ttEval H y ![v]-ttEval F y ![v]*ttEval H y ![u] := by
  ext a b
  simp only [ttEval,ttWedge11,Matrix.mul_apply,Matrix.sub_apply,
    ContinuousAlternatingMap.sum_apply,ttWedgeScalar_eval,Finset.sum_sub_distrib]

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
  simp only [DerivativeTypes.minusPart,smul_apply,add_apply,
    ContinuousLinearMap.comp_apply,Slots.J_apply,ContinuousLinearMap.coe_restrictScalars',
    map_smul,smul_eq_mul]
  rw [←mul_assoc Complex.I Complex.I,Complex.I_mul_I,neg_one_mul]
  ring

private theorem ttGrad_add (A B : PV→Matrix (Fin m) (Fin n) ℂ)
    (ha : ∀ a b, Differentiable ℝ (fun y=>A y a b))
    (hb : ∀ a b, Differentiable ℝ (fun y=>B y a b)) :
    ttGrad (A+B)=ttGrad A+ttGrad B := by
  funext y a b
  ext v
  change DerivativeTypes.minusPart (fderiv ℝ (fun z=>A z a b+B z a b) y) (v 0)=_
  rw [fderiv_fun_add (ha a b y) (hb a b y)]
  change _=DerivativeTypes.minusPart (fderiv ℝ (fun z=>A z a b) y) (v 0)+
    DerivativeTypes.minusPart (fderiv ℝ (fun z=>B z a b) y) (v 0)
  simp [DerivativeTypes.minusPart,smul_add]
  ring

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
    ContinuousLinearMap.comp_apply,Slots.J_apply,sum_apply,
    smul_apply,add_apply,
    Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_fun_mul (ha a j y) (hb j b y)]
  change _ = B y j b * DerivativeTypes.minusPart (fderiv ℝ (fun z=>A z a j) y) (v 0) +
     A y a j * DerivativeTypes.minusPart (fderiv ℝ (fun z=>B z j b) y) (v 0)
  simp [DerivativeTypes.minusPart,smul_eq_mul]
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
  rw [chartDbar_finset_sum Finset.univ
    (fun j z=>A z a j • F z j b) (fun j _=>(ha a j y).smul (hf j b y))]
  simp only [ttWedge11,Pi.add_apply,Matrix.add_apply,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.sum_apply]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [chartDbar_one_apply]
  have he : fderiv ℝ (fun z=>A z a j • F z j b) y =
      A y a j • fderiv ℝ (fun z=>F z j b) y +
        (fderiv ℝ (fun z=>A z a j) y).smulRight (F y j b) :=
    fderiv_fun_smul (ha a j y) (hf j b y)
  rw [he]
  rw [ttWedgeScalar_eval]
  change _=DerivativeTypes.minusPart (fderiv ℝ (fun z=>A z a j) y) (v 0)*F y j b ![v 1]-
    DerivativeTypes.minusPart (fderiv ℝ (fun z=>A z a j) y) (v 1)*F y j b ![v 0] + _
  simp [DerivativeTypes.minusPart,smul_add,smul_smul,chartDbar_one_apply,smul_eq_mul]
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
  rw [chartDbar_finset_sum Finset.univ
    (fun j z=>A z j b • F z a j) (fun j _=>(ha j b y).smul (hf a j y))]
  simp only [ttWedge11,Pi.sub_apply,ContinuousAlternatingMap.sub_apply,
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
  rw [ttWedgeScalar_eval]
  change _ = _ - (F y a j ![v 0] * DerivativeTypes.minusPart
      (fderiv ℝ (fun z=>A z j b) y) (v 1)-
    F y a j ![v 1]*DerivativeTypes.minusPart (fderiv ℝ (fun z=>A z j b) y) (v 0))
  simp [DerivativeTypes.minusPart,smul_add,smul_smul,chartDbar_one_apply,smul_eq_mul]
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
  rw [sub_eq_add_neg,←neg_one_smul ℂ G,ttWedge11_add_left,ttWedge11_smul_left]
  exact congrArg (fun x : ttForm g m p 2=>ttWedge11 F H+x)
    (neg_one_smul ℂ (ttWedge11 G H))

private theorem ttWedge11_sub_right (F : ttForm g m n 1) (G H : ttForm g n p 1) :
    ttWedge11 F (G-H)=ttWedge11 F G-ttWedge11 F H := by
  rw [sub_eq_add_neg,←neg_one_smul ℂ H,ttWedge11_add_right,ttWedge11_smul_right]
  exact congrArg (fun x : ttForm g m p 2=>ttWedge11 F G+x)
    (neg_one_smul ℂ (ttWedge11 F H))

set_option backward.isDefEq.respectTransparency true in
private theorem ttWedgeScalar_smooth {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] (F H : T→Alt 1 T)
    (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ ((fun p : Alt 1 T × Alt 1 T=>wedgeCovector p.1 p.2) ∘
      fun y=>(F y,H y)) :=
  (contDiff_wedgeCovector (E:=T) 1 1).comp (hF.prodMk hH)

private theorem ttWedge11_good
    (A : HolomorphicCocycle (ppavPeriodData g).L₀ (Fin m))
    (B : HolomorphicCocycle (ppavPeriodData g).L₀ (Fin n))
    (C : HolomorphicCocycle (ppavPeriodData g).L₀ (Fin p))
    {F : ttForm g m n 1} {H : ttForm g n p 1}
    (hF : ttGood A B F) (hH : ttGood B C H) :
    ttGood A C (ttWedge11 F H) := by
  have hFS : ∀ a b, ContDiff ℝ ∞ (fun y=>F y a b) := hF.1
  have hHS : ∀ a b, ContDiff ℝ ∞ (fun y=>H y a b) := hH.1
  have hFP : ttPure F := hF.2.1
  have hHP : ttPure H := hH.2.1
  have hFD := hF.2.2
  have hHD := hH.2.2
  refine ⟨?_,?_,?_⟩
  · intro a b
    change ContDiff ℝ ∞ (fun y=>∑ j : Fin n,wedgeCovector (F y a j) (H y j b))
    have h (j : Fin n) : ContDiff ℝ ∞ (fun y=>wedgeCovector (F y a j) (H y j b)) :=
      ttWedgeScalar_smooth _ _ (hFS a j) (hHS j b)
    exact ContDiff.sum (fun j _=>h j)
  · intro y a b
    change K (∑ j : Fin n,wedgeCovector (F y a j) (H y j b)) =
      weight 2 0 • ∑ j : Fin n,wedgeCovector (F y a j) (H y j b)
    rw [map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact Semiregularity.Forms.Filtered.wedge_eigen (E:=PV) (k:=1) (l:=1) (p:=0) (q:=0)
      (hFP y a j) (hHP y j b)
  · intro y l v
    have hv : v=![v 0,v 1] := by funext j; fin_cases j <;> rfl
    have step (u w : PV) :
      (ttEval F (y+l.val) ![u]*ttEval H (y+l.val) ![w])*C.J l y =
        A.J l y*(ttEval F y ![u]*ttEval H y ![w]) := by
      rw [Matrix.mul_assoc,hHD y l ![w],←Matrix.mul_assoc,hFD y l ![u],Matrix.mul_assoc]
    rw [hv,ttWedge11_eval,ttWedge11_eval,Matrix.sub_mul,Matrix.mul_sub,step,step]

private theorem ttWedge11_D_zero
    {F : ttForm g m n 1} {H : ttForm g n p 1}
    (hF : ∀ a b, ContDiff ℝ ∞ (fun y=>F y a b)) (hpF : ttPure F)
    (hH : ∀ a b, ContDiff ℝ ∞ (fun y=>H y a b)) (hpH : ttPure H)
    (hDF : ttD F=0) (hDH : ttD H=0) : ttD (ttWedge11 F H)=0 := by
  funext y a b
  unfold ttD ttWedge11
  rw [chartDbar_finset_sum Finset.univ (fun j z=>wedgeCovector (F z a j) (H z j b))]
  · change ∑ j : Fin n,chartDbar (fun z=>wedgeCovector (F z a j) (H z j b)) y=0
    apply Finset.sum_eq_zero
    intro j _
    rw [chartDbar_wedge _ _ isOpen_univ (Set.mem_univ y) (Nat.zero_le _) (Nat.zero_le _)
      (hF a j).contDiffOn (hH j b).contDiffOn (fun z=>hpF z a j) (fun z=>hpH z j b)]
    have hf0 : chartDbar (fun z=>F z a j) y=0 := congrArg (fun M : ttForm g m n 2=>M y a j) hDF
    have hh0 : chartDbar (fun z=>H z j b) y=0 := congrArg (fun M : ttForm g n p 2=>M y j b) hDH
    rw [hf0,hh0]
    have h0 : wedgeCovector (0 : Alt 2 PV) (H y j b)=0 := by
      change wedgeCovectorBilinear (E:=PV) 2 1 0 _=_
      rw [map_zero]; rfl
    have h1 : wedgeCovector (F y a j) (0 : Alt 2 PV)=0 := by
      change wedgeCovectorBilinear (E:=PV) 1 2 _ 0=_
      rw [map_zero]
    rw [h0,h1]
    ext u; change (0:ℂ)+(-1:ℂ)^1*0=0; simp
  · intro j _
    have hc : ContDiff ℝ ∞ (fun z=>wedgeCovector (F z a j) (H z j b)) :=
      ttWedgeScalar_smooth _ _ (hF a j) (hH j b)
    exact hc.contDiffAt.differentiableAt (by simp)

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
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero,pow_zero,one_smul]
  have hL (a : ℂ) (w : Fin 0→PV) : L a w=a := rfl
  simp only [DerivativeTypes.minusPart,smul_apply,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars',Slots.J_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply,hL]
  change _=DerivativeTypes.minusPart (fderiv ℝ (fun z=>M z a b) y) (v 0)
  simp [DerivativeTypes.minusPart]
  ring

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

section ProductRetractionIdentity

variable {a b : ℕ}

/-- Rectangular matrix calculation underlying multiplicativity up to an
actual Dolbeault boundary of the two-term retraction. No commutativity of
endomorphisms is assumed. The symbols dV and dW are the two cocycle
differentials evaluated on tangent vectors. -/
private theorem ttProductRetraction_matrix
    (P : Matrix (Fin a) (Fin a) ℂ)
    (G : Matrix (Fin b) (Fin a) ℂ)
    (R : Matrix (Fin a) (Fin b) ℂ)
    (s t : Matrix (Fin a) (Fin b) ℂ)
    (c d h k : Matrix (Fin a) (Fin a) ℂ)
    (e f e' f' : Matrix (Fin b) (Fin b) ℂ)
    (v w : Matrix (Fin b) (Fin a) ℂ)
    (hP : P*P=P) (hRG : R*G=1-P) (hGR : G*R=1)
    (hGP : G*P=0) (hs : P*s=s) (ht : P*t=t) :
    -- The projected derivative of (S V R W − P C R W)P.
    P * (
      -(s*(G*d-f*G)*R*w-t*(G*c-e*G)*R*w)
      -(s*v*t*w-t*v*s*w)
      -(s*v*R*(G*k-f'*G)-t*v*R*(G*h-e'*G))
      -((-s*G)*d*R*w-(-t*G)*c*R*w)
      +(P*c*t*w-P*d*s*w)
      +(P*c*R*(G*k-f'*G)-P*d*R*(G*h-e'*G))) * P =
    P*(c*k-d*h)*P+(s*(f*w-v*k)-t*(e*w-v*h))*P -
      ((P*c*P-s*v*P)*(P*k*P-t*w*P)-
       (P*d*P-t*v*P)*(P*h*P-s*w*P)) := by
  -- Normalize all products on the right so the defining projector
  -- identities match even when the remaining factors are rectangular.
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_neg, Matrix.neg_mul, neg_sub, Matrix.mul_assoc]
  -- The identity GR=1, when written right-associated, is used inside
  -- products with arbitrary dimensions.
  have gr {n : ℕ} (M : Matrix (Fin b) (Fin n) ℂ) : G*(R*M)=M := by
    rw [←Matrix.mul_assoc,hGR,Matrix.one_mul]
  have rg {n : ℕ} (M : Matrix (Fin a) (Fin n) ℂ) : R*(G*M)=M-P*M := by
    rw [←Matrix.mul_assoc,hRG,Matrix.sub_mul,Matrix.one_mul]
  have pp {n : ℕ} (M : Matrix (Fin a) (Fin n) ℂ) : P*(P*M)=P*M := by
    rw [←Matrix.mul_assoc,hP]
  have sp {n : ℕ} (M : Matrix (Fin b) (Fin n) ℂ) : P*(s*M)=s*M := by
    rw [←Matrix.mul_assoc,hs]
  have tp {n : ℕ} (M : Matrix (Fin b) (Fin n) ℂ) : P*(t*M)=t*M := by
    rw [←Matrix.mul_assoc,ht]
  simp only [gr,rg,pp,sp,tp,hGP,Matrix.mul_zero,Matrix.mul_sub,sub_zero]
  abel

end ProductRetractionIdentity

end
end TruthMines.Results.WeakSemiregularityObstruction
