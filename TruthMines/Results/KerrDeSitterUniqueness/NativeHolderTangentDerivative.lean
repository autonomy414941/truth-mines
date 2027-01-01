/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderAugmentedRows
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Derivative along the full bordered affine direction

This is the actual product derivative of the augmented map at zero
corner coefficients. Every variable-column derivative is multiplied
by zero there; the fixed columns themselves remain in the derivative.
-/

@[expose] public noncomputable section
open scoped ContDiff Matrix BigOperators Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderMapCalculus

variable {X Y:Type*}[NormedAddCommGroup X][NormedSpace ℝ X]
  [NormedAddCommGroup Y][NormedSpace ℝ Y]
local notation "Z" => ((Fin 4→X)×ℝ)
local notation "D" => ((Fin 4→X)×(ℝ×(Fin 3→ℝ)))
local notation "O" => ((Fin 4→Y)×(Fin 4→ℝ))

private theorem affineDerivative {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
    (u v:V):HasDerivAt (fun t:ℝ=>u+t•v) v 0:=by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add u

/-- A derivative in the kernel gives the four true regular-row rates
and four scalar rates, for arbitrary simultaneous field, modulus and
corner directions. -/
theorem augmentedRows_border_rates (R:Z→Fin 4→Y)(B:Z→Fin 4→ℝ)(E G:Fin 3→Z→Y)
    (u₀:Fin 4→X)(k₀ area:ℝ)(v:D)(bRate:Fin 4→ℝ)
    (hM:DifferentiableAt ℝ (fun z:D=>augmentedRows R B E G (z,area)) (u₀,(k₀,0)))
    (hker:(fderiv ℝ (fun z:D=>augmentedRows R B E G (z,area)) (u₀,(k₀,0))) v=(0,bRate))
    (hE:∀j,DifferentiableAt ℝ (E j) (u₀,k₀))
    (hG:∀j,DifferentiableAt ℝ (G j) (u₀,k₀)):
    let e₀:=∑j,v.2.2 j•E j (u₀,k₀)
    let g₀:=∑j,v.2.2 j•G j (u₀,k₀)
    (∀i:Fin 4,HasDerivAt (fun t:ℝ=>R (u₀+t•v.1,k₀+t*v.2.1) i)
      (![0,e₀,g₀-e₀,0] i) 0)∧
    (∀i:Fin 4,HasDerivAt (fun t:ℝ=>B (u₀+t•v.1,area) i) (bRate i) 0):=by
  let q₀:D:=(u₀,(k₀,0))
  let q:ℝ→D:=fun t=>q₀+t•v
  let z:ℝ→Z:=fun t=>(u₀+t•v.1,k₀+t*v.2.1)
  let e:ℝ→Y:=fun t=>∑j,(t*v.2.2 j)•E j (z t)
  let g:ℝ→Y:=fun t=>∑j,(t*v.2.2 j)•G j (z t)
  let e₀:Y:=∑j,v.2.2 j•E j (u₀,k₀)
  let g₀:Y:=∑j,v.2.2 j•G j (u₀,k₀)
  have qzero:q 0=q₀:=by simp [q]
  have zzero:z 0=(u₀,k₀):=by simp [z]
  have qder:HasDerivAt q v 0:=affineDerivative q₀ v
  have zder:HasDerivAt z (v.1,v.2.1) 0:=by
    exact affineDerivative ((u₀,k₀):Z) (v.1,v.2.1)
  let M:D→O:=fun z=>augmentedRows R B E G (z,area)
  have hD:HasFDerivAt M (fderiv ℝ M q₀) (q 0):=by
    rw [qzero]
    exact hM.hasFDerivAt
  have rate:HasDerivAt (fun t=>M (q t)) (0,bRate) 0:=by
    have H:=hD.comp_hasDerivAt 0 qder
    change HasDerivAt (fun t=>M (q t)) ((fderiv ℝ M q₀) v) 0 at H
    rw [show (fderiv ℝ M q₀) v=(0,bRate) from hker] at H
    exact H
  have col (A:Fin 3→Z→Y)(hA:∀j,DifferentiableAt ℝ (A j) (u₀,k₀)):
      HasDerivAt (fun t:ℝ=>∑j,(t*v.2.2 j)•A j (z t))
        (∑j,v.2.2 j•A j (u₀,k₀)) 0:=by
    have h (j:Fin 3):HasDerivAt (fun t:ℝ=>(t*v.2.2 j)•A j (z t)) (v.2.2 j•A j (u₀,k₀)) 0:=by
      have hj:HasFDerivAt (A j) (fderiv ℝ (A j) (u₀,k₀)) (z 0):=by
        rw [zzero]
        exact (hA j).hasFDerivAt
      have hJ:=hj.comp_hasDerivAt 0 zder
      have H:=((hasDerivAt_id (0:ℝ)).mul_const (v.2.2 j)).smul hJ
      change HasDerivAt (fun t:ℝ=>(t*v.2.2 j)•A j (z t)) _ 0 at H
      simpa only [id_eq,one_mul,zero_mul,zero_smul,add_zero,zero_add,Function.comp_apply,zzero] using H
    have H:=((h 0).add (h 1)).add (h 2)
    change HasDerivAt (fun t:ℝ=>(t*v.2.2 0)•A 0 (z t)+(t*v.2.2 1)•A 1 (z t)+(t*v.2.2 2)•A 2 (z t)) _ 0 at H
    simpa only [Fin.sum_univ_three] using H
  have ed:HasDerivAt e e₀ 0:=col E hE
  have gd:HasDerivAt g g₀ 0:=col G hG
  have rowEq (t:ℝ):M (q t)=
      (R (z t)-![0,e t,g t-e t,0],B (u₀+t•v.1,area)):=by
    simp [M,q,q₀,z,e,g,augmentedRows,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  constructor
  · intro i
    let L:O→L[ℝ]Y:=(ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin 4→Y) (Fin 4→ℝ))
    have hL:=L.hasFDerivAt.comp_hasDerivAt 0 rate
    have hrow:HasDerivAt (fun t=>R (z t) i-![0,e t,g t-e t,0] i) 0 0:=by
      change HasDerivAt (fun t=>(M (q t)).1 i) (L (0,bRate)) 0 at hL
      have hzero:L (0,bRate)=0:=rfl
      rw [hzero] at hL
      simpa only [rowEq,Pi.sub_apply] using hL
    have hvec:HasDerivAt (fun t:ℝ=>![0,e t,g t-e t,0] i) (![0,e₀,g₀-e₀,0] i) 0:=by
      fin_cases i
      · exact hasDerivAt_const 0 (0:Y)
      · exact ed
      · exact gd.sub ed
      · exact hasDerivAt_const 0 (0:Y)
    have H:=hrow.add hvec
    rw [show (fun t=>R (z t) i-![0,e t,g t-e t,0] i)+(fun t=>![0,e t,g t-e t,0] i)=
      (fun t=>R (z t) i) from funext fun t=>sub_add_cancel _ _] at H
    simpa only [zero_add,z] using H
  · intro i
    let L:O→L[ℝ]ℝ:=(ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Fin 4→Y) (Fin 4→ℝ))
    have hL:=L.hasFDerivAt.comp_hasDerivAt 0 rate
    change HasDerivAt (fun t=>(M (q t)).2 i) (L (0,bRate)) 0 at hL
    have hval:L (0,bRate)=bRate i:=rfl
    rw [hval] at hL
    simpa only [rowEq] using hL

/-- The homogeneous kernel is the zero scalar-border specialization. -/
theorem augmentedRows_kernel_rates (R:Z→Fin 4→Y)(B:Z→Fin 4→ℝ)(E G:Fin 3→Z→Y)
    (u₀:Fin 4→X)(k₀ area:ℝ)(v:D)
    (hM:DifferentiableAt ℝ (fun z:D=>augmentedRows R B E G (z,area)) (u₀,(k₀,0)))
    (hker:(fderiv ℝ (fun z:D=>augmentedRows R B E G (z,area)) (u₀,(k₀,0))) v=0)
    (hE:∀j,DifferentiableAt ℝ (E j) (u₀,k₀))
    (hG:∀j,DifferentiableAt ℝ (G j) (u₀,k₀)):
    let e₀:=∑j,v.2.2 j•E j (u₀,k₀)
    let g₀:=∑j,v.2.2 j•G j (u₀,k₀)
    (∀i:Fin 4,HasDerivAt (fun t:ℝ=>R (u₀+t•v.1,k₀+t*v.2.1) i)
      (![0,e₀,g₀-e₀,0] i) 0)∧
    (∀i:Fin 4,HasDerivAt (fun t:ℝ=>B (u₀+t•v.1,area) i) 0 0):=by
  exact augmentedRows_border_rates R B E G u₀ k₀ area v 0 hM hker hE hG

end TruthMines.Results.KerrDeSitterUniqueness.HolderMapCalculus
