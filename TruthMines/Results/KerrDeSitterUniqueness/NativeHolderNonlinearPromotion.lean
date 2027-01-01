/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderMixedOrderCompatibility

/-!
# The triangular four-row nonlinear regularity bootstrap

For an actual vanishing Holder residual, the high-order linear
triangular part is solved one component at a time. The compact
lower-order nonlinear terms of the next level are already functions
of the original fields. Thus the radius, axial, area, and twist
components successively gain a derivative, with no assumption of
higher regularity on the initial fields.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 900000

open scoped NNReal ContDiff Topology Matrix
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m : ℕ} {α : ℝ≥0}
local notation "Plane" => ℝ × ℝ
local notation "X" => EvenPeriodic2 (m+2) α
local notation "X₊" => EvenPeriodic2 (m+3) α
local notation "Y" => EvenPeriodic2 m α
local notation "Y₊" => EvenPeriodic2 (m+1) α
local notation "Z" => EvenPeriodic2 (m+1) α

private theorem zero_value {n : ℕ} (p : Plane) :
    (0:EvenPeriodic2 n α) p=0 := rfl

/-- The coupled residual gains one full order in all four components.
The improved tuple represents the same functions and still solves the
actual nonlinear equation at the new order. -/
theorem holderRegularResidual_promote_one (hα : 0<α) (ha : α<1)
    (Λ J : ℝ) {k : ℝ} (hk : 0<k) (u : Fin 4→X)
    (hzero : holderRegularResidual hα ha.le Λ J (u,k)=0) :
    ∃ U : Fin 4→X₊, holderRegularResidual (m:=m+1) hα ha.le Λ J (U,k)=0 ∧
      ∀ i p, U i p=u i p := by
  let v : Fin 4→Z := lowerFields ha.le u
  let v' : Fin 4→EvenPeriodic2 ((m+1)+1) α := u
  let L : Fin 4→Y := holderMixedRegularResidual hα ha.le Λ J k (0,v)
  let G : Fin 4→Y₊ := holderMixedRegularResidual (m:=m+1) hα ha.le Λ J k (0,v')
  have hv (i : Fin 4) : (v i : Plane→ℝ) = v' i := funext (lowerFields_apply ha.le u i)
  have LG (i : Fin 4) (p : Plane) : L i p=G i p :=
    holderMixedLower_order_congr hα ha.le Λ J k v v' hv i p
  have hmix : holderMixedRegularResidual hα ha.le Λ J k (u,v)=0 :=
    (holderRegularResidual_eq_mixed hα ha.le Λ J k u).symm.trans hzero
  let Tx := cotDerivativeXCLM (m:=m) hα ha.le
  let Ty := cotDerivativeYCLM (m:=m) hα ha.le
  let Dy := sinDivisionYCLM (m:=m) hα ha.le
  let Tx' := cotDerivativeXCLM (m:=m+1) hα ha.le
  let Ty' := cotDerivativeYCLM (m:=m+1) hα ha.le
  let Dy' := sinDivisionYCLM (m:=m+1) hα ha.le
  let B := evenRepresentation ha.le (holderPrincipalCoefficient ha.le J v)
  let B' := evenRepresentation ha.le (holderPrincipalCoefficient ha.le J v')
  have E : (0:Fin 4→Y)-L =
      ![weightedAngularOperator hα ha.le 2 2 k 0 (u 0),
        weightedAngularOperator hα ha.le 1 1 k 0 (u 1)+Ty (u 0),
        weightedAngularOperator hα ha.le 0 0 k 0 (u 2)-Ty (u 0)+
          (Ty (u 1)-k^2•Tx (u 1)),
        weightedAngularOperator hα ha.le 1 5 k 4 (u 3)+B (Dy (u 0))-(4:ℝ)•B (Dy (u 1))] := by
    have e := holderMixedRegularResidual_high_delta hα ha.le Λ J k u v
    dsimp only at e
    rw [hmix] at e
    exact e
  let s0 : Y₊ := 0-G 0
  have h0 (x y : ℝ) (_hx : Real.sin x≠0) (_hy : Real.sin y≠0) :
      weightedAngularOperator hα ha.le 2 2 k 0 (u 0) (x,y)=s0 (x,y) := by
    have h := congrArg (fun f : Fin 4→Y => f 0 (x,y)) E
    simp only [Pi.sub_apply,Pi.zero_apply,EvenPeriodic2.sub_apply,zero_value,
      Matrix.cons_val_zero,LG] at h
    simpa only [s0,EvenPeriodic2.sub_apply,zero_value] using h.symm
  obtain ⟨U0,hU0⟩ := weightedAngular_promote_one hα ha 2 2 hk (ν:=0) le_rfl (u 0) s0 h0
  have H0 : (u 0 : Plane→ℝ) = U0 := funext fun p => (hU0 p).symm
  let s1 : Y₊ := 0-G 1-Ty' U0
  have h1 (x y : ℝ) (_hx : Real.sin x≠0) (_hy : Real.sin y≠0) :
      weightedAngularOperator hα ha.le 1 1 k 0 (u 1) (x,y)=s1 (x,y) := by
    have h := congrArg (fun f : Fin 4→Y => f 1 (x,y)) E
    simp only [Pi.sub_apply,Pi.zero_apply,EvenPeriodic2.sub_apply,zero_value,
      Matrix.cons_val_one,Matrix.cons_val_zero,EvenPeriodic2.add_apply,LG] at h
    have e : Ty (u 0) (x,y)=Ty' U0 (x,y) :=
      cotDerivativeY_order_congr hα ha.le (u 0) U0 H0 x y
    rw [e] at h
    simp only [s1,EvenPeriodic2.sub_apply,zero_value]
    linarith only [h]
  obtain ⟨U1,hU1⟩ := weightedAngular_promote_one hα ha 1 1 hk (ν:=0) le_rfl (u 1) s1 h1
  have H1 : (u 1 : Plane→ℝ) = U1 := funext fun p => (hU1 p).symm
  let s2 : Y₊ := 0-G 2+Ty' U0-(Ty' U1-k^2•Tx' U1)
  have h2 (x y : ℝ) (_hx : Real.sin x≠0) (_hy : Real.sin y≠0) :
      weightedAngularOperator hα ha.le 0 0 k 0 (u 2) (x,y)=s2 (x,y) := by
    have h := congrArg (fun f : Fin 4→Y => f 2 (x,y)) E
    change 0-L 2 (x,y) =
      weightedAngularOperator hα ha.le 0 0 k 0 (u 2) (x,y)-Ty (u 0) (x,y)+
        (Ty (u 1) (x,y)-k^2*Tx (u 1) (x,y)) at h
    rw [LG] at h
    have e0 : Ty (u 0) (x,y)=Ty' U0 (x,y) :=
      cotDerivativeY_order_congr hα ha.le (u 0) U0 H0 x y
    have e1 : Ty (u 1) (x,y)=Ty' U1 (x,y) :=
      cotDerivativeY_order_congr hα ha.le (u 1) U1 H1 x y
    have e2 : Tx (u 1) (x,y)=Tx' U1 (x,y) :=
      cotDerivativeX_order_congr hα ha.le (u 1) U1 H1 x y
    rw [e0,e1,e2] at h
    simp only [s2,EvenPeriodic2.sub_apply,EvenPeriodic2.add_apply,
      EvenPeriodic2.smul_apply,zero_value]
    linarith only [h]
  obtain ⟨U2,hU2⟩ := weightedAngular_promote_one hα ha 0 0 hk (ν:=0) le_rfl (u 2) s2 h2
  let s3 : Y₊ := 0-G 3-B' (Dy' U0)+(4:ℝ)•B' (Dy' U1)
  have h3 (x y : ℝ) (_hx : Real.sin x≠0) (_hy : Real.sin y≠0) :
      weightedAngularOperator hα ha.le 1 5 k 4 (u 3) (x,y)=s3 (x,y) := by
    have h := congrArg (fun f : Fin 4→Y => f 3 (x,y)) E
    change 0-L 3 (x,y) =
      weightedAngularOperator hα ha.le 1 5 k 4 (u 3) (x,y)+B (Dy (u 0)) (x,y)-
        4*B (Dy (u 1)) (x,y) at h
    rw [LG] at h
    have Bc (w : X) (w' : X₊) (hw : (w : Plane→ℝ) = w') :
        B (Dy w) (x,y)=B' (Dy' w') (x,y) := by
      simp only [B,B',evenRepresentation_apply,Dy,Dy',
        holderPrincipalCoefficient_order_congr ha.le J v v' hv (x,y),
        sinDivisionY_order_congr hα ha.le w w' hw x y]
    rw [Bc (u 0) U0 H0,Bc (u 1) U1 H1] at h
    simp only [s3,EvenPeriodic2.sub_apply,EvenPeriodic2.add_apply,
      EvenPeriodic2.smul_apply,zero_value]
    linarith only [h]
  obtain ⟨U3,hU3⟩ := weightedAngular_promote_one hα ha 1 5 hk (ν:=4) (by norm_num)
    (u 3) s3 h3
  let U : Fin 4→X₊ := ![U0,U1,U2,U3]
  have hU (i : Fin 4) (p : Plane) : U i p=u i p := by
    fin_cases i
    · exact hU0 p
    · exact hU1 p
    · exact hU2 p
    · exact hU3 p
  have hu' (i : Fin 4) : (u i : Plane→ℝ)=U i := funext fun p => (hU i p).symm
  have hlow (i : Fin 4) : (v i : Plane→ℝ)=lowerFields (m:=m+1) ha.le U i := by
    funext p
    calc
      v i p = u i p := lowerFields_apply ha.le u i p
      _ = U i p := (hU i p).symm
      _ = lowerFields (m:=m+1) ha.le U i p :=
        (lowerFields_apply ha.le U i p).symm
  refine ⟨U,?_,hU⟩
  rw [holderRegularResidual_eq_mixed]
  funext i
  apply EvenPeriodic2.ext
  intro p
  have h := congrArg (fun f : Y => f p)
    (holderMixedRegularResidual_lower_eq hα ha.le (Nat.le_succ m) Λ J k
      u U v (lowerFields (m:=m+1) ha.le U) hu' hlow i)
  simpa only [evenPeriodicLowerCLM_apply,hmix,Pi.zero_apply,zero_value] using h

/-- Repetition at each higher level retains the actual equation and
the same represented tuple. -/
theorem holderRegularResidual_promote_finite (hα : 0<α) (ha : α<1)
    (Λ J : ℝ) {k : ℝ} (hk : 0<k) (u : Fin 4→X)
    (hzero : holderRegularResidual hα ha.le Λ J (u,k)=0) (N : ℕ) :
    ∃ U : Fin 4→EvenPeriodic2 (m+N+2) α,
      holderRegularResidual (m:=m+N) hα ha.le Λ J (U,k)=0 ∧
        ∀ i p, U i p=u i p := by
  induction N with
  | zero => exact ⟨u,hzero,fun _ _ => rfl⟩
  | succ N ih =>
    obtain ⟨V,hV,he⟩ := ih
    obtain ⟨W,hW,hwe⟩ := holderRegularResidual_promote_one hα ha Λ J hk V hV
    exact ⟨W,hW,fun i p => (hwe i p).trans (he i p)⟩

/-- Each actual coefficient field of a finite Hölder solution is smooth
on the complete reflected plane, including the four corners. -/
theorem holderRegularResidual_contDiff_infty (hα : 0<α) (ha : α<1)
    (Λ J : ℝ) {k : ℝ} (hk : 0<k) (u : Fin 4→X)
    (hzero : holderRegularResidual hα ha.le Λ J (u,k)=0) (i : Fin 4) :
    ContDiff ℝ ∞ (u i : Plane→ℝ) := by
  rw [contDiff_infty]
  intro N
  obtain ⟨U,_,he⟩ := holderRegularResidual_promote_finite hα ha Λ J hk u hzero N
  rw [← show (U i : Plane→ℝ)=(u i : Plane→ℝ) from funext (he i)]
  exact (U i).contDiff.of_le (by exact_mod_cast (show N≤m+N+2 by omega))

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
end
