/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderMixedLinearRates

/-! # Inhomogeneous angular promotion for the actual high difference

The principal triangular part is solved with a higher-order source.
No higher-order hypothesis is imposed on the direction being promoted.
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


/-- Gain one derivative for a direction in the high linear part,
with prescribed higher representatives for the right hand side
and the lower background coefficients. -/
theorem holderMixedHigh_promote_one (hα : 0<α) (ha : α<1)
    (Λ J : ℝ) {k : ℝ} (hk : 0<k) (u : Fin 4→X)
    (v : Fin 4→Z) (v' : Fin 4→X)
    (hv : ∀i, (v i : Plane→ℝ)=v' i)
    (q : Fin 4→Y) (q' : Fin 4→Y₊)
    (hqval : ∀ i p, q i p=q' i p)
    (hq : holderMixedRegularResidual hα ha.le Λ J k (u,v)-
      holderMixedRegularResidual hα ha.le Λ J k (0,v)=q) :
    ∃ U : Fin 4→X₊, ∀ i p, U i p=u i p := by
  let Tx := cotDerivativeXCLM (m:=m) hα ha.le
  let Ty := cotDerivativeYCLM (m:=m) hα ha.le
  let Dy := sinDivisionYCLM (m:=m) hα ha.le
  let Tx' := cotDerivativeXCLM (m:=m+1) hα ha.le
  let Ty' := cotDerivativeYCLM (m:=m+1) hα ha.le
  let Dy' := sinDivisionYCLM (m:=m+1) hα ha.le
  let B := evenRepresentation ha.le (holderPrincipalCoefficient ha.le J v)
  let B' := evenRepresentation ha.le (holderPrincipalCoefficient ha.le J v')
  have E : q = ![weightedAngularOperator hα ha.le 2 2 k 0 (u 0),
        weightedAngularOperator hα ha.le 1 1 k 0 (u 1)+Ty (u 0),
        weightedAngularOperator hα ha.le 0 0 k 0 (u 2)-Ty (u 0)+
          (Ty (u 1)-k^2•Tx (u 1)),
        weightedAngularOperator hα ha.le 1 5 k 4 (u 3)+B (Dy (u 0))-(4:ℝ)•B (Dy (u 1))] :=
    hq.symm.trans (holderMixedRegularResidual_high_delta hα ha.le Λ J k u v)
  let s0 : Y₊ := q' 0
  have h0 (x y : ℝ) (_hx : Real.sin x≠0) (_hy : Real.sin y≠0) :
      weightedAngularOperator hα ha.le 2 2 k 0 (u 0) (x,y)=s0 (x,y) := by
    have h := congrArg (fun f : Fin 4→Y => f 0 (x,y)) E
    simp only [Matrix.cons_val_zero,hqval] at h
    simpa only [s0] using h.symm
  obtain ⟨U0,hU0⟩ := weightedAngular_promote_one hα ha 2 2 hk (ν:=0) le_rfl (u 0) s0 h0
  have H0 : (u 0 : Plane→ℝ) = U0 := funext fun p => (hU0 p).symm
  let s1 : Y₊ := q' 1-Ty' U0
  have h1 (x y : ℝ) (_hx : Real.sin x≠0) (_hy : Real.sin y≠0) :
      weightedAngularOperator hα ha.le 1 1 k 0 (u 1) (x,y)=s1 (x,y) := by
    have h := congrArg (fun f : Fin 4→Y => f 1 (x,y)) E
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero,EvenPeriodic2.add_apply,hqval] at h
    have e : Ty (u 0) (x,y)=Ty' U0 (x,y) :=
      cotDerivativeY_order_congr hα ha.le (u 0) U0 H0 x y
    rw [e] at h
    simp only [s1,EvenPeriodic2.sub_apply]
    linarith only [h]
  obtain ⟨U1,hU1⟩ := weightedAngular_promote_one hα ha 1 1 hk (ν:=0) le_rfl (u 1) s1 h1
  have H1 : (u 1 : Plane→ℝ) = U1 := funext fun p => (hU1 p).symm
  let s2 : Y₊ := q' 2+Ty' U0-(Ty' U1-k^2•Tx' U1)
  have h2 (x y : ℝ) (_hx : Real.sin x≠0) (_hy : Real.sin y≠0) :
      weightedAngularOperator hα ha.le 0 0 k 0 (u 2) (x,y)=s2 (x,y) := by
    have h := congrArg (fun f : Fin 4→Y => f 2 (x,y)) E
    change q 2 (x,y) =
      weightedAngularOperator hα ha.le 0 0 k 0 (u 2) (x,y)-Ty (u 0) (x,y)+
        (Ty (u 1) (x,y)-k^2*Tx (u 1) (x,y)) at h
    rw [hqval] at h
    have e0 : Ty (u 0) (x,y)=Ty' U0 (x,y) :=
      cotDerivativeY_order_congr hα ha.le (u 0) U0 H0 x y
    have e1 : Ty (u 1) (x,y)=Ty' U1 (x,y) :=
      cotDerivativeY_order_congr hα ha.le (u 1) U1 H1 x y
    have e2 : Tx (u 1) (x,y)=Tx' U1 (x,y) :=
      cotDerivativeX_order_congr hα ha.le (u 1) U1 H1 x y
    rw [e0,e1,e2] at h
    simp only [s2,EvenPeriodic2.sub_apply,EvenPeriodic2.add_apply,
      EvenPeriodic2.smul_apply]
    linarith only [h]
  obtain ⟨U2,hU2⟩ := weightedAngular_promote_one hα ha 0 0 hk (ν:=0) le_rfl (u 2) s2 h2
  let s3 : Y₊ := q' 3-B' (Dy' U0)+(4:ℝ)•B' (Dy' U1)
  have h3 (x y : ℝ) (_hx : Real.sin x≠0) (_hy : Real.sin y≠0) :
      weightedAngularOperator hα ha.le 1 5 k 4 (u 3) (x,y)=s3 (x,y) := by
    have h := congrArg (fun f : Fin 4→Y => f 3 (x,y)) E
    change q 3 (x,y) =
      weightedAngularOperator hα ha.le 1 5 k 4 (u 3) (x,y)+B (Dy (u 0)) (x,y)-
        4*B (Dy (u 1)) (x,y) at h
    rw [hqval] at h
    have Bc (w : X) (w' : X₊) (hw : (w : Plane→ℝ) = w') :
        B (Dy w) (x,y)=B' (Dy' w') (x,y) := by
      simp only [B,B',evenRepresentation_apply,Dy,Dy',
        holderPrincipalCoefficient_order_congr ha.le J v v' hv (x,y),
        sinDivisionY_order_congr hα ha.le w w' hw x y]
    rw [Bc (u 0) U0 H0,Bc (u 1) U1 H1] at h
    simp only [s3,EvenPeriodic2.sub_apply,EvenPeriodic2.add_apply,
      EvenPeriodic2.smul_apply]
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
  exact ⟨U,hU⟩

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
end
