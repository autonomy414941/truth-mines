/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderHighPromotion
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderSmoothTangentKernel

/-! # Regularity of the actual bordered derivative

Compatibility of the mixed nonlinear map under lowering implies
compatibility of its derivatives along the same represented curves.
The fixed-high lower derivative already has the next regularity;
the inhomogeneous high part then gains one order by the four angular
inverses. Repeated gains apply also to nonzero scalar border rates.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 900000

open scoped NNReal ContDiff Topology Matrix BigOperators
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.HolderSpaces
open TruthMines.Results.KerrDeSitterUniqueness.AngularSchauder
open TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields

namespace TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

variable {m : ℕ} {α : ℝ≥0}
local notation "Plane" => ℝ × ℝ
local notation "X" => EvenPeriodic2 (m+2) α
local notation "X₊" => EvenPeriodic2 (m+3) α
local notation "Y" => EvenPeriodic2 m α
local notation "Y₊" => EvenPeriodic2 (m+1) α
local notation "Z" => EvenPeriodic2 (m+1) α

private theorem rates_lower (ha : α≤1) {f : ℝ→Fin 4→Y} {F : ℝ→Fin 4→Y₊}
    {q : Fin 4→Y} {Q : Fin 4→Y₊}
    (hf : HasDerivAt f q 0) (hF : HasDerivAt F Q 0)
    (h : ∀ t i, evenPeriodicLowerCLM (Nat.le_succ m) ha (F t i)=f t i) :
    ∀ i p, q i p=Q i p := by
  intro i p
  let P : (Fin 4→Y)→L[ℝ]Y := ContinuousLinearMap.proj i
  let L : (Fin 4→Y₊)→L[ℝ]Y :=
    (evenPeriodicLowerCLM (Nat.le_succ m) ha).comp (ContinuousLinearMap.proj i)
  have H := P.hasFDerivAt.comp_hasDerivAt 0 hf
  have H' := L.hasFDerivAt.comp_hasDerivAt 0 hF
  change HasDerivAt (fun t => f t i) (q i) 0 at H
  change HasDerivAt (fun t => evenPeriodicLowerCLM (Nat.le_succ m) ha (F t i))
    (evenPeriodicLowerCLM (Nat.le_succ m) ha (Q i)) 0 at H'
  rw [show (fun t => evenPeriodicLowerCLM (Nat.le_succ m) ha (F t i))=
    (fun t => f t i) from funext fun t=>h t i] at H'
  exact (congrArg (fun w:Y=>w p) (H.unique H')).trans
    (evenPeriodicLowerCLM_apply (Nat.le_succ m) ha _ p)

/-- The actual regular residual rate on the simultaneous affine
curve, in its native Hölder target. -/
theorem holderRegularResidual_affine_rate (hα : 0<α) (ha : α≤1) (Λ J k : ℝ)
    (u d : Fin 4→X) (dk : ℝ) :
    HasDerivAt (fun t : ℝ=>holderRegularResidual hα ha Λ J (u+t•d,k+t*dk))
      (fderiv ℝ (holderRegularResidual hα ha Λ J) (u,k) (d,dk)) 0 := by
  let V := (Fin 4→X)×ℝ
  have hP : HasDerivAt (fun t : ℝ => (u,k)+t•(d,dk)) (d,dk) 0 :=
    by simpa using ((hasDerivAt_id (0:ℝ)).smul_const (d,dk)).const_add (u,k)
  have hs : ContDiff ℝ ∞ (holderRegularResidual (m:=m) hα ha Λ J) :=
    holderRegularResidual_smooth hα ha Λ J
  have hR : DifferentiableAt ℝ (holderRegularResidual hα ha Λ J) ((u,k):V) :=
    hs.differentiable (by simp) (u,k)
  have h := hR.hasFDerivAt.comp_hasDerivAt_of_eq 0 hP (by simp)
  exact h

/-- One step of bootstrap for an actual affine tangent and a source
known in the next target. Both the lifted direction and the same
inhomogeneous equation are obtained at the next order. -/
theorem holderRegularResidual_rate_promote_one (hα : 0<α) (ha : α<1) (Λ J : ℝ)
    {k : ℝ} (hk : 0<k) (u : Fin 4→X) (U : Fin 4→X₊)
    (hu : ∀i p, u i p=U i p)
    (d : Fin 4→X) (dk : ℝ) (g : Fin 4→Y) (G : Fin 4→Y₊)
    (hG : ∀ i p, g i p=G i p)
    (hg : HasDerivAt (fun t : ℝ=>holderRegularResidual hα ha.le Λ J
      (u+t•d,k+t*dk)) g 0) :
    ∃ D : Fin 4→X₊,
      HasDerivAt (fun t : ℝ=>holderRegularResidual (m:=m+1) hα ha.le Λ J
        (U+t•D,k+t*dk)) G 0 ∧ ∀i p, D i p=d i p := by
  let v := lowerFields ha.le u
  let dv := lowerFields ha.le d
  let v' : Fin 4→EvenPeriodic2 (m+1+1) α := u
  let dv' : Fin 4→EvenPeriodic2 (m+1+1) α := d
  let l := mixedLowRate hα ha.le Λ J k u v dv dk
  let L := mixedLowRate (m:=m+1) hα ha.le Λ J k U v' dv' dk
  have hl := mixedLowRate_hasDerivAt hα ha.le Λ J k u v dv dk
  have hL := mixedLowRate_hasDerivAt (m:=m+1) hα ha.le Λ J k U v' dv' dk
  have hv (i : Fin 4) : (v i:Plane→ℝ)=v' i := funext (lowerFields_apply ha.le u i)
  have hlow : ∀ i p, l i p=L i p := by
    apply rates_lower ha.le hl hL
    intro t i
    exact holderMixedRegularResidual_lower_eq hα ha.le (Nat.le_succ m) Λ J
      (k+t*dk) u U (v+t•dv) (v'+t•dv')
      (fun j=>funext (hu j)) (fun j=>by
        funext p
        simp only [Pi.add_apply,Pi.smul_apply,EvenPeriodic2.add_apply,EvenPeriodic2.smul_apply,
          v,dv,v',dv',lowerFields_apply]) i
  have hsplit := holderRegularResidual_rate_split hα ha.le Λ J k u d dk g hg
  change g=(holderMixedRegularResidual hα ha.le Λ J k (d,v)-
      holderMixedRegularResidual hα ha.le Λ J k (0,v))+l at hsplit
  have hq : holderMixedRegularResidual hα ha.le Λ J k (d,v)-
      holderMixedRegularResidual hα ha.le Λ J k (0,v)=g-l := by
    rw [hsplit,add_sub_cancel_right]
  obtain ⟨D,hD⟩ := holderMixedHigh_promote_one hα ha Λ J hk d v v' hv (g-l) (G-L)
    (fun i p=>by simp only [Pi.sub_apply,EvenPeriodic2.sub_apply,hG,hlow]) hq
  let H := fderiv ℝ (holderRegularResidual (m:=m+1) hα ha.le Λ J) (U,k) (D,dk)
  have hH := holderRegularResidual_affine_rate (m:=m+1) hα ha.le Λ J k U D dk
  have eq : ∀ i p, g i p=H i p := by
    apply rates_lower ha.le hg hH
    intro t i
    let a := u+t•d
    let A := U+t•D
    have e (j : Fin 4) : (a j:Plane→ℝ)=A j := by
      funext p
      simp only [a,A,Pi.add_apply,Pi.smul_apply,EvenPeriodic2.add_apply,EvenPeriodic2.smul_apply,
        hu, hD]
    rw [holderRegularResidual_eq_mixed,holderRegularResidual_eq_mixed]
    exact holderMixedRegularResidual_lower_eq hα ha.le (Nat.le_succ m) Λ J
      (k+t*dk) a A (lowerFields ha.le a) (lowerFields ha.le A) e (fun j=>by
        funext p
        simp only [lowerFields_apply,congrFun (e j)]) i
  have hHG : H=G := by
    funext i
    apply EvenPeriodic2.ext
    intro p
    exact (eq i p).symm.trans (hG i p)
  change HasDerivAt _ H 0 at hH
  rw [hHG] at hH
  exact ⟨D,hH,hD⟩

section Native

variable (hα : 0<α) (ha : α<1) (S : Space) (T : GlobalTwist S)
  (C : (j:Fin 3)→HolderCornerFixedData (nativeRegularFields S T) S.μ j.succ)

private def nativeFieldRate (β : Fin 3→ℝ) : Fin 4→Y :=
  let z := (nativeHolderFields (n:=m+2) ha.le S T,S.μ⁻¹)
  let e : Y := ∑ j, β j•holderCornerCorrectionE (m:=m) (C j) ha.le z
  let g : Y := ∑ j, β j•holderCornerCorrectionG (m:=m) (C j) ha.le z
  ![0,e,g-e,0]

private theorem nativeBackground_congr {n : ℕ} (i : Fin 4) (p : Plane) :
    nativeHolderFields (n:=m+2) ha.le S T i p=
      nativeHolderFields (n:=n+2) ha.le S T i p := by
  have V := nativeHolderFields_values (n:=m+2) ha.le S T p
  have W := nativeHolderFields_values (n:=n+2) ha.le S T p
  fin_cases i
  · exact V.1.trans W.1.symm
  · exact V.2.1.trans W.2.1.symm
  · exact V.2.2.1.trans W.2.2.1.symm
  · exact V.2.2.2.trans W.2.2.2.symm

private theorem nativeFieldRate_congr {n : ℕ} (β : Fin 3→ℝ) (i : Fin 4) (p : Plane) :
    nativeFieldRate (m:=m) ha S T C β i p=nativeFieldRate (m:=n) ha S T C β i p := by
  let z := (nativeHolderFields (n:=m+2) ha.le S T,S.μ⁻¹)
  let z' := (nativeHolderFields (n:=n+2) ha.le S T,S.μ⁻¹)
  have e (j : Fin 3) : holderCornerCorrectionE (m:=m) (C j) ha.le z p=
      holderCornerCorrectionE (m:=n) (C j) ha.le z' p :=
    (fixedColumnsOfHolderCornerData_eval (m:=m) ha.le S T C j p).1.trans
      (fixedColumnsOfHolderCornerData_eval (m:=n) ha.le S T C j p).1.symm
  have g (j : Fin 3) : holderCornerCorrectionG (m:=m) (C j) ha.le z p=
      holderCornerCorrectionG (m:=n) (C j) ha.le z' p :=
    (fixedColumnsOfHolderCornerData_eval (m:=m) ha.le S T C j p).2.trans
      (fixedColumnsOfHolderCornerData_eval (m:=n) ha.le S T C j p).2.symm
  have z0 {l : ℕ} : (0:EvenPeriodic2 l α) p=0 := rfl
  fin_cases i <;>
    simp [nativeFieldRate,z0,EvenPeriodic2.sub_apply,EvenPeriodic2.smul_apply,
      Fin.sum_univ_three,EvenPeriodic2.add_apply,z,z',e,g]

private theorem nativeFieldRate_finite (d : Fin 4→X) (dk : ℝ) (β : Fin 3→ℝ)
    (h : HasDerivAt (fun t:ℝ=>holderRegularResidual hα ha.le S.Λ T.J
      (nativeHolderFields (n:=m+2) ha.le S T+t•d,S.μ⁻¹+t*dk))
      (nativeFieldRate (m:=m) ha S T C β) 0) (N : ℕ) :
    ∃ D : Fin 4→EvenPeriodic2 (m+N+2) α,
      HasDerivAt (fun t:ℝ=>holderRegularResidual (m:=m+N) hα ha.le S.Λ T.J
        (nativeHolderFields (n:=m+N+2) ha.le S T+t•D,S.μ⁻¹+t*dk))
        (nativeFieldRate (m:=m+N) ha S T C β) 0 ∧ ∀i p,D i p=d i p := by
  induction N with
  | zero => exact ⟨d,h,fun _ _=>rfl⟩
  | succ N ih =>
    obtain ⟨D,hD,e⟩ := ih
    obtain ⟨U,hU,E⟩ := holderRegularResidual_rate_promote_one (m:=m+N) hα ha S.Λ T.J
      (inv_pos.mpr S.μ_pos) _ _ (nativeBackground_congr ha S T)
      D dk _ _ (nativeFieldRate_congr ha S T C β) hD
    exact ⟨U,hU,fun i p=>(E i p).trans (e i p)⟩

/-- Every tangent whose actual augmented derivative has zero field
half is smooth, without any restriction on the scalar border rates.
The theorem therefore applies to both kernel and varying-area
directions at the same geometric background. -/
theorem nativeHolder_fieldBorder_contDiff_infty
    (v : (Fin 4→X)×(ℝ×(Fin 3→ℝ)))
    (hfield : ((fderiv ℝ (holderUnknownMap (m:=m) C hα ha.le S.Λ T.J
      (nativeHolderFields (n:=m+2) ha.le S T 0) S.horizonAreaLeft)
      (nativeHolderFields (n:=m+2) ha.le S T,(S.μ⁻¹,0))) v).1=0) :
    ∀ i, ContDiff ℝ ∞ (v.1 i : Plane→ℝ) := by
  let u := nativeHolderFields (n:=m+2) ha.le S T
  let g := fderiv ℝ (holderRegularResidual hα ha.le S.Λ T.J) (u,S.μ⁻¹) (v.1,v.2.1)
  have hg := holderRegularResidual_affine_rate hα ha.le S.Λ T.J S.μ⁻¹ u v.1 v.2.1
  have h := nativeHolder_fieldBorder_rates hα ha.le S T C v hfield
  have eq : g=nativeFieldRate (m:=m) ha S T C v.2.2 := by
    funext i
    let P : (Fin 4→Y)→L[ℝ]Y := ContinuousLinearMap.proj i
    have H := P.hasFDerivAt.comp_hasDerivAt 0 hg
    change HasDerivAt (fun t:ℝ=>holderRegularResidual hα ha.le S.Λ T.J
      (u+t•v.1,S.μ⁻¹+t*v.2.1) i) (g i) 0 at H
    exact H.unique (h i)
  change HasDerivAt _ g 0 at hg
  rw [eq] at hg
  intro i
  rw [contDiff_infty]
  intro N
  obtain ⟨D,_,e⟩ := nativeFieldRate_finite hα ha S T C v.1 v.2.1 v.2.2 hg N
  rw [← show (D i:Plane→ℝ)=(v.1 i:Plane→ℝ) from funext (e i)]
  exact (D i).contDiff.of_le (by exact_mod_cast (show N≤m+N+2 by omega))

end Native

end TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
end
