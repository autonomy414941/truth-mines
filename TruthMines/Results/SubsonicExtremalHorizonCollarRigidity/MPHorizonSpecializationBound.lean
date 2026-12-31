/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.MPHorizonSpecializationTwist
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All-spin positive margin in the frozen subsonicity condition
-/
@[expose] public noncomputable section
open Set Matrix Finset TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma mpAngle_diff_sq {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (mpAngle1 a b-mpAngle2 a b)^2=(a-b)^2/(4*a*b) := by
  unfold mpAngle1 mpAngle2
  field_simp [ha.ne',hb.ne']
  ring_nf
  rw [Real.sq_sqrt (mul_nonneg ha.le hb.le)]
  ring

lemma mpSubsonic_reference {a b r₀ : ℝ} (ha : 0<a) (hb : 0<b) {h₀ : 0<r₀} {h₁ : r₀<1}
    {q : E4} (hq : q∈(mpShell r₀ h₀ h₁).crossSection) (w : E4)
    (hw : dot4 ((mpShell r₀ h₀ h₁).gradR q) w=0)
    (hZw : sectionForm (referenceMP a b) q (mpCalZ q) w=0) :
    (sectionForm (referenceMP a b) q (mpCalK a b q) w)^2≤
      (1-mpMargin a b)*mpCalGamma a b q*sectionForm (referenceMP a b) q w w := by
  let γ := sectionForm (referenceMP a b) q
  let J := mpJ1 q
  let L := mpJ2 q
  let Z := J+L
  let y := mpYq1 q
  let z := mpYq2 q
  let u := mpUq a b q
  let v := mpVq a b q
  have hy : 0≤y := by unfold y mpYq1; positivity
  have hz : 0≤z := by unfold z mpYq2; positivity
  have hyz : y+z=1 := mpYq_sum hq
  have hU : 0<u := by
    unfold u
    rw [← mpUq_eq hq]
    apply mpU_pos ha hb
    rw [mpRho_embed,mpSection_rho hq]
    norm_num
  have hV : 0<v := by
    change 0<a*y+b*z
    by_cases h : y=0
    · rw [h,show z=1 by linarith,mul_zero,mul_one,zero_add];exact hb
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (lt_of_le_of_ne hy (Ne.symm h))) (mul_nonneg hb.le hz)
  have hL := add_pos ha hb
  have huv : u+v=a+b := by
    change a*z+b*y+(a*y+b*z)=a+b
    linear_combination (a+b)*hyz
  have hA : γ J J=(a+b)*a*y+((a+b)/u)*a^2*y^2 := (mpAngle_gram (a:=a) (b:=b) hq).1
  have hB : γ J L=((a+b)/u)*a*b*y*z := (mpAngle_gram (a:=a) (b:=b) hq).2.1
  have hC : γ L L=(a+b)*b*z+((a+b)/u)*b^2*z^2 := (mpAngle_gram (a:=a) (b:=b) hq).2.2
  have hsym (u w : E4) : γ u w=γ w u := sectionForm_symm (referenceMP_symm a b (embed4 0 q)) u w
  have hadd (x y z : E4) : γ (x+y) z=γ x z+γ y z := sectionForm_add_left _ _ _ _ _
  have hsmul (c : ℝ) (x y : E4) : γ (c • x) y=c*γ x y := sectionForm_smul_left _ _ _ _ _
  have hsub (x y z : E4) : γ (x-y) z=γ x z-γ y z := sectionForm_sub_left _ _ _ _ _
  have hZZ : γ Z Z=(a+b)^2*v/u := by
    unfold Z
    rw [hadd,hsym J (J+L),hsym L (J+L),hadd,hadd,hsym L J,hA,hB,hC]
    change _=(a+b)^2*v/u
    have hv : v=a*y+b*z := rfl
    rw [← huv,hv] at ⊢
    field_simp [hU.ne']
    ring
  have hZZpos : 0<γ Z Z := by rw [hZZ];positivity
  have hdet : γ J J*γ L L-(γ J L)^2=(a+b)^3*a*b*y*z/u := by
    rw [hA,hB,hC]
    calc
      _ = (a+b)^2*a*b*y*z*(u+v)/u := by
        change _=(a+b)^2*a*b*y*z*(u+(a*y+b*z))/u
        field_simp [hU.ne']
        ring
      _ = _ := by rw [huv];ring
  let c := γ J Z/γ Z Z
  let W := J-c • Z
  have hWZ : γ W Z=0 := by
    unfold W c
    rw [hsub,hsmul]
    field_simp [hZZpos.ne']
    ring
  have hJZ : γ J Z=γ J J+γ J L := by
    change γ J (J+L)=_
    rw [hsym J (J+L),hadd,hsym L J]
  have hZsum : γ Z Z=γ J J+2*γ J L+γ L L := by
    change γ (J+L) (J+L)=_
    rw [hadd,hsym J (J+L),hsym L (J+L),hadd,hadd,hsym L J]
    ring
  have hWW : γ W W=(γ J J*γ L L-(γ J L)^2)/γ Z Z := by
    have h1 : γ W W=γ J J-c*γ J Z := by
      calc
        γ W W=γ W J-c*γ W Z := by
          change γ (J-c • Z) W=_
          rw [hsub,hsmul,hsym J W,hsym Z W]
        _ = γ J J-c*γ J Z := by rw [hWZ,mul_zero,sub_zero];unfold W;rw [hsub,hsmul,hsym Z J]
    apply (eq_div_iff hZZpos.ne').2
    rw [h1]
    unfold c
    calc
      _ = γ J J*γ Z Z-γ J Z*((γ J Z/γ Z Z)*γ Z Z) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hZZpos.ne',hJZ,hZsum];ring
  have htJ : dot4 ((mpShell r₀ h₀ h₁).gradR q) J=0 := mpJ1_tangent hq
  have htL : dot4 ((mpShell r₀ h₀ h₁).gradR q) L=0 := mpJ2_tangent hq
  have htW : dot4 ((mpShell r₀ h₀ h₁).gradR q) W=0 := by
    unfold W Z
    simp only [dot4_eq_dotProduct,dotProduct_sub,dotProduct_smul,dotProduct_add,smul_eq_mul] at *
    rw [htJ,htL]
    ring
  have hca := sectionForm_cauchy (referenceMP_symm a b (embed4 0 q))
    (fun _ hu hn=>mpSection_positive ha hb hq hu hn) htW hw
  change (γ W w)^2≤γ W W*γ w w at hca
  have hZw' : γ Z w=0 := hZw
  have hWw : γ W w=γ J w := by unfold W; rw [hsub,hsmul,hZw'];ring
  have hLw : γ L w= -γ J w := by
    unfold Z at hZw'
    rw [hadd] at hZw'
    linarith
  have hKw : γ (mpCalK a b q) w=(mpAngle1 a b-mpAngle2 a b)*γ W w := by
    unfold mpCalK
    change γ (mpAngle1 a b • J+mpAngle2 a b • L) w=_
    rw [hadd,hsmul,hsmul,hLw,hWw]
    ring
  have hscaled := mul_le_mul_of_nonneg_left hca (sq_nonneg (mpAngle1 a b-mpAngle2 a b))
  have hWnorm : (mpAngle1 a b-mpAngle2 a b)^2*γ W W=(a+b)*y*z*(a-b)^2/(4*v) := by
    rw [hWW,hdet,hZZ,mpAngle_diff_sq ha hb]
    field_simp [ha.ne',hb.ne',hL.ne',hU.ne',hV.ne']
  have hww : 0≤γ w w := by
    by_cases h : w=0
    · subst w; simp [γ,sectionForm,form,embed4_zero_zero]
    · exact (mpSection_positive ha hb hq hw h).le
  have hGamma : mpCalGamma a b q=(a+b)*u/4 := by
    unfold mpCalGamma mpGamma
    rw [mpUq_eq hq]
  have hbnd : (a+b)*y*z*(a-b)^2/(4*v)≤(1-mpMargin a b)*mpCalGamma a b q := by
    rw [hGamma]
    exact mpMargin_bound_algebra ha hb hy hz hyz
  change (γ (mpCalK a b q) w)^2≤_ * γ w w
  rw [hKw,mul_pow]
  apply le_trans hscaled
  calc
    _ = ((mpAngle1 a b-mpAngle2 a b)^2*γ W W)*γ w w := by ring
    _ ≤ _ := by rw [hWnorm]; exact mul_le_mul_of_nonneg_right hbnd hww

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
