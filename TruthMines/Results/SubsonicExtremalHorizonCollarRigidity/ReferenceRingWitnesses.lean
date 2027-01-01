/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceRingCalibration
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceRingVacuum
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.MPHorizonSpecializationTwist
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Literal twisted ring witnesses, including the free circle and the rotation axis

The perpendicular-twist estimate uses the actual horizon bilinear form
and the radial tangent plane, not an abstract model of the azimuthal
Gram matrix.
-/
@[expose] public noncomputable section
open Set Matrix Finset TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma ringKFlow_zero (q : E4) : mpPairRot 0 0 q=q := by
  ext i
  fin_cases i <;> simp [mpPairRot,mpRotVec,proj4,embed4,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4]

lemma ringKFlow_deriv (q : E4) :
    HasDerivAt (fun t : ℝ=>mpPairRot t 0 q) (ringCalK q) 0 := by
  apply hasDerivAt_pi.2
  intro i
  fin_cases i
  · simpa [mpPairRot,mpRotVec,proj4,embed4,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4,ringCalK,mpJ1] using
      ((Real.hasDerivAt_cos 0).mul_const (q 0)).fun_sub ((Real.hasDerivAt_sin 0).mul_const (q 1))
  · simpa [mpPairRot,mpRotVec,proj4,embed4,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4,ringCalK,mpJ1] using
      ((Real.hasDerivAt_sin 0).mul_const (q 0)).fun_add ((Real.hasDerivAt_cos 0).mul_const (q 1))
  · simpa [mpPairRot,mpRotVec,proj4,embed4,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4,ringCalK,mpJ1] using hasDerivAt_const (0:ℝ) (q 2)
  · simpa [mpPairRot,mpRotVec,proj4,embed4,mpEmbed1,mpEmbed2,mpEmbed3,mpEmbed4,ringCalK,mpJ1] using hasDerivAt_const (0:ℝ) (q 3)

lemma ringCalK_killing {free : Bool} (b ell : ℝ) {q : E4}
    (hq : q∈(ringShell free).crossSection) (u w : E4) :
    (∑ i : I4,ringCalK q i*D4 i (fun y=>sectionForm (referenceTwistedNHEKRing b ell) y u w) q)+
      sectionForm (referenceTwistedNHEKRing b ell) q (fderiv ℝ ringCalK q u) w+
      sectionForm (referenceTwistedNHEKRing b ell) q u (fderiv ℝ ringCalK q w)=0 := by
  have hs (i j : I) : ContDiffOn ℝ ∞ (fun x=>referenceTwistedNHEKRing b ell x i j)
      ((ringShell free).collar (ringShell free).r₀) := by
    rw [ringShell_collar];exact referenceRing_smooth b ell i j
  have hd := fun i j=>refSectionDifferentiable hs hq i j
  have h := refSectionLie_deriv hd (ringKFlow_zero q) (ringKFlow_zero u) (ringKFlow_zero w)
    (ringKFlow_deriv q) (ringKFlow_deriv u) (ringKFlow_deriv w)
  have he : (fun t=>sectionForm (referenceTwistedNHEKRing b ell) (mpPairRot t 0 q)
      (mpPairRot t 0 u) (mpPairRot t 0 w))=fun _ : ℝ=>sectionForm (referenceTwistedNHEKRing b ell) q u w := by
    funext t
    have hf := ringReference_shift_isometry b ell t 0 0 (embed4 0 q) (embed4 0 u) (embed4 0 w)
    unfold sectionForm
    simpa only [mpShiftRot,zero_smul,add_zero,mpPairRot_embed] using hf
  rw [he] at h
  rw [ringCalK_deriv,ringCalK_deriv]
  exact h.unique (hasDerivAt_const 0 _)

lemma ringReference_section_positive {free : Bool} {b ell : ℝ} (he : ell≠0) {q w : E4}
    (hq : q∈(ringShell free).crossSection) (hw : dot4 ((ringShell free).gradR q) w=0) (hn : w≠0) :
    0<sectionForm (referenceTwistedNHEKRing b ell) q w w := by
  have hx : embed4 0 q∈ringFullDomain := by change proj4 (embed4 0 q)∈ringShellDomain;simpa using (show q∈ringShellDomain from hq.1)
  have ht : mpCov (ringDR (embed4 0 q)) (embed4 0 w)=0 := by
    rw [← ringShell_tangent_cov free hx,proj4_embed4];exact hw
  exact referenceRing_section_pos he hx rfl ht (fun h=>hn (by have he := congrArg proj4 h; rw [proj4_embed4] at he; exact he.trans rfl))

lemma ringZ_tangent {q : E4} (hq : q∈(ringShell true).crossSection) :
    dot4 ((ringShell true).gradR q) (mpJ2 q)=0 := by
  have hx : embed4 0 q∈ringFullDomain := by change proj4 (embed4 0 q)∈ringShellDomain;simpa using (show q∈ringShellDomain from hq.1)
  rw [← proj4_embed4 0 q,ringShell_tangent_cov true hx,proj4_embed4,
    ringDR_cov_split,ringDP_cov]
  change ringN (embed4 0 q) 0*0+ringN (embed4 0 q) 1*0+
    ringN (embed4 0 q) 2*((q 2*(-q 3)+q 3*q 2)/ringP (embed4 0 q))=0
  ring

lemma ringZ_DN {q : E4} (hq : q∈(ringShell true).crossSection) :
    mpCov (ringDN1 (embed4 0 q)) (embed4 0 (mpJ2 q))=0 ∧
    mpCov (ringDN2 (embed4 0 q)) (embed4 0 (mpJ2 q))=0 ∧
    mpCov (ringDN3 (embed4 0 q)) (embed4 0 (mpJ2 q))=0 ∧
    mpCov (ringDPsi (embed4 0 q)) (embed4 0 (mpJ2 q))=1 := by
  have hx : embed4 0 q∈ringFullDomain := by change proj4 (embed4 0 q)∈ringShellDomain;simpa using (show q∈ringShellDomain from hq.1)
  have ht : mpCov (ringDR (embed4 0 q)) (embed4 0 (mpJ2 q))=0 := by
    rw [← ringShell_tangent_cov true hx,proj4_embed4];exact ringZ_tangent hq
  have hp := ringP_pos hx
  have hp2 : q 2^2+q 3^2≠0 := by
    have h := ringP_sq (embed4 0 q)
    change ringP (embed4 0 q)^2=q 2^2+q 3^2 at h
    rw [← h];exact pow_ne_zero _ hp.ne'
  rw [ringDN1_cov,ringDN2_cov,ringDN3_cov,ht,ringDP_cov,ringDPsi_cov]
  simp only [mul_zero,sub_zero]
  constructor
  · change (0:ℝ)/ringR (embed4 0 q)=0
    exact zero_div _
  constructor
  · change (0:ℝ)/ringR (embed4 0 q)=0
    exact zero_div _
  constructor
  · change ((q 2*(-q 3)+q 3*q 2)/ringP (embed4 0 q))/ringR (embed4 0 q)=0
    ring
  · change (q 2*q 2-q 3*(-q 3))/(q 2^2+q 3^2)=1
    field_simp [hp2];ring

lemma ringFree_gram {q : E4} (hq : q∈(ringShell true).crossSection) :
    let γ := sectionForm (referenceTwistedNHEKRing 2 1) q
    let A := ringKK (embed4 0 q)
    γ (ringCalK q) (ringCalK q)=A ∧ γ (ringCalK q) (mpJ2 q)=2*A ∧
      γ (mpJ2 q) (mpJ2 q)=4*A+1 := by
  dsimp only
  have hd := ringZ_DN hq
  have hW : mpCov (ringW (embed4 0 q)) (embed4 0 (mpJ2 q))=0 := by
    rw [ringW_cov,hd.1,hd.2.1];ring
  refine ⟨ringCalKK_eq 2 1 hq,?_,?_⟩
  · rw [ringCalK_flat_eq 2 1 hq]
    have h : mpCov (ringKFlat 2 (embed4 0 q)) (embed4 0 (mpJ2 q))=
        (2/(1+ringN (embed4 0 q) 2^2))*(mpCov (ringW (embed4 0 q)) (embed4 0 (mpJ2 q))+
          2*ringSinSq (embed4 0 q)*mpCov (ringDPsi (embed4 0 q)) (embed4 0 (mpJ2 q))) := by
      simp [mpCov,ringKFlat,Fin.sum_univ_five];ring
    rw [h,hW,hd.2.2.2]
    unfold ringKK
    ring
  · unfold sectionForm
    rw [referenceRing_form,hd.1,hd.2.1,hd.2.2.1,hd.2.2.2,hW]
    simp only [embed4_zero_coord,zero_mul,mul_zero,zero_add,add_zero,mul_one]
    unfold ringPP ringKK
    ring

lemma ringFree_margin {q : E4} (hq : q∈(ringShell true).crossSection) :
    let A := ringKK (embed4 0 q)
    A/(4*A+1)≤(1-(5/9:ℝ))*ringCalGamma q := by
  dsimp only
  let x := embed4 0 q
  let s := ringSinSq x
  have hx : x∈ringFullDomain := by change proj4 (embed4 0 q)∈ringShellDomain;simpa using (show q∈ringShellDomain from hq.1)
  have hs : 0≤s := by unfold s ringSinSq; positivity
  have hn := ringN_sq hx
  change s+ringN x 2^2=1 at hn
  have hs1 : s≤1 := by nlinarith [sq_nonneg (ringN x 2)]
  have hd : 0<2-s := by linarith
  have hdd : 0<7*s+2 := by linarith
  have hA : ringKK x=2*s/(2-s) := by
    unfold ringKK
    change 2*s/(1+ringN x 2^2)=_
    rw [show 1+ringN x 2^2=2-s by linarith]
  have hΓ : ringCalGamma q=(2-s)/2 := by
    unfold ringCalGamma ringGam
    change (1+ringN x 2^2)/2=_
    rw [show 1+ringN x 2^2=2-s by linarith]
  change ringKK x/(4*ringKK x+1)≤_
  rw [hA,hΓ]
  have he : 4*(2*s/(2-s))+1=(7*s+2)/(2-s) := by field_simp [hd.ne'];ring
  rw [he,div_div_div_cancel_right₀ hd.ne']
  apply (div_le_iff₀ hdd).2
  have h := mul_nonneg (sub_nonneg.mpr hs1) (show 0≤7*s+4 by linarith)
  nlinarith

lemma ringFree_subsonic {q w : E4} (hq : q∈(ringShell true).crossSection)
    (hw : dot4 ((ringShell true).gradR q) w=0)
    (hZw : sectionForm (referenceTwistedNHEKRing 2 1) q (mpJ2 q) w=0) :
    (sectionForm (referenceTwistedNHEKRing 2 1) q (ringCalK q) w)^2≤
      (1-(5/9:ℝ))*ringCalGamma q*sectionForm (referenceTwistedNHEKRing 2 1) q w w := by
  let γ := sectionForm (referenceTwistedNHEKRing 2 1) q
  let k := ringCalK q
  let Z := mpJ2 q
  let A := ringKK (embed4 0 q)
  have h := ringFree_gram hq
  have hkk : γ k k=A := h.1
  have hkZ : γ k Z=2*A := h.2.1
  have hZZ : γ Z Z=4*A+1 := h.2.2
  have hA : 0≤A := by unfold A ringKK ringSinSq;positivity
  have hZpos : 0<4*A+1 := by linarith
  have hsym (u v : E4) : γ u v=γ v u := sectionForm_symm (referenceRing_symm 2 1 (embed4 0 q)) u v
  have hsub (u v w : E4) : γ (u-v) w=γ u w-γ v w := sectionForm_sub_left _ _ _ _ _
  have hsmul (c : ℝ) (u w : E4) : γ (c • u) w=c*γ u w := sectionForm_smul_left _ _ _ _ _
  let c := (2*A)/(4*A+1)
  let W := k-c • Z
  have hWZ : γ W Z=0 := by unfold W c;rw [hsub,hsmul,hkZ,hZZ];field_simp [hZpos.ne'];ring
  have hZw' : γ Z w=0 := hZw
  have hWw : γ W w=γ k w := by unfold W;rw [hsub,hsmul,hZw'];ring
  have hWW : γ W W=A/(4*A+1) := by
    calc
      γ W W=γ W k-c*γ W Z := by
        conv_lhs=>rw [hsym W W]
        change γ (k-c • Z) W=_
        rw [hsub,hsmul,hsym k W,hsym Z W]
      _ = A-c*(2*A) := by rw [hWZ,mul_zero,sub_zero];unfold W;rw [hsub,hsmul,hkk,hsym Z k,hkZ]
      _ = _ := by unfold c;field_simp [hZpos.ne'];ring
  have hk := ringCalK_tangent true hq.1
  have hZ := ringZ_tangent hq
  have ht : dot4 ((ringShell true).gradR q) W=0 := by
    change ((ringShell true).gradR q) ⬝ᵥ (k-c • Z)=0
    rw [dotProduct_sub,dotProduct_smul]
    change dot4 ((ringShell true).gradR q) k-c*dot4 ((ringShell true).gradR q) Z=0
    rw [hk,hZ,mul_zero,sub_zero]
  have hca := sectionForm_cauchy (referenceRing_symm 2 1 (embed4 0 q))
    (fun _ hu hn=>ringReference_section_positive (b:=2) (ell:=1) one_ne_zero hq hu hn) ht hw
  change (γ W w)^2≤γ W W*γ w w at hca
  rw [hWw,hWW] at hca
  have hww : 0≤γ w w := by
    by_cases hn : w=0
    · subst w;simp [γ,sectionForm,form,embed4_zero_zero]
    · exact (ringReference_section_positive (b:=2) (ell:=1) one_ne_zero hq hw hn).le
  exact hca.trans (mul_le_mul_of_nonneg_right (ringFree_margin hq) hww)

lemma ringHorizon_R {free : Bool} {x : E} (hx : x∈(ringShell free).horizon) :
    ringR x=1 := sub_eq_zero.mp hx.2

theorem referenceRing_subsonic_of_margin (free : Bool) (b ell Ω δ : ℝ)
    (he : ell≠0) (hδ : 0<δ)
    (hm : ∀ q∈(ringShell free).crossSection,(ringShell free).rotGen q≠0→∀ w : E4,
      dot4 ((ringShell free).gradR q) w=0→
      sectionForm (referenceTwistedNHEKRing b ell) q ((ringShell free).rotGen q) w=0→
      (sectionForm (referenceTwistedNHEKRing b ell) q (ringCalK q) w)^2≤
        (1-δ)*ringCalGamma q*sectionForm (referenceTwistedNHEKRing b ell) q w w) :
    SubsonicExtremalCollarVacuum (ringShell free) Ω (referenceTwistedNHEKRing b ell)
      ringCalGamma ringCalK δ where
  smooth i j := by rw [ringShell_collar];exact referenceRing_smooth b ell i j
  symmetric x _ := referenceRing_symm b ell x
  section_spacelike x hx w ht hn := by
    have hx' : x∈ringFullDomain := hx.1
    rw [ringShell_tangent_cov free hx'] at ht
    exact referenceRing_section_pos he hx' rfl ht (fun h=>hn (by have he := congrArg proj4 h; rw [proj4_embed4] at he; exact he.trans rfl))
  stationary_isometry s x _ u v := referenceRing_stationary free b ell Ω s x u v
  vacuum x hx i j := referenceRing_vacuum b he hx.1 i j
  gaussian_null x hx w := by rw [← ringDR_eq free hx.1];exact referenceRing_gaussian_null b ell hx.1 w
  horizon_null x hx := by rw [ringReference00,ringHorizon_R hx];ring
  horizon_orthog x hx w hw := by
    rw [ringReference0w b ell x _ rfl,ringHorizon_R hx,← ringShell_tangent_cov free hx.1,hw];ring
  zero_surface_gravity x hx := by rw [ringReference_radial00 free b ell hx.1,ringHorizon_R hx];ring
  smooth_Γ := ringCalGamma_smooth
  smooth_k i := (contDiff_pi.1 ringCalK_smooth i).contDiffOn
  pos_Γ q _ := ringGam_pos (embed4 0 q)
  tangent_k q hq := ringCalK_tangent free hq
  rot_invariant_Γ θ q _ := ringCalGamma_invariant free θ q
  rot_equivariant_k θ q _ := ringCalK_equivariant free θ q
  k_preserves_Γ q hq := ringCalK_preserves_Gamma hq
  k_killing_section q hq u w _ _ := ringCalK_killing b ell hq u w
  twist_calibration q hq w _ := ringTwist_ref b ell hq w
  lapse_calibration q hq := ringLapse_ref b ell hq
  margin_pos := hδ
  subsonic_perp_twist := hm

theorem referenceRing_axis_witness (Ω : ℝ) :
    SubsonicExtremalCollarVacuum (ringShell false) Ω (referenceTwistedNHEKRing 0 1)
      ringCalGamma ringCalK 1 := by
  apply referenceRing_subsonic_of_margin false 0 1 Ω 1 one_ne_zero zero_lt_one
  intro q _ _ w _ hw
  rw [ringRotGen] at hw
  change sectionForm (referenceTwistedNHEKRing 0 1) q (ringCalK q) w=0 at hw
  rw [hw]
  norm_num

theorem referenceRing_free_witness (Ω : ℝ) :
    SubsonicExtremalCollarVacuum (ringShell true) Ω (referenceTwistedNHEKRing 2 1)
      ringCalGamma ringCalK (5/9) := by
  apply referenceRing_subsonic_of_margin true 2 1 Ω (5/9) one_ne_zero (by norm_num)
  intro q hq _ w hw hZw
  rw [ringRotGen] at hZw
  change sectionForm (referenceTwistedNHEKRing 2 1) q (mpJ2 q) w=0 at hZw
  exact ringFree_subsonic hq hw hZw

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
