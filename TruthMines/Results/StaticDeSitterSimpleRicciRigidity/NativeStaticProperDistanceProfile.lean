/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.Statement
import all TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticNoStrutODE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Proper-distance scalar classification

The actual scalar equations of the spherical static product have
(R'/V) constant on the positive interior. A nonzero value produces
the stated proper-distance SdS profile after choosing its orientation.
A zero value gives the constant Nariai radius, with the positive lapse
fixed by the elementary harmonic ODE and its true endpoint conditions.
The geometric hypotheses giving these equations are not assumed here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ContDiff Topology

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity

/-- Positivity of the actual lapse on the open interval is enough to
derive the constant ratio; smooth endpoint continuity closes the
nonsingular product relation, without dividing by the endpoint lapse. -/
theorem static_properDistance_ratio_constant {L : ℝ} (hL : 0<L)
    {U : Set ℝ} (hU : IsOpen U) (hcover : Icc 0 L⊆U)
    (R V : ℝ→ℝ) (hR : ContDiff ℝ 2 R) (hV : ContDiffOn ℝ 2 V U)
    (hvpos : ∀s∈Ioo 0 L,0<V s)
    (hcross : ∀s∈Ioo 0 L,deriv V s*deriv R s=V s*deriv (deriv R) s) :
    ∃ k : ℝ,∀s∈Icc 0 L,deriv R s=k*V s := by
  let Q := deriv R / V
  have hVAt (s : ℝ) (hs : s∈Icc 0 L) : ContDiffAt ℝ 2 V s :=
    (hV s (hcover hs)).contDiffAt (hU.mem_nhds (hcover hs))
  have hD (s : ℝ) (hs : s∈Ioo 0 L) : HasDerivAt Q 0 s := by
    have hR' := (((hR.contDiffAt (x := s)).derivWithin (m := 1) le_rfl).differentiableAt
      (by norm_num)).hasDerivAt
    have hV' := ((hVAt s (Ioo_subset_Icc_self hs)).differentiableAt (by norm_num)).hasDerivAt
    have h := hR'.div hV' (hvpos s hs).ne'
    have hz : deriv (deriv R) s*V s-deriv R s*deriv V s=0 := by
      linarith only [hcross s hs]
    simpa only [Q,hz,zero_div] using h
  have hm : L/2∈Ioo 0 L := ⟨by linarith,by linarith⟩
  let k := Q (L/2)
  have hEq : EqOn (deriv R) (fun s=>k*V s) (Ioo 0 L) := by
    intro s hs
    have h := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0:ℝ) L).isPreconnected
      (fun t ht=>(hD t ht).differentiableAt.differentiableWithinAt)
      (fun t ht=>(hD t ht).deriv) hs hm
    exact (div_eq_iff (hvpos s hs).ne').mp h
  have hRcont : ContinuousOn (deriv R) (Icc 0 L) := by
    intro s _
    exact ((hR.contDiffAt (x := s)).derivWithin (m := 1) le_rfl).continuousAt.continuousWithinAt
  have hVcont : ContinuousOn (fun s=>k*V s) (Icc 0 L) :=
    (hV.continuousOn.mono hcover).const_mul k
  refine ⟨k, Set.EqOn.of_subset_closure hEq hRcont hVcont Ioo_subset_Icc_self ?_⟩
  rw [closure_Ioo hL.ne]

/-- The literal reference Schwarzschild--de Sitter profile is
constructed from an actual increasing proper-distance radius. -/
private theorem static_properDistance_positive_profile {Λ m L k : ℝ}
    (hm : 0<m) (hL : 0<L) (hk : 0<k) (R V : ℝ→ℝ)
    (hR : ContDiff ℝ ∞ R)
    (hrpos : ∀s∈Icc 0 L,0<R s) (hv0 : V 0=0) (hvL : V L=0)
    (hvpos : ∀s∈Ioo 0 L,0<V s)
    (hRate : ∀s∈Icc 0 L,deriv R s=k*V s)
    (hE : ∀s∈Icc 0 L,(deriv R s)^2=1-2*m/R s-(Λ/3)*(R s)^2)
    (hODE : ∀s∈Icc 0 L,deriv (deriv R) s=m/(R s)^2-(Λ/3)*R s) :
    ∃ P : SubextremalSdSProfile Λ,P.L=L ∧ P.r=R ∧
      ∀s∈Icc 0 L,deriv P.r s=k*V s := by
  have h0 : 0∈Icc 0 L := ⟨le_rfl,hL.le⟩
  have hL' : L∈Icc 0 L := ⟨hL.le,le_rfl⟩
  have hd0 := hRate 0 h0
  rw [hv0,mul_zero] at hd0
  have hdL := hRate L hL'
  rw [hvL,mul_zero] at hdL
  have hdp (s : ℝ) (hs : s∈Ioo 0 L) : 0<deriv R s := by
    rw [hRate s (Ioo_subset_Icc_self hs)]
    exact mul_pos hk (hvpos s hs)
  have hmono : StrictMonoOn R (Icc 0 L) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hR.continuous.continuousOn
    intro s hs
    rw [interior_Icc] at hs
    exact hdp s hs
  have he0 := hE 0 h0
  have heL := hE L hL'
  rw [hd0,zero_pow (by norm_num : 2≠0)] at he0
  rw [hdL,zero_pow (by norm_num : 2≠0)] at heL
  let P : SubextremalSdSProfile Λ :=
    { m:=m, r_b:=R 0, r_c:=R L, L:=L, r:=R, hm:=hm,
      hr_b:=hrpos 0 h0, hr_lt:=hmono h0 hL' hL, hL:=hL,
      root_b:=he0.symm, root_c:=heL.symm, r_smooth:=hR,
      r_zero:=rfl, dr_zero:=hd0, r_end:=rfl, dr_end:=hdL,
      dr_pos:=hdp, energy:=hE, r_ode:=fun s hs=>⟨hrpos s hs,hODE s hs⟩ }
  exact ⟨P,rfl,rfl,hRate⟩

/-- The actual twice-differentiated radius reflected in proper
distance keeps its literal autonomous ODE. -/
private theorem static_properDistance_reverse_derivatives (R : ℝ→ℝ) (L : ℝ)
    (hR : ContDiff ℝ 2 R) :
    (∀s,deriv (fun t=>R (L-t)) s= -deriv R (L-s)) ∧
    ∀s,deriv (deriv (fun t=>R (L-t))) s=deriv (deriv R) (L-s) := by
  have hr (s : ℝ) : deriv (fun t=>R (L-t)) s= -deriv R (L-s) := by
    have h := ((hR.differentiable (by norm_num) (L-s)).hasDerivAt).comp s
      ((hasDerivAt_const s L).sub (hasDerivAt_id s))
    simpa only [Function.comp_def,id_eq,zero_sub,mul_neg_one] using h.deriv
  refine ⟨hr,?_⟩
  intro s
  rw [show deriv (fun t=>R (L-t))=fun t=>-deriv R (L-t) from funext hr]
  have h := (((hR.contDiffAt (x:=L-s)).derivWithin (m:=1) le_rfl).differentiableAt
    (by norm_num)).hasDerivAt.comp s ((hasDerivAt_const s L).sub (hasDerivAt_id s))
  change deriv (-(fun t=>deriv R (L-t))) s=deriv (deriv R) (L-s)
  simpa only [Function.comp_def,id_eq,zero_sub,mul_neg_one,neg_neg] using h.neg.deriv

/-- Positive Dirichlet solution of the actual harmonic lapse
equation, with the correct length and amplitude. -/
theorem static_properDistance_nariai_lapse {Λ L : ℝ} (hΛ : 0<Λ) (hL : 0<L)
    {U : Set ℝ} (hU : IsOpen U) (hcover : Icc 0 L⊆U)
    (V : ℝ→ℝ) (hV : ContDiffOn ℝ 2 V U)
    (hv0 : V 0=0) (hvL : V L=0) (hvpos : ∀s∈Ioo 0 L,0<V s)
    (hODE : ∀s∈Ioo 0 L,deriv (deriv V) s= -Λ*V s) :
    L=Real.pi/Real.sqrt Λ ∧ ∃c>0,∀s∈Icc 0 L,V s=c*Real.sin (Real.sqrt Λ*s) := by
  let w := Real.sqrt Λ
  have hw : 0<w := Real.sqrt_pos.2 hΛ
  have hw2 : w^2=Λ := Real.sq_sqrt hΛ.le
  let c := deriv V 0/w
  let F₀ := fun s=>V s-c*Real.sin (w*s)
  let F₁ := fun s=>deriv V s-c*w*Real.cos (w*s)
  have hVAt (s : ℝ) (hs : s∈Icc 0 L) : ContDiffAt ℝ 2 V s :=
    (hV s (hcover hs)).contDiffAt (hU.mem_nhds (hcover hs))
  have hF₀ (s : ℝ) (hs : s∈Icc 0 L) : HasDerivAt F₀ (F₁ s) s := by
    have hv := ((hVAt s hs).differentiableAt (by norm_num)).hasDerivAt
    have hsine := (((hasDerivAt_id s).const_mul w).sin).const_mul c
    have h := hv.sub hsine
    convert h using 1
    · rfl
    · change deriv V s-c*w*Real.cos (w*s)=deriv V s-c*(Real.cos (w*s)*(w*1))
      ring
  have hF₁ (s : ℝ) (hs : s∈Ioo 0 L) : HasDerivAt F₁ (-Λ*F₀ s) s := by
    have hv := (((hVAt s (Ioo_subset_Icc_self hs)).derivWithin (m:=1) le_rfl).differentiableAt
      (by norm_num)).hasDerivAt
    have hcos := (((hasDerivAt_id s).const_mul w).cos).const_mul (c*w)
    have h := hv.sub hcos
    convert h using 1
    · rfl
    · simp only [id_eq,mul_one,hODE s hs]
      change -Λ*(V s-c*Real.sin (w*s)) =
        -Λ*V s - c*w*(-Real.sin (w*s)*w)
      rw [show c*w*(-Real.sin (w*s)*w)= -c*Real.sin (w*s)*w^2 by ring,hw2]
      ring
  let A := fun s=> (F₁ s)^2+Λ*(F₀ s)^2
  have hAc : ContinuousOn A (Icc 0 L) := by
    intro s hs
    have hF₁c : ContinuousAt F₁ s :=
      (((hVAt s hs).derivWithin (m:=1) le_rfl).continuousAt).sub
        (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt).const_mul (c*w))
    exact ((hF₁c.pow 2).add (((hF₀ s hs).continuousAt.pow 2).const_mul Λ)).continuousWithinAt
  have hAd (s : ℝ) (hs : s∈Ioo 0 L) : HasDerivAt A 0 s := by
    have h := ((hF₁ s hs).pow 2).add (((hF₀ s (Ioo_subset_Icc_self hs)).pow 2).const_mul Λ)
    convert h using 1
    ring
  have hA := pole_constant_on_closed A hAc hAd
  have hF₀0 : F₀ 0=0 := by simp [F₀,hv0]
  have hF₁0 : F₁ 0=0 := by
    simp only [F₁,mul_zero,Real.cos_zero,mul_one,c]
    field_simp [hw.ne']
    ring
  have hA0 : A 0=0 := by simp [A,hF₁0,hF₀0]
  have hF (s : ℝ) (hs : s∈Icc 0 L) : F₀ s=0 := by
    have h := hA s hs
    rw [hA0] at h
    change (F₁ s)^2+Λ*(F₀ s)^2=0 at h
    by_contra hn
    have hh := mul_pos hΛ (sq_pos_of_ne_zero hn)
    linarith only [h,hh,sq_nonneg (F₁ s)]
  have hVeq (s : ℝ) (hs : s∈Icc 0 L) : V s=c*Real.sin (w*s) := sub_eq_zero.mp (hF s hs)
  have hπw : 0<Real.pi/w := div_pos Real.pi_pos hw
  let t := min L (Real.pi/w)/2
  have ht : t∈Ioo 0 L := by
    change 0<min L (Real.pi/w)/2 ∧ min L (Real.pi/w)/2<L
    exact ⟨div_pos (lt_min hL hπw) (by norm_num),by linarith [min_le_left L (Real.pi/w)]⟩
  have hwt : 0<w*t := mul_pos hw ht.1
  have hwtπ : w*t<Real.pi := by
    have hh : t≤Real.pi/w/2 := by
      dsimp [t]
      linarith [min_le_right L (Real.pi/w)]
    have h₁ := mul_le_mul_of_nonneg_left hh hw.le
    have h₂ : w*(Real.pi/w/2)=Real.pi/2 := by field_simp [hw.ne']
    rw [h₂] at h₁
    linarith [Real.pi_pos]
  have hc : 0<c := by
    have h := hvpos t ht
    rw [hVeq t (Ioo_subset_Icc_self ht)] at h
    exact (mul_pos_iff.mp h).resolve_right
      (fun h=> (not_lt_of_ge (Real.sin_pos_of_pos_of_lt_pi hwt hwtπ).le) h.2) |>.1
  have hsinL : Real.sin (w*L)=0 := by
    have h := hVeq L ⟨hL.le,le_rfl⟩
    rw [hvL] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hc.ne'
  have hlen : w*L=Real.pi := by
    rcases lt_trichotomy (w*L) Real.pi with h|h|h
    · exact ((Real.sin_pos_of_pos_of_lt_pi (mul_pos hw hL) h).ne' hsinL).elim
    · exact h
    · have hs : Real.pi/w∈Ioo 0 L := ⟨hπw,(div_lt_iff₀ hw).mpr (by rwa [mul_comm])⟩
      have hz := hvpos _ hs
      rw [hVeq _ (Ioo_subset_Icc_self hs),show w*(Real.pi/w)=Real.pi by field_simp [hw.ne'],
        Real.sin_pi,mul_zero] at hz
      exact (lt_irrefl 0 hz).elim
  exact ⟨(eq_div_iff hw.ne').mpr (by rwa [mul_comm]),c,hc,hVeq⟩

/-- Classification of the actual proper-distance scalar equations.
The SdS profile is exactly the frozen reference structure, with its
actual orientation and lapse scale. The alternative has the literal
Nariai radius, length and sine lapse. -/
theorem static_properDistance_classification {Λ m L : ℝ}
    (hΛ : 0<Λ) (hm : 0<m) (hL : 0<L)
    {U : Set ℝ} (hU : IsOpen U) (hcover : Icc 0 L⊆U)
    (R V : ℝ→ℝ) (hR : ContDiff ℝ ∞ R) (hV : ContDiffOn ℝ 2 V U)
    (hrpos : ∀s∈Icc 0 L,0<R s) (hv0 : V 0=0) (hvL : V L=0)
    (hvpos : ∀s∈Ioo 0 L,0<V s)
    (hODE : ∀s∈Icc 0 L,deriv (deriv R) s=m/(R s)^2-(Λ/3)*R s)
    (hE : ∀s∈Icc 0 L,(deriv R s)^2=1-2*m/R s-(Λ/3)*(R s)^2)
    (hcross : ∀s∈Ioo 0 L,deriv V s*deriv R s=V s*deriv (deriv R) s)
    (hVODE : ∀s∈Ioo 0 L,deriv (deriv V) s= -V s*(2*m/(R s)^3+Λ/3)) :
    (∃P : SubextremalSdSProfile Λ,P.L=L ∧ ∃c>0,∃reverse : Bool,
      ∀s∈Icc 0 L,R s=P.r (if reverse then L-s else s) ∧
        V s=c*deriv P.r (if reverse then L-s else s)) ∨
    (L=Real.pi/Real.sqrt Λ ∧ ∃c>0,∀s∈Icc 0 L,R s^2=Λ⁻¹ ∧
      V s=c*Real.sin (Real.sqrt Λ*s)) := by
  have hR2 : ContDiff ℝ 2 R := hR.of_le (by simp)
  obtain ⟨k,hRate⟩ := static_properDistance_ratio_constant hL hU hcover R V hR2 hV hvpos hcross
  rcases lt_trichotomy k 0 with hk|hk|hk
  · left
    let Rr := fun s=>R (L-s)
    let Vr := fun s=>V (L-s)
    have hRr : ContDiff ℝ ∞ Rr := hR.comp (contDiff_const.sub contDiff_id)
    obtain ⟨hr1,hr2⟩ := static_properDistance_reverse_derivatives R L hR2
    have hmI (s : ℝ) (hs : s∈Icc 0 L) : L-s∈Icc 0 L := ⟨by linarith [hs.2],by linarith [hs.1]⟩
    have hmO (s : ℝ) (hs : s∈Ioo 0 L) : L-s∈Ioo 0 L := ⟨by linarith [hs.2],by linarith [hs.1]⟩
    have hRate' : ∀s∈Icc 0 L,deriv Rr s= (-k)*Vr s := by
      intro s hs
      change deriv (fun t=>R (L-t)) s= (-k)*V (L-s)
      rw [hr1,hRate _ (hmI s hs)]
      ring
    have hE' : ∀s∈Icc 0 L,(deriv Rr s)^2=1-2*m/Rr s-(Λ/3)*(Rr s)^2 := by
      intro s hs
      change (deriv (fun t=>R (L-t)) s)^2=_
      rw [hr1,neg_sq]
      exact hE _ (hmI s hs)
    have hODE' : ∀s∈Icc 0 L,deriv (deriv Rr) s=m/(Rr s)^2-(Λ/3)*Rr s := by
      intro s hs
      change deriv (deriv (fun t=>R (L-t))) s=_
      rw [hr2]
      exact hODE _ (hmI s hs)
    have hv0' : Vr 0=0 := by simp [Vr,hvL]
    have hvL' : Vr L=0 := by simp [Vr,hv0]
    obtain ⟨P,hPL,hPr,hPd⟩ := static_properDistance_positive_profile hm hL (neg_pos.mpr hk)
      Rr Vr hRr (fun s hs=>hrpos _ (hmI s hs)) hv0' hvL'
      (fun s hs=>hvpos _ (hmO s hs)) hRate' hE' hODE'
    refine ⟨P,hPL,(-k)⁻¹,inv_pos.mpr (neg_pos.mpr hk),true,?_⟩
    intro s hs
    have hh := hPd (L-s) (hmI s hs)
    constructor
    · simp [hPr,Rr]
    · simp only [ite_true,hh,Vr]
      rw [show L-(L-s)=s by ring,← mul_assoc,inv_mul_cancel₀ (neg_ne_zero.mpr hk.ne),one_mul]
  · right
    have hRzero (s : ℝ) (hs : s∈Icc 0 L) : deriv R s=0 := by rw [hRate s hs,hk,zero_mul]
    have hRconst := pole_constant_on_closed R hR.continuous.continuousOn
      (fun s hs=>by
        have h := (hR.differentiable (by simp) s).hasDerivAt
        rwa [hRzero s (Ioo_subset_Icc_self hs)] at h)
    have h0 : 0∈Icc 0 L := ⟨le_rfl,hL.le⟩
    have hp0 := hrpos 0 h0
    have hs : L/2∈Ioo 0 L := ⟨by linarith,by linarith⟩
    have hs' := Ioo_subset_Icc_self hs
    have hev : deriv R =ᶠ[𝓝 (L/2)] fun _=>0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with s hs
      exact hRzero s (Ioo_subset_Icc_self hs)
    have hdd : deriv (deriv R) (L/2)=0 := by rw [hev.deriv_eq,deriv_const]
    have hmass := hODE (L/2) hs'
    rw [hdd,hRconst _ hs'] at hmass
    have hmass' : m=(Λ/3)*(R 0)^3 := by
      field_simp [hp0.ne'] at hmass
      nlinarith only [hmass]
    have hE₀ := hE 0 h0
    rw [hRzero 0 h0,zero_pow (by norm_num : 2≠0)] at hE₀
    have hquot : 2*m/R 0=2*(Λ/3)*(R 0)^2 := by
      rw [hmass']
      field_simp [hp0.ne']
    rw [hquot] at hE₀
    have hRinv : (R 0)^2=Λ⁻¹ := by
      rw [← one_div]
      apply (eq_div_iff hΛ.ne').mpr
      linarith only [hE₀]
    have hVh (s : ℝ) (hs : s∈Ioo 0 L) : deriv (deriv V) s= -Λ*V s := by
      rw [hVODE s hs,hRconst s (Ioo_subset_Icc_self hs),hmass']
      field_simp [hp0.ne']
      ring
    obtain ⟨hLen,c,hc,hVeq⟩ := static_properDistance_nariai_lapse hΛ hL hU hcover V hV hv0 hvL hvpos hVh
    exact ⟨hLen,c,hc,fun s hs=>⟨by rw [hRconst s hs,hRinv],hVeq s hs⟩⟩
  · left
    obtain ⟨P,hPL,hPr,hPd⟩ := static_properDistance_positive_profile hm hL hk R V hR
      hrpos hv0 hvL hvpos hRate hE hODE
    refine ⟨P,hPL,k⁻¹,inv_pos.mpr hk,false,?_⟩
    intro s hs
    simp only [Bool.false_eq_true,ite_false]
    refine ⟨by rw [hPr],?_⟩
    rw [hPd s hs,← mul_assoc,inv_mul_cancel₀ hk.ne',one_mul]

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
