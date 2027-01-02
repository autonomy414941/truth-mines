/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticUnitLineLapseRate
import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticCartan

/-! # Local proper-distance rates when the actual tilt vanishes

The closed repeated-Weyl unit-line equation and the true sectional
Cartan equation yield the reciprocal scale's second normal derivative.
The static tangential Hessian gives the cross equation without
division by the lapse, and its nonzero horizon gradient forces zero
normal reciprocal derivative at the actual horizon. Tilt zero is
explicit on a local open set; no global product or orbit is asserted.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

/-- The true signed reciprocal derivative in the local unit line. -/
def staticReciprocalLineRate (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (nu : Fld) : M→ℝ :=
  fun p=>mvfderiv I3 (staticReciprocalScale S hgap) p (nu p)

private def staticLineH (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (nu : Fld) : M→ℝ :=
  fun p=> -(mvfderiv I3 (staticWeylScale S hgap) p (nu p))/staticWeylScale S hgap p

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem staticReciprocalLineRate_product (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (nu : Fld) (p : M) :
    staticReciprocalLineRate S hgap nu p =
      staticLineH S hgap nu p*staticReciprocalScale S hgap p := by
  let r := staticWeylScale S hgap
  let w := staticReciprocalScale S hgap
  have rp : r p≠0 := (staticWeylScale_pos S hgap p).ne'
  have hr := (staticWeylScale_smooth S hgap p).mdifferentiableAt (by simp)
  have hw := (staticReciprocalScale_smooth S hgap p).mdifferentiableAt (by simp)
  have he : r*w=fun _=>1 := by
    funext q
    change r q*(r q)⁻¹=1
    exact mul_inv_cancel₀ (staticWeylScale_pos S hgap q).ne'
  have h : mvfderiv I3 (r*w) p (nu p)=r p*mvfderiv I3 w p (nu p)+w p*mvfderiv I3 r p (nu p) := by
    rw [mvfderiv_mul hr hw]
    simp only [add_apply,smul_apply,smul_eq_mul]
    rfl
  rw [he,mvfderiv_const,zero_apply] at h
  change mvfderiv I3 w p (nu p)= -(mvfderiv I3 r p (nu p))/r p*w p
  field_simp [rp]
  linarith only [h]

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem staticLineH_smoothAt (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (nu : Fld) {p : M}
    (hn : ContMDiffAt I3 I3.tangent ∞ (T% nu) p) :
    ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (staticLineH S hgap nu) p := by
  let r := staticWeylScale S hgap
  have hr := staticWeylScale_smooth S hgap p
  have hD := staticScalarRate_smoothAt r nu hr hn
  have hs := hD.neg.mul (hr.inv₀ (staticWeylScale_pos S hgap p).ne')
  apply hs.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun q=>div_eq_mul_inv _ _

private theorem staticZeroTilt_line_covariant (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀q∈U,S.g.form q (nu q) (nu q)=1 ∧
      ∀v,staticWeyl3 S q (nu q) v=staticWeylLargest S hgap q*S.g.form q (nu q) v)
    {p : M} (hp : p∈U) (ht : staticTilt S hgap nu p=0) (v : TangentSpace I3 p) :
    S.cov nu p v=staticLineH S hgap nu p •
      (v-S.g.form p (nu p) v • nu p) := by
  let r := staticWeylScale S hgap
  let B := riemannianGrad S.g r
  let d := mvfderiv I3 r p (nu p)/r p
  have hP := (staticTilt_eq_zero_iff S hgap nu p).mp ht
  change B p-S.g.form p (nu p) (B p) • nu p=0 at hP
  have hb := sub_eq_zero.mp hP
  rw [S.g.symmetric p (nu p) (B p),riemannianGrad_pair] at hb
  have hD := staticRepeated_unitLine_covariant S hgap hU nu hn he hp v
  change S.cov nu p v=(S.g.form p (nu p) v/r p) • B p-d • v at hD
  have hH : staticLineH S hgap nu p= -d := by
    change -(mvfderiv I3 r p (nu p))/r p= -(mvfderiv I3 r p (nu p)/r p)
    rw [neg_div]
  rw [hH]
  calc
    _ = (S.g.form p (nu p) v*d) • nu p-d • v := by
      rw [hD,hb,smul_smul]
      have hscalar : S.g.form p (nu p) v/r p*mvfderiv I3 r p (nu p)=
        S.g.form p (nu p) v*d := by dsimp [d]; ring
      rw [hscalar]
    _ = _ := by rw [smul_sub,smul_smul,neg_smul,neg_mul,neg_smul,mul_comm d]; abel

private theorem staticZeroTilt_lapse_gradient (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀q∈U,S.g.form q (nu q) (nu q)=1 ∧
      ∀v,staticWeyl3 S q (nu q) v=staticWeylLargest S hgap q*S.g.form q (nu q) v)
    {p : M} (hp : p∈U) (ht : staticTilt S hgap nu p=0) :
    riemannianGrad S.g S.V p=staticUnitLineLapseRate S nu p • nu p := by
  let Q := staticTransverseProjection S p (nu p) (riemannianGrad S.g S.V p)
  have hP := (staticTilt_eq_zero_iff S hgap nu p).mp ht
  have h := staticTilt_projected_product S hgap hU nu hn he hp
  change S.V p • staticTransverseProjection S p (nu p)
    (riemannianGrad S.g (staticWeylScale S hgap) p)= -(staticWeylScale S hgap p) • Q at h
  rw [hP,smul_zero] at h
  have hQ : Q=0 := (smul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr (staticWeylScale_pos S hgap p).ne')
  change riemannianGrad S.g S.V p-S.g.form p (nu p) (riemannianGrad S.g S.V p) • nu p=0 at hQ
  rw [S.g.symmetric p (nu p) (riemannianGrad S.g S.V p),staticGrad_pair] at hQ
  exact sub_eq_zero.mp hQ

/-- A true local ordered frame around the point with the prescribed
actual top unit section as its literal zeroth field. -/
private theorem staticLine_exists_ordered_frame (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀q∈U,S.g.form q (nu q) (nu q)=1 ∧
      ∀v,staticWeyl3 S q (nu q) v=staticWeylLargest S hgap q*S.g.form q (nu q) v)
    {p : M} (hp : p∈U) :
    ∃ W : Set M, IsOpen W ∧ p∈W ∧ W⊆U ∧ ∃ F : StaticWeylFrame S W,
      F.e 0=nu ∧ ∀q∈W,∀i,F.ell i q=staticWeylValues S hgap q i := by
  have hreg : p∈staticWeylStrictSet S hgap ∪ staticWeylRepeatedOpenSet S hgap := by
    rw [staticWeylRepeatedOpenSet_eq_univ S hgap,union_univ]
    trivial
  obtain ⟨A,hA,hpa,F,hF⟩ := staticWeyl_exists_regular_frame S hgap hreg
  let W := U∩A
  let e (i : Fin 3) : Fld := if i=0 then nu else F.e i
  have htop (q : M) (hq : q∈W) (v : TangentSpace I3 q) :
      staticWeyl3 S q (F.e 0 q) v=staticWeylLargest S hgap q*S.g.form q (F.e 0 q) v := by
    rw [F.eigen q hq.2 0,hF q hq.2 0,staticWeylValues_zero]
  let G : StaticWeylFrame S W :=
    { e:=e,ell:=F.ell
      smooth:=by
        intro i
        by_cases hi : i=0
        · simpa only [e,hi,ite_true] using hn.mono (inter_subset_left : W⊆U)
        · simpa only [e,hi,ite_false] using (F.smooth i).mono (inter_subset_right : W⊆A)
      orthonormal:=by
        intro q hq i j
        rcases staticWeyl_unit_sections_sign S hgap q (F.e 0 q) (nu q)
          (by simpa using F.orthonormal q hq.2 0 0) (he q hq.1).1 (htop q hq) (he q hq.1).2 with h|h
        · fin_cases i <;> fin_cases j <;> simp [e,h,F.orthonormal q hq.2]
        · fin_cases i <;> fin_cases j <;> simp [e,h,F.orthonormal q hq.2]
      eigen:=by
        intro q hq i v
        by_cases hi : i=0
        · subst i
          change staticWeyl3 S q (nu q) v=F.ell 0 q*S.g.form q (nu q) v
          rw [hF q hq.2 0,staticWeylValues_zero]
          exact (he q hq.1).2 v
        · simpa only [e,hi,ite_false] using F.eigen q hq.2 i v }
  exact ⟨W,hU.inter hA,⟨hp,hpa⟩,inter_subset_left,G,rfl,fun q hq i=>hF q hq.2 i⟩

private theorem staticZeroTilt_frame_rates (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (F : StaticWeylFrame S U)
    (hF : ∀q∈U,∀i,F.ell i q=staticWeylValues S hgap q i)
    (htilt : ∀q∈U,staticTilt S hgap (F.e 0) q=0)
    {p : M} (hp : p∈U) :
    let nu := F.e 0
    let H := staticLineH S hgap nu
    let r := staticWeylScale S hgap
    mvfderiv I3 H p (nu p)=(r p)^3/2-S.Λ/3-(H p)^2 ∧
      staticUnitLineLapseRate S nu p * H p=S.V p*((r p)^3/2-S.Λ/3) := by
  let nu := F.e 0
  let H := staticLineH S hgap nu
  let r := staticWeylScale S hgap
  have he (q : M) (hq : q∈U) : S.g.form q (nu q) (nu q)=1 ∧
      ∀v,staticWeyl3 S q (nu q) v=staticWeylLargest S hgap q*S.g.form q (nu q) v := by
    refine ⟨by simpa using F.orthonormal q hq 0 0,?_⟩
    intro v
    rw [show nu q=F.e 0 q from rfl,F.eigen q hq 0,hF q hq 0,staticWeylValues_zero]
  have hc (q : M) (hq : q∈U) (v : TangentSpace I3 q) :=
    staticZeroTilt_line_covariant S hgap hU nu (F.smooth 0) he hq (htilt q hq) v
  have h01 (q : M) (hq : q∈U) : F.h 0 1 q=H q := by
    change S.g.form q (S.cov nu q (F.e 1 q)) (F.e 1 q)=_
    rw [hc q hq]
    simp [nu,F.orthonormal q hq]
    rfl
  have h00 (q : M) (hq : q∈U) (i : Fin 3) : F.connection 0 0 i q=0 := by
    change S.g.form q (S.cov nu q (nu q)) (F.e i q)=0
    rw [hc q hq]
    simp [(he q hq).1]
  have h10 (q : M) (hq : q∈U) : F.h 1 0 q=0 := by
    change F.connection 0 1 0 q=0
    rw [F.connection_skew hU hq 0 1 0,h00 q hq 1,neg_zero]
  have h20 : F.h 2 0 p=0 := by
    change F.connection 0 2 0 p=0
    rw [F.connection_skew hU hp 0 2 0,h00 p hp 2,neg_zero]
  have h102 : F.connection 1 0 2 p=0 := by
    change S.g.form p (S.cov nu p (F.e 1 p)) (F.e 2 p)=0
    rw [hc p hp]
    simp [nu,F.orthonormal p hp]
  have h201 : F.connection 2 0 1 p=0 := by
    change S.g.form p (S.cov nu p (F.e 2 p)) (F.e 1 p)=0
    rw [hc p hp]
    simp [nu,F.orthonormal p hp]
  have hD01 : F.directional 0 (F.h 0 1) p=mvfderiv I3 H p (nu p) := by
    have hEq : F.h 0 1=ᶠ[𝓝 p] H := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact h01 q hq
    unfold StaticWeylFrame.directional
    rw [show mvfderiv I3 (F.h 0 1) p=mvfderiv I3 H p from hEq.mfderiv_eq]
  have hD10 : F.directional 1 (F.h 1 0) p=0 := by
    have hEq : F.h 1 0=ᶠ[𝓝 p] fun _=>0 := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact h10 q hq
    unfold StaticWeylFrame.directional
    rw [show mvfderiv I3 (F.h 1 0) p=mvfderiv I3 (fun _=>0) p from hEq.mfderiv_eq,mvfderiv_const,zero_apply]
  have hsec := F.sectional_h_equation hU hp (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
  have hlower := F.repeated_lower hgap hF hp
  have htop : F.ell 0 p=(r p)^3 := by rw [hF p hp 0,staticWeylValues_zero,staticWeylScale_cube]
  rw [F.sectional_eq hU hp (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide),
    hlower.2,htop,hD01,hD10,h01 p hp,h10 p hp,h20,h102,h201] at hsec
  have hRic : mvfderiv I3 H p (nu p)=(r p)^3/2-S.Λ/3-(H p)^2 := by linarith only [hsec]
  let A := staticUnitLineLapseRate S nu
  let B := riemannianGrad S.g S.V
  have hb : B=ᶠ[𝓝 p] A • nu := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact staticZeroTilt_lapse_gradient S hgap hU nu (F.smooth 0) he hq (htilt q hq)
  have hnu := (F.smooth 0 p hp).contMDiffAt (hU.mem_nhds hp)
  have hA := staticScalarRate_smoothAt S.V nu (S.V_smooth p) hnu
  have hB := S.gradV_smooth p
  have hcov := S.cov.isCovariantDerivativeOn.congr_of_eventuallyEq
    (hB.mdifferentiableAt (by simp)) ((hA.smul_section hnu).mdifferentiableAt (by simp))
    Filter.univ_mem hb
  rw [S.cov.isCovariantDerivativeOnUniv.leibniz (hnu.mdifferentiableAt (by simp))
    (hA.mdifferentiableAt (by simp))] at hcov
  have hpair := congrArg (fun D=>S.g.form p (D (F.e 1 p)) (F.e 1 p)) hcov
  change S.g.form p (S.cov B p (F.e 1 p)) (F.e 1 p) =
    S.g.form p (A p • S.cov nu p (F.e 1 p)+mvfderiv I3 A p (F.e 1 p) • nu p)
      (F.e 1 p) at hpair
  rw [hc p hp] at hpair
  simp only [nu,F.orthonormal p hp,ite_true,ite_false,show (0:Fin 3)≠1 by decide,
    zero_smul,sub_zero,map_add,add_apply,map_smul,smul_apply,smul_eq_mul,mul_one,mul_zero,add_zero] at hpair
  have hEss := S.static_ricci p (F.e 1 p) (F.e 1 p)
  change S.V p*S.ricci p (F.e 1 p) (F.e 1 p)=
    S.g.form p (S.cov B p (F.e 1 p)) (F.e 1 p)+S.Λ*S.V p*S.g.form p (F.e 1 p) (F.e 1 p) at hEss
  change S.g.form p (S.cov B p (F.e 1 p)) (F.e 1 p)=A p*H p at hpair
  rw [F.orthonormal p hp 1 1,hpair] at hEss
  simp only [ite_true,mul_one] at hEss
  have hW := F.eigen p hp 1 (F.e 1 p)
  change (2*S.Λ/3)*S.g.form p (F.e 1 p) (F.e 1 p)-S.ricci p (F.e 1 p) (F.e 1 p) =
    F.ell 1 p*S.g.form p (F.e 1 p) (F.e 1 p) at hW
  rw [F.orthonormal p hp 1 1,hlower.1,htop] at hW
  simp only [ite_true,mul_one] at hW
  have hcross : A p*H p=S.V p*((r p)^3/2-S.Λ/3) := by
    linear_combination -(S.V p)*hW-hEss
  exact ⟨hRic,hcross⟩

/-- Both genuine proper-distance equations and the original horizon
endpoint derivative, conditional only on the actual local zero tilt. -/
theorem staticZeroTilt_reciprocal_rates (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {U : Set M} (hU : IsOpen U)
    (nu : Fld) (hn : ContMDiffOn I3 I3.tangent ∞ (T% nu) U)
    (he : ∀q∈U,S.g.form q (nu q) (nu q)=1 ∧
      ∀v,staticWeyl3 S q (nu q) v=staticWeylLargest S hgap q*S.g.form q (nu q) v)
    (htilt : ∀q∈U,staticTilt S hgap nu q=0) {p : M} (hp : p∈U) :
    let w := staticReciprocalScale S hgap
    let r := staticWeylScale S hgap
    let d := staticReciprocalLineRate S hgap nu
    mvfderiv I3 d p (nu p)=((r p)^3/2-S.Λ/3)*w p ∧
    staticUnitLineLapseRate S nu p*d p=S.V p*((r p)^3/2-S.Λ/3)*w p ∧
    (p∈I3.boundary M→d p=0) := by
  obtain ⟨W,hW,hpW,hsub,F,hν,hF⟩ := staticLine_exists_ordered_frame S hgap hU nu hn he hp
  have h := staticZeroTilt_frame_rates S hgap hW F hF
    (fun q hq=>by rw [hν]; exact htilt q (hsub hq)) hpW
  rw [hν] at h
  let w := staticReciprocalScale S hgap
  let r := staticWeylScale S hgap
  let H := staticLineH S hgap nu
  let d := staticReciprocalLineRate S hgap nu
  let A := staticUnitLineLapseRate S nu
  obtain ⟨hRic,hcross⟩ := h
  have heq : d=H*w := funext (staticReciprocalLineRate_product S hgap nu)
  have hH := (staticLineH_smoothAt S hgap nu ((hn p hp).contMDiffAt (hU.mem_nhds hp))).mdifferentiableAt (by simp)
  have hw := (staticReciprocalScale_smooth S hgap p).mdifferentiableAt (by simp)
  have hD : mvfderiv I3 d p (nu p)=((r p)^3/2-S.Λ/3)*w p := by
    rw [heq,mvfderiv_mul hH hw]
    simp only [add_apply,smul_apply,smul_eq_mul]
    change H p*d p+w p*mvfderiv I3 H p (nu p)=_
    rw [show d p=H p*w p from congrFun heq p,hRic]
    ring
  have hC : A p*d p=S.V p*((r p)^3/2-S.Λ/3)*w p := by
    rw [show d p=H p*w p from congrFun heq p,←mul_assoc,hcross]
  refine ⟨hD,hC,?_⟩
  intro hpB
  have hnz := S.gradV_nonvanishing_boundary p hpB
  have hg := staticZeroTilt_lapse_gradient S hgap hU nu hn he hp (htilt p hp)
  have hA : A p≠0 := by
    intro hz
    apply hnz
    rw [hg,show staticUnitLineLapseRate S nu p=0 from hz,zero_smul]
  rw [S.V_zero_boundary p hpB,zero_mul,zero_mul] at hC
  exact (mul_eq_zero.mp hC).resolve_left hA

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
