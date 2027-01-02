/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentRawModelMatch
public import TruthMines.Results.KerrDeSitterUniqueness.B1GlobalEndgame
public import TruthMines.Results.KerrDeSitterUniqueness.CanonicalFluxExistence
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRegularRouthian
import Mathlib.Tactic

/-! Native signed model realizations. The time normalization of the
lapse changes only a constant in the first regular logarithmic field;
the fourth-order twist is matched using its actual global continuous
profile, not by division at the axes. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Background
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches.SeparationInverse.CurveClockFamily
variable {Λ J : ℝ} {K : FixedSpinAreaLevels Λ J} {B : K.MassBranches}
variable {S:B.SeparationInverse} (C:S.CurveClockFamily)

def RawModelAgrees (d:ℝ) (R:Space) (T:GlobalTwist R) : Prop :=
  R.μ⁻¹=C.inverseModulus d ∧ T.J=J ∧ ∃ c>0,∀p:OrbitPlane,
    regularRhoLog R p=C.rawFields 0 (d,p)+log c ∧
    regularLogV R p=C.rawFields 1 (d,p) ∧
    R.a p=C.rawFields 2 (d,p) ∧
    (nativeRegularFields R T).W p=C.rawFields 3 (d,p)

theorem raw_agreement_of_profiles {d:ℝ} (hd:d∈B.signedDomain)
    (R:Space) (T:GlobalTwist R) {c:ℝ} (hc:0<c)
    (hμ:R.μ⁻¹=C.inverseModulus d) (hJ:T.J=J)
    (hU:∀p,R.u₀ p=c*C.rawUHat (d,p))
    (hV:∀p,R.v₀ p=C.rawV (d,p)) (ha:∀p,R.a p=C.rawConformal (d,p))
    (hY:∀p,T.Y p= -2*J*Kerr.komarPrimitive (C.rawR (d,p)) (C.rawSpin (d,p)) (C.rawU (d,p))) :
    C.RawModelAgrees d R T := by
  have hs : ContDiff ℝ ∞ (fun p:OrbitPlane=>C.rawW (d,p)) :=
    contDiffOn_univ.mp (C.rawW_smooth.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _=>⟨hd,mem_univ _⟩))
  have hW : (nativeRegularFields R T).W = (fun p=>C.rawW (d,p)) := by
    apply continuous_fourth_twist_unique T (nativeRegularFields R T).W_smooth.continuous hs.continuous
    · intro p
      exact (congrFun (nativeRegularFields_twist R T) p).symm
    · intro p
      rw [hY,hJ]
      exact C.rawTwist_factor hd p
  refine ⟨hμ,hJ,c,hc,fun p=>⟨?_,?_,?_,?_⟩⟩
  · change log (R.u₀ p)+log (R.v₀ p)=C.rawRhoLog (d,p)+log c
    rw [hU,hV,rawRhoLog,log_mul hc.ne' (C.rawUHat_pos (z:=(d,p)) ⟨hd,mem_univ _⟩).ne']
    ring
  · exact congrArg log (hV p)
  · exact ha p
  · exact congrFun hW p

theorem raw_kerr_positive_agrees (P:SubextremalKerrDeSitterParams)
    (R:RadialClock P) (D:Kerr.AngleClock P)
    {d:ℝ} (hd:d∈B.signedDomain) (hp:0<d)
    (hl:P.Λ=Λ) (hJ:P.komarAngularMomentum=J)
    (hM:P.M=S.signedKerrMass d) (ha:P.a^2=(S.signedAngular d)^2)
    (hm:P.r_m=S.signedInner d)
    (hb:P.r_b=S.signedMidpoint d-|d|) (hc:P.r_c=S.signedMidpoint d+|d|)
    (T:GlobalTwist (Kerr.realized P R D (Kerr.model_einstein P R D))) :
    C.RawModelAgrees d (Kerr.realized P R D (Kerr.model_einstein P R D)) T := by
  obtain ⟨hμ,h⟩:=C.raw_kerr_profiles P R D hd hp.ne' hl hM ha hm hb hc
  have hJ':T.J=J := (Kerr.twist_charge P R D _ T).trans hJ
  apply C.raw_agreement_of_profiles hd _ T (abs_pos.mpr hp.ne') hμ.symm hJ'
  · intro p
    change Kerr.u₀ P R D p = _
    simpa [signedKerrPoint,hp] using (h p).1.symm
  · intro p
    change Kerr.v₀ P R D p = _
    simpa [signedKerrPoint,hp] using (h p).2.1.symm
  · intro p
    change Kerr.a P R D p = _
    simpa [signedKerrPoint,hp] using (h p).2.2.1.symm
  · intro p
    have hprim := (h p).2.2.2
    rw [Kerr.twist_closed_algebra P R D _ T]
    simp only [hJ']
    rw [show signedKerrPoint d p=p by simp [signedKerrPoint,hp]] at hprim
    rw [hprim]

theorem raw_kerr_negative_agrees (P:SubextremalKerrDeSitterParams)
    (R:RadialClock P) (D:Kerr.AngleClock P)
    {d:ℝ} (hd:d∈B.signedDomain) (hn:d<0)
    (hl:P.Λ=Λ) (hJ:P.komarAngularMomentum= -J)
    (hM:P.M=S.signedKerrMass d) (ha:P.a^2=(S.signedAngular d)^2)
    (hm:P.r_m=S.signedInner d)
    (hb:P.r_b=S.signedMidpoint d-|d|) (hc:P.r_c=S.signedMidpoint d+|d|)
    (T:GlobalTwist (HorizonReversal.swap (Kerr.realized P R D (Kerr.model_einstein P R D)))) :
    C.RawModelAgrees d (HorizonReversal.swap (Kerr.realized P R D (Kerr.model_einstein P R D))) T := by
  let M:=Kerr.realized P R D (Kerr.model_einstein P R D)
  obtain ⟨T0⟩:=globalTwist_exists M
  have hJ0:T0.J= -J := (Kerr.twist_charge P R D _ T0).trans hJ
  have hJ':T.J=J := by rw [swap_twist_charge M T0 T,hJ0,neg_neg]
  obtain ⟨hμ,h⟩:=C.raw_kerr_profiles P R D hd hn.ne hl hM ha hm hb hc
  apply C.raw_agreement_of_profiles hd _ T (abs_pos.mpr hn.ne) hμ.symm hJ'
  · intro p
    change Kerr.u₀ P R D (HorizonReversal.orbitRev p)=_
    simpa [signedKerrPoint,not_lt.mpr hn.le] using (h p).1.symm
  · intro p
    change Kerr.v₀ P R D (HorizonReversal.orbitRev p)=_
    simpa [signedKerrPoint,not_lt.mpr hn.le] using (h p).2.1.symm
  · intro p
    change Kerr.a P R D (HorizonReversal.orbitRev p)=_
    simpa [signedKerrPoint,not_lt.mpr hn.le] using (h p).2.2.1.symm
  · intro p
    have hprim := (h p).2.2.2
    rw [show signedKerrPoint d p=HorizonReversal.orbitRev p by simp [signedKerrPoint,not_lt.mpr hn.le]] at hprim
    rw [swap_twist_algebra M T0 T,Kerr.twist_closed_algebra P R D _ T0]
    simp only [hJ0,hprim]
    ring

theorem raw_nariai_positive_agrees (Q:KerrNariaiParams) (D:Nariai.AngleClock Q)
    (hl:Q.Λ=Λ) (hJ:Q.komarAngularMomentum=|J|) (hp:0<J)
    (T:GlobalTwist (Nariai.realized Q D (Nariai.model_einstein Q D))) :
    C.RawModelAgrees 0 (Nariai.realized Q D (Nariai.model_einstein Q D)) T := by
  obtain ⟨hμ,h⟩:=C.raw_nariai_profiles Q D hl hJ
  have hJ':T.J=J := (Nariai.twist_charge Q D _ T).trans (hJ.trans (abs_of_pos hp))
  apply C.raw_agreement_of_profiles B.signedDomain_zero _ T
    (inv_pos.mpr (sqrt_pos.mpr (Nariai.factorB_pos Q))) hμ.symm hJ'
  · intro p; exact (h p).1.symm
  · intro p; exact (h p).2.1.symm
  · intro p; exact (h p).2.2.1.symm
  · intro p
    rw [Nariai.twist_common_algebra Q D _ T]
    simp only [hJ']
    rw [(h p).2.2.2]

theorem raw_nariai_negative_agrees (Q:KerrNariaiParams) (D:Nariai.AngleClock Q)
    (hl:Q.Λ=Λ) (hJ:Q.komarAngularMomentum=|J|) (hn:J<0)
    (T:GlobalTwist (HorizonReversal.swap (Nariai.realized Q D (Nariai.model_einstein Q D)))) :
    C.RawModelAgrees 0 (HorizonReversal.swap (Nariai.realized Q D (Nariai.model_einstein Q D))) T := by
  let M:=Nariai.realized Q D (Nariai.model_einstein Q D)
  obtain ⟨T0⟩:=globalTwist_exists M
  have hJ0:T0.J= -J := (Nariai.twist_charge Q D _ T0).trans (hJ.trans (abs_of_neg hn))
  have hJ':T.J=J := by rw [swap_twist_charge M T0 T,hJ0,neg_neg]
  obtain ⟨hμ,h⟩:=C.raw_nariai_profiles Q D hl hJ
  apply C.raw_agreement_of_profiles B.signedDomain_zero _ T
    (inv_pos.mpr (sqrt_pos.mpr (Nariai.factorB_pos Q))) hμ.symm hJ'
  · intro p
    change Nariai.u₀ Q D p=_
    exact (h p).1.symm
  · intro p
    change Nariai.v₀ Q D p=_
    exact (h p).2.1.symm
  · intro p
    change Nariai.a Q D p=_
    exact (h p).2.2.1.symm
  · intro p
    rw [swap_twist_algebra M T0 T,Nariai.twist_common_algebra Q D _ T0]
    simp only [HorizonReversal.orbitRev,hJ0,(h p).2.2.2]
    ring

theorem raw_agreement_reflected {d:ℝ} {R:Space} {T:GlobalTwist R}
    (h:C.RawModelAgrees d R T) (i:Fin 4) : IsReflectedEven2D (fun p=>C.rawFields i (d,p)) := by
  obtain ⟨_,_,c,_,hv⟩:=h
  fin_cases i
  · change IsReflectedEven2D (fun p=>C.rawFields 0 (d,p))
    have E:(fun p=>C.rawFields 0 (d,p))=(fun p=>regularRhoLog R p-log c) := by
      funext p
      linarith [(hv p).1]
    rw [E]
    intro x y
    have h:=regularRhoLog_reflected R x y
    exact ⟨congrArg (fun a:ℝ=>a-log c) h.1,congrArg (fun a:ℝ=>a-log c) h.2.1,
      congrArg (fun a:ℝ=>a-log c) h.2.2.1,congrArg (fun a:ℝ=>a-log c) h.2.2.2⟩
  · change IsReflectedEven2D (fun p=>C.rawFields 1 (d,p))
    have E:(fun p=>C.rawFields 1 (d,p))=regularLogV R:=funext (fun p=>(hv p).2.1.symm)
    rw [E];exact regularLogV_reflected R
  · change IsReflectedEven2D (fun p=>C.rawFields 2 (d,p))
    have E:(fun p=>C.rawFields 2 (d,p))=R.a:=funext (fun p=>(hv p).2.2.1.symm)
    rw [E];exact R.a_reflected
  · change IsReflectedEven2D (fun p=>C.rawFields 3 (d,p))
    have E:(fun p=>C.rawFields 3 (d,p))=(nativeRegularFields R T).W:=funext (fun p=>(hv p).2.2.2.symm)
    rw [E];exact (nativeRegularFields R T).W_reflected

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches.SeparationInverse.CurveClockFamily
end
