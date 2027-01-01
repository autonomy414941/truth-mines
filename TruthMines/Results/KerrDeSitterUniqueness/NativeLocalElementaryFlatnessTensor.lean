/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeElementaryFlatnessTensor
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SmoothRadialCutoff
import Mathlib.Tactic

/-! # The elementary-flat Cartesian tensor on a genuine signed strip

The global elementary-flatness tensor construction also applies to
profiles known only on a signed strip. An even compact normal cutoff
extends the two exponents and the logarithm of the positive density
quotient. It preserves the trace exactly, and exponentiating gives
a positive global quotient. On the smaller strip the Cartesian tensor
is the actual tensor of the original profiles, with its smoothness,
positive definiteness and precise polar quadratic form.

This is conditional on smooth even profiles and the elementary-flat
trace, not a regularity assertion for a limiting solution. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Matrix Function
open scoped ContDiff Topology Matrix BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The actual signed normal-first strip with unlimited time. -/
def signedNormalStrip (R:ℝ):Set OrbitPlane:={p| |p.1|<R}

theorem signedNormalStrip_open (R:ℝ):IsOpen (signedNormalStrip R):=
  isOpen_lt continuous_fst.abs continuous_const

/-- An even cutoff gives a globally smooth even extension, equal
to the original profile on the smaller closed signed strip. -/
theorem signedNormalProfile_extend {R:ℝ}(hR:0<R)(f:OrbitPlane→ℝ)
    (hf:ContDiffOn ℝ ∞ f (signedNormalStrip R))
    (he:∀x y:ℝ,|x|<R→f (-x,y)=f (x,y)):
    ∃F:OrbitPlane→ℝ,ContDiff ℝ ∞ F∧(∀x y,F (-x,y)=F (x,y))∧
      ∀p:OrbitPlane,|p.1|≤R/4→F p=f p:=by
  let b:ContDiffBump (0:ℝ):=⟨R/4,R/2,by positivity,by linarith⟩
  let F:OrbitPlane→ℝ:=fun p=>b p.1*f p
  have hs:ContDiff ℝ ∞ (fun p:OrbitPlane=>b p.1):=b.contDiff.comp contDiff_fst
  have hFs:ContDiff ℝ ∞ F:=by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp:|p.1|<R
    · exact hs.contDiffAt.mul (hf.contDiffAt ((signedNormalStrip_open R).mem_nhds hp))
    · have hv:p.1∉tsupport (b:ℝ→ℝ):=by
        rw [b.tsupport_eq,mem_closedBall,Real.dist_eq,sub_zero]
        change ¬ |p.1|≤R/2
        intro h
        exact hp (h.trans_lt (half_lt_self hR))
      have E:(b:ℝ→ℝ)=ᶠ[𝓝 p.1] 0:=notMem_tsupport_iff_eventuallyEq.mp hv
      have Ev:∀ᶠ q:OrbitPlane in 𝓝 p,b q.1=0:=
        continuous_fst.continuousAt.tendsto.eventually E
      have J:F=ᶠ[𝓝 p] (fun _:OrbitPlane=>(0:ℝ)):=Ev.mono fun q hq=>by simp [F,hq]
      exact contDiffAt_const.congr_of_eventuallyEq J
  refine ⟨F,hFs,?_,?_⟩
  · intro x y
    change b (-x)*f (-x,y)=b x*f (x,y)
    rw [b.neg]
    by_cases hx:|x|<R
    · rw [he x y hx]
    · have hz:b x=0:=b.zero_of_le_dist (by
        rw [Real.dist_eq,sub_zero]
        change R/2≤|x|
        exact (by linarith : R/2≤R).trans (le_of_not_gt hx))
      rw [hz,zero_mul,zero_mul]
  · intro p hp
    have hb:b p.1=1:=b.one_of_mem_closedBall (by
      rw [mem_closedBall,Real.dist_eq,sub_zero]
      exact hp)
    simp [F,hb]

/-- The genuine Cartesian elementary-flat tensor of the original
profiles on the smaller radial tube. The global smooth coefficient
H is obtained by applying the already verified elementary-flatness
construction to extensions which agree with the original profiles
on the smaller strip. No global regularity of the original profiles
away from their signed strip is required. -/
theorem elementaryFlat_local_cartesian_tensor_extension {R:ℝ}(hR:0<R)
    (σ h g:OrbitPlane→ℝ)
    (hσ:ContDiffOn ℝ ∞ σ (signedNormalStrip R))
    (hh:ContDiffOn ℝ ∞ h (signedNormalStrip R))
    (hlog:ContDiffOn ℝ ∞ (fun p=>Real.log (g p)) (signedNormalStrip R))
    (hσe:∀x y:ℝ,|x|<R→σ (-x,y)=σ (x,y))
    (hhe:∀x y:ℝ,|x|<R→h (-x,y)=h (x,y))
    (hge:∀x y:ℝ,|x|<R→g (-x,y)=g (x,y))
    (hgp:∀p∈signedNormalStrip R,0<g p)
    (htrace:∀y,Real.log (g (0,y))=σ (0,y)+h (0,y)):
    let E:=fun p=>Real.exp (2*σ p)
    let P:=fun p=>g p^2*Real.exp (-2*h p)
    let W:=fun p=>Real.exp (2*h p)
    ∃H:OrbitPlane→ℝ,ContDiff ℝ ∞ H∧(∀x y,H (-x,y)=H (x,y))∧
      (∀p:OrbitPlane,|p.1|≤R/4→E p-P p=p.1^2*H p)∧
      (∀i j:Fin 4,ContDiffOn ℝ ∞
        (fun z:E₃×ℝ=>elementaryFlatCartesianMetric E P W H z.1 i j)
        {z:E₃×ℝ|‖radialProj z.1‖<R/4})∧
      (∀z:E₃,‖radialProj z‖≤R/4→(elementaryFlatCartesianMetric E P W H z).PosDef)∧
      (∀z:E₃,radialProj z=0→elementaryFlatCartesianMetric E P W H z=
        Matrix.diagonal ![lift3 E z,lift3 E z,lift3 E z,lift3 W z])∧
      (∀z:E₃,‖radialProj z‖≤R/4 → radialProj z≠0→∀v:Fin 4→ℝ,
        star v ⬝ᵥ (elementaryFlatCartesianMetric E P W H z *ᵥ v)=
        lift3 E z*(((z 0*v 0+z 1*v 1)/‖radialProj z‖)^2+v 2^2)+
        ‖radialProj z‖^2*lift3 P z*((z 0*v 1-z 1*v 0)/‖radialProj z‖^2)^2+
        lift3 W z*v 3^2):=by
  intro E P W
  obtain ⟨σ',hσ's,hσ'e,hσ'⟩:=signedNormalProfile_extend hR σ hσ hσe
  obtain ⟨h',hh's,hh'e,hh'⟩:=signedNormalProfile_extend hR h hh hhe
  obtain ⟨l',hl's,hl'e,hl'⟩:=signedNormalProfile_extend hR (fun p=>Real.log (g p)) hlog
    (fun x y hx=>by rw [hge x y hx])
  let g':OrbitPlane→ℝ:=fun p=>Real.exp (l' p)
  have hg's:ContDiff ℝ ∞ g':=Real.contDiff_exp.comp hl's
  have hg'e(x y:ℝ):g' (-x,y)=g' (x,y):=by simp only [g',hl'e]
  have hEqG(p:OrbitPlane)(hp:|p.1|≤R/4):g' p=g p:=by
    have hpR:p∈signedNormalStrip R:=hp.trans_lt (by linarith)
    dsimp [g']
    rw [hl' p hp,Real.exp_log (hgp p hpR)]
  have htr(y:ℝ):Real.exp (2*σ' (0,y))=g' (0,y)^2*Real.exp (-2*h' (0,y)):=by
    have hz:|(0:ℝ)|≤R/4:=by rw [abs_zero];positivity
    have H:l' (0,y)=σ' (0,y)+h' (0,y):=by rw [hl' _ hz,hσ' _ hz,hh' _ hz,htrace]
    change Real.exp (2*σ' (0,y))=Real.exp (l' (0,y))^2*Real.exp (-2*h' (0,y))
    rw [←Real.exp_nat_mul,←Real.exp_add,H]
    congr 1
    ring
  let E':OrbitPlane→ℝ:=fun p=>Real.exp (2*σ' p)
  let P':OrbitPlane→ℝ:=fun p=>g' p^2*Real.exp (-2*h' p)
  let W':OrbitPlane→ℝ:=fun p=>Real.exp (2*h' p)
  have hE'(p:OrbitPlane)(hp:|p.1|≤R/4):E' p=E p:=by simp only [E',E,hσ' p hp]
  have hP'(p:OrbitPlane)(hp:|p.1|≤R/4):P' p=P p:=by simp only [P',P,hEqG p hp,hh' p hp]
  have hW'(p:OrbitPlane)(hp:|p.1|≤R/4):W' p=W p:=by simp only [W',W,hh' p hp]
  obtain ⟨H,hHs,hHe,hFac,hSmooth,hPD,hAxis,hOff⟩:=
    elementaryFlat_cartesian_tensor_extension σ' h' g' hσ's hh's hg's hσ'e hh'e hg'e
      (fun p=>Real.exp_pos _) htr
  have hLift(z:E₃)(hz:‖radialProj z‖≤R/4):
      lift3 E' z=lift3 E z∧lift3 P' z=lift3 P z∧lift3 W' z=lift3 W z:=by
    have hz':|(radialPoint z).1|≤R/4:=by
      change |‖radialProj z‖|≤R/4
      simpa only [abs_of_nonneg (norm_nonneg _)] using hz
    exact ⟨hE' _ hz',hP' _ hz',hW' _ hz'⟩
  have hMat(z:E₃)(hz:‖radialProj z‖≤R/4):
      elementaryFlatCartesianMetric E' P' W' H z=elementaryFlatCartesianMetric E P W H z:=by
    obtain ⟨he,hp,hw⟩:=hLift z hz
    simp only [elementaryFlatCartesianMetric,he,hp,hw]
  refine ⟨H,hHs,hHe,?_,?_,?_,?_,?_⟩
  · intro p hp
    rw [←hE' p hp,←hP' p hp]
    exact hFac p
  · intro i j
    apply (hSmooth i j).contDiffOn.congr
    intro z hz
    exact congrArg (fun M:Matrix (Fin 4) (Fin 4) ℝ=>M i j) (hMat z.1 hz.le).symm
  · intro z hz
    rw [←hMat z hz]
    exact hPD z
  · intro z hz
    have hrz:‖radialProj z‖≤R/4:=by rw [hz,norm_zero];positivity
    obtain ⟨he,_,hw⟩:=hLift z hrz
    rw [←hMat z hrz,←he,←hw]
    exact hAxis z hz
  · intro z hz hn v
    obtain ⟨he,hp,hw⟩:=hLift z hz
    rw [←hMat z hz,←he,←hp,←hw]
    exact hOff z hn v

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
