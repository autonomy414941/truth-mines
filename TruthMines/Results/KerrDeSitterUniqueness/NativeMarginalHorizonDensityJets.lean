/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMarginalHorizonInitialJets
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeHessian
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeConnection
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! # The true area density has zero first and second initial jets

At a marginal horizon the second initial derivative of the
characteristic area density is exactly the positive null field
times its native graph Jacobi residual. This is a pointwise
statement in the true original conformal chart. -/

@[expose] public noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.RawCircular

private theorem local_deriv_regular {f:ℝ→ℝ}{t:ℝ}
    (hf:ContDiffAt ℝ ∞ f t):ContDiffAt ℝ ∞ (deriv f) t:=by
  rw [show deriv f=(fun r=>fderiv ℝ f r 1) from funext fun r=>fderiv_apply_one_eq_deriv.symm]
  exact (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

private theorem scalar_time_second {f:OrbitPlane→ℝ}{s t:ℝ}
    (hf:ContDiffAt ℝ ∞ f (s,t)):
    deriv (deriv (fun r=>f (s,r))) t=orbitD 1 (orbitD 1 f) (s,t):=by
  have D:ContDiffAt ℝ ∞ (orbitD 1 f) (s,t):=
    (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have e:deriv (fun r=>f (s,r))=ᶠ[𝓝 t] fun r=>orbitD 1 f (s,r):=by
    have H:∀ᶠ r in 𝓝 t,ContDiffAt ℝ 1 f (s,r):=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually ((hf.of_le (by simp : (1:ℕ∞ω)≤∞)).eventually (by norm_num))
    exact H.mono fun r hr=>(orbitD_time_section (hr.differentiableAt (by norm_num))).deriv
  rw [e.deriv_eq]
  exact (orbitD_time_section (D.differentiableAt (by simp))).deriv

private theorem second_mul_stationary {f g:ℝ→ℝ}
    (fs:ContDiffAt ℝ ∞ f 0)(gs:ContDiffAt ℝ ∞ g 0)
    (f0:deriv f 0=0)(g0:deriv g 0=0):
    deriv (deriv (fun t=>f t*g t)) 0=
      deriv (deriv f) 0*g 0+f 0*deriv (deriv g) 0 := by
  have e:deriv (fun t=>f t*g t)=ᶠ[𝓝 (0:ℝ)] fun t=>deriv f t*g t+f t*deriv g t:=by
    filter_upwards [(fs.of_le (by simp : (1:ℕ∞ω)≤∞)).eventually (by norm_num),(gs.of_le (by simp : (1:ℕ∞ω)≤∞)).eventually (by norm_num)] with t ft gt
    exact ((ft.differentiableAt (by norm_num)).hasDerivAt.mul
      (gt.differentiableAt (by norm_num)).hasDerivAt).deriv
  have df:=fs.differentiableAt (by simp)
  have dg:=gs.differentiableAt (by simp)
  have ddf: DifferentiableAt ℝ (deriv f) 0:=(local_deriv_regular fs).differentiableAt (by simp)
  have ddg: DifferentiableAt ℝ (deriv g) 0:=(local_deriv_regular gs).differentiableAt (by simp)
  have D:HasDerivAt (fun t=>deriv f t*g t+f t*deriv g t)
    (deriv (deriv f) 0*g 0+deriv f 0*deriv g 0+
      (deriv f 0*deriv g 0+f 0*deriv (deriv g) 0)) 0:=
    (ddf.hasDerivAt.mul dg.hasDerivAt).add (df.hasDerivAt.mul ddg.hasDerivAt)
  rw [e.deriv_eq,D.deriv,f0,g0,zero_mul,add_zero,zero_add]

private theorem sqrt_square_jets {g:ℝ→ℝ}(gs:ContDiffAt ℝ ∞ g 0)(g0:g 0=0):
    deriv (fun t=>Real.sqrt (1+(g t)^2)) 0=0∧
      deriv (deriv (fun t=>Real.sqrt (1+(g t)^2))) 0=(deriv g 0)^2:=by
  let q:=fun t=>Real.sqrt (1+(g t)^2)
  have qp(t:ℝ):0<q t:=Real.sqrt_pos.mpr (by positivity)
  have qs:ContDiffAt ℝ ∞ q 0:=
    (contDiffAt_const.add (gs.pow 2)).sqrt (by positivity)
  have q0:q 0=1:=by simp [q,g0]
  have e:deriv q=ᶠ[𝓝 (0:ℝ)] fun t=>g t*deriv g t/q t:=by
    filter_upwards [(gs.of_le (by simp : (1:ℕ∞ω)≤∞)).eventually (by norm_num)] with t ht
    have D:=(((ht.differentiableAt (by norm_num)).hasDerivAt.pow 2).const_add 1).sqrt
      (by positivity : 1+(g t)^2≠0)
    change HasDerivAt q _ t at D
    rw [D.deriv]
    change _=g t*deriv g t/Real.sqrt (1+(g t)^2)
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
    field_simp [(qp t).ne']
  refine ⟨by rw [e.self_of_nhds];simp [g0],?_⟩
  rw [e.deriv_eq]
  have ddf:DifferentiableAt ℝ (deriv g) 0:=(local_deriv_regular gs).differentiableAt (by simp)
  have D:=((gs.differentiableAt (by simp)).hasDerivAt.mul ddf.hasDerivAt).div
    (qs.differentiableAt (by simp)).hasDerivAt (qp 0).ne'
  change HasDerivAt (fun t=>g t*deriv g t/q t) _ 0 at D
  rw [D.deriv]
  simp only [Pi.mul_apply,g0,q0,zero_mul,add_zero,sub_zero,one_pow,mul_one,div_one]
  ring

private theorem native_plain_second_chain (S:Space){f:OrbitPlane→ℝ}{φ:OrbitPlane→OrbitPlane}
    {z:OrbitPlane}(hf:ContDiffAt ℝ 2 f (φ z))(hφ:ContDiffAt ℝ 2 φ z)(i j:OrbitSlot):
    orbitD i (orbitD j (fun w=>f (φ w))) z =
      (planeD i φ z).1*(planeD j φ z).1*orbDD 0 0 f (φ z)+
      (planeD i φ z).1*(planeD j φ z).2*orbDD 0 1 f (φ z)+
      (planeD i φ z).2*(planeD j φ z).1*orbDD 1 0 f (φ z)+
      (planeD i φ z).2*(planeD j φ z).2*orbDD 1 1 f (φ z)+
      (planeD i (planeD j φ) z).1*orbD 0 f (φ z)+
      (planeD i (planeD j φ) z).2*orbD 1 f (φ z) := by
  rw [tube_hessian_chain S hf hφ i j,directional_components]
  simp [tubeHessPair,tubeCovVelocity,tubeGammaPair,tubeSlot,Fin.sum_univ_two,horizHess]
  ring

private theorem horizon_meridianDensity_x_zero (S:Space){x:ℝ}(hx:x=0∨x=Real.pi)(s:ℝ):
    orbD 0 (meridianDensity S) (x,s)=0:=by
  let f:=fun r=>meridianDensity S (r,s)
  have e:∀r,f (2*x-r)=f r:=by
    intro r
    unfold f meridianDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    rcases hx with h|h
    · rw [h,mul_zero,zero_sub,(S.v₀_reflected r s).1,(S.a_reflected r s).1]
    · rw [h,(S.v₀_reflected r s).2.1,(S.a_reflected r s).2.1]
  have D:HasDerivAt f (orbD 0 (meridianDensity S) (x,s)) x:=sliceX_hasDeriv (meridianDensity_smooth S) x s
  have D':HasDerivAt f (orbD 0 (meridianDensity S) (x,s)) (2*x-x):=by
    rw [show 2*x-x=x by ring];exact D
  have E:=D'.comp x ((hasDerivAt_id x).const_sub (2*x))
  rw [show f∘(fun r:ℝ=>2*x-r)=f from funext e] at E
  have H:=E.unique D
  linarith

namespace MarginalHorizonGraph

variable {S:Space}{x:ℝ}{d:ℝ→ℝ}(F:MarginalHorizonGraph S x d)

def characteristicDensity (z:OrbitPlane):ℝ:=
  meridianDensity S (F.physical z)*F.physicalGraphNorm z*orbitD 0 (graphCharY F.X) z

theorem characteristicDensity_regular {z:OrbitPlane}(hz:z∈graphCharSource F.ε):
    ContDiffAt ℝ ∞ F.characteristicDensity z:=by
  have R:=F.family.regular z hz
  have pR:ContDiffAt ℝ ∞ (graphCharP F.X) z:=R.snd.snd.snd
  have YR:ContDiffAt ℝ ∞ (graphCharY F.X) z:=R.snd.fst
  have qR:ContDiffAt ℝ ∞ F.physicalGraphNorm z:=
    (contDiffAt_const.add ((contDiffAt_snd.pow 2).mul (pR.pow 2))).sqrt (by positivity)
  have Jacob:ContDiffAt ℝ ∞ (orbitD 0 (graphCharY F.X)) z:=
    (YR.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  exact (((meridianDensity_smooth S).contDiffAt.comp z (F.physical_regular hz)).mul qR).mul Jacob

theorem initial_characteristic_density {s:ℝ}(hs:s∈Ioo (-1) (Real.pi+1)):
    F.characteristicDensity (s,0)=meridianDensity S (x,s):=by
  unfold characteristicDensity physicalGraphNorm
  rw [F.physical_initial (Ioo_subset_Icc_self hs),F.family.project_initial_rate hs]
  simp

/-- Exact initial Jacobi cancellation, pointwise on the original
smooth meridian, before taking any horizon limit. -/
theorem initial_characteristic_density_jets {s:ℝ}(hs:s∈Ioo (-1) (Real.pi+1))
    (hx:x=0∨x=Real.pi):
    deriv (fun t=>F.characteristicDensity (s,t)) 0=0 ∧
      deriv (deriv (fun t=>F.characteristicDensity (s,t))) 0=
        d s*graphJacobiResidual S x d s := by
  let z:OrbitPlane:=(s,0)
  let a:=fun t=>meridianDensity S (F.physical (s,t))
  let q:=fun t=>F.physicalGraphNorm (s,t)
  let j:=fun t=>orbitD 0 (graphCharY F.X) (s,t)
  let P:=fun t=>graphCharP F.X (s,t)
  let r:=fun t=>t*P t
  have h0:(0:ℝ)∈Ioo (-F.ε) F.ε:=⟨neg_lt_zero.mpr F.family.time_pos,F.family.time_pos⟩
  have hz:z∈graphCharSource F.ε:=⟨Ioo_subset_Icc_self hs,h0⟩
  have c:ContDiffAt ℝ ∞ (fun t:ℝ=>(s,t)) 0:=contDiffAt_const.prodMk contDiffAt_id
  have ar:ContDiffAt ℝ ∞ (fun w=>meridianDensity S (F.physical w)) z:=
    (meridianDensity_smooth S).contDiffAt.comp z (F.physical_regular hz)
  have aR:ContDiffAt ℝ ∞ a 0:=ar.comp 0 c
  have YR:ContDiffAt ℝ ∞ (graphCharY F.X) z:=(F.family.regular z hz).snd.fst
  have jR0:ContDiffAt ℝ ∞ (orbitD 0 (graphCharY F.X)) z:=
    (YR.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have jR:ContDiffAt ℝ ∞ j 0:=jR0.comp 0 c
  have pR:ContDiffAt ℝ ∞ P 0:=((F.family.regular z hz).snd.snd.snd).comp 0 c
  have rR:ContDiffAt ℝ ∞ r 0:=contDiffAt_id.mul pR
  have r0:r 0=0:=zero_mul _
  have qR:ContDiffAt ℝ ∞ q 0:=
    (contDiffAt_const.add ((contDiffAt_id.pow 2).mul (pR.pow 2))).sqrt (by positivity)
  have p0:P 0=deriv d s:=by unfold P graphCharP;rw [F.family.initial s hz.1];rfl
  have r1:deriv r 0=deriv d s:=by
    have D:=(hasDerivAt_id (0:ℝ)).mul ((pR.differentiableAt (by simp)).hasDerivAt)
    change HasDerivAt r _ 0 at D
    rw [D.deriv,p0]
    simp
  have eq:q=fun t=>Real.sqrt (1+(r t)^2):=by funext t;unfold q physicalGraphNorm r P;rw [mul_pow]
  have Q:=sqrt_square_jets rR r0
  rw [←eq,r1] at Q
  have J:=F.initial_polar_jacobian_jets hs
  have j0:j 0=1:=J.1
  have j1:deriv j 0=0:=(orbitD_time_section (jR0.differentiableAt (by simp))).deriv.trans J.2.1
  have j2:deriv (deriv j) 0= -(deriv d s)^2-d s*deriv (deriv d) s:=
    (scalar_time_second jR0).trans J.2.2
  have a0:a 0=meridianDensity S (x,s):=congrArg (meridianDensity S) (F.physical_initial hz.1)
  have ax:=horizon_meridianDensity_x_zero S hx s
  have vb:=F.initial_physical_velocity hs
  have a1:deriv a 0=0:=by
    have D:=orbitD_time_section (ar.differentiableAt (by simp))
    rw [D.deriv,tube_scalar_chain ((meridianDensity_smooth S).differentiable (by simp) _)
      ((F.physical_regular hz).differentiableAt (by simp)) 1,vb,directional_components,
      F.physical_initial hz.1]
    change (horizonInwardSign x*d s/S.μ)*orbD 0 (meridianDensity S) (x,s)+
      0*orbD 1 (meridianDensity S) (x,s)=0
    rw [ax]
    ring
  have a2:deriv (deriv a) 0=
      S.μ⁻¹^2*orbDD 0 0 (meridianDensity S) (x,s)*(d s)^2-
        d s*deriv d s*orbD 1 (meridianDensity S) (x,s):=by
    rw [scalar_time_second ar,native_plain_second_chain S
      ((meridianDensity_smooth S).contDiffAt.of_le (by simp))
      ((F.physical_regular hz).of_le (by simp)) 1 1,vb,F.physical_initial hz.1,ax]
    have Y2:(planeD 1 (planeD 1 F.physical) z).2= -d s*deriv d s:=
      F.initial_polar_time_second hs
    simp only [zero_mul,mul_zero,add_zero,Y2]
    have E:=horizonInwardSign_sq x
    field_simp [S.μ_pos.ne']
    linear_combination (d s)^2*orbDD 0 0 (meridianDensity S) (x,s)*E
  have q0:q 0=1:=by simp [q,physicalGraphNorm]
  have aq1:deriv (fun t=>a t*q t) 0=0:=by
    have D:=(aR.differentiableAt (by simp)).hasDerivAt.mul (qR.differentiableAt (by simp)).hasDerivAt
    change HasDerivAt (fun t=>a t*q t) _ 0 at D
    rw [D.deriv,a1,Q.1]
    ring
  have aq2:=second_mul_stationary aR qR a1 Q.1
  have Z:=second_mul_stationary (aR.mul qR) jR aq1 j1
  change deriv (deriv (fun t=>F.characteristicDensity (s,t))) 0=
    deriv (deriv (fun t=>a t*q t)) 0*j 0+a 0*q 0*deriv (deriv j) 0 at Z
  rw [aq2,a2,a0,q0,Q.2,j0,j2] at Z
  refine ⟨?_,?_⟩
  · change deriv (fun t=>a t*q t*j t) 0=0
    have D:=((aR.mul qR).differentiableAt (by simp)).hasDerivAt.mul (jR.differentiableAt (by simp)).hasDerivAt
    change HasDerivAt (fun t=>a t*q t*j t) _ 0 at D
    rw [D.deriv,aq1,j1]
    ring
  · have Dj:deriv (fun y=>graphJacobiWeight S x y*deriv d y) s=
        orbD 1 (meridianDensity S) (x,s)*deriv d s+
          meridianDensity S (x,s)*deriv (deriv d) s:=
      ((sliceY_hasDeriv (meridianDensity_smooth S) x s).mul
        (((contDiff_infty_iff_deriv.mp F.d_smooth).2.differentiable (by simp) s).hasDerivAt)).deriv
    unfold graphJacobiResidual graphJacobiPotential graphJacobiWeight
    rw [show (fun y=>meridianDensity S (x,y)*deriv d y)=
      (fun y=>graphJacobiWeight S x y*deriv d y) by rfl,Dj]
    rw [Z]
    ring

end MarginalHorizonGraph
end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
