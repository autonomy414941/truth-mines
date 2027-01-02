/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMarginalHorizonNormalFlow
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLapseTubeFactorization
import Mathlib.Tactic

/-! # The initial characteristic jets at the true marginal horizon

The regularized Hamiltonian vanishes at t=0, and its polar-slope
partial is t times the regular coefficient. Its initial slope
derivative is d d'. These exact jets determine the first two
time derivatives of the actual characteristic Jacobian and
density, including the Jacobi cancellation at a marginal horizon. -/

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

def marginalGraphGState (S:Space)(x:ℝ)(C:OrbitPlane→ℝ)(q:GraphCharState):ℝ:=
  marginalGraphG S x C q.1 q.2.1 q.2.2.1 q.2.2.2

theorem marginalGraphGState_smooth (S:Space)(x:ℝ){C:OrbitPlane→ℝ}(Cs:ContDiff ℝ ∞ C):
    ContDiff ℝ ∞ (marginalGraphGState S x C):=marginalGraphG_smooth S x Cs

theorem marginalHamiltonian_P_factor (S:Space)(x:ℝ){C:OrbitPlane→ℝ}(Cs:ContDiff ℝ ∞ C)
    (t y v p:ℝ):
    graphCharPPartial (marginalHamiltonian S x C) (t,y,v,p)=
      t*graphCharPPartial (marginalGraphGState S x C) (t,y,v,p) := by
  have A:=graphCharPPartial_hasDerivAt (marginalHamiltonian_smooth S x Cs) t y v p
  have B:=(graphCharPPartial_hasDerivAt (marginalGraphGState_smooth S x Cs) t y v p).const_mul t
  exact A.unique B

theorem marginalGraphG_P_initial (S:Space)(x:ℝ){C:OrbitPlane→ℝ}(Cs:ContDiff ℝ ∞ C)
    (y v p:ℝ):
    graphCharPPartial (marginalGraphGState S x C) (0,y,v,p)=v*p := by
  have D:=graphCharPPartial_hasDerivAt (marginalGraphGState_smooth S x Cs) 0 y v p
  have E:(fun r=>marginalGraphGState S x C (0,y,v,r))=
      fun r=>v*r^2/2+v^3*C (y,0)/marginalKappa S x:=by
    funext r
    norm_num [marginalGraphGState,marginalGraphG]
  have A:=((((hasDerivAt_id p).pow 2).const_mul v).div_const 2).add_const
    (v^3*C (y,0)/marginalKappa S x)
  rw [E] at D
  have eq:=D.unique A
  norm_num [id] at eq
  linarith only [eq]

namespace MarginalHorizonGraph

variable {S:Space}{x:ℝ}{d:ℝ→ℝ}(F:MarginalHorizonGraph S x d)

theorem Y_time_eq {z:OrbitPlane}(hz:z∈graphCharSource F.ε):
    orbitD 1 (graphCharY F.X) z= -z.2*graphCharPPartial (marginalGraphGState S x F.C) (F.X z):=by
  have D:=F.family.component_rates hz
  have dy:= (orbitD_time_section ((F.family.regular z hz).snd.fst.differentiableAt (by simp))).unique D.1
  have e:F.X z=((F.X z).1,(F.X z).2.1,(F.X z).2.2.1,(F.X z).2.2.2):=by cases F.X z; rfl
  have h:=marginalHamiltonian_P_factor S x F.C_smooth (F.X z).1 (F.X z).2.1 (F.X z).2.2.1 (F.X z).2.2.2
  rw [←e,F.family.time_eq z hz] at h
  change orbitD 1 (graphCharY F.X) z=-graphCharPPartial (marginalHamiltonian S x F.C) (F.X z) at dy
  rw [dy,h,neg_mul]

theorem initial_polar_time_zero {s:ℝ}(hs:s∈Icc (-1) (Real.pi+1)):
    orbitD 1 (graphCharY F.X) (s,0)=0:=by
  rw [F.Y_time_eq (show (s,0)∈graphCharSource F.ε from
    ⟨hs,neg_lt_zero.mpr F.family.time_pos,F.family.time_pos⟩)]
  simp

theorem initial_polar_time_second {s:ℝ}(hs:s∈Ioo (-1) (Real.pi+1)):
    orbitD 1 (orbitD 1 (graphCharY F.X)) (s,0)= -d s*deriv d s := by
  let Y:=graphCharY F.X
  let B:=fun q=>graphCharPPartial (marginalGraphGState S x F.C) (F.X q)
  let z:OrbitPlane:=(s,0)
  have hz:z∈graphCharSource F.ε:=⟨Ioo_subset_Icc_self hs,neg_lt_zero.mpr F.family.time_pos,F.family.time_pos⟩
  have R:=F.family.regular z hz
  have e:(orbitD 1 Y)=ᶠ[𝓝 z] fun q=> -q.2*B q :=
    (show ∀ᶠ q in 𝓝 z,q∈Ioo (-1) (Real.pi+1)×ˢIoo (-F.ε) F.ε from
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hs,hz.2⟩).mono
      (fun q hq=>F.Y_time_eq ⟨Ioo_subset_Icc_self hq.1,hq.2⟩)
  have bD:DifferentiableAt ℝ B z:=((graphCharPPartial_smooth
    (marginalGraphGState_smooth S x F.C_smooth)).differentiable (by simp) _).comp z
      (R.differentiableAt (by simp))
  have D:orbitD 1 (fun q=> -q.2*B q) z= -B z:=by
    have hn:DifferentiableAt ℝ (fun q:OrbitPlane=> -q.2) z:=differentiableAt_snd.neg
    have R:=directional_mul_real (planarBasis 1) hn bD
    change directional (planarBasis 1) (fun q:OrbitPlane=> -q.2*B q) z=_
    rw [R]
    unfold directional
    rw [fderiv_fun_neg,fderiv_snd]
    simp [planarBasis,z]
  change orbitD 1 (orbitD 1 Y) z=_
  have E:orbitD 1 (orbitD 1 Y) z=orbitD 1 (fun q=> -q.2*B q) z:=by
    unfold orbitD;rw [e.fderiv_eq]
  rw [E,D]
  unfold B z
  rw [F.family.initial s (Ioo_subset_Icc_self hs)]
  change -graphCharPPartial (marginalGraphGState S x F.C) (0,s,d s,deriv d s)=_
  rw [marginalGraphG_P_initial S x F.C_smooth]
  ring

/-- Initial graph Jacobian: Y_s=1, its first time derivative is zero,
and its second time derivative is the derivative of -d d'. -/
theorem initial_polar_jacobian_jets {s:ℝ}(hs:s∈Ioo (-1) (Real.pi+1)):
    orbitD 0 (graphCharY F.X) (s,0)=1 ∧
    orbitD 1 (orbitD 0 (graphCharY F.X)) (s,0)=0 ∧
    orbitD 1 (orbitD 1 (orbitD 0 (graphCharY F.X))) (s,0)=
      -(deriv d s)^2-d s*deriv (deriv d) s := by
  let Y:=graphCharY F.X
  let z:OrbitPlane:=(s,0)
  have h0:(0:ℝ)∈Ioo (-F.ε) F.ε:=⟨neg_lt_zero.mpr F.family.time_pos,F.family.time_pos⟩
  have hz:z∈graphCharSource F.ε:=⟨Ioo_subset_Icc_self hs,h0⟩
  have R:ContDiffAt ℝ ∞ Y z:=(F.family.regular z hz).snd.fst
  have D1:ContDiffAt ℝ ∞ (orbitD 1 Y) z:=
    (R.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have win:∀ᶠ r in 𝓝 s,r∈Ioo (-1) (Real.pi+1):=isOpen_Ioo.mem_nhds hs
  refine ⟨F.family.project_initial_rate hs,?_,?_⟩
  · change orbitD 1 (orbitD 0 Y) z=0
    rw [orbitD_comm_of_C2 (R.of_le (by simp))]
    exact (tube_scalar_space_section (D1.differentiableAt (by simp))).unique
      ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
        (win.mono fun r hr=>F.initial_polar_time_zero (Ioo_subset_Icc_self hr)))
  · have e:orbitD 1 (orbitD 0 Y)=ᶠ[𝓝 z] orbitD 0 (orbitD 1 Y):=by
      filter_upwards [(R.of_le (by simp : (2:ℕ∞ω)≤∞)).eventually (by norm_num)] with w hw
      exact orbitD_comm_of_C2 hw 1 0
    have E:orbitD 1 (orbitD 1 (orbitD 0 Y)) z=orbitD 1 (orbitD 0 (orbitD 1 Y)) z:=by
      unfold orbitD
      rw [e.fderiv_eq]
    change orbitD 1 (orbitD 1 (orbitD 0 Y)) z=_
    rw [E,orbitD_comm_of_C2 (D1.of_le (by simp))]
    have D2:ContDiffAt ℝ ∞ (orbitD 1 (orbitD 1 Y)) z:=
      (D1.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    have ed:(fun r=>orbitD 1 (orbitD 1 Y) (r,0))=ᶠ[𝓝 s] fun r=> -d r*deriv d r:=
      win.mono fun r hr=>F.initial_polar_time_second hr
    have dd:=((F.d_smooth.differentiable (by simp) s).hasDerivAt).neg.mul
      (((contDiff_infty_iff_deriv.mp F.d_smooth).2.differentiable (by simp) s).hasDerivAt)
    exact (tube_scalar_space_section (D2.differentiableAt (by simp))).unique
      (by
        convert dd.congr_of_eventuallyEq ed using 1
        simp only [Pi.neg_apply]
        ring)

theorem initial_physical_velocity {s:ℝ}(hs:s∈Ioo (-1) (Real.pi+1)):
    planeD 1 F.physical (s,0)=(horizonInwardSign x*d s/S.μ,0) := by
  have z0:(s,0)∈graphCharSource F.ε:=⟨Ioo_subset_Icc_self hs,neg_lt_zero.mpr F.family.time_pos,F.family.time_pos⟩
  have R:=F.family.regular (s,0) z0
  have dy:=orbitD_time_section (R.snd.fst.differentiableAt (by simp))
  change HasDerivAt (fun t=>graphCharY F.X (s,t)) (orbitD 1 (graphCharY F.X) (s,0)) 0 at dy
  rw [F.initial_polar_time_zero (Ioo_subset_Icc_self hs)] at dy
  have dv:=orbitD_time_section (R.snd.snd.fst.differentiableAt (by simp))
  change HasDerivAt (fun t=>graphCharV F.X (s,t)) (orbitD 1 (graphCharV F.X) (s,0)) 0 at dv
  have A:HasDerivAt (fun t=>t*graphCharV F.X (s,t)) (d s) 0:=by
    have H:=(hasDerivAt_id (0:ℝ)).mul dv
    have v0:graphCharV F.X (s,0)=d s:=by unfold graphCharV;rw [F.family.initial s (Ioo_subset_Icc_self hs)];rfl
    rw [v0] at H
    convert H using 1 <;> first | rfl | simp [id_eq]
  have D:=(((A.const_mul (horizonInwardSign x)).div_const S.μ).const_add x).prodMk dy
  change HasDerivAt (fun t=>F.physical (s,t)) _ 0 at D
  exact (planeD_time_section ((F.physical_regular z0).differentiableAt (by simp))).unique D

end MarginalHorizonGraph
end TruthMines.Results.KerrDeSitterUniqueness.RawCircular
