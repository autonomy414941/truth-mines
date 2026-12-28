module

public import TruthMines.Results.KerrDeSitterUniqueness.PrincipalPotentialRods
public import TruthMines.Results.KerrDeSitterUniqueness.IntegralDivergence
import Mathlib.Tactic

/-! # Distinct horizon angular velocities at nonzero Komar momentum

Equal horizon shifts make the actual smooth twist-shift bilinear
flux vanish at the entire boundary. The exact inverse twist
relations give nonnegative bulk energy, hence zero Komar momentum. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)

theorem equal_horizon_shift_zero_J (h:S.drag (0,0)=S.drag (Real.pi,0)):P.J=0:=by
  obtain ⟨T⟩:=globalTwist_exists S
  let W:=fun p=>S.drag p-S.drag (0,0)
  let F:Fin 2→OrbitPlane→ℝ:=fun i p=>if i=0 then -(W p*orbD 1 T.Y p) else W p*orbD 0 T.Y p
  let D:=fun p=> -(orbD 0 S.drag p*orbD 1 T.Y p)+orbD 1 S.drag p*orbD 0 T.Y p
  have Wsmooth:ContDiff ℝ ∞ W:=S.drag_smooth.sub contDiff_const
  have f0:ContDiff ℝ ∞ (F 0):=(Wsmooth.mul (orbD_smooth T.smooth 1)).neg
  have f1:ContDiff ℝ ∞ (F 1):=Wsmooth.mul (orbD_smooth T.smooth 0)
  have f0C:ContDiffOn ℝ 1 (fun p=>(1:ℝ)*F 0 p) (univ:Set OrbitPlane):=
    (contDiff_const.mul (f0.of_le (by simp))).contDiffOn
  have f1C:ContDiffOn ℝ 1 (fun p=>(1:ℝ)*F 1 p) (univ:Set OrbitPlane):=
    (contDiff_const.mul (f1.of_le (by simp))).contDiffOn
  have b0(y:ℝ)(hy:y∈Icc 0 Real.pi):F 0 (Real.pi,y)=F 0 (0,y):=by
    have eq1:=PrincipalPotential.horizon_shift_constant S (x:=0) (Or.inl rfl) hy
    have eq2:=PrincipalPotential.horizon_shift_constant S (x:=Real.pi) (Or.inr rfl) hy
    simp only [F,ite_true,W,eq1,eq2,h,sub_self,zero_mul,neg_zero]
  have b1(x:ℝ)(_hx:x∈Icc 0 Real.pi):F 1 (x,Real.pi)=F 1 (x,0):=by
    simp only [F,one_ne_zero,ite_false,T.dx,twistX,Prod.snd,Real.sin_pi,Real.sin_zero,
      zero_pow (by decide : 2≠0),mul_zero,zero_mul]
  have i0:=rect_weightedDivergence_integral_eq_zero Real.pi_pos.le Real.pi_pos.le
    isOpen_univ (subset_univ (orbitRect 0 Real.pi 0 Real.pi))
    (w:=fun _ _=>1) (F:=F) f0C f1C
    (fun y hy=>by simpa only [one_mul] using b0 y hy)
    (fun x hx=>by simpa only [one_mul] using b1 x hx)
  have eq(p:OrbitPlane):weightedDivergence directions (fun _ _=>1) F p=D p:=by
    unfold weightedDivergence D
    rw [Fin.sum_univ_two]
    simp only [smul_eq_mul,one_mul,F,ite_true,one_ne_zero,ite_false]
    change orbD 0 (fun q=>-(W q*orbD 1 T.Y q)) p+
      orbD 1 (fun q=>W q*orbD 0 T.Y q) p=_
    rw [orbD_neg (Wsmooth.mul (orbD_smooth T.smooth 1)),
      orbD_mul Wsmooth (orbD_smooth T.smooth 1),orbD_mul Wsmooth (orbD_smooth T.smooth 0)]
    have hd(i:OrbitSlot):orbD i W p=orbD i S.drag p:=by
      unfold W
      rw [orbD_sub S.drag_smooth contDiff_const]
      simp [orbD]
    rw [hd 0,hd 1]
    change -(orbD 0 S.drag p*orbD 1 T.Y p+W p*orbDD 0 1 T.Y p)+
      (orbD 1 S.drag p*orbD 0 T.Y p+W p*orbDD 1 0 T.Y p)=_
    rw [orbDD_comm T.smooth p 0 1]
    ring
  have dc:Continuous D:=
    (((orbD_smooth S.drag_smooth 0).continuous.mul (orbD_smooth T.smooth 1).continuous).neg).add
      ((orbD_smooth S.drag_smooth 1).continuous.mul (orbD_smooth T.smooth 0).continuous)
  have energy(p:OrbitPlane)(hp:p∈Exterior):D p=
      S.μ⁻¹*weight S p*(orbD 0 S.drag p)^2+
        S.μ*weight S p*(orbD 1 S.drag p)^2:=by
    unfold D
    rw [twist_dx_eq S T hp,twist_dy_eq S T hp]
    ring
  have nn:∀p∈Exterior,0≤D p:=by
    intro p hp
    rw [energy p hp]
    have w0:0<weight S p:=div_pos (pow_pos (V_pos S hp) _) (U_pos S hp)
    exact add_nonneg (mul_nonneg (mul_nonneg (inv_pos.mpr S.μ_pos).le w0.le) (sq_nonneg _))
      (mul_nonneg (mul_pos S.μ_pos w0).le (sq_nonneg _))
  have cl:closure Exterior=closedOrbitRect2:=by
    unfold Exterior closedOrbitRect2
    rw [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  have nC:∀p∈closedOrbitRect2,0≤D p:=by
    have c:IsClosed {p|0≤D p}:=isClosed_le continuous_const dc
    have s:Exterior⊆{p|0≤D p}:=nn
    have d:=c.closure_subset_iff.mpr s
    rwa [cl] at d
  have integral0:(∫ p in orbitRect 0 Real.pi 0 Real.pi,D p)=0:=by
    calc
      _=(∫ p in orbitRect 0 Real.pi 0 Real.pi, weightedDivergence directions (fun _ _=>1) F p):=by
        apply setIntegral_congr_fun (orbitRect_measurableSet _ _ _ _)
        intro p _
        exact (eq p).symm
      _=0:=i0
  have z:=nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero
    Real.pi_pos Real.pi_pos dc.continuousOn nC integral0
  have dy0(p:OrbitPlane)(hp:p∈Exterior):orbD 1 T.Y p=0:=by
    have e:=z p ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
    rw [energy p hp] at e
    have w0:0<weight S p:=div_pos (pow_pos (V_pos S hp) _) (U_pos S hp)
    have z0:0≤ S.μ⁻¹*weight S p*(orbD 0 S.drag p)^2:=
      mul_nonneg (mul_pos (inv_pos.mpr S.μ_pos) w0).le (sq_nonneg _)
    have z1:0≤ S.μ*weight S p*(orbD 1 S.drag p)^2:=
      mul_nonneg (mul_pos S.μ_pos w0).le (sq_nonneg _)
    have zz:S.μ⁻¹*weight S p*(orbD 0 S.drag p)^2=0:=by linarith
    have dz:orbD 0 S.drag p=0:=by
      by_contra h
      exact (pow_ne_zero 2 h) ((mul_eq_zero.mp zz).resolve_left (mul_pos (inv_pos.mpr S.μ_pos) w0).ne')
    rw [twist_dy_eq S T hp,dz,mul_zero]
  let x:=Real.pi/2
  have hx:x∈Ioo 0 Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have dy(y:ℝ)(hy:y∈Ioo 0 Real.pi):HasDerivAt (fun y=>T.Y (x,y)) 0 y:=
    dy0 (x,y) ⟨hx,hy⟩ ▸ sliceY_hasDeriv T.smooth x y
  have it:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le
    ((T.smooth.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn) dy
    (intervalIntegrable_const (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero] at it
  change 0=T.Y (x,Real.pi)-T.Y (x,0) at it
  rw [T.axisLeft,T.axisRight] at it
  have eqJ:T.J=P.J:=(T.komar x hx).symm.trans (P.komar_const x hx)
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.TypeD
