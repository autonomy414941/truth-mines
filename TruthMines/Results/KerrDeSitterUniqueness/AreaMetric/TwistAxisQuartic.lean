module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeAxisProfiles
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeSmoothMeridian
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OppositeAxisReflection
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.RotationPotential
import Mathlib.Tactic

/-! # The actual fourth-order axis twist factor.
The divided twist is obtained by integrating its genuine shift derivative
with the signed-sine factor. It is smooth through the two corners adjacent
to its own axis, without a manufactured extension of the physical field. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))

theorem native_twist_derivative_factor {μ:ℝ}(hm:μ≠0){F:Fields}{shift u v:Plane→ℝ}
    (us:ContDiff ℝ ∞ u)(vs:ContDiff ℝ ∞ v)(ys:ContDiff ℝ ∞ F.twist)(ss:ContDiff ℝ ∞ shift)
    (U:∀q:Plane,F.lapse q=Real.sin q.1*u q)(V:∀q:Plane,F.axial q=Real.sin q.2*v q)
    (up:∀q:Plane,0<u q)(vp:∀q:Plane,0<v q)
    (sx0:∀x y,shift (-x,y)=shift (x,y))(sxπ:∀x y,shift (2*Real.pi-x,y)=shift (x,y))
    (twist:F.IsShift μ shift Ωπ):
    ∃K:Plane→ℝ,ContDiff ℝ ∞ K∧∀q∈Dπ,orbitD 1 F.twist q=(Real.sin q.2)^3*K q := by
  let f:=orbitD 0 shift
  have fs:ContDiff ℝ ∞ f:=by
    rw [contDiff_iff_contDiffAt]
    intro p
    exact directional_contDiffAt (n:=∞) (planarBasis 0) (by simpa only [show (∞:ℕ∞ω)+1=∞ by simp] using ss.contDiffAt)
  have vanish(p:Plane)(hp:Real.sin p.1=0):f p=0:=reflected_sine_derivative_vanish ss sx0 sxπ hp
  let Q:=smoothSinQuotientX f
  have Qs:ContDiff ℝ ∞ Q:=smooth_sin_quotient_x fs vanish
  let K:=fun p:Plane=>v p^3/(μ*u p)*Q p
  have Ks:ContDiff ℝ ∞ K:=((vs.pow 3).div (contDiff_const.mul us) (fun p=>mul_ne_zero hm (up p).ne')).mul Qs
  have H:EqOn (orbitD 1 F.twist) (fun q=>(Real.sin q.2)^3*K q) Ωπ:=by
    intro p hp
    have sx:0<Real.sin p.1:=Real.sin_pos_of_pos_of_lt_pi hp.1.1 hp.1.2
    have sy:0<Real.sin p.2:=Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
    have d:=congrArg (fun A:Plane→L[ℝ]ℝ=>A (planarBasis 0)) (twist p hp).fderiv
    change f p=F.dragForm μ p (planarBasis 0) at d
    have d':f p=μ*(F.lapse p/F.axial p^3*orbitD 1 F.twist p):=by
      rw [d]
      norm_num [Routhian.VacuumFields.dragForm,planarBasis,dyConformal]
      exact Or.inl (Or.inl rfl)
    have e:Q p=f p/Real.sin p.1:=if_neg sx.ne'
    change orbitD 1 F.twist p=Real.sin p.2^3*K p
    unfold K
    rw [U,V] at d'
    rw [e,d']
    field_simp [hm,sx.ne',sy.ne',(vp p).ne',(up p).ne']
  have Yd:ContDiff ℝ ∞ (orbitD 1 F.twist):=by
    rw [contDiff_iff_contDiffAt]
    intro p
    exact directional_contDiffAt (n:=∞) (planarBasis 1) (by simpa only [show (∞:ℕ∞ω)+1=∞ by simp] using ys.contDiffAt)
  have Gs:ContDiff ℝ ∞ (fun q=>(Real.sin q.2)^3*K q):=((Real.contDiff_sin.comp contDiff_snd).pow 3).mul Ks
  have cl:closure Ωπ=Dπ:=by
    change closure (Ioo (0:ℝ) Real.pi×ˢIoo 0 Real.pi)=Icc 0 Real.pi×ˢIcc 0 Real.pi
    simp only [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
  exact ⟨K,Ks,H.of_subset_closure Yd.continuous.continuousOn Gs.continuous.continuousOn
    (by rw [←cl];exact subset_closure) (by rw [cl])⟩

/-- Lower-axis normalization of the actual scalar; the denominator is
smooth and nonvanishing at its own axis. -/
theorem lower_quartic_twist_extension {Y v K:Plane→ℝ}{c:ℝ}
    (Ys:ContDiff ℝ ∞ Y)(vs:ContDiff ℝ ∞ v)(Ks:ContDiff ℝ ∞ K)
    (vp:∀q∈Dπ,0<v q)(Y0:∀x∈Icc (0:ℝ) Real.pi,Y (x,0)=c)
    (der:∀q∈Dπ,orbitD 1 Y q=(Real.sin q.2)^3*K q):
    ∃Q:Plane→ℝ,
      (∀q∈Dπ,q.2<Real.pi→ContDiffAt ℝ ∞ Q q)∧
      ∀q∈Dπ,q.2∈Ioo 0 Real.pi→Q q=(Y q-c)/(Real.sin q.2*v q)^4 := by
  let G:=fun q:Plane=>(signedSineAxisFactor q.2)^3*K q
  have Gs:ContDiff ℝ ∞ G:=((signedSineAxisFactor_smooth.comp contDiff_snd).pow 3).mul Ks
  let H:=transverseFactor 3 G
  have Hs:ContDiff ℝ ∞ H:=transverseFactor_smooth 3 Gs
  let Q:=fun q:Plane=>H q/(signedSineAxisFactor q.2*v q)^4
  have HId(q:Plane)(hq:q∈Dπ):Y q-c=q.2^4*H q:=by
    have E:=transverse_factor_identity_along 3 (Ys.of_le (by simp)) Gs.continuous q
      (fun t ht=>by
        have p:(q.1,t*q.2)∈Dπ:=⟨hq.1,mul_nonneg ht.1 hq.2.1,
          (mul_le_mul_of_nonneg_right ht.2 hq.2.1).trans (by simpa using hq.2.2)⟩
        rw [der _ p]
        unfold G
        rw [signedSineAxisFactor_identity (t*q.2),mul_pow]
        ring)
    rw [Y0 _ hq.1] at E
    exact E
  refine ⟨Q,?_,?_⟩
  · intro q hq ht
    have den:0<signedSineAxisFactor q.2*v q:=mul_pos (signedSineAxisFactor_positive ⟨hq.2.1,ht⟩) (vp q hq)
    exact Hs.contDiffAt.div (((signedSineAxisFactor_smooth.comp contDiff_snd).mul vs).pow 4).contDiffAt (pow_ne_zero _ den.ne')
  · intro q hq y
    unfold Q
    rw [HId q hq,signedSineAxisFactor_identity q.2]
    field_simp [y.1.ne',(vp q hq).ne',(signedSineAxisFactor_positive ⟨y.1.le,y.2⟩).ne']

theorem native_axis_twist_extensions {μ:ℝ}(hm:μ≠0){F:Fields}{shift u v:Plane→ℝ}
    (us:ContDiff ℝ ∞ u)(vs:ContDiff ℝ ∞ v)(ys:ContDiff ℝ ∞ F.twist)(ss:ContDiff ℝ ∞ shift)
    (U:∀q:Plane,F.lapse q=Real.sin q.1*u q)(V:∀q:Plane,F.axial q=Real.sin q.2*v q)
    (up:∀q:Plane,0<u q)(vp:∀q:Plane,0<v q)
    (sx0:∀x y,shift (-x,y)=shift (x,y))(sxπ:∀x y,shift (2*Real.pi-x,y)=shift (x,y))
    (twist:F.IsShift μ shift Ωπ)
    {c₀ c₁:ℝ}(Y0:∀x∈Icc 0 Real.pi,F.twist (x,0)=c₀)
    (Y1:∀x∈Icc 0 Real.pi,F.twist (x,Real.pi)=c₁):
    ∃Q₀ Q₁:Plane→ℝ,
      (∀q∈Dπ,q.2<Real.pi→ContDiffAt ℝ ∞ Q₀ q)∧
      (∀q∈Dπ,0<q.2→ContDiffAt ℝ ∞ Q₁ q)∧
      ∀q∈Dπ,q.2∈Ioo 0 Real.pi→
        Q₀ q=normalizedTwist F c₀ (-4) q ∧ Q₁ q=normalizedTwist F c₁ (-4) q := by
  obtain ⟨K,Ks,KId⟩:=native_twist_derivative_factor hm us vs ys ss U V up vp sx0 sxπ twist
  obtain ⟨Q₀,Q₀s,Q₀Id⟩:=lower_quartic_twist_extension ys vs Ks (fun z _=>vp z) Y0 KId
  let Y':=fun q:Plane=>F.twist (verticalReflect Real.pi q)
  let v':=fun q:Plane=>v (verticalReflect Real.pi q)
  let K':=fun q:Plane=> -K (verticalReflect Real.pi q)
  have Ys':ContDiff ℝ ∞ Y':=ys.comp (verticalReflect_smooth _)
  have vs':ContDiff ℝ ∞ v':=vs.comp (verticalReflect_smooth _)
  have Ks':ContDiff ℝ ∞ K':=(Ks.comp (verticalReflect_smooth _)).neg
  have mapD(q:Plane)(hq:q∈Dπ):verticalReflect Real.pi q∈Dπ:=⟨hq.1,sub_nonneg.mpr hq.2.2,sub_le_self _ hq.2.1⟩
  have Id'(q:Plane)(hq:q∈Dπ):orbitD 1 Y' q=(Real.sin q.2)^3*K' q:=by
    have H:=reflected_directional Real.pi (ys.differentiable (by simp) (verticalReflect Real.pi q)) (planarBasis 1)
    rw [verticalReflect_involutive] at H
    have E:verticalReflectLinear (planarBasis 1)=-planarBasis 1:=by ext <;> simp [verticalReflectLinear,planarBasis]
    rw [E] at H
    change orbitD 1 Y' q=directional (-planarBasis 1) F.twist (verticalReflect Real.pi q) at H
    have neg:directional (-planarBasis 1) F.twist (verticalReflect Real.pi q)= -orbitD 1 F.twist (verticalReflect Real.pi q):=by
      unfold directional orbitD;rw [map_neg]
    rw [neg,KId _ (mapD q hq)] at H
    unfold K'
    simpa [verticalReflect,Real.sin_pi_sub,mul_neg] using H
  have Y0'(x:ℝ)(hx:x∈Icc 0 Real.pi):Y' (x,0)=c₁:=by simpa [Y',verticalReflect] using Y1 x hx
  obtain ⟨Q',Q's,Q'Id⟩:=lower_quartic_twist_extension Ys' vs' Ks' (fun z _=>vp _) Y0' Id'
  let Q₁:=fun q:Plane=>Q' (verticalReflect Real.pi q)
  refine ⟨Q₀,Q₁,Q₀s,?_,?_⟩
  · intro q hq h
    exact (Q's _ (mapD q hq) (sub_lt_self _ h)).comp q (verticalReflect_smooth _).contDiffAt
  · intro q hq h
    have V0:0<F.axial q:=by rw [V];exact mul_pos (Real.sin_pos_of_pos_of_lt_pi h.1 h.2) (vp _)
    have e0:normalizedTwist F c₀ (-4) q=(F.twist q-c₀)/(F.axial q)^4:=by
      simpa only [Nat.cast_ofNat] using normalizedTwist_eq_div F c₀ 4 V0
    have e1:normalizedTwist F c₁ (-4) q=(F.twist q-c₁)/(F.axial q)^4:=by
      simpa only [Nat.cast_ofNat] using normalizedTwist_eq_div F c₁ 4 V0
    refine ⟨?_,?_⟩
    · rw [Q₀Id _ hq h,e0,V]
    · unfold Q₁
      rw [Q'Id _ (mapD q hq) ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩]
      unfold Y' v'
      simp only [verticalReflect_involutive,verticalReflect,sub_sub_cancel,Real.sin_pi_sub]
      rw [e1,V]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
