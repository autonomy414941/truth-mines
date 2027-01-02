/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessIntegralBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTargetBackground
import Mathlib.Tactic

/-! # Fixed interior-strip estimates from the global weighted bounds

On every fixed angular interval compactly contained in (0,π), the
literal target logarithms, physical gradient energy, target twist
and cosmological potential have the modulus-independent integral
bound (6.9). Multiplying normalized integrals by μ gives the stated
physical estimates proportional to the modulus length μπ. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ContDiff Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
namespace TruthMines.Results.KerrDeSitterUniqueness

private theorem log_target_eq (S : Space) (T : GlobalTwist S) {z : OrbitPlane}
    (hz : z.2∈Ioo (0:ℝ) Real.pi) :
    (actualTargetBackground S T).p z=regularLogV S z+Real.log (Real.sin z.2) := by
  have sy := Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2
  change Real.log ((nativeRegularFields S T).axial z)=_
  rw [nativeRegularFields_axial,nativeV_sineExp]
  unfold sineExp sineCoord
  simp only [Fin.isValue,one_ne_zero,ite_false]
  rw [Real.log_mul sy.ne' (Real.exp_ne_zero _),Real.log_exp]
  ring

private theorem target_log_rate (S : Space) (T : GlobalTwist S) {z : OrbitPlane}
    (hz : z.2∈Ioo (0:ℝ) Real.pi) (i : OrbitSlot) :
    orbD i (actualTargetBackground S T).p z=
      orbD i (regularLogV S) z+(if i=1 then Real.cos z.2/Real.sin z.2 else 0) := by
  have sy := Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2
  have vz : 0<S.V z := mul_pos sy (vProfile_pos S z)
  have E : (actualTargetBackground S T).p=fun p=>Real.log (S.V p) := by
    change (nativeRegularFields S T).logAxial=_
    unfold RegularTrialFields.logAxial
    rw [nativeRegularFields_axial]
  rw [E]
  have D := ((V_smooth S).differentiable (by simp) z).hasFDerivAt.log vz.ne'
  have H : orbD i (fun p=>Real.log (S.V p)) z=orbD i S.V z/S.V z := by
    unfold orbD
    rw [D.fderiv]
    simp [div_eq_mul_inv,mul_comm]
  rw [H,nativeV_sineExp]
  exact sineExp_ratio (regularLogV_smooth S) 1 i sy.ne'

def compactnessInteriorDensity (S : Space) (T : GlobalTwist S) (z : OrbitPlane) : ℝ :=
  let A := actualTargetBackground S T
  |A.p z|+|A.q z|+conformalDot S.μ A.p A.p z+
    (∑ i : Fin 2,(targetB S.μ A i z)^2)+targetPotential A z

private theorem interior_density_eq (S : Space) (T : GlobalTwist S) {z : OrbitPlane}
    (hz : z.2∈Ioo (0:ℝ) Real.pi) :
    compactnessInteriorDensity S T z=
      |regularLogV S z+Real.log (Real.sin z.2)|+
      |regularLogV S z+Real.log (Real.sin z.2)+S.a z|+
      S.μ⁻¹^2*(orbD 0 (regularLogV S) z)^2+
      (orbD 1 (regularLogV S) z+Real.cos z.2/Real.sin z.2)^2+
      twistEnergy S T z+S.Λ*Real.exp (2*S.a z) := by
  let A := actualTargetBackground S T
  have pE := log_target_eq S T hz
  have qE : A.q z=A.p z+S.a z := rfl
  have PE : A.p z=Real.log (S.V z) := by
    change Real.log ((nativeRegularFields S T).axial z)=_
    rw [nativeRegularFields_axial]
  have sv : 0<S.V z := mul_pos (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2) (vProfile_pos S z)
  have bE : (∑ i : Fin 2,(targetB S.μ A i z)^2)=twistEnergy S T z := by
    rw [Fin.sum_univ_two]
    unfold targetB twistEnergy conformalDot
    rw [d0,d1,PE]
    simp only [show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl]
    have ex : Real.exp (2*Real.log (S.V z))=S.V z^2 := by
      rw [show 2*Real.log (S.V z)=Real.log (S.V z)+Real.log (S.V z) by ring,
        Real.exp_add,Real.exp_log sv,pow_two]
    rw [ex]
    change (S.μ⁻¹*orbD 0 T.Y z/(2*S.V z^2))^2+(orbD 1 T.Y z/(2*S.V z^2))^2=_
    field_simp [sv.ne']
    ring
  have pot : targetPotential A z=S.Λ*Real.exp (2*S.a z) := by
    unfold targetPotential
    rw [qE]
    congr 2
    ring
  unfold compactnessInteriorDensity
  change |A.p z|+|A.q z|+conformalDot S.μ A.p A.p z+
    (∑i:Fin 2,(targetB S.μ A i z)^2)+targetPotential A z=_
  rw [qE,pE,bE,pot]
  unfold conformalDot
  rw [show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl,
    target_log_rate S T hz 0,target_log_rate S T hz 1]
  norm_num
  ring

private theorem strip_integrable (S : Space) (T : GlobalTwist S) {a b : ℝ}
    (ha : 0<a) (hb : b<Real.pi) :
    IntegrableOn (compactnessInteriorDensity S T) (Icc (0:ℝ) Real.pi ×ˢ Icc a b) volume := by
  let R := Icc (0:ℝ) Real.pi ×ˢ Icc a b
  have hs : ∀ p∈R,0<Real.sin p.2 := fun p hp=>
    Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hp.2.1) (hp.2.2.trans_lt hb)
  have s : ContinuousOn (fun p:OrbitPlane=>Real.sin p.2) R :=
    (Real.continuous_sin.comp continuous_snd).continuousOn
  have c : ContinuousOn (fun p:OrbitPlane=>Real.cos p.2) R :=
    (Real.continuous_cos.comp continuous_snd).continuousOn
  have v := (regularLogV_smooth S).continuous.continuousOn (s:=R)
  have w := S.a_smooth.continuous.continuousOn (s:=R)
  have l := s.log (fun p hp=>(hs p hp).ne')
  have d := (orbD_smooth (regularLogV_smooth S) 0).continuous.continuousOn (s:=R)
  have e := (orbD_smooth (regularLogV_smooth S) 1).continuous.continuousOn (s:=R)
  have N : Continuous (twistEnergy S T) := by
    rw [funext (compactness_twist_energy S T)]
    exact ((compactnessTwistX_smooth S T).continuous.pow 2).add ((compactnessTwistY_smooth S T).continuous.pow 2)
  have H : ContinuousOn (compactnessInteriorDensity S T) R := by
    apply ContinuousOn.congr ((((((v.add l).abs.add ((v.add l).add w).abs).add
      (continuousOn_const.mul (d.pow 2))).add ((e.add (c.div s (fun p hp=>(hs p hp).ne'))).pow 2)).add
      N.continuousOn).add
      (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul w))))
    intro p hp
    exact interior_density_eq S T ⟨ha.trans_le hp.2.1,hp.2.2.trans_lt hb⟩
  exact H.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private theorem interior_density_le (S : Space) (T : GlobalTwist S) {z : OrbitPlane}
    (hz : z.2∈Ioo (0:ℝ) Real.pi) {m : ℝ} (hm : 0<m) (hs : m≤Real.sin z.2) :
    compactnessInteriorDensity S T z≤2*(|regularLogV S z|+|S.a z|)+
      2*compactnessEnergy S T z+2*m⁻¹+2*m⁻¹^2 := by
  have sy := Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2
  have ll : |Real.log (Real.sin z.2)|≤m⁻¹ := by
    rw [abs_of_nonpos (Real.log_nonpos sy.le (Real.sin_le_one _))]
    have H := Real.log_le_sub_one_of_pos (inv_pos.mpr sy)
    rw [Real.log_inv] at H
    exact H.trans (by linarith only [(inv_le_inv₀ sy hm).mpr hs])
  have cot : |Real.cos z.2/Real.sin z.2|≤m⁻¹ := by
    rw [abs_div,abs_of_pos sy]
    have c : |Real.cos z.2|≤1 := abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    exact (div_le_div_of_nonneg_right c sy.le).trans (by simpa [one_div] using (inv_le_inv₀ sy hm).mpr hs)
  have cot2 : (Real.cos z.2/Real.sin z.2)^2≤m⁻¹^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) cot 2
  have a := abs_add_le (regularLogV S z) (Real.log (Real.sin z.2))
  have b := abs_add_le (regularLogV S z+Real.log (Real.sin z.2)) (S.a z)
  have e := sq_nonneg (orbD 1 (regularLogV S) z-Real.cos z.2/Real.sin z.2)
  have N : 0≤twistEnergy S T z := by rw [compactness_twist_energy];positivity
  have L : 0≤S.Λ*Real.exp (2*S.a z) := mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
  have x : 0≤S.μ⁻¹^2*(orbD 0 (regularLogV S) z)^2 := by positivity
  rw [interior_density_eq S T hz]
  unfold compactnessEnergy
  change _≤2*(|regularLogV S z|+|S.a z|)+2*(S.μ⁻¹^2*(orbD 0 (regularLogV S) z*orbD 0 (regularLogV S) z)+
    orbD 1 (regularLogV S) z*orbD 1 (regularLogV S) z+twistEnergy S T z+S.Λ*Real.exp (2*S.a z))+2*m⁻¹+2*m⁻¹^2
  nlinarith only [a,b,ll,cot2,e,N,L,x,abs_nonneg (S.a z)]

/-- Export the existing interior-density integrability estimate with a
specific name, leaving other local strip lemmas private. -/
theorem compactnessInterior_strip_integrable (S : Space) (T : GlobalTwist S) {a b : ℝ}
    (ha : 0<a) (hb : b<Real.pi) :
    IntegrableOn (compactnessInteriorDensity S T) (Icc (0:ℝ) Real.pi ×ˢ Icc a b) volume :=
  strip_integrable S T ha hb

/-- Export the existing away-from-axis majorization used for physical
unit windows. -/
theorem compactnessInterior_density_le (S : Space) (T : GlobalTwist S) {z : OrbitPlane}
    (hz : z.2∈Ioo (0:ℝ) Real.pi) {m : ℝ} (hm : 0<m) (hs : m≤Real.sin z.2) :
    compactnessInteriorDensity S T z≤2*(|regularLogV S z|+|S.a z|)+
      2*compactnessEnergy S T z+2*m⁻¹+2*m⁻¹^2 :=
  interior_density_le S T hz hm hs

theorem compactness_interior_strip_bounds {Λ J a b : ℝ} (hΛ : 0<Λ) (hJ : J≠0)
    (ha : 0<a) (hab : a≤b) (hb : b<Real.pi) :
    ∃ C>0, ∀ (S : Space) (T : GlobalTwist S), S.Λ=Λ → T.J=J →
    (∫ z in Icc (0:ℝ) Real.pi ×ˢ Icc a b,compactnessInteriorDensity S T z)≤C ∧
    S.μ*(∫ z in Icc (0:ℝ) Real.pi ×ˢ Icc a b,compactnessInteriorDensity S T z)≤C/Real.pi*(S.μ*Real.pi) := by
  obtain ⟨C,Cp,HC⟩ := compactness_weighted_global_bounds hΛ hJ
  obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    Real.continuous_sin.continuousOn
  let m := Real.sin y
  have mp : 0<m := Real.sin_pos_of_pos_of_lt_pi (ha.trans_le hy.1) (hy.2.trans_lt hb)
  let M := m⁻¹*(4*C+(2*m⁻¹+2*m⁻¹^2)*(2*Real.pi))
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro S T hl hj
  obtain ⟨he,hn⟩ := HC S T hl hj
  let R := Icc (0:ℝ) Real.pi ×ˢ Icc a b
  let W := fun z:OrbitPlane=>Real.sin z.2*(2*(|regularLogV S z|+|S.a z|)+
      2*compactnessEnergy S T z+2*m⁻¹+2*m⁻¹^2)
  have rs : R⊆closedOrbitRect2 := fun z hz=>⟨hz.1,ha.le.trans hz.2.1,hz.2.2.trans hb.le⟩
  have wc' : Continuous W := by
    unfold W
    exact (Real.continuous_sin.comp continuous_snd).mul
      ((((continuous_const.mul ((regularLogV_smooth S).continuous.abs.add S.a_smooth.continuous.abs)).add
        (continuous_const.mul (compactnessEnergy_smooth S T).continuous)).add continuous_const).add continuous_const)
  have wi : IntegrableOn W closedOrbitRect2 volume :=
    wc'.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have wn (z : OrbitPlane) (hz : z∈closedOrbitRect2) : 0≤W z := by
    unfold W
    have e := compactnessEnergy_nonneg S T z
    have s := Real.sin_nonneg_of_nonneg_of_le_pi hz.2.1 hz.2.2
    positivity
  have h1 : (∫ z in R,compactnessInteriorDensity S T z)≤ m⁻¹*(∫ z in R,W z) := by
    rw [←integral_const_mul]
    apply setIntegral_mono_on (strip_integrable S T ha hb) ((wi.mono_set rs).const_mul _) (isClosed_Icc.prod isClosed_Icc).measurableSet
    intro z hz
    have hyz : z.2∈Ioo (0:ℝ) Real.pi := ⟨ha.trans_le hz.2.1,hz.2.2.trans_lt hb⟩
    have sm : m≤Real.sin z.2 := hmin hz.2
    have E := interior_density_le S T hyz mp sm
    let B := 2*(|regularLogV S z|+|S.a z|)+2*compactnessEnergy S T z+2*m⁻¹+2*m⁻¹^2
    have Bn : 0≤B := by dsimp [B]; have q := compactnessEnergy_nonneg S T z; positivity
    have hms : 1≤m⁻¹*Real.sin z.2 := by rw [←div_eq_inv_mul,le_div_iff₀ mp,one_mul]; exact sm
    exact E.trans (by change B≤m⁻¹*(Real.sin z.2*B); rw [←mul_assoc]; nlinarith only [mul_nonneg (sub_nonneg.mpr hms) Bn])
  have h2 : (∫ z in R,W z)≤∫ z in closedOrbitRect2,W z := by
    apply setIntegral_mono_set wi _ rs.eventuallySubset
    filter_upwards [ae_restrict_mem (isClosed_Icc.prod isClosed_Icc).measurableSet] with z hz using wn z hz
  have h3 : (∫ z in closedOrbitRect2,W z)≤4*C+(2*m⁻¹+2*m⁻¹^2)*(2*Real.pi) := by
    let f := fun z:OrbitPlane=>Real.sin z.2*(|regularLogV S z|+|S.a z|)
    let g := fun z:OrbitPlane=>Real.sin z.2*compactnessEnergy S T z
    let s := fun z:OrbitPlane=>Real.sin z.2
    have fi : IntegrableOn f closedOrbitRect2 volume :=
      ((Real.continuous_sin.comp continuous_snd).mul ((regularLogV_smooth S).continuous.abs.add
        S.a_smooth.continuous.abs)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have gi : IntegrableOn g closedOrbitRect2 volume :=
      ((Real.continuous_sin.comp continuous_snd).mul (compactnessEnergy_smooth S T).continuous).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have si : IntegrableOn s closedOrbitRect2 volume :=
      (Real.continuous_sin.comp continuous_snd).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have W' : W=fun z=>2*f z+2*g z+(2*m⁻¹+2*m⁻¹^2)*s z := by funext z;unfold W f g s;ring
    have I1 := integral_add ((fi.const_mul (2:ℝ)).add (gi.const_mul (2:ℝ))) (si.const_mul (2*m⁻¹+2*m⁻¹^2))
    change (∫ z in closedOrbitRect2,2*f z+2*g z+(2*m⁻¹+2*m⁻¹^2)*s z)=
      (∫ z in closedOrbitRect2,2*f z+2*g z)+(∫ z in closedOrbitRect2,(2*m⁻¹+2*m⁻¹^2)*s z) at I1
    have I2 := integral_add (fi.const_mul (2:ℝ)) (gi.const_mul (2:ℝ))
    rw [W',I1,I2,integral_const_mul,integral_const_mul,integral_const_mul]
    have sm : (∫ z in closedOrbitRect2,s z)=2*Real.pi := compactness_weight_mass
    rw [sm]
    change (∫ z in closedOrbitRect2,f z)≤C at hn
    change (∫ z in closedOrbitRect2,g z)≤C at he
    linarith only [he,hn]
  have H := h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (inv_nonneg.mpr mp.le))
  refine ⟨H,?_⟩
  calc _ ≤ S.μ*M := mul_le_mul_of_nonneg_left H S.μ_pos.le
    _ = _ := by field_simp [Real.pi_pos.ne']

end TruthMines.Results.KerrDeSitterUniqueness
