/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessIntegralIdentity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessIntegralPolar
import Mathlib.Tactic

/-! # Uniform weighted global bounds independent of the modulus

The actual normalized orbit fields satisfy the weighted energy
and logarithmic L¹ bounds of (6.7)--(6.8), at fixed positive
cosmological constant and fixed nonzero signed Komar charge. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.NativeCompactnessPolar
namespace TruthMines.Results.KerrDeSitterUniqueness

private theorem rect_integrable {f : OrbitPlane→ℝ} (hf : Continuous f) :
    IntegrableOn f closedOrbitRect2 volume :=
  hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private theorem rect_slice_integrable {f : OrbitPlane→ℝ} (hf : Continuous f) :
    IntegrableOn (fun x=>∫ y in Icc (0:ℝ) Real.pi,f (x,y)) (Icc 0 Real.pi) volume := by
  have h := rect_integrable hf
  unfold closedOrbitRect2 IntegrableOn at h
  rw [Measure.volume_eq_prod ℝ ℝ,←Measure.prod_restrict] at h
  exact h.integral_prod_left

private theorem rect_fubini {f : OrbitPlane→ℝ} (hf : Continuous f) :
    (∫ p in closedOrbitRect2,f p) =
      ∫ x in Icc (0:ℝ) Real.pi,∫ y in Icc (0:ℝ) Real.pi,f (x,y) := by
  have h := rect_integrable hf
  unfold closedOrbitRect2 at h ⊢
  rw [Measure.volume_eq_prod ℝ ℝ] at h ⊢
  exact setIntegral_prod f h

private theorem rect_mono {f g : OrbitPlane→ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ p∈closedOrbitRect2,f p≤g p) :
    (∫ p in closedOrbitRect2,f p)≤∫ p in closedOrbitRect2,g p :=
  setIntegral_mono_on (rect_integrable hf) (rect_integrable hg)
    (isClosed_Icc.prod isClosed_Icc).measurableSet h

variable (S : Space) (T : GlobalTwist S)

def compactnessPolarDensity (p : OrbitPlane) : ℝ :=
  Real.sin p.2*((orbD 1 (regularLogV S) p)^2+(compactnessTwistY S T p)^2)

theorem compactnessPolarDensity_continuous : Continuous (compactnessPolarDensity S T) :=
  (Real.continuous_sin.comp continuous_snd).mul
    (((orbD_smooth (regularLogV_smooth S) 1).continuous.pow 2).add
      ((compactnessTwistY_smooth S T).continuous.pow 2))

theorem compactness_slice_negative_bound (hJ : T.J≠0) (x : ℝ) :
    (∫ y in (0:ℝ)..Real.pi,Real.sin y*max (-regularLogV S (x,y)) 0)≤
    (15/16)*(∫ y in (0:ℝ)..Real.pi,compactnessPolarDensity S T (x,y))+polarConstant T.J := by
  let v := fun y=>regularLogV S (x,y)
  let d := fun y=>orbD 1 (regularLogV S) (x,y)
  let B := fun y=>compactnessTwistY S T (x,y)
  have hd : Continuous d :=
    (orbD_smooth (regularLogV_smooth S) 1).continuous.comp (continuous_const.prodMk continuous_id)
  have hB : Continuous B :=
    (compactnessTwistY_smooth S T).continuous.comp (continuous_const.prodMk continuous_id)
  have hv (y : ℝ) : HasDerivAt v (d y) y := sliceY_hasDeriv (regularLogV_smooth S) x y
  have dy (y : ℝ) : orbD 1 T.Y (x,y)=2*Real.sin y^2*Real.exp (2*v y)*B y := by
    rw [(compactness_twist_rates S T (x,y)).2,nativeV_sineExp]
    unfold sineExp sineCoord
    simp only [Fin.isValue,one_ne_zero,ite_false]
    change 2*(Real.sin y*Real.exp (v y))^2*B y=2*Real.sin y^2*Real.exp (2*v y)*B y
    rw [show Real.exp (2*v y)=Real.exp (v y)^2 by rw [show 2*v y=v y+v y by ring,Real.exp_add,pow_two] ]
    ring
  have I : IntervalIntegrable (fun y=>orbD 1 T.Y (x,y)) volume 0 Real.pi := ((orbD_smooth T.smooth 1).continuous.comp
    (continuous_const.prodMk continuous_id)).intervalIntegrable 0 Real.pi
  have F := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _=>sliceY_hasDeriv T.smooth x y) I
  rw [funext dy,T.axisRight x,T.axisLeft x] at F
  have jump : |∫ y in (0:ℝ)..Real.pi,2*Real.sin y^2*Real.exp (2*v y)*B y|=8*|T.J| := by
    rw [F,show 4*T.J-(-4*T.J)=8*T.J by ring,abs_mul,abs_of_nonneg (by norm_num:0≤(8:ℝ))]
  exact polar_negative_bound hd hB hv hJ jump

theorem compactness_negative_integral (hJ : T.J≠0) :
    (∫ p in closedOrbitRect2,Real.sin p.2*max (-regularLogV S p) 0) ≤
      (15/16)*(∫ p in closedOrbitRect2,compactnessPolarDensity S T p)+Real.pi*polarConstant T.J := by
  let f := fun p:OrbitPlane=>Real.sin p.2*max (-regularLogV S p) 0
  let g := compactnessPolarDensity S T
  have fc : Continuous f := (Real.continuous_sin.comp continuous_snd).mul
    ((regularLogV_smooth S).continuous.neg.max continuous_const)
  have gc := compactnessPolarDensity_continuous S T
  change (∫ p in closedOrbitRect2,f p)≤(15/16)*(∫ p in closedOrbitRect2,g p)+_
  rw [rect_fubini fc,rect_fubini gc]
  have hf := rect_slice_integrable fc
  have hg := rect_slice_integrable gc
  have hcc : IntegrableOn (fun _ : ℝ=>polarConstant T.J) (Icc 0 Real.pi) volume :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have H (x : ℝ) (hx : x∈Icc (0:ℝ) Real.pi) :
      (∫ y in Icc (0:ℝ) Real.pi,f (x,y))≤
      (15/16)*(∫ y in Icc (0:ℝ) Real.pi,g (x,y))+polarConstant T.J := by
    simp only [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le Real.pi_pos.le]
    exact compactness_slice_negative_bound S T hJ x
  have L := setIntegral_mono_on hf ((hg.const_mul (15/16:ℝ)).add hcc) measurableSet_Icc H
  have hcc' : (∫ x in Icc (0:ℝ) Real.pi,polarConstant T.J)=Real.pi*polarConstant T.J := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_const]
    simp
  change (∫ x in Icc (0:ℝ) Real.pi,∫ y in Icc (0:ℝ) Real.pi,f (x,y))≤
    ∫ x in Icc (0:ℝ) Real.pi,(15/16)*(∫ y in Icc (0:ℝ) Real.pi,g (x,y))+polarConstant T.J at L
  rw [integral_add (hg.const_mul _) hcc,integral_const_mul,hcc'] at L
  exact L

def compactnessPositiveConstant (Λ : ℝ) : ℝ := |Real.log Λ|/2+1

private theorem positive_le_exp {Λ : ℝ} (hΛ : 0<Λ) (w : ℝ) :
    max w 0≤(Λ/2)*Real.exp (2*w)+compactnessPositiveConstant Λ := by
  have H := Real.log_le_sub_one_of_pos (mul_pos hΛ (Real.exp_pos (2*w)))
  rw [Real.log_mul hΛ.ne' (Real.exp_ne_zero _),Real.log_exp] at H
  apply max_le
  · unfold compactnessPositiveConstant
    linarith only [H,neg_le_abs (Real.log Λ)]
  · unfold compactnessPositiveConstant
    positivity

theorem compactness_positive_integral :
    (∫ p in closedOrbitRect2,Real.sin p.2*max (S.a p) 0)≤
      (1/2)*(∫ p in closedOrbitRect2,Real.sin p.2*(S.Λ*Real.exp (2*S.a p)))+
      2*Real.pi*compactnessPositiveConstant S.Λ := by
  let f := fun p:OrbitPlane=>Real.sin p.2*max (S.a p) 0
  let potf := fun p:OrbitPlane=>Real.sin p.2*(S.Λ*Real.exp (2*S.a p))
  let c := compactnessPositiveConstant S.Λ
  have si : Continuous (fun p:OrbitPlane=>Real.sin p.2) := Real.continuous_sin.comp continuous_snd
  have fc : Continuous f := si.mul (S.a_smooth.continuous.max continuous_const)
  have lc : Continuous potf := si.mul (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul S.a_smooth.continuous)))
  have gc : Continuous (fun p:OrbitPlane=>(1/2:ℝ)*potf p+c*Real.sin p.2) :=
    (continuous_const.mul lc).add (continuous_const.mul si)
  have H : (∫ p in closedOrbitRect2,f p)≤
      ∫ p in closedOrbitRect2,(1/2:ℝ)*potf p+c*Real.sin p.2 := by
    apply rect_mono fc gc
    intro p hp
    have sp := Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2
    calc _ ≤ Real.sin p.2*((S.Λ/2)*Real.exp (2*S.a p)+c):=
      mul_le_mul_of_nonneg_left (positive_le_exp S.Λ_pos _) sp
      _ = _:=by unfold potf;ring
  rw [integral_add ((rect_integrable lc).const_mul _) ((rect_integrable si).const_mul _),
    integral_const_mul,integral_const_mul,compactness_weight_mass] at H
  change _ ≤ (1/2)*(∫ p in closedOrbitRect2,potf p)+2*Real.pi*c
  linarith only [H]

theorem compactness_energy_bound (hJ : T.J≠0) :
    (∫ p in closedOrbitRect2,Real.sin p.2*compactnessEnergy S T p)≤
      16*(2*Real.pi+Real.pi*polarConstant T.J+2*Real.pi*compactnessPositiveConstant S.Λ) := by
  let en := fun p:OrbitPlane=>Real.sin p.2*compactnessEnergy S T p
  let d := compactnessPolarDensity S T
  let potf := fun p:OrbitPlane=>Real.sin p.2*(S.Λ*Real.exp (2*S.a p))
  let f := fun p:OrbitPlane=>Real.sin p.2*max (-regularLogV S p) 0
  let g := fun p:OrbitPlane=>Real.sin p.2*max (S.a p) 0
  have si : Continuous (fun p:OrbitPlane=>Real.sin p.2) := Real.continuous_sin.comp continuous_snd
  have ec : Continuous en := si.mul (compactnessEnergy_smooth S T).continuous
  have dc := compactnessPolarDensity_continuous S T
  have lc : Continuous potf := si.mul (continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul S.a_smooth.continuous)))
  have fc : Continuous f := si.mul ((regularLogV_smooth S).continuous.neg.max continuous_const)
  have gc : Continuous g := si.mul (S.a_smooth.continuous.max continuous_const)
  have hpot : 0≤∫ p in closedOrbitRect2,potf p := by
    apply setIntegral_nonneg (isClosed_Icc.prod isClosed_Icc).measurableSet
    intro p hp
    unfold potf
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2) (by
      have h := S.Λ_pos; positivity)
  have hE : (∫ p in closedOrbitRect2,d p)+(∫ p in closedOrbitRect2,potf p)≤
      ∫ p in closedOrbitRect2,en p := by
    have I := rect_mono (f:=fun p=>d p+potf p) (g:=en) (dc.add lc) ec (fun p hp=>by
      unfold d potf en compactnessPolarDensity
      rw [compactnessEnergy_eq]
      have h : 0≤S.μ⁻¹^2*(orbD 0 (regularLogV S) p)^2+(compactnessTwistX S T p)^2 := by positivity
      have sy := Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2
      nlinarith only [mul_nonneg sy h])
    rw [integral_add (rect_integrable dc) (rect_integrable lc)] at I
    exact I
  have hN := compactness_negative_integral S T hJ
  have hP := compactness_positive_integral S
  have hI := compactness_integral_identity S T
  have hM : (∫ p in closedOrbitRect2,Real.sin p.2*(S.a p-regularLogV S p))≤
      (∫ p in closedOrbitRect2,f p)+(∫ p in closedOrbitRect2,g p) := by
    have hc := si.mul (S.a_smooth.continuous.sub (regularLogV_smooth S).continuous)
    have H := rect_mono (f:=fun p:OrbitPlane=>Real.sin p.2*(S.a p-regularLogV S p)) (g:=fun p=>f p+g p) hc (fc.add gc) (fun p hp=>by
      have sy := Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2
      have E : S.a p-regularLogV S p≤max (-regularLogV S p) 0+max (S.a p) 0 := by
        linarith only [le_max_left (-regularLogV S p) 0,le_max_left (S.a p) 0]
      exact (mul_le_mul_of_nonneg_left E sy).trans_eq (by unfold f g;ring))
    rw [integral_add (rect_integrable fc) (rect_integrable gc)] at H
    exact H
  change (∫ p in closedOrbitRect2,f p)≤(15/16)*(∫ p in closedOrbitRect2,d p)+_ at hN
  change (∫ p in closedOrbitRect2,g p)≤(1/2)*(∫ p in closedOrbitRect2,potf p)+_ at hP
  change (∫ p in closedOrbitRect2,en p)=_ at hI
  change (∫ p in closedOrbitRect2,en p)≤_
  linarith only [hI,hM,hE,hpot,hN,hP]

/-- The same global bound controls both undifferentiated fields.
No lower or upper modulus bound or area-window premise is used. -/
theorem compactness_weighted_global_bounds {Λ J : ℝ} (_hΛ : 0<Λ) (hJ : J≠0) :
    ∃ C>0, ∀ (S : Space) (T : GlobalTwist S), S.Λ=Λ → T.J=J →
      (∫ p in closedOrbitRect2,Real.sin p.2*compactnessEnergy S T p)≤C ∧
      (∫ p in closedOrbitRect2,Real.sin p.2*(|regularLogV S p|+|S.a p|))≤C := by
  let CE := 16*(2*Real.pi+Real.pi*polarConstant J+2*Real.pi*compactnessPositiveConstant Λ)
  let C := 2*Real.pi+4*CE+2*Real.pi*polarConstant J+4*Real.pi*compactnessPositiveConstant Λ
  have pc : 0≤polarConstant J := by unfold polarConstant; positivity
  have qc : 0≤compactnessPositiveConstant Λ := by unfold compactnessPositiveConstant; positivity
  have ce : 0<CE := by unfold CE; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro R P hl hj
  have jn : P.J≠0 := hj.symm ▸ hJ
  have HE := compactness_energy_bound R P jn
  rw [hl,hj] at HE
  change _≤CE at HE
  refine ⟨HE.trans (by unfold C; linarith only [ce,Real.pi_pos, mul_nonneg Real.pi_pos.le pc,mul_nonneg Real.pi_pos.le qc]),?_⟩
  let si := fun p:OrbitPlane=>Real.sin p.2
  let en := fun p:OrbitPlane=>si p*compactnessEnergy R P p
  let d := compactnessPolarDensity R P
  let potf := fun p:OrbitPlane=>si p*(R.Λ*Real.exp (2*R.a p))
  let f := fun p:OrbitPlane=>si p*max (-regularLogV R p) 0
  let g := fun p:OrbitPlane=>si p*max (R.a p) 0
  have sc : Continuous si := Real.continuous_sin.comp continuous_snd
  have ec : Continuous en := sc.mul (compactnessEnergy_smooth R P).continuous
  have dc := compactnessPolarDensity_continuous R P
  have lc : Continuous potf := sc.mul (continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul R.a_smooth.continuous)))
  have fc : Continuous f := sc.mul ((regularLogV_smooth R).continuous.neg.max continuous_const)
  have gc : Continuous g := sc.mul (R.a_smooth.continuous.max continuous_const)
  have hD : (∫ p in closedOrbitRect2,d p)≤∫ p in closedOrbitRect2,en p :=
    rect_mono dc ec (fun p hp=>by
      unfold d en si compactnessPolarDensity
      rw [compactnessEnergy_eq]
      have h := R.Λ_pos
      have s := Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2
      nlinarith only [mul_nonneg s (show 0≤R.μ⁻¹^2*(orbD 0 (regularLogV R) p)^2+
        (compactnessTwistX R P p)^2+R.Λ*Real.exp (2*R.a p) by positivity)])
  have hL : (∫ p in closedOrbitRect2,potf p)≤∫ p in closedOrbitRect2,en p :=
    rect_mono lc ec (fun p hp=>by
      unfold potf en si
      rw [compactnessEnergy_eq]
      have s := Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2
      nlinarith only [mul_nonneg s (show 0≤R.μ⁻¹^2*(orbD 0 (regularLogV R) p)^2+
        (orbD 1 (regularLogV R) p)^2+(compactnessTwistX R P p)^2+(compactnessTwistY R P p)^2 by positivity)])
  have HE0 : 0≤∫ p in closedOrbitRect2,en p := by
    apply setIntegral_nonneg (isClosed_Icc.prod isClosed_Icc).measurableSet
    intro p hp
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2) (compactnessEnergy_nonneg R P p)
  have hn := compactness_negative_integral R P jn
  have hg := compactness_positive_integral R
  rw [hj] at hn
  rw [show compactnessPositiveConstant R.Λ=compactnessPositiveConstant Λ by rw [hl] ] at hg
  have hi := compactness_integral_identity R P
  let k := fun p:OrbitPlane=>si p*(regularLogV R p-R.a p)
  have kc : Continuous k := sc.mul ((regularLogV_smooth R).continuous.sub R.a_smooth.continuous)
  have eqk : (fun p=>si p*(R.a p-regularLogV R p))=fun p=>-k p := by funext p; unfold k;ring
  change (∫ p in closedOrbitRect2,en p)=2*Real.pi+∫ p in closedOrbitRect2,si p*(R.a p-regularLogV R p) at hi
  rw [eqk,integral_neg] at hi
  have eqabs (p : OrbitPlane) :
      si p*(|regularLogV R p|+|R.a p|)=k p+2*f p+2*g p := by
    unfold k f g
    rcases le_total 0 (regularLogV R p) with hv|hv <;>
      rcases le_total 0 (R.a p) with hw|hw
    all_goals first
      | rw [abs_of_nonneg hv,abs_of_nonneg hw,max_eq_right (by linarith: -regularLogV R p≤0),max_eq_left hw];ring
      | rw [abs_of_nonneg hv,abs_of_nonpos hw,max_eq_right (by linarith: -regularLogV R p≤0),max_eq_right hw];ring
      | rw [abs_of_nonpos hv,abs_of_nonneg hw,max_eq_left (by linarith: 0≤-regularLogV R p),max_eq_left hw];ring
      | rw [abs_of_nonpos hv,abs_of_nonpos hw,max_eq_left (by linarith: 0≤-regularLogV R p),max_eq_right hw];ring
  change (∫ p in closedOrbitRect2,si p*(|regularLogV R p|+|R.a p|))≤C
  simp_rw [eqabs]
  have I1 := integral_add ((rect_integrable kc).add ((rect_integrable fc).const_mul (2:ℝ))) ((rect_integrable gc).const_mul (2:ℝ))
  change (∫ p in closedOrbitRect2,k p+2*f p+2*g p)=(∫ p in closedOrbitRect2,k p+2*f p)+(∫ p in closedOrbitRect2,2*g p) at I1
  have I2 := integral_add (rect_integrable kc) ((rect_integrable fc).const_mul (2:ℝ))
  change (∫ p in closedOrbitRect2,k p+2*f p)=(∫ p in closedOrbitRect2,k p)+(∫ p in closedOrbitRect2,2*f p) at I2
  rw [I1,I2,integral_const_mul,integral_const_mul]
  change (∫ p in closedOrbitRect2,f p)≤(15/16)*(∫ p in closedOrbitRect2,d p)+_ at hn
  change (∫ p in closedOrbitRect2,g p)≤(1/2)*(∫ p in closedOrbitRect2,potf p)+_ at hg
  change (∫ p in closedOrbitRect2,en p)≤CE at HE
  unfold C
  linarith only [hi,hn,hg,hD,hL,HE,HE0,ce]

/-- Physical longitudinal measure is μ times normalized measure, and
the physical modulus length is μπ. The constants are independent of μ. -/
theorem compactness_weighted_physical_bounds {Λ J : ℝ} (hΛ : 0<Λ) (hJ : J≠0) :
    ∃ C>0, ∀ (S : Space) (T : GlobalTwist S), S.Λ=Λ → T.J=J →
      S.μ*(∫ p in closedOrbitRect2,Real.sin p.2*compactnessEnergy S T p)≤C*(S.μ*Real.pi) ∧
      S.μ*(∫ p in closedOrbitRect2,Real.sin p.2*(|regularLogV S p|+|S.a p|))≤C*(S.μ*Real.pi) := by
  obtain ⟨C,hC,H⟩ := compactness_weighted_global_bounds hΛ hJ
  refine ⟨C/Real.pi,div_pos hC Real.pi_pos,?_⟩
  intro S T hL hJ'
  obtain ⟨a,b⟩ := H S T hL hJ'
  have E : C/Real.pi*(S.μ*Real.pi)=S.μ*C := by field_simp [Real.pi_pos.ne']
  rw [E]
  exact ⟨mul_le_mul_of_nonneg_left a S.μ_pos.le,mul_le_mul_of_nonneg_left b S.μ_pos.le⟩

end TruthMines.Results.KerrDeSitterUniqueness
