/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeDilationCurvatureJets5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- A finite change of frame between the intrinsic calibrated boost
and the true dilation coordinate frame. Singular inverse powers of
h cancel in this formula; the reference point has nonzero radius. -/
def nativeDilationBoostChange5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (h : ℝ) (x w : Vec5) : Vec5 :=
  let X:=proj4 x
  let Y:=nativeDilation4 S h X
  let ρ:=calR5 S g x
  let Γ:=collingFactor4 S g Y
  let V:=nativeDilationTangent5 S h x w
  embed4_5 (ρ*w 0)
    (V+((⟪S.gradR4 X,proj4 w⟫_ℝ-ρ*(fderiv ℝ (collingFactor4 S g) Y) V)/(Γ*ρ)) • S.gradR4 Y)

theorem nativeDilationBoostChange_eq5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {h : ℝ} (hh : |h|≤1) (hn : h≠0) {x : Vec5} (hx : x∈S.collarDomain5)
    (w : Vec5) :
    calibratedUnboostVector5 S g (nativeBoostDilation5 S h x)
      (fderiv ℝ (nativeBoostDilation5 S h) x w)=nativeDilationBoostChange5 S g h x w := by
  let X:=proj4 x
  let Y:=nativeDilation4 S h X
  let ρ:=calR5 S g x
  let Γ:=collingFactor4 S g Y
  let J:=nativeDilationSpatialDerivative5 S h x w
  let V:=nativeDilationTangent5 S h x w
  have hr := nativeBoostDilation5_calibrated_radius S g hh hx
  have hr' : calR4 S g Y=h*ρ := by simpa [nativeBoostDilation5,calR5,Y,ρ,X,proj4_embed4_5] using hr
  have hd := nativeDilation4_deriv_normal S hh hx (proj4 w)
  rw [nativeBoostDilation5_deriv S h hx]
  unfold calibratedUnboostVector5 calibratedUnboostSpatial4 nativeDilationBoostChange5
  simp only [nativeBoostDilation5,embed4_5_zero,proj4_embed4_5]
  change embed4_5 (calR4 S g Y*(w 0/h))
      (V+((⟪S.gradR4 Y,J⟫_ℝ-
        calR4 S g Y*(fderiv ℝ (collingFactor4 S g) Y) V)/
        (Γ*calR4 S g Y)) • S.gradR4 Y)=_
  rw [hr']
  change ⟪S.gradR4 Y,J⟫_ℝ=h*⟪S.gradR4 X,proj4 w⟫_ℝ at hd
  rw [hd]
  congr 1
  · field_simp; ring
  · have he (a b : ℝ) : (h*a-h*ρ*b)/(Γ*(h*ρ))=(a-ρ*b)/(Γ*ρ) := by
      rw [show h*a-h*ρ*b=h*(a-ρ*b) by ring,show Γ*(h*ρ)=h*(Γ*ρ) by ring,
        mul_div_mul_left _ _ hn]
    rw [he]

/-- Linear map representation of the actual frame change; no basis is
selected in the torus tangent plane. -/
def nativeDilationBoostChangeCLM5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (h : ℝ) (x : Vec5) : Vec5→L[ℝ] Vec5 :=
  let X:=proj4 x
  let Y:=nativeDilation4 S h X
  let ρ:=calR5 S g x
  let Γ:=collingFactor4 S g Y
  let V:Vec5→L[ℝ] Vec4:=(tangentProj4CLM S Y).comp (nativeDilationSpatialCLM5 S h x)
  let N:=nativeDilationNormalCLM5 S x-ρ • ((fderiv ℝ (collingFactor4 S g) Y).comp V)
  (proj5CLM 0).smulRight (ρ • basisVec5 0)+
    embed04CLM.comp (V+((Γ*ρ)⁻¹ • N).smulRight (S.gradR4 Y))

lemma nativeDilationBoostChangeCLM_apply5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (h : ℝ) (x w : Vec5) :
    nativeDilationBoostChangeCLM5 S g h x w=nativeDilationBoostChange5 S g h x w := by
  unfold nativeDilationBoostChangeCLM5 nativeDilationBoostChange5
  simp only [_root_.add_apply,_root_.sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,_root_.smul_apply,nativeDilationNormalCLM_apply5,
    tangentProj4CLM_apply,nativeDilationSpatialCLM_apply5,embed04CLM_apply,smul_eq_mul]
  have hV : S.tangentProj4 (nativeDilation4 S h (proj4 x))
      (nativeDilationSpatialDerivative5 S h x w)=nativeDilationTangent5 S h x w := rfl
  rw [hV]
  ext i; fin_cases i <;>
    simp [embed4_5,mkVec5,basisVec5,EuclideanSpace.single,proj5CLM,div_eq_mul_inv] <;> ring <;> exact Or.inl trivial

def nativeDilationBoostChangeMatrix5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (h : ℝ) (x : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j=>nativeDilationBoostChange5 S g h x (basisVec5 j) i

def nativeDilationBoostChangeDomain5 (S : CompactT2HorizonShell3) (g : Sym2Field5) : Set DilationParam5 :=
  {p∈nativeDilationParamDomain5 S | calR5 S g p.2≠0}

lemma nativeDilationBoostChange_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (w : Vec5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : DilationParam5=>nativeDilationBoostChange5 S g p.1 p.2 w)
      (nativeDilationBoostChangeDomain5 S g) := by
  let U:=nativeDilationBoostChangeDomain5 S g
  let X:=fun p : DilationParam5=>proj4 p.2
  let Y:=fun p : DilationParam5=>nativeDilation4 S p.1 (X p)
  have hU : U⊆nativeDilationParamDomain5 S := fun _ hp=>hp.1
  have hX : ContDiffOn ℝ (⊤ : ℕ∞) X U := contDiff_proj4.comp_contDiffOn contDiffOn_snd
  have hY : ContDiffOn ℝ (⊤ : ℕ∞) Y U := by
    apply (nativeDilation4_joint_smooth5 S).comp (contDiffOn_fst.prodMk hX)
    exact fun p hp=>⟨hp.1.1,hp.1.2⟩
  have hm : MapsTo Y U S.U_shell := fun p hp=>nativeDilation4_maps S (abs_lt.mpr hp.1.1).le hp.1.2
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : DilationParam5=>calR5 S g p.2) U :=
    (contDiffOn_calR5 D).comp contDiffOn_snd fun _ hp=>hp.1.2
  have hΓ := (contDiffOn_collingFactor4 D).comp hY hm
  have hV := (nativeDilationTangent_joint_smooth5 S w).mono hU
  have hR : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : DilationParam5=>⟪S.gradR4 (X p),proj4 w⟫_ℝ) U :=
    ContDiffOn.inner ℝ (S.contDiffOn_gradR4.comp hX fun _ hp=>hp.1.2) contDiffOn_const
  have hdΓ := ((contDiffOn_collingFactor4 D).fderiv_of_isOpen S.isOpen_shell (by simp)).comp hY hm
  have hden (p : DilationParam5) (hp : p∈U) :
      collingFactor4 S g (Y p)*calR5 S g p.2≠0 :=
    mul_ne_zero (collingFactor4_pos S g (Y p)).ne' hp.2
  unfold nativeDilationBoostChange5
  exact contDiff_embed4_5.comp_contDiffOn ((hρ.mul contDiffOn_const).prodMk
    (hV.add ((((hR.sub (hρ.mul (hdΓ.clm_apply hV))).div (hΓ.mul hρ) hden).smul
      (S.contDiffOn_gradR4.comp hY hm)))))

lemma nativeDilationBoostChange_zero_injective5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {x : Vec5}
    (hx : x∈S.collarDomain5) (hρ : calR5 S g x≠0) :
    Function.Injective (nativeDilationBoostChangeCLM5 S g 0 x) := by
  have hk (w : Vec5) (hw : nativeDilationBoostChangeCLM5 S g 0 x w=0) : w=0 := by
    rw [nativeDilationBoostChangeCLM_apply5] at hw
    let X:=proj4 x
    let q:=retractSection S X
    let ρ:=calR5 S g x
    let V:=nativeDilationSpatialDerivative5 S 0 x w
    have hV : ⟪S.gradR4 q,V⟫_ℝ=0 := by
      have hh := nativeDilation4_deriv_normal S (h:=0) (by norm_num) hx (proj4 w)
      rw [zero_mul] at hh
      change ⟪S.gradR4 (nativeDilation4 S 0 X),V⟫_ℝ=0 at hh
      rwa [nativeDilation4_zero_eq5] at hh
    unfold nativeDilationBoostChange5 at hw
    rw [nativeDilation4_zero_eq5] at hw
    have hT : nativeDilationTangent5 S 0 x w=V := by
      unfold nativeDilationTangent5
      rw [nativeDilation4_zero_eq5]
      change S.tangentProj4 q V=V
      simp [CompactT2HorizonShell3.tangentProj4,hV]
    rw [hT] at hw
    have ht := congrArg (fun z : Vec5=>z 0) hw
    rw [embed4_5_zero] at ht
    have hw0 : w 0=0 := (mul_eq_zero.mp ht).resolve_left hρ
    have hp := congrArg proj4 hw
    rw [proj4_embed4_5] at hp
    have hpzero : proj4 (0:Vec5)=0 := by ext i; fin_cases i <;> simp [proj4,mkVec4]
    rw [hpzero] at hp
    let a := (⟪S.gradR4 X,proj4 w⟫_ℝ-ρ*(fderiv ℝ (collingFactor4 S g) q) V)/
      (collingFactor4 S g q*ρ)
    change V+a • S.gradR4 q=0 at hp
    have hq := retractSection_mem S hx
    have hqnorm := S.inner_gradR4_self hq.1
    have ha := congrArg (fun z : Vec4=>⟪S.gradR4 q,z⟫_ℝ) hp
    rw [inner_add_right,real_inner_smul_right,hV,hqnorm,mul_one,zero_add,inner_zero_right] at ha
    have hv : V=0 := by simpa [ha] using hp
    have hnormal : ⟪S.gradR4 X,proj4 w⟫_ℝ=0 := by
      unfold a at ha
      rw [hv,map_zero,mul_zero,sub_zero] at ha
      exact (div_eq_zero_iff.mp ha).resolve_right (mul_ne_zero (collingFactor4_pos S g q).ne' hρ)
    have hwsp := nativeDilation4_zero_kernel5 S hx hv hnormal
    ext i; fin_cases i
    · exact hw0
    · exact congrFun (congrArg WithLp.ofLp hwsp) (0:Fin 4)
    · exact congrFun (congrArg WithLp.ofLp hwsp) (1:Fin 4)
    · exact congrFun (congrArg WithLp.ofLp hwsp) (2:Fin 4)
    · exact congrFun (congrArg WithLp.ofLp hwsp) (3:Fin 4)
  intro u v huv
  exact sub_eq_zero.mp (hk (u-v) (by rw [map_sub,huv,sub_self]))

lemma nativeDilationBoostChange_det_zero5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {x : Vec5}
    (hx : x∈S.collarDomain5) (hρ : calR5 S g x≠0) :
    (nativeDilationBoostChangeMatrix5 S g 0 x).det≠0 := by
  have hD := nativeDilationBoostChange_zero_injective5 hx hρ
  let M:=nativeDilationBoostChangeMatrix5 S g 0 x
  let T:=nativeDilationBoostChangeCLM5 S g 0 x
  have he (v : Vec5) : M *ᵥ (fun i=>v i)=fun i=>T v i := by
    funext i
    unfold M nativeDilationBoostChangeMatrix5 Matrix.mulVec dotProduct
    simp_rw [←nativeDilationBoostChangeCLM_apply5]
    conv_rhs => arg 1; rw [vec5_eq_sum_basis v]
    simp only [map_sum,map_smul,piLp_sum_apply,PiLp.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _=>by ring
  have hM : Function.Injective M.mulVec := by
    intro u v huv
    let U : Vec5 := (WithLp.equiv 2 (Fin 5→ℝ)).symm u
    let V : Vec5 := (WithLp.equiv 2 (Fin 5→ℝ)).symm v
    have h₁ := he U
    have h₂ := he V
    change M *ᵥ u=_ at h₁
    change M *ᵥ v=_ at h₂
    rw [huv,h₂] at h₁
    have ht : T U=T V := by ext i; exact congrFun h₁.symm i
    exact congrArg WithLp.ofLp (hD ht)
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hM))

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
