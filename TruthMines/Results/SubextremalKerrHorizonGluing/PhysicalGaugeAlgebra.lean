module

public import TruthMines.Results.SubextremalKerrHorizonGluing.VacuumPaste
public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarDilation
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrMassHomothety

/-!
# Composition of positive endpoint gauges
-/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

/-! ## Exact metric two-jet matching is preserved by positive affine normal and generator gauges -/

section AffineEndpointGauge

open TruthMines.BlackHoleUniqueness

def coordAffine (c d e : ℝ) : Vec4→Vec4 := normalGauge c (fun v=>d*v+e)

def coordLinear (c d : ℝ) : Vec4→L[ℝ] Vec4 :=
  c • (coordCLM4 0).smulRight (basisVec4 0)+d • (coordCLM4 1).smulRight (basisVec4 1)+
    (coordCLM4 2).smulRight (basisVec4 2)+(coordCLM4 3).smulRight (basisVec4 3)

lemma coordAffine_eq (c d e : ℝ) (z : Vec4) :
    coordAffine c d e z=coordLinear c d z+e•basisVec4 1 := by
  ext i;fin_cases i<;>simp [coordAffine,normalGauge,uDilation4,generatorChange,coordLinear,basisVec4_apply]

lemma coordAffine_smooth (c d e : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (coordAffine c d e) := by
  rw [show coordAffine c d e=(fun z=>coordLinear c d z+e•basisVec4 1) from funext (coordAffine_eq c d e)]
  exact (coordLinear c d).contDiff.add contDiff_const

lemma affineTime_deriv (d e v : ℝ) : deriv (fun t : ℝ=>d*t+e) v=d := by
  simp

lemma coordAffine_jacobian (c d e : ℝ) (z : Vec4) :
    jacobianMat4 (coordAffine c d e) z=diagonal ![c,d,1,1] := by
  have hf : DifferentiableAt ℝ (fun v : ℝ=>d*v+e) (z 1) := by fun_prop
  rw [coordAffine,jacobian_normalGauge hf,affineTime_deriv]

lemma coordAffine_det (c d e : ℝ) (z : Vec4) :
    (jacobianMat4 (coordAffine c d e) z).det=c*d := by
  rw [coordAffine_jacobian,det_diagonal]
  simp [Fin.prod_univ_four]

lemma coordAffine_stereo (c d e : ℝ) (z : Vec4) :
    coordAffine c d e (stereoTransition4 z)=stereoTransition4 (coordAffine c d e z) := by
  ext i;fin_cases i <;> simp [coordAffine,normalGauge,uDilation4,generatorChange,stereoTransition4]

lemma coordAffine_pullback (c d e : ℝ) (g : Sym2Field4) (z : Vec4) (i j : Fin 4) :
    pullbackSym2_4 (coordAffine c d e) g z i j=
      (![(c:ℝ),d,1,1]:Fin 4→ℝ) i * (![c,d,1,1]:Fin 4→ℝ) j * g (coordAffine c d e z) i j := by
  unfold pullbackSym2_4
  rw [coordAffine_jacobian]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal] <;> ring

lemma iteratedFDeriv_coordAffine {g : Vec4→ℝ} {W : Set Vec4} (hW : IsOpen W)
    (hG : ContDiffOn ℝ 2 g W) (c d e : ℝ) {z : Vec4} (hz : coordAffine c d e z∈W)
    (j : ℕ) (hj : j≤2) :
    iteratedFDeriv ℝ j (fun z=>g (coordAffine c d e z)) z=
      (iteratedFDeriv ℝ j g (coordAffine c d e z)).compContinuousLinearMap (fun _=>coordLinear c d) := by
  let T:=coordLinear c d
  let p:=e•basisVec4 1
  let f:=fun y:Vec4=>g (y+p)
  let V:=(fun y:Vec4=>y+p) ⁻¹' W
  have hV : IsOpen V:=hW.preimage (continuous_id.add continuous_const)
  have hVcd : ContDiffOn ℝ 2 f V:=hG.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ h=>h)
  have hPre : IsOpen (T ⁻¹' V):=hV.preimage T.continuous
  have hz' : T z∈V := by
    change T z+p∈W
    simpa [T,p,coordAffine_eq] using hz
  have hE : (fun z=>g (coordAffine c d e z))=f ∘ T:=by funext z;simp [f,T,p,coordAffine_eq]
  rw [hE,←iteratedFDerivWithin_of_isOpen j hPre hz']
  rw [T.iteratedFDerivWithin_comp_right hVcd hV.uniqueDiffOn hPre.uniqueDiffOn hz' (by exact_mod_cast hj)]
  rw [iteratedFDerivWithin_of_isOpen j hV hz']
  change (iteratedFDeriv ℝ j (fun y:Vec4=>g (y+p)) (T z)).compContinuousLinearMap _=_
  rw [iteratedFDeriv_comp_add_right,coordAffine_eq]

theorem matchesMetricTwoJetAlong4_comp_coordAffine {k : ℕ} {v₀ v' δ δ' c d e : ℝ}
    (hc : 0<c) (hd : 0<d) (hδ : 0<δ') (hv : d*v'+e=v₀) (hδeq : d*δ'=δ)
    {g_orig g_bridge g_target : Bool→Sym2Field4} {U_orig U_bridge U_target : Bool→Set Vec4}
    {Φ : Bool→Vec4→Vec4}
    (hM : MatchesMetricTwoJetAlong4 k v₀ δ g_orig g_target U_orig U_target Φ)
    (hU : ∀ b,IsOpen (U_bridge b))
    (hcol : ∀ b,{z : Vec4 | z 0=0 ∧ |z 1-v'|<δ' ∧ (z 2)^2+(z 3)^2<4}⊆U_bridge b)
    (hg : ∀ b μ ν,ContDiffOn ℝ 2 (fun w=>g_orig b w μ ν) (U_orig b))
    (hgt : ∀ b μ ν,ContDiffOn ℝ 2 (fun w=>g_target b w μ ν) (U_target b))
    (hk : 3≤k)
    (hJ : ∀ b z,z 0=0→|z 1-v'|<δ'→(z 2)^2+(z 3)^2<4→∀ j:ℕ,j≤2→∀ μ ν : Fin 4,
      iteratedFDeriv ℝ j (fun w=>g_bridge b w μ ν) z=
        iteratedFDeriv ℝ j (fun w=>pullbackSym2_4 (coordAffine c d e) (g_orig b) w μ ν) z) :
    MatchesMetricTwoJetAlong4 k v' δ' g_bridge g_target U_bridge U_target
      (fun b z=>Φ b (coordAffine c d e z)) := by
  let T:=coordAffine c d e
  have hT (z : Vec4) (hz : z 0=0) (ht : |z 1-v'|<δ') (hρ : (z 2)^2+(z 3)^2<4) :
      (T z) 0=0 ∧ |(T z) 1-v₀|<δ ∧ ((T z) 2)^2+((T z) 3)^2<4 := by
    refine ⟨by simp [T,coordAffine,normalGauge,uDilation4,generatorChange,hz],?_,by simpa [T,coordAffine,normalGauge,uDilation4,generatorChange] using hρ⟩
    change |d*z 1+e-v₀|<δ
    rw [show d*z 1+e-v₀=d*(z 1-v') by linarith [hv],abs_mul,abs_of_pos hd,←hδeq]
    exact mul_lt_mul_of_pos_left ht hd
  refine ⟨hδ,hcol,?_,?_,?_⟩
  · intro b
    obtain ⟨W,hWo,hWcol,hWsub,hΦcd,hΦmap,hΦdet⟩:=hM.open_nbhd_diffeo b
    let W':=U_bridge b∩T⁻¹' W
    have hWo' : IsOpen W' := (hU b).inter (hWo.preimage (coordAffine_smooth c d e (n:=1)).continuous)
    refine ⟨W',hWo',fun z hz=>⟨hcol b hz,hWcol (hT z hz.1 hz.2.1 hz.2.2)⟩,inter_subset_left,
      hΦcd.comp (coordAffine_smooth c d e).contDiffOn (fun _ h=>h.2),fun _ h=>hΦmap h.2,?_⟩
    intro z hz
    have hΦd := (hΦcd.contDiffAt (hWo.mem_nhds hz.2)).differentiableAt (by norm_cast; omega)
    rw [show TruthMines.Results.SubextremalKerrHorizonGluing.jacobianMat4=jacobianMat4 from rfl]
    change 0<(jacobianMat4 (Φ b ∘ T) z).det
    rw [jacobianMat4_comp hΦd ((coordAffine_smooth c d e (n:=1)).differentiable one_ne_zero z),det_mul,coordAffine_det]
    exact mul_pos (hΦdet _ hz.2) (mul_pos hc hd)
  · intro z hz0 ht h14 h4
    obtain ⟨e0,e1,e2⟩:=hT z hz0 ht h4
    have hh : (1/4:ℝ)<((T z) 2)^2+((T z) 3)^2 := by simpa [T,coordAffine,normalGauge,uDilation4,generatorChange] using h14
    rw [show TruthMines.Results.SubextremalKerrHorizonGluing.stereoTransition4=stereoTransition4 from rfl,coordAffine_stereo]
    exact hM.transition_intertwine _ e0 e1 hh e2
  · intro b z hz0 hzv hz4 j hj μ ν
    rw [hJ b z hz0 hzv hz4 j hj μ ν]
    obtain ⟨W,hWo,hWcol,hWsub,hΦcd,hΦmap,_⟩:=hM.open_nbhd_diffeo b
    have hzT := hT z hz0 hzv hz4
    have hzW : T z∈W:=hWcol hzT
    have hW' : IsOpen (T⁻¹' W):=hWo.preimage (coordAffine_smooth c d e (n:=1)).continuous
    have hpb_cd : ∀ μ ν,ContDiffOn ℝ 2 (fun y=>pullbackSym2_4 (Φ b) (g_target b) y μ ν) W :=
      fun μ ν=>contDiffOn_pullbackSym2_4_nat 2 hWo (hΦcd.of_le (by norm_cast)) hΦmap (hgt b) μ ν
    have hev : (fun w=>pullbackSym2_4 (fun y=>Φ b (T y)) (g_target b) w μ ν)=ᶠ[𝓝 z]
        (fun w=>pullbackSym2_4 T (pullbackSym2_4 (Φ b) (g_target b)) w μ ν) := by
      filter_upwards [hW'.mem_nhds hzW] with w hw
      have hΦd := (hΦcd.contDiffAt (hWo.mem_nhds hw)).differentiableAt (by norm_cast; omega)
      exact congrFun (congrFun (pullbackSym2_4_comp _ hΦd
        ((coordAffine_smooth c d e (n:=1)).differentiable one_ne_zero w)) μ) ν
    rw [show TruthMines.Results.SubextremalKerrHorizonGluing.pullbackSym2_4=pullbackSym2_4 from rfl,
      (hev.iteratedFDeriv ℝ j).eq_of_nhds]
    simp_rw [show T=coordAffine c d e from rfl,coordAffine_pullback]
    let h:=(![c,d,1,1]:Fin 4→ℝ) μ*(![c,d,1,1]:Fin 4→ℝ) ν
    change iteratedFDeriv ℝ j (fun w=>h*g_orig b (T w) μ ν) z=
      iteratedFDeriv ℝ j (fun w=>h*pullbackSym2_4 (Φ b) (g_target b) (T w) μ ν) z
    have hL : ContDiffOn ℝ 2 (fun w=>h*g_orig b w μ ν) W:=contDiffOn_const.mul ((hg b μ ν).mono hWsub)
    have hR : ContDiffOn ℝ 2 (fun w=>h*pullbackSym2_4 (Φ b) (g_target b) w μ ν) W:=
      contDiffOn_const.mul (hpb_cd μ ν)
    rw [iteratedFDeriv_coordAffine hWo hL c d e hzW j hj,
      iteratedFDeriv_coordAffine hWo hR c d e hzW j hj]
    congr 1
    have hc1 : ContDiffAt ℝ (j:WithTop ℕ∞) (fun y=>g_orig b y μ ν) (T z) :=
      (((hg b μ ν).mono hWsub).contDiffAt (hWo.mem_nhds hzW)).of_le (by exact_mod_cast hj)
    have hc2 : ContDiffAt ℝ (j:WithTop ℕ∞) (fun y=>pullbackSym2_4 (Φ b) (g_target b) y μ ν) (T z) :=
      ((hpb_cd μ ν).contDiffAt (hWo.mem_nhds hzW)).of_le (by exact_mod_cast hj)
    ext m
    change iteratedFDeriv ℝ j (h • fun y=>g_orig b y μ ν) (T z) m=
      iteratedFDeriv ℝ j (h • fun y=>pullbackSym2_4 (Φ b) (g_target b) y μ ν) (T z) m
    rw [iteratedFDeriv_const_smul_apply hc1,iteratedFDeriv_const_smul_apply hc2,
      ←show TruthMines.Results.SubextremalKerrHorizonGluing.pullbackSym2_4=pullbackSym2_4 from rfl,
      hM.twoJet_eq b _ hzT.1 hzT.2.1 hzT.2.2 j hj μ ν]

end AffineEndpointGauge

/-! ## Positive normal gauges form the exact coordinate-composition law; compatible vacuum data give the physical bridge -/

open TruthMines.BlackHoleUniqueness Collar Correction

lemma gaugeJet_comp {c d : ℝ} (hc : 0<c) (hd : 0<d)
    {f g : ℝ→ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hp : ∀ t,0<deriv f t) (hq : ∀ t,0<deriv g t) (J : DoubleNullJetData4) :
    gaugeJet c f (gaugeJet d g J)=gaugeJet (c*d) (g ∘ f) J := by
  have hder (v : ℝ) : deriv (g ∘ f) v=deriv g (f v)*deriv f v :=
    (((hg (f v)).hasDerivAt).comp v (hf v).hasDerivAt).deriv
  have hmap (z : Vec4) : generatorChange g (generatorChange f z)=generatorChange (g ∘ f) z := by
    ext i;fin_cases i<;>simp [generatorChange]
  have hS (z : Vec4) : Real.sqrt (deriv g (f (z 1))*deriv f (z 1))=
      Real.sqrt (deriv g (f (z 1)))*Real.sqrt (deriv f (z 1)) :=
    Real.sqrt_mul (hq _).le _
  apply doubleNullJetData4_ext_fields <;> funext z <;>
    simp only [gaugeJet,generatorJet,scaleUJetData4,generatorChange_one,hmap,hder,hS,Real.sqrt_mul hc.le] <;> ring

lemma lengthScale_gaugeJet (σ c : ℝ) (f : ℝ→ℝ) (J : DoubleNullJetData4) :
    lengthScaleJet σ (gaugeJet c f J)=gaugeJet c f (lengthScaleJet σ J) := by
  apply doubleNullJetData4_ext_fields <;> funext z <;> simp [gaugeJet,generatorJet,scaleUJetData4,lengthScaleJet] <;> ring

lemma scaleU_comp (c d : ℝ) (hc : 0<c) (J : DoubleNullJetData4) :
    scaleUJetData4 c (scaleUJetData4 d J)=scaleUJetData4 (c*d) J := by
  apply doubleNullJetData4_ext_fields <;> funext z <;> simp [scaleUJetData4,Real.sqrt_mul hc.le] <;> ring

lemma scaleU_lengthScale (c σ : ℝ) (J : DoubleNullJetData4) :
    scaleUJetData4 c (lengthScaleJet σ J)=lengthScaleJet σ (scaleUJetData4 c J) := by
  apply doubleNullJetData4_ext_fields <;> funext z <;> simp [lengthScaleJet,scaleUJetData4] <;> ring

theorem Correction.Compatible.bridge {l u v₁ v₃ : ℝ} {k : ℕ} {J : Bool→DoubleNullJetData4}
    (h : Compatible l u J) (hE : ∀ c,Einstein (⟨c,l,u⟩:Patch) k (J c))
    (hl : l<v₁) (hv : v₁<v₃) (hu : v₃<u) :
    TruthMines.Results.SubextremalKerrHorizonGluing.CharacteristicVacuumBridge4 k v₁ v₃
      (fun c=>jetDoubleNullMetric4 (J c)) (fun c=>jetDoubleNullDomain4 l u (J c)) := by
  apply characteristicVacuumBridge4_of_vacuum_jets hl hv hu
    (fun c=>(hE c).cd) (fun c=>(hE c).lapse) (fun c=>(hE c).xx) (fun c=>(hE c).det)
  · intro z hzN hn hzS
    have hzA := mem_annulusCylH4_of_stereoTransition4_mem hzN.1 hn hzS.1
    have hp : ∀ w∈annulusCylH4 l u (1/4),projH4 w∈annulusCylH4 l u (1/4) :=
      fun w hw=>⟨projH4_mem_cylH4.mpr hw.1,by simpa using hw.2⟩
    exact (pullback_stereoTransition4_jetDoubleNullMetric4_eq (J false) hn).trans
      (jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hp h.stereo z hzA).symm
  · intro c z hz
    have hzC:=hz.1
    have he := (jetDoubleNullMetric4_eq_on_of_jetDataEqOn4
      (fun _ hz=>projH4_mem_cylH4.mpr hz) (h.turn c) z hzC).symm
    have hz' : z∈jetDoubleNullDomain4 l u (halfTurnJetData4 (J c)) := by
      refine ⟨hzC,?_,?_⟩
      · change 0<jetDoubleNullMetric4 (halfTurnJetData4 (J c)) z 2 2
        rw [he];exact hz.2.1
      · change 0<jetDoubleNullMetric4 (halfTurnJetData4 (J c)) z 2 2*
          jetDoubleNullMetric4 (halfTurnJetData4 (J c)) z 3 3-(jetDoubleNullMetric4 (halfTurnJetData4 (J c)) z 2 3)^2
        rw [he];exact hz.2.2
    exact ⟨mem_jetDoubleNullDomain4_halfTurnJetData4.mp hz',
      (pullback_halfTurnPolar4_jetDoubleNullMetric4_eq (J c) z).trans he⟩
  · exact fun c=>(hE c).ricci
  · exact fun c=>(hE c).cov

end TruthMines.SubextremalKerrHorizonGluing
