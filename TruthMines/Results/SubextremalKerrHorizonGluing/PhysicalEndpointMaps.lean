module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PhysicalGaugeAlgebra

/-!
# Physical endpoint maps after restoring the mass
-/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

/-! ## Mass homothety transfers the complete unit-mass endpoint metric two-jet -/

theorem matchesMetricTwoJetAlong4_mass {k : ℕ} {v δ M a σ : ℝ} (hσ : 0<σ) (hk : 3≤k)
    {g : Bool→Sym2Field4} {U : Bool→Set Vec4} {Φ : Bool→Vec4→Vec4}
    (hM : MatchesMetricTwoJetAlong4 k v δ g (fun b=>kerrIngoingPolarMetric4 b M a)
      U (fun _=>kerrPositiveRadiusDomain4) Φ)
    (hg : ∀ b μ ν,ContDiffOn ℝ 2 (fun w=>g b w μ ν) (U b)) :
    MatchesMetricTwoJetAlong4 k v δ (fun b=>metricScale (σ^2) (g b))
      (fun b=>kerrIngoingPolarMetric4 b (σ*M) (σ*a)) U (fun _=>kerrPositiveRadiusDomain4)
      (fun b=>massDilation4 σ ∘ Φ b) := by
  refine ⟨hM.delta_pos,hM.collar_subset,?_,?_,?_⟩
  · intro b
    obtain ⟨W,hWo,hWcol,hWsub,hΦcd,hΦmap,hΦdet⟩:=hM.open_nbhd_diffeo b
    have hD : ContDiff ℝ (k:WithTop ℕ∞) (massDilation4 σ) :=
      (massDilation4_smooth σ).of_le (by simp [smoothOrder])
    refine ⟨W,hWo,hWcol,hWsub,hD.comp_contDiffOn hΦcd,?_ ,?_⟩
    · intro z hz
      have h:0<Φ b z 1:=hΦmap hz
      exact mul_pos hσ h
    · intro z hz
      have hΦd := (hΦcd.contDiffAt (hWo.mem_nhds hz)).differentiableAt (by norm_cast; omega)
      rw [show TruthMines.Results.SubextremalKerrHorizonGluing.jacobianMat4=jacobianMat4 from rfl,
        jacobianMat4_comp (hD.differentiable (by norm_cast; omega) _) hΦd,det_mul,massDilation4_det]
      exact mul_pos (sq_pos_of_pos hσ) (hΦdet z hz)
  · intro z hz0 ht h14 h4
    change massDilation4 σ (Φ false (stereoTransition4 z))=stereoTransition4 (massDilation4 σ (Φ true z))
    have h:=hM.transition_intertwine z hz0 ht h14 h4
    change Φ false (stereoTransition4 z)=stereoTransition4 (Φ true z) at h
    rw [h,massDilation4_stereo]
  · intro b z hz0 hzv hz4 j hj μ ν
    obtain ⟨W,hWo,hWcol,hWsub,hΦcd,hΦmap,_⟩:=hM.open_nbhd_diffeo b
    have hzW : z∈W:=hWcol ⟨hz0,hzv,hz4⟩
    have hD : Differentiable ℝ (massDilation4 σ) :=
      (massDilation4_smooth σ).differentiable (by simp [smoothOrder])
    have hgt : ∀ i j,ContDiffOn ℝ 2 (fun y=>kerrIngoingPolarMetric4 b M a y i j) kerrPositiveRadiusDomain4 :=
      fun i j=>((satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 b M a).smooth i j).of_le (by simp)
    have hPb : ∀ i j,ContDiffOn ℝ 2
        (fun w=>pullbackSym2_4 (Φ b) (kerrIngoingPolarMetric4 b M a) w i j) W :=
      fun i j=>contDiffOn_pullbackSym2_4_nat 2 hWo (hΦcd.of_le (by norm_cast)) hΦmap hgt i j
    have hev : (fun w=>pullbackSym2_4 (massDilation4 σ ∘ Φ b) (kerrIngoingPolarMetric4 b (σ*M) (σ*a)) w μ ν)=ᶠ[𝓝 z]
        (fun w=>σ^2*pullbackSym2_4 (Φ b) (kerrIngoingPolarMetric4 b M a) w μ ν) := by
      filter_upwards [hWo.mem_nhds hzW] with w hw
      have hΦd := (hΦcd.contDiffAt (hWo.mem_nhds hw)).differentiableAt (by norm_cast; omega)
      rw [pullbackSym2_4_comp _ (hD _) hΦd]
      have hS := kerrMassHomothety σ hσ M a b (hΦmap hw)
      change ((jacobianMat4 (Φ b) w)ᵀ * pullbackSym2_4 (massDilation4 σ) (kerrIngoingPolarMetric4 b (σ*M) (σ*a)) (Φ b w) * jacobianMat4 (Φ b) w) μ ν = _
      rw [hS,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
      rfl
    rw [show TruthMines.Results.SubextremalKerrHorizonGluing.pullbackSym2_4=pullbackSym2_4 from rfl,
      (hev.iteratedFDeriv ℝ j).eq_of_nhds]
    have hc1 : ContDiffAt ℝ (j:WithTop ℕ∞) (fun w=>g b w μ ν) z :=
      ((hg b μ ν).contDiffAt (Filter.mem_of_superset (hWo.mem_nhds hzW) hWsub)).of_le (by exact_mod_cast hj)
    have hc2 : ContDiffAt ℝ (j:WithTop ℕ∞) (fun w=>pullbackSym2_4 (Φ b) (kerrIngoingPolarMetric4 b M a) w μ ν) z :=
      ((hPb μ ν).contDiffAt (hWo.mem_nhds hzW)).of_le (by exact_mod_cast hj)
    ext m
    change iteratedFDeriv ℝ j (σ^2 • fun w=>g b w μ ν) z m=
      iteratedFDeriv ℝ j (σ^2 • fun w=>pullbackSym2_4 (Φ b) (kerrIngoingPolarMetric4 b M a) w μ ν) z m
    rw [iteratedFDeriv_const_smul_apply hc1,iteratedFDeriv_const_smul_apply hc2,
      ←show TruthMines.Results.SubextremalKerrHorizonGluing.pullbackSym2_4=pullbackSym2_4 from rfl,
      hM.twoJet_eq b z hz0 hzv hz4 j hj μ ν]

/-! ## The initial sphere and horizon generator transform with their exact physical normalization -/

lemma matchesMetricTwoJetAlong4_shrink {k : ℕ} {v δ δ' : ℝ}
    {g h : Bool→Sym2Field4} {U V : Bool→Set Vec4} {Φ : Bool→Vec4→Vec4}
    (hM : MatchesMetricTwoJetAlong4 k v δ g h U V Φ) (hδ : 0<δ') (hle : δ'≤δ) :
    MatchesMetricTwoJetAlong4 k v δ' g h U V Φ := by
  have hs : {z : Vec4 | z 0=0 ∧ |z 1-v|<δ' ∧ (z 2)^2+(z 3)^2<4} ⊆
      {z : Vec4 | z 0=0 ∧ |z 1-v|<δ ∧ (z 2)^2+(z 3)^2<4} :=
    fun _ hz=>⟨hz.1,hz.2.1.trans_le hle,hz.2.2⟩
  exact ⟨hδ,fun b=>hs.trans (hM.collar_subset b),fun b=>by
    obtain ⟨W,hWo,hWcol,hh,hcd,hm,hd⟩:=hM.open_nbhd_diffeo b
    exact ⟨W,hWo,hs.trans hWcol,hh,hcd,hm,hd⟩,
    fun z h0 h1 ha hb=>hM.transition_intertwine z h0 (h1.trans_le hle) ha hb,
    fun b z h0 h1 ha=>hM.twoJet_eq b z h0 (h1.trans_le hle) ha⟩

lemma coordAffine_cut (c d e v x y : ℝ) :
    coordAffine c d e (mkVec4 0 v x y)=mkVec4 0 (d*v+e) x y := by
  ext i;fin_cases i<;>simp [coordAffine,normalGauge,uDilation4,generatorChange]

lemma mapsStart_comp_coordAffine {k : ℕ} {v v' δ vK r c d e : ℝ}
    {g h : Bool→Sym2Field4} {U V : Bool→Set Vec4} {Φ : Bool→Vec4→Vec4}
    (hk : 3≤k) (hd : 0<d) (hv : d*v'+e=v)
    (hM : MatchesMetricTwoJetAlong4 k v δ g h U V Φ) (hS : MapsStartToBoyerLindquistSphere4 v vK r Φ) :
    MapsStartToBoyerLindquistSphere4 v' vK r (fun b z=>Φ b (coordAffine c d e z)) := by
  intro b x y hxy
  let z:=mkVec4 0 v' x y
  let w:=mkVec4 0 v x y
  have hT : coordAffine c d e z=w:=by rw [coordAffine_cut,hv]
  obtain ⟨h1,h2⟩:=hS b x y hxy
  obtain ⟨W,hWo,hWcol,_,hcd,_,_⟩:=hM.open_nbhd_diffeo b
  have hw : w∈W:=hWcol ⟨by simp [w],by simpa [w] using hM.delta_pos,by simpa [w] using hxy⟩
  have hΦd: DifferentiableAt ℝ (Φ b) w :=
    (hcd.contDiffAt (hWo.mem_nhds hw)).differentiableAt (by norm_cast; omega)
  refine ⟨by change Φ b (coordAffine c d e z)=_;rw [hT];exact h1,?_⟩
  change 0<jacobianMat4 (Φ b ∘ coordAffine c d e) z 1 1
  rw [jacobianMat4_comp (hT.symm ▸ hΦd) ((coordAffine_smooth c d e (n:=1)).differentiable one_ne_zero z),
    coordAffine_jacobian,hT,Matrix.mul_diagonal]
  exact mul_pos h2 hd

lemma mapsEnd_mass_coordAffine {k : ℕ} {δ σ a : ℝ}
    {g h : Bool→Sym2Field4} {U V : Bool→Set Vec4} {Φ : Bool→Vec4→Vec4}
    (hk : 3≤k) (hσ : 0<σ)
    (hM : MatchesMetricTwoJetAlong4 k 1 δ g h U V Φ) (hS : MapsEndToSubextremalKerrHorizon4 1 δ 1 a Φ) :
    MapsEndToSubextremalKerrHorizon4 σ (σ*δ) σ (σ*a)
      (fun b z=>massDilation4 σ (Φ b (coordAffine 1 σ⁻¹ 0 z))) := by
  intro b v x y hv hxy
  let z:=mkVec4 0 v x y
  let q:=σ⁻¹*v
  let w:=mkVec4 0 q x y
  have hT : coordAffine 1 σ⁻¹ 0 z=w:=by rw [coordAffine_cut,add_zero]
  have hq : |q-1|<δ := by
    change |σ⁻¹*v-1|<δ
    rw [show σ⁻¹*v-1=σ⁻¹*(v-σ) by field_simp [hσ.ne'],abs_mul,abs_of_pos (inv_pos.mpr hσ)]
    simpa only [←mul_assoc,inv_mul_cancel₀ hσ.ne',one_mul] using mul_lt_mul_of_pos_left hv (inv_pos.mpr hσ)
  obtain ⟨h0,h1,h2,h3⟩:=hS b q x y hq hxy
  change (Φ b w) 0=q at h0
  change (Φ b w) 1=kerrOuterHorizonRadius 1 a at h1
  change q=1→Φ b w=mkVec4 1 (kerrOuterHorizonRadius 1 a) x y at h2
  change ∀ i : Fin 4,jacobianMat4 (Φ b) w i 1=horizonKillingPolarVec4 1 a (Φ b w) i at h3
  have hr := kerrRadius_scale σ hσ 1 a
  rw [mul_one] at hr
  have hqv : σ*q=v:=by dsimp [q];field_simp [hσ.ne']
  obtain ⟨W,hWo,hWcol,_,hcd,_,_⟩:=hM.open_nbhd_diffeo b
  have hw : w∈W:=hWcol ⟨by simp [w],by simpa [w] using hq,by simpa [w] using hxy⟩
  have hΦd: DifferentiableAt ℝ (Φ b) w :=
    (hcd.contDiffAt (hWo.mem_nhds hw)).differentiableAt (by norm_cast; omega)
  have hTd:=((coordAffine_smooth 1 σ⁻¹ 0 (n:=1)).differentiable one_ne_zero z)
  have hMd:=((massDilation4_smooth σ).differentiable (by simp [smoothOrder]) (Φ b w))
  refine ⟨?_,?_,?_,?_⟩
  · change massDilation4 σ (Φ b (coordAffine 1 σ⁻¹ 0 z)) 0=v
    rw [hT];change σ*(Φ b w) 0=v;rw [h0,hqv]
  · change massDilation4 σ (Φ b (coordAffine 1 σ⁻¹ 0 z)) 1=kerrOuterHorizonRadius σ (σ*a)
    rw [hT,hr];change σ*(Φ b w) 1=_;rw [h1]
  · intro e
    have eq : q=1:=by dsimp [q];rw [e,inv_mul_cancel₀ hσ.ne']
    change massDilation4 σ (Φ b (coordAffine 1 σ⁻¹ 0 z))=mkVec4 σ (kerrOuterHorizonRadius σ (σ*a)) x y
    rw [hT,h2 eq,hr]
    ext i;fin_cases i<;>simp [massDilation4]
  · intro i
    have hΦd' : DifferentiableAt ℝ (Φ b) (coordAffine 1 σ⁻¹ 0 z):=hT.symm ▸ hΦd
    change jacobianMat4 (massDilation4 σ ∘ (Φ b ∘ coordAffine 1 σ⁻¹ 0)) z i 1=
      horizonKillingPolarVec4 σ (σ*a) (massDilation4 σ (Φ b (coordAffine 1 σ⁻¹ 0 z))) i
    rw [jacobianMat4_comp (by simpa [Function.comp_def,hT] using hMd) (hΦd'.comp z hTd),
      jacobianMat4_comp hΦd' hTd,coordAffine_jacobian,massDilation4_jac,hT,Matrix.diagonal_mul,Matrix.mul_diagonal,h3 i]
    have hω:=kerrAngularVelocity_scale σ hσ 1 a
    rw [mul_one] at hω
    fin_cases i <;> simp [horizonKillingPolarVec4,massDilation4,hω] <;> field_simp [hσ.ne']

end TruthMines.SubextremalKerrHorizonGluing
