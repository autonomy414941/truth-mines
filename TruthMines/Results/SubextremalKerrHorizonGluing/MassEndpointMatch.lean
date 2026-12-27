module
public import TruthMines.Results.SubextremalKerrHorizonGluing.PhysicalGaugeAlgebra

/-! Mass homothety transfers the complete unit-mass endpoint metric two-jet. -/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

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
      have hΦd := (hΦcd.contDiffAt (hWo.mem_nhds hz)).differentiableAt (by norm_cast <;> omega)
      rw [show TruthMines.Results.SubextremalKerrHorizonGluing.jacobianMat4=jacobianMat4 from rfl,
        jacobianMat4_comp (hD.differentiable (by norm_cast <;> omega) _) hΦd,det_mul,massDilation4_det]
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
      fun i j=>((satisfiesEinsteinVacuum4_kerrIngoingPolarMetric4 b M a).smooth i j).of_le (by simp [smoothOrder])
    have hPb : ∀ i j,ContDiffOn ℝ 2
        (fun w=>pullbackSym2_4 (Φ b) (kerrIngoingPolarMetric4 b M a) w i j) W :=
      fun i j=>contDiffOn_pullbackSym2_4_nat 2 hWo (hΦcd.of_le (by norm_cast <;> omega)) hΦmap hgt i j
    have hev : (fun w=>pullbackSym2_4 (massDilation4 σ ∘ Φ b) (kerrIngoingPolarMetric4 b (σ*M) (σ*a)) w μ ν)=ᶠ[𝓝 z]
        (fun w=>σ^2*pullbackSym2_4 (Φ b) (kerrIngoingPolarMetric4 b M a) w μ ν) := by
      filter_upwards [hWo.mem_nhds hzW] with w hw
      have hΦd := (hΦcd.contDiffAt (hWo.mem_nhds hw)).differentiableAt (by norm_cast <;> omega)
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

end TruthMines.SubextremalKerrHorizonGluing
