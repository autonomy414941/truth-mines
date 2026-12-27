/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiConjugation3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace BackwardRiccati

namespace NativeModeChain
variable {M : DegenerateHorizonModelOpData}

theorem amplitudeCross_symbol (C : NativeModeChain M) (right : Bool)
    {f : ℕ→Vec3→ℝ} {w : ℕ→ℝ} (hw : ∀ n, 0≤w n)
    (hf : WeightedSymbol (C.patchTube right) w f) :
    WeightedSymbol (C.patchTube right) w (fun n => C.amplitudeCross right n (f n)) := by
  have hU := C.patchTube_open right
  obtain ⟨hA,hB₁,hB₂,_hc,_hG⟩ :=
    C.tube_operator_coefficients (C.patchBand_open right) (C.patchBand_sub right)
  have hd i := WeightedSymbol.pderiv hU hw hf i
  have h₀ := WeightedSymbol.smul_left hU hw hA (hd 0)
  have h₁ := WeightedSymbol.smul_left hU hw hB₁ (hd 1)
  have h₂ := WeightedSymbol.smul_left hU hw hB₂ (hd 2)
  exact WeightedSymbol.smul_left hU hw (C.amplitudeRate_symbol right)
    (WeightedSymbol.add hU hw (WeightedSymbol.add hU hw h₀ h₁) h₂)

theorem amplitudePotential_symbol (C : NativeModeChain M) (right : Bool) :
    SmoothSymbol (C.patchTube right) (C.amplitudePotential right) := by
  have hU := C.patchTube_open right
  obtain ⟨hA,_hB₁,_hB₂,hc,_hG⟩ :=
    C.tube_operator_coefficients (C.patchBand_open right) (C.patchBand_sub right)
  have hq := C.amplitudeRate_symbol right
  have hq' := WeightedSymbol.pderiv hU (fun _ => zero_le_one) hq 0
  have hs : SmoothSymbol (C.patchTube right) (fun n z => (C.amplitudeRate right n z)^2) := by
    simpa only [pow_two] using SmoothSymbol.mul hU hq hq
  exact SmoothSymbol.add hU (SmoothSymbol.mul hU hA (SmoothSymbol.add hU hs hq'))
    (SmoothSymbol.mul hU hc hq)

theorem conjugatedOperator_symbol (C : NativeModeChain M) (right : Bool)
    {f : ℕ→Vec3→ℝ} {w : ℕ→ℝ} (hw : ∀ n, 0≤w n)
    (hf : WeightedSymbol (C.patchTube right) w f) :
    WeightedSymbol (C.patchTube right) w (fun n => C.conjugatedOperator right n (f n)) := by
  have hU := C.patchTube_open right
  have hp := C.tube_applyP0_symbol (C.patchBand_open right) (C.patchBand_sub right) hw hf
  have hcross := C.amplitudeCross_symbol right hw hf
  have hpot := C.amplitudePotential_symbol right
  exact WeightedSymbol.add hU hw
    (WeightedSymbol.add hU hw hp (WeightedSymbol.smul_left hU hw (SmoothSymbol.fixed (2:ℝ)) hcross))
    (WeightedSymbol.smul_left hU hw hpot hf)

def patchMinor (C : NativeModeChain M) (right : Bool) (n : ℕ) (z : Vec3) : ℝ :=
  C.patchRamp right n z*C.minorRelative right n z

theorem patchMinor_symbol (C : NativeModeChain M) (right : Bool) :
    WeightedSymbol (C.patchTube right) C.switchWeight (C.patchMinor right) :=
  WeightedSymbol.smul_left (C.patchTube_open right) (fun n => (C.switchWeight_pos n).le)
    (C.patchRamp_symbol right) (C.minorRelative_symbol right)

theorem patch_profile_residual (C : NativeModeChain M) (right : Bool) (n : ℕ)
    {z : Vec3} (hz : z∈C.patchTube right n) :
    M.applyP0 (fun y => C.majorAmplitude right n y*C.patchProfile right n y) z=
      C.majorAmplitude right n z*C.conjugatedOperator right n (C.patchMinor right n) z := by
  let A := C.majorAmplitude right n
  let u := C.majorUnit right n
  let v := C.patchMinor right n
  have hU := C.patchTube_open right n
  have hA := C.majorAmplitude_smooth right n
  have hu := (C.majorUnit_symbol right).1 n
  have hv := (C.patchMinor_symbol right).1 n
  have he : (fun y => A y*C.patchProfile right n y) = fun y => A y*u y+A y*v y := by
    funext y
    change A y*(u y+v y)=_
    ring
  change M.applyP0 (fun y => A y*C.patchProfile right n y) z=_
  rw [he,native_applyP0_add M hU (hA.mul hu) (hA.mul hv) hz]
  have hwave : (fun y => A y*u y)=(C.aligned (majorIndex right n)).wave :=
    funext (C.majorAmplitude_mul_unit right n)
  rw [hwave,(C.aligned (majorIndex right n)).wave_solves hz.2
    (C.capRadius_native ⟨(C.tube_radial_small (C.patchBand_sub right) n hz).1.le,
      (C.tube_radial_small (C.patchBand_sub right) n hz).2.le⟩).2.ne'
    (C.patchBand_sub_major right n hz.1),zero_add]
  exact C.conjugatedOperator_identity right n hv hz

def residualRatio (C : NativeModeChain M) (right : Bool) (n : ℕ) (z : Vec3) : ℝ :=
  C.conjugatedOperator right n (C.patchMinor right n) z

theorem residualRatio_symbol (C : NativeModeChain M) (right : Bool) :
    WeightedSymbol (C.patchTube right) C.switchWeight (C.residualRatio right) :=
  C.conjugatedOperator_symbol right (fun n => (C.switchWeight_pos n).le) (C.patchMinor_symbol right)

theorem profile_carre_error_symbol (C : NativeModeChain M) (right : Bool) :
    WeightedSymbol (C.patchTube right) C.switchWeight
      (fun n z => M.carreDuChamp (C.patchProfile right n) (C.patchProfile right n) z-
        M.carreDuChamp (C.majorUnit right n) (C.majorUnit right n) z) := by
  have hU := C.patchTube_open right
  have hV := C.patchBand_open right
  have hsub := C.patchBand_sub right
  have hw n := (C.switchWeight_pos n).le
  have hu := C.majorUnit_symbol right
  have hv := C.patchMinor_symbol right
  have h₁ := C.tube_carre_symbol hV hsub (fun _ => zero_le_one) hw hu hv
  have h₂ := C.tube_carre_symbol hV hsub hw (fun _ => zero_le_one) hv hu
  have h₃ := C.tube_carre_symbol hV hsub hw hw hv hv
  have h₁' : WeightedSymbol (C.patchTube right) C.switchWeight
      (fun n => M.carreDuChamp (C.majorUnit right n) (C.patchMinor right n)) := by
    change WeightedSymbol (nativeTube (C.patchBand right)) (fun n => C.switchWeight n) _
    simpa only [one_mul] using h₁
  have h₂' : WeightedSymbol (C.patchTube right) C.switchWeight
      (fun n => M.carreDuChamp (C.patchMinor right n) (C.majorUnit right n)) := by
    change WeightedSymbol (nativeTube (C.patchBand right)) (fun n => C.switchWeight n) _
    simpa only [mul_one] using h₂
  have h₃' := h₃.weight_mono (fun n => mul_le_of_le_one_right (hw n) (C.switchWeight_le_one n))
  refine WeightedSymbol.congr (WeightedSymbol.add hU hw (WeightedSymbol.add hU hw h₁' h₂') h₃') hU ?_
  intro n z hz
  have hdu := ((hu.1 n).contDiffAt ((hU n).mem_nhds hz)).differentiableAt (by simp)
  have hdv := ((hv.1 n).contDiffAt ((hU n).mem_nhds hz)).differentiableAt (by simp)
  change _ = M.carreDuChamp (fun y => C.majorUnit right n y+C.patchMinor right n y)
      (fun y => C.majorUnit right n y+C.patchMinor right n y) z-_
  rw [native_carre_add_left M hdu hdv,native_carre_add_right M hdu hdv,native_carre_add_right M hdu hdv]
  ring

theorem switch_symbol_eventually_small (C : NativeModeChain M) {U : ℕ→Set Vec3}
    {f : ℕ→Vec3→ℝ} (hf : WeightedSymbol U C.switchWeight f) {ε : ℝ} (hε : 0<ε) :
    ∃ N : ℕ, ∀ n≥N, ∀ z∈U n, |f n z|≤ε := by
  obtain ⟨B,P,hB,hP,hb⟩ := hf.2 0
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp (C.switchWeight_decay (B := B)
    (show 0<P by linarith))).2 ε hε)
  refine ⟨N,fun n hn z hz => ?_⟩
  have h := hb n z hz 0 le_rfl
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  exact h.trans (hN n hn).le

theorem a_uniform_lower (C : NativeModeChain M) :
    ∃ a₀>0, ∀ r∈Icc 0 C.capRadius, a₀≤M.a r := by
  have hcont : ContinuousOn M.a (Icc 0 C.capRadius) := fun r hr =>
    (M.smooth_a.contDiffAt (isOpen_Ioo.mem_nhds (C.capRadius_native hr).1)).continuousAt.continuousWithinAt
  obtain ⟨r,hr,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc 0 C.capRadius).Nonempty from ⟨0,le_rfl,C.capRadius_pos.le⟩) hcont
  exact ⟨M.a r,(C.capRadius_native hr).2,hmin⟩

/-- On every sufficiently late switching band, the actual principal
symbol is uniformly nonzero around the entire node region; the actual
normalized residual is arbitrarily small. -/
theorem patch_eventually_good (C : NativeModeChain M) (right : Bool) :
    ∃ N : ℕ, ∀ n≥N, ∀ z∈C.patchTube right n,
      |C.patchProfile right n z|≤2 ∧ |C.residualRatio right n z|≤1 ∧
      (|C.patchProfile right n z|≤5/8 →
        1≤M.carreDuChamp (C.patchProfile right n) (C.patchProfile right n) z) := by
  obtain ⟨N₁,h₁⟩ := C.switch_symbol_eventually_small (C.patchProfile_error_symbol right)
    (ε := 1/8) (by norm_num)
  obtain ⟨N₂,h₂⟩ := C.switch_symbol_eventually_small (C.residualRatio_symbol right)
    (ε := 1) (by norm_num)
  obtain ⟨N₃,h₃⟩ := C.switch_symbol_eventually_small (C.profile_carre_error_symbol right)
    (ε := 1) (by norm_num)
  obtain ⟨a₀,ha₀,haBound⟩ := C.a_uniform_lower
  let K := max 1 (32/(7*a₀*C.κ^2))
  have hK : 1≤K := le_max_left _ _
  obtain ⟨N₄,h₄⟩ := eventually_atTop.mp ((tendsto_atTop.mp C.scale_tendsto) K)
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn z hz => ?_⟩
  have h1 := h₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn)) z hz
  have h2 := h₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn)) z hz
  have h3 := h₃ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) z hz
  have h4 := h₄ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hu := C.majorUnit_bounded right n z
  have hF : |C.patchProfile right n z|≤2 := by
    have h := abs_add_le (C.patchProfile right n z-C.majorUnit right n z) (C.majorUnit right n z)
    rw [sub_add_cancel] at h
    linarith
  refine ⟨hF,h2,fun hn => ?_⟩
  have hnod : |C.majorUnit right n z|≤3/4 := by
    have hh := abs_add_le (C.majorUnit right n z-C.patchProfile right n z) (C.patchProfile right n z)
    rw [sub_add_cancel,abs_sub_comm] at hh
    linarith
  have hr := C.tube_radial_small (C.patchBand_sub right) n hz
  have ha := haBound (z 0) ⟨hr.1.le,hr.2.le⟩
  have hmajor : C.S n≤C.S (majorIndex right n) := by
    cases right
    · exact le_rfl
    · change C.S n≤C.S (n+1)
      rw [C.scale_succ n]
      exact le_mul_of_one_le_left (C.scale_pos n).le C.ρ_gt.le
  have hgap := C.gap (majorIndex right n) (-Real.log (z 0))
    ⟨(C.patchBand_sub_major right n hz.1).1.le,(C.patchBand_sub_major right n hz.1).2.le⟩
  have hgap' := (mul_le_mul_of_nonneg_left hmajor C.κ_pos.le).trans hgap
  have hgapPos := (mul_pos C.κ_pos (C.scale_pos n)).trans_le hgap'
  have hprincipal := (C.aligned (majorIndex right n)).unitWave_nodal_gap hz.2
    (ha₀.trans_le ha) hgapPos hnod
  have hcoef : 0<7*a₀*C.κ^2 := mul_pos (mul_pos (by norm_num) ha₀) (pow_pos C.κ_pos _)
  have hS1 : 1≤C.S n := hK.trans h4
  have hSK : 32/(7*a₀*C.κ^2)≤C.S n := (le_max_right _ _).trans h4
  have hSprod : 32≤(7*a₀*C.κ^2)*C.S n := by
    have hh := (div_le_iff₀ hcoef).mp hSK
    linarith
  have hss : C.S n≤(C.S n)^2 := by nlinarith
  have hh : 2≤(7/16:ℝ)*a₀*(C.κ*C.S n)^2 := by
    have hs := mul_le_mul_of_nonneg_left hss hcoef.le
    nlinarith
  have hh' : (7/16:ℝ)*a₀*(C.κ*C.S n)^2≤
      (7/16:ℝ)*M.a (z 0)*(nativeGap M (C.m (majorIndex right n)) (-Real.log (z 0)))^2 := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num))
      (pow_le_pow_left₀ (mul_nonneg C.κ_pos.le (C.scale_pos n).le) hgap' 2)
      (by positivity) (mul_nonneg (by norm_num) (ha₀.trans_le ha).le)
  have hH := hh.trans (hh'.trans hprincipal)
  have h3' := (abs_le.mp h3).1
  change 2≤M.carreDuChamp (C.majorUnit right n) (C.majorUnit right n) z at hH
  linarith

end NativeModeChain

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
