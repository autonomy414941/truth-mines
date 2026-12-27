/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiNodalJets3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace BackwardRiccati

namespace NativeModeChain
variable {M : DegenerateHorizonModelOpData}

theorem latePatch_sub_time (C : NativeModeChain M) (right : Bool) (N n : ℕ) :
    C.latePatchBand right N n⊆C.timeBand n :=
  (C.latePatchBand_sub right N n).trans (C.patchBand_sub right n)

theorem lateCross_symbol (C : NativeModeChain M) (right : Bool) (N : ℕ)
    {f : ℕ→Vec3→ℝ} {w : ℕ→ℝ} (hw : ∀ n, 0≤w n)
    (hf : WeightedSymbol (C.latePatchTube right N) w f) :
    WeightedSymbol (C.latePatchTube right N) w (fun n => C.amplitudeCross right n (f n)) := by
  have hU := C.latePatchTube_open right N
  have hsub : ∀ n, C.latePatchTube right N n⊆C.patchTube right n :=
    fun n _ hz => (C.latePatchTube_mem right N n hz).2
  obtain ⟨hA,hB₁,hB₂,_hc,_hG⟩ :=
    C.tube_operator_coefficients (C.latePatchBand_open right N) (C.latePatch_sub_time right N)
  have hd i := WeightedSymbol.pderiv hU hw hf i
  have h₀ := WeightedSymbol.smul_left hU hw hA (hd 0)
  have h₁ := WeightedSymbol.smul_left hU hw hB₁ (hd 1)
  have h₂ := WeightedSymbol.smul_left hU hw hB₂ (hd 2)
  exact WeightedSymbol.smul_left hU hw ((C.amplitudeRate_symbol right).restrict hsub)
    (WeightedSymbol.add hU hw (WeightedSymbol.add hU hw h₀ h₁) h₂)

theorem lateConjugated_symbol (C : NativeModeChain M) (right : Bool) (N : ℕ)
    {f : ℕ→Vec3→ℝ} {w : ℕ→ℝ} (hw : ∀ n, 0≤w n)
    (hf : WeightedSymbol (C.latePatchTube right N) w f) :
    WeightedSymbol (C.latePatchTube right N) w (fun n => C.conjugatedOperator right n (f n)) := by
  have hU := C.latePatchTube_open right N
  have hsub : ∀ n, C.latePatchTube right N n⊆C.patchTube right n :=
    fun n _ hz => (C.latePatchTube_mem right N n hz).2
  have hp := C.tube_applyP0_symbol (C.latePatchBand_open right N) (C.latePatch_sub_time right N) hw hf
  have hcross := C.lateCross_symbol right N hw hf
  have hpot := (C.amplitudePotential_symbol right).restrict hsub
  exact WeightedSymbol.add hU hw
    (WeightedSymbol.add hU hw hp (WeightedSymbol.smul_left hU hw (SmoothSymbol.fixed (2:ℝ)) hcross))
    (WeightedSymbol.smul_left hU hw hpot hf)

theorem patchDenominator_symbol (C : NativeModeChain M) (right : Bool) {N : ℕ} (hG : C.GoodPatch right N) :
    SmoothSymbol (C.latePatchTube right N) (fun n z => 1+C.patchH right n z*C.patchProfile right n z) := by
  have hU := C.latePatchTube_open right N
  have hsub : ∀ n, C.latePatchTube right N n⊆C.patchTube right n :=
    fun n _ hz => (C.latePatchTube_mem right N n hz).2
  have hH := (C.patchH_small_symbol right hG).weight_mono C.switchWeight_le_one
  exact SmoothSymbol.add hU (SmoothSymbol.fixed 1)
    (SmoothSymbol.mul hU hH ((C.patchProfile_symbol right).restrict hsub))

/-- Every physical derivative of the division-free nodal potential
inherits the small normalized residual weight. The estimate is obtained
after cancelling the tiny dominant amplitude algebraically. -/
theorem patchW_small_symbol (C : NativeModeChain M) (right : Bool) {N : ℕ} (hG : C.GoodPatch right N) :
    WeightedSymbol (C.latePatchTube right N) C.switchWeight (C.patchW right) := by
  let U := C.latePatchTube right N
  let F := C.patchProfile right
  let H := C.patchH right
  let A := C.majorAmplitude right
  have hU := C.latePatchTube_open right N
  have hV := C.latePatchBand_open right N
  have hsubV := C.latePatch_sub_time right N
  have hsub : ∀ n, U n⊆C.patchTube right n := fun n _ hz => (C.latePatchTube_mem right N n hz).2
  have hw n := (C.switchWeight_pos n).le
  have hF : SmoothSymbol U F := (C.patchProfile_symbol right).restrict hsub
  have hH : WeightedSymbol U C.switchWeight H := C.patchH_small_symbol right hG
  have hR := (C.residualRatio_symbol right).restrict hsub
  have hP0f : SmoothSymbol U (fun n => M.applyP0 (F n)) :=
    C.tube_applyP0_symbol hV hsubV (fun _ => zero_le_one) hF
  have hQ := bounded_symbol_comp hU hF
    (fun n z hz => (hG n (C.latePatchTube_mem right N n hz).1 z (hsub n hz)).1)
    outerQuot outerQuot_smooth
  have h₁ := WeightedSymbol.smul_left hU hw hQ hR
  have h₂ := WeightedSymbol.smul_left hU hw (SmoothSymbol.fixed (2:ℝ))
    (WeightedSymbol.smul_right hU hw hH hP0f)
  have h₃ := WeightedSymbol.smul_left hU hw hF (C.lateConjugated_symbol right N hw hH)
  have hΓ : WeightedSymbol U C.switchWeight (fun n => M.carreDuChamp (H n) (F n)) := by
    change WeightedSymbol (nativeTube (C.latePatchBand right N)) (fun n => C.switchWeight n) _
    simpa only [mul_one] using C.tube_carre_symbol hV hsubV hw (fun _ => zero_le_one) hH hF
  have hcross := C.lateCross_symbol right N (fun _ => zero_le_one) hF
  have h₄ := WeightedSymbol.smul_left hU hw (SmoothSymbol.fixed (4:ℝ))
    (WeightedSymbol.add hU hw hΓ (WeightedSymbol.smul_right hU hw hH hcross))
  have hnumer := (WeightedSymbol.add hU hw (WeightedSymbol.add hU hw (WeightedSymbol.add hU hw h₁ h₂) h₃) h₄).neg
  have hD := C.patchDenominator_symbol right hG
  have hDlow (n : ℕ) (z : Vec3) (hz : z∈U n) := (C.patchGood_exact right hG n).2.2.2 z hz
  have hDinv := SmoothSymbol.inv hU hD (fun n z hz => (by linarith [hDlow n z hz] : 0<1+H n z*F n z))
    (B := 2) (P := 1) (by norm_num) le_rfl (fun n z hz => by
      simp only [one_pow,mul_one]
      exact (inv_le_inv₀ (by linarith [hDlow n z hz] : 0<1+H n z*F n z) (by norm_num : 0<(3/4:ℝ))).mpr
        (hDlow n z hz) |>.trans (by norm_num))
  refine WeightedSymbol.congr (WeightedSymbol.smul_right hU hw hnumer hDinv) hU ?_
  intro n z hz
  have hp := hsub n hz
  have hA := ((C.majorAmplitude_smooth right n).contDiffAt ((C.patchTube_open right n).mem_nhds hp)).differentiableAt (by simp)
  have hdH := ((hH.1 n).contDiffAt ((hU n).mem_nhds hz)).differentiableAt (by simp)
  have hHlocal : ContDiffOn ℝ (⊤ : ℕ∞) (H n) (C.patchTube right n) := by
    have hn := (C.latePatchTube_mem right N n hz).1
    have heq : U n=C.patchTube right n := by
      change nativeTube (C.latePatchBand right N) n=nativeTube (C.patchBand right) n
      have hb : C.latePatchBand right N n=C.patchBand right n := by
        unfold latePatchBand
        simp [hn]
      unfold nativeTube
      rw [hb]
    rw [← heq]
    exact hH.1 n
  have hCA := C.conjugatedOperator_identity right n hHlocal hp
  have hΓ := native_carre_mul_left M (h := F n) hA hdH
  unfold patchW nodalW
  change _ = -(outerQuot (F n z)*M.applyP0 (fun y => A n y*F n y) z+
      2*A n z*H n z*M.applyP0 (F n) z+
      F n z*M.applyP0 (fun y => A n y*H n y) z+
      4*M.carreDuChamp (fun y => A n y*H n y) (F n) z)/(A n z*(1+H n z*F n z))
  rw [C.patch_profile_residual right n hp,hCA,hΓ,C.amplitudeCross_identity right n (F n) hp]
  change -(outerQuot (F n z)*C.residualRatio right n z+2*(H n z*M.applyP0 (F n) z)+
      F n z*C.conjugatedOperator right n (H n) z+
      4*(M.carreDuChamp (H n) (F n) z+H n z*C.amplitudeCross right n (F n) z))*
      (1+H n z*F n z)⁻¹=
    -(outerQuot (F n z)*(A n z*C.residualRatio right n z)+2*A n z*H n z*M.applyP0 (F n) z+
      F n z*(A n z*C.conjugatedOperator right n (H n) z)+
      4*(A n z*M.carreDuChamp (H n) (F n) z+H n z*(A n z*C.amplitudeCross right n (F n) z)))/
      (A n z*(1+H n z*F n z))
  have hne : A n z≠0 := (C.majorAmplitude_pos right n z).ne'
  have hd : 1+H n z*F n z≠0 := by linarith [hDlow n z hz]
  field_simp [hne,hd]

theorem patchAmplitude_symbol (C : NativeModeChain M) (right : Bool) {N : ℕ} (hN : 3≤N) :
    WeightedSymbol (C.latePatchTube right N) C.amplitudeWeight (C.majorAmplitude right) := by
  have hV := C.latePatchBand_open right N
  have hsub := C.latePatch_sub_time right N
  have hA : WeightedSymbol C.lateTimeBand C.amplitudeWeight (fun n t => ‖(C.aligned n).f t‖) := by
    refine ⟨?_,C.amplitude_late_jets⟩
    intro n t ht
    have h := (C.aligned n).smooth_f.contDiffAt (isOpen_Ioo.mem_nhds (C.lateTimeBand_subset n ht))
    exact (ContDiffAt.norm ℂ h ((C.aligned n).nonzero_f t)).contDiffWithinAt
  have hn {n : ℕ} {t : ℝ} (ht : t∈C.latePatchBand right N n) : N≤n := by
    by_contra hf
    simp [latePatchBand,hf] at ht
  have h₀ (n : ℕ) : C.latePatchBand right N n⊆C.lateTimeBand n := by
    intro t ht
    have h3 := hN.trans (hn ht)
    simpa only [lateTimeBand,h3,ite_true] using hsub n ht
  have h₁ (n : ℕ) : C.latePatchBand right N n⊆C.lateTimeBand (n+1) := by
    intro t ht
    have h3 := hN.trans ((hn ht).trans (Nat.le_succ n))
    simpa only [lateTimeBand,h3,ite_true] using C.patchBand_sub_succ right n (C.latePatchBand_sub right N n ht)
  cases right
  · exact C.lift_time_symbol hV hsub (fun n => (C.amplitudeWeight_pos n).le) (hA.restrict h₀)
  · exact C.lift_time_symbol hV hsub (fun n => (C.amplitudeWeight_pos n).le)
      ((hA.shift h₁).weight_mono C.amplitudeWeight_succ_le)

theorem patchU_small_symbol (C : NativeModeChain M) (right : Bool) {N : ℕ}
    (hN : 3≤N) (hG : C.GoodPatch right N) :
    WeightedSymbol (C.latePatchTube right N) C.amplitudeWeight (C.patchU right) := by
  have hU := C.latePatchTube_open right N
  have hsub : ∀ n, C.latePatchTube right N n⊆C.patchTube right n :=
    fun n _ hz => (C.latePatchTube_mem right N n hz).2
  have hw n := (C.amplitudeWeight_pos n).le
  exact WeightedSymbol.smul_right hU hw
    (WeightedSymbol.smul_right hU hw (C.patchAmplitude_symbol right hN)
      ((C.patchProfile_symbol right).restrict hsub)) (C.patchDenominator_symbol right hG)

end NativeModeChain

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
