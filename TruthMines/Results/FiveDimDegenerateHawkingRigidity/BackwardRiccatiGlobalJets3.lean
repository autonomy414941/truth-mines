/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiTail3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace BackwardRiccati

namespace NativeModeChain
variable {M : DegenerateHorizonModelOpData}

/-- Uniform physical-radius estimate, including the finite prefix of
the mode sequence. -/
theorem weight_radial_bound (C : NativeModeChain M) {B P c : ℝ} (hP : 0<P) (hc : 0<c) :
    ∃ K≥0, ∀ n : ℕ, ∀ r∈C.radialBand n, B*P^n*Real.exp (-c*C.S n)≤K*r^2 := by
  have ht := C.weighted_decay (B := B*Real.exp (2*(C.t 0+C.h)))
    (mul_pos hP (Real.exp_pos (2*C.L))) hc
  obtain ⟨K,hK⟩ := ht.bddAbove_range
  let K' := max 0 K
  have hK' : 0≤K' := le_max_left _ _
  refine ⟨K',hK',fun n r hr => ?_⟩
  have h := (hK (mem_range_self n)).trans (le_max_right (0:ℝ) K)
  have hh : B*P^n*Real.exp (-c*C.S n)*Real.exp (2*(C.t n+C.h))≤K' := by
    have hxe : Real.exp (2*(C.t 0+C.h))*Real.exp ((n:ℝ)*(2*C.L))=Real.exp (2*(C.t n+C.h)) := by
      rw [← Real.exp_add,C.time_eq n]
      congr 1
      ring
    rw [←hxe]
    rw [mul_pow,←Real.exp_nat_mul] at h
    calc
      _ = B*Real.exp (2*(C.t 0+C.h))*(P^n*Real.exp ((n:ℝ)*(2*C.L)))*Real.exp (-c*C.S n) := by ring
      _ ≤ _ := h
  have hle := (le_div_iff₀ (Real.exp_pos (2*(C.t n+C.h)))).mpr hh
  have hE : (Real.exp (2*(C.t n+C.h)))⁻¹=(Real.exp (-(C.t n+C.h)))^2 := by
    rw [← Real.exp_neg,← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [div_eq_mul_inv,hE] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hr.1.le _) hK')

theorem symbol_radial_flat (C : NativeModeChain M) {V : ℕ→Set ℝ} (hsub : ∀ n, V n⊆C.timeBand n)
    {f : ℕ→Vec3→ℝ} {c : ℝ} (hc : 0<c)
    (hf : WeightedSymbol (nativeTube V) (fun n => Real.exp (-c*C.S n)) f)
    (k : ℕ) :
    ∃ K≥0, ∀ n z, z∈nativeTube V n → ‖iteratedFDeriv ℝ k (f n) z‖≤K*(z 0)^2 := by
  obtain ⟨B,P,hB,hP,hbound⟩ := hf.2 k
  obtain ⟨K,hK,hK'⟩ := C.weight_radial_bound (B := B) (show 0<P by linarith) hc
  exact ⟨K,hK,fun n z hz => (hbound n z hz k le_rfl).trans
    (hK' n (z 0) (C.tube_radialBand hsub n hz))⟩

theorem switch_symbol_radial_flat (C : NativeModeChain M) {V : ℕ→Set ℝ}
    (hsub : ∀ n, V n⊆C.timeBand n) {f : ℕ→Vec3→ℝ}
    (hf : WeightedSymbol (nativeTube V) C.switchWeight f) (k : ℕ) :
    ∃ K≥0, ∀ n z, z∈nativeTube V n → ‖iteratedFDeriv ℝ k (f n) z‖≤K*(z 0)^2 :=
  C.symbol_radial_flat hsub (div_pos (mul_pos C.κ_pos C.h_pos) (by norm_num)) hf k

theorem amplitude_symbol_radial_flat (C : NativeModeChain M) {V : ℕ→Set ℝ}
    (hsub : ∀ n, V n⊆C.timeBand n) {f : ℕ→Vec3→ℝ}
    (hf : WeightedSymbol (nativeTube V) C.amplitudeWeight f) (k : ℕ) :
    ∃ K≥0, ∀ n z, z∈nativeTube V n → ‖iteratedFDeriv ℝ k (f n) z‖≤K*(z 0)^2 :=
  C.symbol_radial_flat hsub (div_pos (mul_pos C.κ_pos C.L_pos)
    (mul_pos (by norm_num) (pow_pos (by linarith [C.ρ_gt]) _))) hf k

theorem assembled_all_jets (C : NativeModeChain M) {N : ℕ} (hN : 3≤N)
    (hG₀ : C.GoodPatch false N) (hG₁ : C.GoodPatch true N) (k : ℕ) :
    ∃ B≥0, ∀ z∈modelPosSlab3 (C.tailRadius N),
      ‖iteratedFDeriv ℝ k C.assembledU z‖≤B*(z 0)^2 ∧
      ‖iteratedFDeriv ℝ k C.assembledW z‖≤B*(z 0)^2 := by
  obtain ⟨B₀,hB₀,hb₀⟩ := C.amplitude_symbol_radial_flat (C.latePatch_sub_time false N)
    (C.patchU_small_symbol false hN hG₀) k
  obtain ⟨B₁,hB₁,hb₁⟩ := C.amplitude_symbol_radial_flat (C.latePatch_sub_time true N)
    (C.patchU_small_symbol true hN hG₁) k
  obtain ⟨D₀,hD₀,hd₀⟩ := C.switch_symbol_radial_flat (C.latePatch_sub_time false N)
    (C.patchW_small_symbol false hG₀) k
  obtain ⟨D₁,hD₁,hd₁⟩ := C.switch_symbol_radial_flat (C.latePatch_sub_time true N)
    (C.patchW_small_symbol true hG₁) k
  have hcsub (n : ℕ) : lateNativeBand C.centerBand N n⊆C.timeBand n :=
    fun _ ht => (C.center_sub n).1 (lateNativeBand_mem ht).2
  have hmsub (n : ℕ) : lateNativeBand C.middleBand N n⊆C.timeBand n :=
    fun _ ht => C.middle_sub n (lateNativeBand_mem ht).2
  obtain ⟨Bc,hBc,hbc⟩ := C.amplitude_symbol_radial_flat hcsub (C.centerWave_small_symbol hN) k
  obtain ⟨Bm,hBm,hbm⟩ := C.amplitude_symbol_radial_flat hmsub (C.middleWave_small_symbol hN) k
  let B := B₀+B₁+D₀+D₁+Bc+Bm
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨B,hB,fun z hz => ?_⟩
  have hPb (b : Bool) (n : ℕ) (hn : N≤n) (hzn : z∈C.patchTube b n) :
      z∈C.latePatchTube b N n := ⟨by simpa only [latePatchBand,hn,ite_true] using hzn.1,hzn.2⟩
  have hpc (b : Bool) (n : ℕ) (hzn : z∈C.patchTube b n) :
      iteratedFDeriv ℝ k C.assembledU z=iteratedFDeriv ℝ k (C.patchU b n) z ∧
      iteratedFDeriv ℝ k C.assembledW z=iteratedFDeriv ℝ k (C.patchW b n) z := by
    have hu : C.assembledU=ᶠ[𝓝 z]C.patchU b n := by
      filter_upwards [(C.patchTube_open b n).mem_nhds hzn] with y hy using (C.assembled_eq_patch hy).1
    have hw : C.assembledW=ᶠ[𝓝 z]C.patchW b n := by
      filter_upwards [(C.patchTube_open b n).mem_nhds hzn] with y hy using (C.assembled_eq_patch hy).2
    exact ⟨(hu.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds,(hw.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds⟩
  rcases C.lateCover N hz with h|h|h|h
  · obtain ⟨n,hn,hzn⟩ := h
    have he := hpc false n hzn
    rw [he.1,he.2]
    exact ⟨(hb₀ n z (hPb false n hn hzn)).trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (sq_nonneg _)),
      (hd₀ n z (hPb false n hn hzn)).trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (sq_nonneg _))⟩
  · obtain ⟨n,hn,hzn⟩ := h
    have he := hpc true n hzn
    rw [he.1,he.2]
    exact ⟨(hb₁ n z (hPb true n hn hzn)).trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (sq_nonneg _)),
      (hd₁ n z (hPb true n hn hzn)).trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (sq_nonneg _))⟩
  · obtain ⟨n,hn,hzn⟩ := h
    have hU := nativeTube_open (V := C.centerBand) (fun _ => isOpen_Ioo) n
    have hu : C.assembledU=ᶠ[𝓝 z]C.centerWave n := by
      filter_upwards [hU.mem_nhds hzn] with y hy using (C.assembled_eq_center n hy).1
    have hw : C.assembledW=ᶠ[𝓝 z]fun _ => 0 := by
      filter_upwards [hU.mem_nhds hzn] with y hy using (C.assembled_eq_center n hy).2
    have hz' : z∈nativeTube (lateNativeBand C.centerBand N) n :=
      ⟨by simpa only [lateNativeBand,hn,ite_true] using hzn.1,hzn.2⟩
    rw [(hu.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds,(hw.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds,
      iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
    exact ⟨(hbc n z hz').trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (sq_nonneg _)),
      mul_nonneg hB (sq_nonneg _)⟩
  · obtain ⟨n,hn,hn',hzn⟩ := h
    have hU := nativeTube_open (V := C.middleBand) (fun _ => isOpen_Ioo) n
    have hu : C.assembledU=ᶠ[𝓝 z](C.aligned n).wave := by
      filter_upwards [hU.mem_nhds hzn] with y hy using (C.assembled_eq_middle n hn' hy).1
    have hw : C.assembledW=ᶠ[𝓝 z]fun _ => 0 := by
      filter_upwards [hU.mem_nhds hzn] with y hy using (C.assembled_eq_middle n hn' hy).2
    have hz' : z∈nativeTube (lateNativeBand C.middleBand N) n :=
      ⟨by simpa only [lateNativeBand,hn,ite_true] using hzn.1,hzn.2⟩
    rw [(hu.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds,(hw.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds,
      iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
    exact ⟨(hbm n z hz').trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (sq_nonneg _)),
      mul_nonneg hB (sq_nonneg _)⟩

end NativeModeChain

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
