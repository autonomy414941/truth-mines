/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiPeriodic3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace BackwardRiccati

def lateNativeBand (V : ℕ→Set ℝ) (N n : ℕ) : Set ℝ := if N≤n then V n else ∅

theorem lateNativeBand_open {V : ℕ→Set ℝ} (hV : ∀ n, IsOpen (V n)) (N n : ℕ) :
    IsOpen (lateNativeBand V N n) := by
  unfold lateNativeBand
  split <;> simp [hV]

theorem lateNativeBand_mem {V : ℕ→Set ℝ} {N n : ℕ} {t : ℝ}
    (ht : t∈lateNativeBand V N n) : N≤n ∧ t∈V n := by
  by_cases hn : N≤n
  · exact ⟨hn,by simpa only [lateNativeBand,hn,ite_true] using ht⟩
  · simp [lateNativeBand,hn] at ht

namespace NativeModeChain
variable {M : DegenerateHorizonModelOpData}

theorem tail_mode_symbol (C : NativeModeChain M) {V : ℕ→Set ℝ}
    (hV : ∀ n, IsOpen (V n)) (hsub : ∀ n, V n⊆C.timeBand n)
    (hlate : ∀ n, V n⊆C.lateTimeBand n) :
    WeightedSymbol (nativeTube V) C.amplitudeWeight (fun n => (C.aligned n).wave) := by
  obtain ⟨B,P,hB,hP,hm⟩ := C.frequencyBound
  have hf : WeightedSymbol C.lateTimeBand C.amplitudeWeight (fun n => (C.aligned n).f) :=
    ⟨fun n => (C.aligned n).smooth_f.mono (C.lateTimeBand_subset n),C.aligned_late_jets⟩
  exact C.lift_native_wave hV hsub (fun n => (C.amplitudeWeight_pos n).le) (hf.restrict hlate) C.m hB hP hm

theorem tail_next_mode_symbol (C : NativeModeChain M) {V : ℕ→Set ℝ}
    (hV : ∀ n, IsOpen (V n)) (hsub : ∀ n, V n⊆C.timeBand n)
    (hlate : ∀ n, V n⊆C.lateTimeBand (n+1)) :
    WeightedSymbol (nativeTube V) C.amplitudeWeight (fun n => (C.aligned (n+1)).wave) := by
  obtain ⟨B,P,hB,hP,hm⟩ := C.frequencyBound
  have hf : WeightedSymbol C.lateTimeBand C.amplitudeWeight (fun n => (C.aligned n).f) :=
    ⟨fun n => (C.aligned n).smooth_f.mono (C.lateTimeBand_subset n),C.aligned_late_jets⟩
  apply C.lift_native_wave hV hsub (fun n => (C.amplitudeWeight_pos n).le)
    ((hf.shift hlate).weight_mono C.amplitudeWeight_succ_le) (fun n => C.m (n+1))
    (B := B*P) (P := P) (one_le_mul_of_one_le_of_one_le hB hP) hP
  intro n i
  convert hm (n+1) i using 1
  rw [pow_succ]
  ring

theorem centerWave_small_symbol (C : NativeModeChain M) {N : ℕ} (hN : 3≤N) :
    WeightedSymbol (nativeTube (lateNativeBand C.centerBand N)) C.amplitudeWeight C.centerWave := by
  have hV := lateNativeBand_open (V := C.centerBand) (fun _ => isOpen_Ioo) N
  have hsub n : lateNativeBand C.centerBand N n⊆C.timeBand n :=
    fun _ ht => (C.center_sub n).1 (lateNativeBand_mem ht).2
  have hl n : lateNativeBand C.centerBand N n⊆C.lateTimeBand n := by
    intro t ht
    have hn := hN.trans (lateNativeBand_mem ht).1
    simpa only [lateTimeBand,hn,ite_true] using hsub n ht
  have hl' n : lateNativeBand C.centerBand N n⊆C.lateTimeBand (n+1) := by
    intro t ht
    have hn := hN.trans ((lateNativeBand_mem ht).1.trans (Nat.le_succ n))
    simpa only [lateTimeBand,hn,ite_true] using (C.center_sub n).2 (lateNativeBand_mem ht).2
  exact WeightedSymbol.add (nativeTube_open hV) (fun n => (C.amplitudeWeight_pos n).le)
    (C.tail_mode_symbol hV hsub hl) (C.tail_next_mode_symbol hV hsub hl')

theorem middleWave_small_symbol (C : NativeModeChain M) {N : ℕ} (hN : 3≤N) :
    WeightedSymbol (nativeTube (lateNativeBand C.middleBand N)) C.amplitudeWeight (fun n => (C.aligned n).wave) := by
  have hV := lateNativeBand_open (V := C.middleBand) (fun _ => isOpen_Ioo) N
  have hsub n : lateNativeBand C.middleBand N n⊆C.timeBand n :=
    fun _ ht => C.middle_sub n (lateNativeBand_mem ht).2
  have hl n : lateNativeBand C.middleBand N n⊆C.lateTimeBand n := by
    intro t ht
    have hn := hN.trans (lateNativeBand_mem ht).1
    simpa only [lateTimeBand,hn,ite_true] using hsub n ht
  exact C.tail_mode_symbol hV hsub hl

/-- The tail starts strictly later than any band with index below N. -/
def tailRadius (C : NativeModeChain M) (N : ℕ) : ℝ :=
  Real.exp (-C.t (N+1))

theorem tailRadius_mem (C : NativeModeChain M) (N : ℕ) : C.tailRadius N∈Ioc 0 M.r₀ := by
  have h := (C.domain (N+1) (C.t (N+1))
    ⟨by linarith [C.L_pos,C.h_pos],by linarith [C.h_pos]⟩).1
  exact ⟨Real.exp_pos _,h.2.le⟩

theorem lateCover (C : NativeModeChain M) (N : ℕ) {z : Vec3} (hz : z∈modelPosSlab3 (C.tailRadius N)) :
    (∃ n≥N, z∈C.patchTube false n) ∨ (∃ n≥N, z∈C.patchTube true n) ∨
      (∃ n≥N, z∈C.centerTube n) ∨ ∃ n≥N, 0<n ∧ z∈C.middleTube n := by
  have ht := Real.log_lt_log hz.1 hz.2
  change Real.log (z 0)<Real.log (Real.exp (-C.t (N+1))) at ht
  rw [Real.log_exp] at ht
  have ht' : C.t (N+1)< -Real.log (z 0) := by linarith
  have index_bound (n : ℕ) (hn : -Real.log (z 0)<C.t n+C.h) : N≤n := by
    by_contra h
    have hmono := C.time_mono (show n≤N by omega)
    linarith [ht',C.time_succ N,C.h_small,C.h_pos]
  rcases C.switching_cover ((C.time_mono (Nat.zero_le (N+1))).trans ht'.le) with h|h|h|h
  · obtain ⟨n,hn⟩ := h
    exact Or.inl ⟨n,index_bound n (by linarith [hn.2,C.h_pos]),hn,hz.1⟩
  · obtain ⟨n,hn⟩ := h
    exact Or.inr (Or.inl ⟨n,index_bound n hn.2,hn,hz.1⟩)
  · obtain ⟨n,hn⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨n,index_bound n (by linarith [hn.2,C.h_pos]),hn,hz.1⟩))
  · obtain ⟨n,hn⟩ := h
    refine Or.inr (Or.inr (Or.inr ⟨n+1,index_bound (n+1) (by linarith [hn.2,C.h_pos]),by omega,?_,hz.1⟩))
    exact ⟨by linarith [hn.1,C.time_succ n],hn.2⟩

theorem assembled_local_exact (C : NativeModeChain M) {N : ℕ}
    (hG₀ : C.GoodPatch false N) (hG₁ : C.GoodPatch true N) {z : Vec3}
    (hz : z∈modelPosSlab3 (C.tailRadius N)) :
    ContDiffAt ℝ (⊤ : ℕ∞) C.assembledU z ∧ ContDiffAt ℝ (⊤ : ℕ∞) C.assembledW z ∧
      M.applyP0 C.assembledU z+C.assembledW z*C.assembledU z=0 := by
  have hp (b : Bool) (hG : C.GoodPatch b N) (n : ℕ) (hn : N≤n) (hzn : z∈C.patchTube b n) :
      ContDiffAt ℝ (⊤ : ℕ∞) C.assembledU z ∧ ContDiffAt ℝ (⊤ : ℕ∞) C.assembledW z ∧
      M.applyP0 C.assembledU z+C.assembledW z*C.assembledU z=0 := by
    have hz' : z∈C.latePatchTube b N n := ⟨by simpa only [latePatchBand,hn,ite_true] using hzn.1,hzn.2⟩
    have hopen := C.latePatchTube_open b N n
    have hu : C.assembledU=ᶠ[𝓝 z] C.patchU b n := by
      filter_upwards [(C.patchTube_open b n).mem_nhds hzn] with y hy using (C.assembled_eq_patch hy).1
    have hw : C.assembledW=ᶠ[𝓝 z] C.patchW b n := by
      filter_upwards [(C.patchTube_open b n).mem_nhds hzn] with y hy using (C.assembled_eq_patch hy).2
    obtain ⟨hsu,hsw,hEq,_⟩ := C.patchGood_exact b hG n
    exact ⟨(hsu.contDiffAt (hopen.mem_nhds hz')).congr_of_eventuallyEq hu,
      (hsw.contDiffAt (hopen.mem_nhds hz')).congr_of_eventuallyEq hw,by
        rw [native_applyP0_congr_local M hu,hu.eq_of_nhds,hw.eq_of_nhds]
        exact hEq z hz'⟩
  rcases C.lateCover N hz with h|h|h|h
  · obtain ⟨n,hn,hy⟩ := h
    exact hp false hG₀ n hn hy
  · obtain ⟨n,hn,hy⟩ := h
    exact hp true hG₁ n hn hy
  · obtain ⟨n,_hn,hy⟩ := h
    have hU := nativeTube_open (V := C.centerBand) (fun _ => isOpen_Ioo) n
    have hu : C.assembledU=ᶠ[𝓝 z]C.centerWave n := by
      filter_upwards [hU.mem_nhds hy] with y hy' using (C.assembled_eq_center n hy').1
    have hw : C.assembledW=ᶠ[𝓝 z]fun _ => 0 := by
      filter_upwards [hU.mem_nhds hy] with y hy' using (C.assembled_eq_center n hy').2
    exact ⟨((C.centerWave_smooth n).contDiffAt (hU.mem_nhds hy)).congr_of_eventuallyEq hu,
      contDiffAt_const.congr_of_eventuallyEq hw,by
        rw [native_applyP0_congr_local M hu,hw.eq_of_nhds,C.centerWave_solves n hy,zero_mul,zero_add]⟩
  · obtain ⟨n,_hn,hn',hy⟩ := h
    have hU := nativeTube_open (V := C.middleBand) (fun _ => isOpen_Ioo) n
    have hu : C.assembledU=ᶠ[𝓝 z](C.aligned n).wave := by
      filter_upwards [hU.mem_nhds hy] with y hy' using (C.assembled_eq_middle n hn' hy').1
    have hw : C.assembledW=ᶠ[𝓝 z]fun _ => 0 := by
      filter_upwards [hU.mem_nhds hy] with y hy' using (C.assembled_eq_middle n hn' hy').2
    exact ⟨((C.aligned n).wave_smooth hy.2 (C.middle_sub n hy.1)).congr_of_eventuallyEq hu,
      contDiffAt_const.congr_of_eventuallyEq hw,by
        rw [native_applyP0_congr_local M hu,hw.eq_of_nhds,C.middleWave_solves n hy,zero_mul,zero_add]⟩

end NativeModeChain

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
