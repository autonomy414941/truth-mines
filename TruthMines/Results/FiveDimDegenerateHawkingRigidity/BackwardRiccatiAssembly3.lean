/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiPotentialJets3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace BackwardRiccati

namespace NativeModeChain
variable {M : DegenerateHorizonModelOpData}

theorem patchBand_unique (C : NativeModeChain M) {t : ℝ} {b d : Bool} {n m : ℕ}
    (hn : t∈C.patchBand b n) (hm : t∈C.patchBand d m) : b=d ∧ n=m := by
  have hn' : C.t n-C.h<t ∧ t<C.t n+C.h := by
    cases b
    · exact ⟨hn.1,by linarith [hn.2,C.h_pos]⟩
    · exact ⟨by linarith [hn.1,C.h_pos],hn.2⟩
  have hm' : C.t m-C.h<t ∧ t<C.t m+C.h := by
    cases d
    · exact ⟨hm.1,by linarith [hm.2,C.h_pos]⟩
    · exact ⟨by linarith [hm.1,C.h_pos],hm.2⟩
  have hnm : n=m := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt|hlt
    · have ht := C.time_mono (Nat.succ_le_of_lt hlt)
      linarith [hn'.2,hm'.1,C.time_succ n,C.h_small,C.h_pos]
    · have ht := C.time_mono (Nat.succ_le_of_lt hlt)
      linarith [hm'.2,hn'.1,C.time_succ m,C.h_small,C.h_pos]
  subst m
  refine ⟨?_,rfl⟩
  cases b <;> cases d
  · rfl
  · exfalso
    linarith [hn.2,hm.1,C.h_pos]
  · exfalso
    linarith [hn.1,hm.2,C.h_pos]
  · rfl

/-- At most one genuine transition band at any time. Outside the bands
the switched mode is already an exact solution. -/
def selectPatch (C : NativeModeChain M) (t : ℝ) : Option (Bool×ℕ) := by
  classical
  exact if h : ∃ p : Bool×ℕ, t∈C.patchBand p.1 p.2 then some h.choose else none

theorem selectPatch_some (C : NativeModeChain M) {t : ℝ} {p : Bool×ℕ}
    (hp : t∈C.patchBand p.1 p.2) : C.selectPatch t=some p := by
  unfold selectPatch
  split
  next h =>
    have hh := C.patchBand_unique h.choose_spec hp
    exact congrArg some (Prod.ext hh.1 hh.2)
  next h => exact False.elim (h ⟨p,hp⟩)

theorem selectPatch_mem (C : NativeModeChain M) {t : ℝ} {p : Bool×ℕ}
    (hp : C.selectPatch t=some p) : t∈C.patchBand p.1 p.2 := by
  unfold selectPatch at hp
  split at hp
  next h =>
    have hh : h.choose=p := Option.some.inj hp
    simpa only [hh] using h.choose_spec
  next h => contradiction

def assembledU (C : NativeModeChain M) (z : Vec3) : ℝ :=
  if 0<z 0 then
    match C.selectPatch (-Real.log (z 0)) with
    | some p => C.patchU p.1 p.2 z
    | none => C.switchSum z
  else 0

def assembledW (C : NativeModeChain M) (z : Vec3) : ℝ :=
  if 0<z 0 then
    match C.selectPatch (-Real.log (z 0)) with
    | some p => C.patchW p.1 p.2 z
    | none => 0
  else 0

theorem assembled_zero (C : NativeModeChain M) {z : Vec3} (hz : z 0≤0) :
    C.assembledU z=0 ∧ C.assembledW z=0 := by
  simp [assembledU,assembledW,not_lt.mpr hz]

theorem assembled_eq_patch (C : NativeModeChain M) {right : Bool} {n : ℕ} {z : Vec3}
    (hz : z∈C.patchTube right n) :
    C.assembledU z=C.patchU right n z ∧ C.assembledW z=C.patchW right n z := by
  have h : C.selectPatch (-Real.log (z 0))=some (right,n) := C.selectPatch_some hz.1
  have hp : 0<z 0 := hz.2
  simp [assembledU,assembledW,hp,h]

def centerBand (C : NativeModeChain M) (n : ℕ) : Set ℝ :=
  Ioo (C.t n-C.h/2) (C.t n+C.h/2)

def middleBand (C : NativeModeChain M) (n : ℕ) : Set ℝ :=
  Ioo (C.t n-C.L+3*C.h/4) (C.t n-3*C.h/4)

def centerTube (C : NativeModeChain M) : ℕ→Set Vec3 := nativeTube C.centerBand
def middleTube (C : NativeModeChain M) : ℕ→Set Vec3 := nativeTube C.middleBand

def centerWave (C : NativeModeChain M) (n : ℕ) (z : Vec3) : ℝ :=
  (C.aligned n).wave z+(C.aligned (n+1)).wave z

theorem center_sub (C : NativeModeChain M) (n : ℕ) :
    C.centerBand n⊆C.timeBand n ∧ C.centerBand n⊆C.timeBand (n+1) := by
  constructor <;> intro t ht
  · exact ⟨by linarith [ht.1,C.L_pos,C.h_pos],by linarith [ht.2,C.h_pos]⟩
  · exact ⟨by linarith [ht.1,C.time_succ n,C.h_pos],by linarith [ht.2,C.time_succ n,C.L_pos,C.h_pos]⟩

theorem middle_sub (C : NativeModeChain M) (n : ℕ) :
    C.middleBand n⊆C.timeBand n := by
  intro t ht
  exact ⟨by linarith [ht.1,C.h_pos],by linarith [ht.2,C.h_pos]⟩

theorem centerWave_smooth (C : NativeModeChain M) (n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (C.centerWave n) (C.centerTube n) := by
  intro z hz
  exact (((C.aligned n).wave_smooth hz.2 ((C.center_sub n).1 hz.1)).add
    ((C.aligned (n+1)).wave_smooth hz.2 ((C.center_sub n).2 hz.1))).contDiffWithinAt

theorem centerWave_solves (C : NativeModeChain M) (n : ℕ) {z : Vec3} (hz : z∈C.centerTube n) :
    M.applyP0 (C.centerWave n) z=0 := by
  have hU := nativeTube_open (V := C.centerBand) (fun _ => isOpen_Ioo) n
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) (C.aligned n).wave (C.centerTube n) := fun w hw =>
    ((C.aligned n).wave_smooth hw.2 ((C.center_sub n).1 hw.1)).contDiffWithinAt
  have hg : ContDiffOn ℝ (⊤ : ℕ∞) (C.aligned (n+1)).wave (C.centerTube n) := fun w hw =>
    ((C.aligned (n+1)).wave_smooth hw.2 ((C.center_sub n).2 hw.1)).contDiffWithinAt
  have ha := (C.domain n _ ⟨((C.center_sub n).1 hz.1).1.le,((C.center_sub n).1 hz.1).2.le⟩).2
  rw [neg_neg,Real.exp_log hz.2] at ha
  unfold centerWave
  rw [native_applyP0_add M hU hf hg hz,
    (C.aligned n).wave_solves hz.2 ha.ne' ((C.center_sub n).1 hz.1),
    (C.aligned (n+1)).wave_solves hz.2 ha.ne' ((C.center_sub n).2 hz.1),zero_add]

theorem middleWave_solves (C : NativeModeChain M) (n : ℕ) {z : Vec3} (hz : z∈C.middleTube n) :
    M.applyP0 (C.aligned n).wave z=0 := by
  have ht := C.middle_sub n hz.1
  have ha := (C.domain n _ ⟨ht.1.le,ht.2.le⟩).2
  rw [neg_neg,Real.exp_log hz.2] at ha
  exact (C.aligned n).wave_solves hz.2 ha.ne' ht

theorem switchSum_exact_center (C : NativeModeChain M) (n : ℕ) {z : Vec3} (hz : z∈C.centerTube n) :
    C.switchSum z=C.centerWave n z := C.switchSum_eq_center n hz.1

theorem switchSum_exact_middle (C : NativeModeChain M) (n : ℕ) (hn : 0<n) {z : Vec3}
    (hz : z∈C.middleTube n) : C.switchSum z=(C.aligned n).wave z := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have ht := hz.1
  change C.t (j+1)-C.L+3*C.h/4< -Real.log (z 0) ∧ -Real.log (z 0)<C.t (j+1)-3*C.h/4 at ht
  exact C.switchSum_eq_middle j ⟨by linarith [ht.1,C.time_succ j],ht.2⟩

/-- Any local patch lying inside an exact-mode region is inactive
there, regardless of how the open band was selected. -/
theorem assembled_inactive (C : NativeModeChain M) {U : Set Vec3} (hU : IsOpen U)
    (hpos : ∀ z∈U, 0<z 0) (hE : ∀ z∈U, M.applyP0 C.switchSum z=0)
    {z : Vec3} (hz : z∈U) :
    C.assembledU z=C.switchSum z ∧ C.assembledW z=0 := by
  by_cases h : ∃ p : Bool×ℕ, -Real.log (z 0)∈C.patchBand p.1 p.2
  · let p := h.choose
    have hp : z∈C.patchTube p.1 p.2 := ⟨h.choose_spec,hpos z hz⟩
    have he : (fun y => C.majorAmplitude p.1 p.2 y*C.patchProfile p.1 p.2 y)=ᶠ[𝓝 z]C.switchSum := by
      filter_upwards [(C.patchTube_open p.1 p.2).mem_nhds hp] with y hy
      exact C.patchProfile_product p.1 p.2 hy
    have he' : M.applyP0 (fun y => C.majorAmplitude p.1 p.2 y*C.patchProfile p.1 p.2 y)=ᶠ[𝓝 z]fun _ => 0 := by
      filter_upwards [(C.patchTube_open p.1 p.2).mem_nhds hp,hU.mem_nhds hz] with y hy hUy
      have hloc : (fun w => C.majorAmplitude p.1 p.2 w*C.patchProfile p.1 p.2 w)=ᶠ[𝓝 y]C.switchSum := by
        filter_upwards [(C.patchTube_open p.1 p.2).mem_nhds hy] with w hw
        exact C.patchProfile_product p.1 p.2 hw
      exact (native_applyP0_congr_local M hloc).trans (hE y hUy)
    have hi := nodal_patch_inactive M (C.majorAmplitude p.1 p.2) (C.patchProfile p.1 p.2) z he'
    have hg := C.assembled_eq_patch hp
    exact ⟨hg.1.trans (hi.1.trans he.eq_of_nhds),hg.2.trans hi.2⟩
  · have hs : C.selectPatch (-Real.log (z 0))=none := by
      unfold selectPatch
      split
      · contradiction
      · rfl
    simp [assembledU,assembledW,hpos z hz,hs]

theorem assembled_eq_center (C : NativeModeChain M) (n : ℕ) {z : Vec3} (hz : z∈C.centerTube n) :
    C.assembledU z=C.centerWave n z ∧ C.assembledW z=0 := by
  have hU := nativeTube_open (V := C.centerBand) (fun _ => isOpen_Ioo) n
  have he (y : Vec3) (hy : y∈C.centerTube n) : M.applyP0 C.switchSum y=0 := by
    have hloc : C.switchSum=ᶠ[𝓝 y]C.centerWave n := by
      filter_upwards [hU.mem_nhds hy] with w hw using C.switchSum_exact_center n hw
    exact (native_applyP0_congr_local M hloc).trans (C.centerWave_solves n hy)
  have h := C.assembled_inactive hU (fun _ hy => hy.2) he hz
  exact ⟨h.1.trans (C.switchSum_exact_center n hz),h.2⟩

theorem assembled_eq_middle (C : NativeModeChain M) (n : ℕ) (hn : 0<n) {z : Vec3}
    (hz : z∈C.middleTube n) :
    C.assembledU z=(C.aligned n).wave z ∧ C.assembledW z=0 := by
  have hU := nativeTube_open (V := C.middleBand) (fun _ => isOpen_Ioo) n
  have he (y : Vec3) (hy : y∈C.middleTube n) : M.applyP0 C.switchSum y=0 := by
    have hloc : C.switchSum=ᶠ[𝓝 y](C.aligned n).wave := by
      filter_upwards [hU.mem_nhds hy] with w hw using C.switchSum_exact_middle n hn hw
    exact (native_applyP0_congr_local M hloc).trans (C.middleWave_solves n hy)
  have h := C.assembled_inactive hU (fun _ hy => hy.2) he hz
  exact ⟨h.1.trans (C.switchSum_exact_middle n hn hz),h.2⟩

end NativeModeChain

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
