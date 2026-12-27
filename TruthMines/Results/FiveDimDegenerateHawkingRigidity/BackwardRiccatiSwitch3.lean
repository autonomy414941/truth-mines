/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiUnitPhase3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace BackwardRiccati

namespace NativeModeChain

variable {M : DegenerateHorizonModelOpData}

theorem time_mono (C : NativeModeChain M) : Monotone C.t := by
  intro n j h
  rw [C.time_eq n,C.time_eq j]
  have hh : (n:ℝ)≤(j:ℝ) := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right hh C.L_pos.le]

/-- Two separated transition windows; the old mode is switched off
strictly to the right of amplitude synchronization and the new one
switched on strictly to the left. In the middle both are exact modes. -/
def leftRamp (C : NativeModeChain M) (n : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (4*(t-(C.t n-C.L))/C.h+3)

def rightRamp (C : NativeModeChain M) (n : ℕ) (t : ℝ) : ℝ :=
  1-Real.smoothTransition (4*(t-C.t n)/C.h-2)

def cut (C : NativeModeChain M) (n : ℕ) (t : ℝ) : ℝ :=
  C.leftRamp n t*C.rightRamp n t

theorem leftRamp_zero (C : NativeModeChain M) (n : ℕ) {t : ℝ}
    (ht : t≤C.t n-C.L-3*C.h/4) : C.leftRamp n t=0 := by
  unfold leftRamp
  apply Real.smoothTransition.zero_of_nonpos
  have h1 := (div_le_iff₀ C.h_pos).mpr (show 4*(t-(C.t n-C.L))≤(-3)*C.h by linarith)
  linarith

theorem leftRamp_one (C : NativeModeChain M) (n : ℕ) {t : ℝ}
    (ht : C.t n-C.L-C.h/2≤t) : C.leftRamp n t=1 := by
  unfold leftRamp
  apply Real.smoothTransition.one_of_one_le
  have h1 := (le_div_iff₀ C.h_pos).mpr (show (-2)*C.h≤4*(t-(C.t n-C.L)) by linarith)
  linarith

theorem rightRamp_zero (C : NativeModeChain M) (n : ℕ) {t : ℝ}
    (ht : C.t n+3*C.h/4≤t) : C.rightRamp n t=0 := by
  unfold rightRamp
  have hh := (le_div_iff₀ C.h_pos).mpr (show (3:ℝ)*C.h≤4*(t-C.t n) by linarith)
  rw [Real.smoothTransition.one_of_one_le (by linarith),sub_self]

theorem rightRamp_one (C : NativeModeChain M) (n : ℕ) {t : ℝ}
    (ht : t≤C.t n+C.h/2) : C.rightRamp n t=1 := by
  unfold rightRamp
  rw [Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos,div_le_iff₀ C.h_pos]; linarith),sub_zero]

theorem ramps_smooth (C : NativeModeChain M) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (C.leftRamp n) ∧ ContDiff ℝ (⊤ : ℕ∞) (C.rightRamp n) := by
  exact ⟨Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _).add contDiff_const),
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _).sub contDiff_const))⟩

theorem cut_smooth (C : NativeModeChain M) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (C.cut n) :=
  (C.ramps_smooth n).1.mul (C.ramps_smooth n).2

theorem cut_zero_left (C : NativeModeChain M) (n : ℕ) {t : ℝ}
    (ht : t≤C.t n-C.L-3*C.h/4) : C.cut n t=0 := by
  simp [cut,C.leftRamp_zero n ht]

theorem cut_zero_right (C : NativeModeChain M) (n : ℕ) {t : ℝ}
    (ht : C.t n+3*C.h/4≤t) : C.cut n t=0 := by
  simp [cut,C.rightRamp_zero n ht]

theorem cut_one (C : NativeModeChain M) (n : ℕ) {t : ℝ}
    (h1 : C.t n-C.L-C.h/2≤t) (h2 : t≤C.t n+C.h/2) : C.cut n t=1 := by
  simp [cut,C.leftRamp_one n h1,C.rightRamp_one n h2]

def cutWave (C : NativeModeChain M) (n : ℕ) (z : Vec3) : ℝ :=
  C.cut n (-Real.log (z 0))*(C.aligned n).wave z

/-- Each compactly supported time-band contribution is smooth even though
the exact radial mode itself is only required to be smooth inside its
larger Riccati interval. -/
theorem cutWave_smooth (C : NativeModeChain M) (n : ℕ) {z : Vec3} (hr : 0<z 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (C.cutWave n) z := by
  let t := -Real.log (z 0)
  have hproj : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec3 => w 0) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).contDiff.contDiffAt
  have hl : ContDiffAt ℝ (⊤ : ℕ∞) (fun r => -Real.log r) (z 0) := (Real.contDiffAt_log.mpr hr.ne').neg
  have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec3 => -Real.log (w 0)) z :=
    ContDiffAt.comp (f := fun w : Vec3 => w 0) (g := fun r : ℝ => -Real.log r) z hl hproj
  by_cases ht : t∈Ioo (C.t n-C.L-C.h) (C.t n+C.h)
  · exact ((C.cut_smooth n).contDiffAt.comp z hlog).mul ((C.aligned n).wave_smooth hr ht)
  · have hc := hlog.continuousAt
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    rcases le_or_gt t (C.t n-C.L-C.h) with h|h
    · have hh : t<C.t n-C.L-3*C.h/4 := by linarith [C.h_pos]
      filter_upwards [hc.tendsto.eventually (gt_mem_nhds hh)] with w hw
      simp [cutWave,C.cut_zero_left n hw.le]
    · have h' : C.t n+C.h≤t := by
        by_contra hlt
        exact ht ⟨h,lt_of_not_ge hlt⟩
      have hh : C.t n+3*C.h/4<t := by linarith [C.h_pos]
      filter_upwards [hc.tendsto.eventually (lt_mem_nhds hh)] with w hw
      simp [cutWave,C.cut_zero_right n hw.le]

/-- Locally finite sum of the exact modes with the actual transition
cutoffs. On each cylinder interval only three indices can occur in
a neighborhood, and at each point at most two are nonzero. -/
def switchSum (C : NativeModeChain M) (z : Vec3) : ℝ := ∑' n, C.cutWave n z

theorem time_exists_cell (C : NativeModeChain M) {t : ℝ} (ht : C.t 0≤t) :
    ∃ n : ℕ, C.t n≤t ∧ t<C.t (n+1) := by
  let x := (t-C.t 0)/C.L
  let n := ⌊x⌋₊
  have hx : 0≤x := div_nonneg (sub_nonneg.mpr ht) C.L_pos.le
  refine ⟨n,?_,?_⟩
  · have hn := Nat.floor_le hx
    have hn' := (le_div_iff₀ C.L_pos).mp hn
    rw [C.time_eq]
    linarith
  · have hn := Nat.lt_floor_add_one x
    have hn' := (div_lt_iff₀ C.L_pos).mp hn
    rw [C.time_eq,Nat.cast_add,Nat.cast_one]
    linarith

theorem cut_support_three (C : NativeModeChain M) (n j : ℕ) {t : ℝ}
    (ht : t∈Ioo (C.t n-C.h/4) (C.t (n+1)+C.h/4))
    (hj : j∉({n,n+1,n+2}:Finset ℕ)) : C.cut j t=0 := by
  by_cases h : j<n
  · have hj' : j+1≤n := by omega
    have ht' := C.time_mono hj'
    rw [C.time_succ j] at ht'
    apply C.cut_zero_right
    linarith [ht.1,C.h_small,C.L_pos]
  · have hj' : n+3≤j := by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
      omega
    have ht' := C.time_mono hj'
    rw [show n+3=(n+2)+1 by omega,C.time_succ (n+2)] at ht'
    have h2 := C.time_succ (n+1)
    apply C.cut_zero_left
    linarith [ht.2,C.h_small,C.L_pos]

theorem switchSum_eq_three (C : NativeModeChain M) (n : ℕ) {z : Vec3}
    (ht : -Real.log (z 0)∈Ioo (C.t n-C.h/4) (C.t (n+1)+C.h/4)) :
    C.switchSum z=∑ j∈({n,n+1,n+2}:Finset ℕ), C.cutWave j z := by
  unfold switchSum
  apply tsum_eq_sum
  intro j hj
  simp [cutWave,C.cut_support_three n j ht hj]

theorem switchSum_smooth (C : NativeModeChain M) {z : Vec3} (hr : 0<z 0)
    (ht : C.t 0≤ -Real.log (z 0)) :
    ContDiffAt ℝ (⊤ : ℕ∞) C.switchSum z := by
  obtain ⟨n,hn1,hn2⟩ := C.time_exists_cell ht
  have ht' : -Real.log (z 0)∈Ioo (C.t n-C.h/4) (C.t (n+1)+C.h/4) :=
    ⟨by linarith [C.h_pos],by linarith [C.h_pos]⟩
  have hproj : Continuous (fun w : Vec3 => w 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).continuous
  have hl : ContinuousAt (fun r => -Real.log r) (z 0) := (Real.continuousAt_log hr.ne').neg
  have hlog : ContinuousAt (fun w : Vec3 => -Real.log (w 0)) z :=
    ContinuousAt.comp (f := fun w : Vec3 => w 0) (g := fun r : ℝ => -Real.log r) hl hproj.continuousAt
  have heq : C.switchSum=ᶠ[𝓝 z] fun w => ∑ j∈({n,n+1,n+2}:Finset ℕ), C.cutWave j w := by
    filter_upwards [hlog.tendsto.eventually (isOpen_Ioo.mem_nhds ht')] with w hw
    exact C.switchSum_eq_three n hw
  exact (ContDiffAt.sum fun j _ => C.cutWave_smooth j hr).congr_of_eventuallyEq heq

theorem switchSum_periodic (C : NativeModeChain M) : IsPeriodicT2_3 C.switchSum := by
  intro r φ₁ φ₂
  constructor
  · apply tsum_congr
    intro n
    unfold cutWave
    rw [((C.aligned n).wave_periodic r φ₁ φ₂).1]
    rfl
  · apply tsum_congr
    intro n
    unfold cutWave
    rw [((C.aligned n).wave_periodic r φ₁ φ₂).2]
    rfl

end NativeModeChain

namespace NativeModeChain

variable {M : DegenerateHorizonModelOpData}

theorem cut_support_two (C : NativeModeChain M) (n j : ℕ) {t : ℝ}
    (ht : t∈Ioo (C.t n-C.h) (C.t n+C.h))
    (hj : j∉({n,n+1}:Finset ℕ)) : C.cut j t=0 := by
  by_cases h : j<n
  · have hh := C.time_mono (show j+1≤n by omega)
    rw [C.time_succ j] at hh
    apply C.cut_zero_right
    linarith [ht.1,C.h_small,C.h_pos]
  · have hj' : n+2≤j := by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
      omega
    have hh := C.time_mono hj'
    rw [show n+2=(n+1)+1 by omega,C.time_succ (n+1),C.time_succ n] at hh
    apply C.cut_zero_left
    linarith [ht.2,C.h_small,C.h_pos]

theorem switchSum_eq_two (C : NativeModeChain M) (n : ℕ) {z : Vec3}
    (ht : -Real.log (z 0)∈Ioo (C.t n-C.h) (C.t n+C.h)) :
    C.switchSum z=C.cutWave n z+C.cutWave (n+1) z := by
  have h : C.switchSum z=∑ j∈({n,n+1}:Finset ℕ), C.cutWave j z := by
    unfold switchSum
    apply tsum_eq_sum
    intro j hj
    simp [cutWave,C.cut_support_two n j ht hj]
  rw [h,Finset.sum_insert (by simp),Finset.sum_singleton]

theorem switchSum_eq_left (C : NativeModeChain M) (n : ℕ) {z : Vec3}
    (ht : -Real.log (z 0)∈Ioo (C.t n-C.h) (C.t n+C.h/2)) :
    C.switchSum z=(C.aligned n).wave z+C.leftRamp (n+1) (-Real.log (z 0))*(C.aligned (n+1)).wave z := by
  have ht' : -Real.log (z 0)∈Ioo (C.t n-C.h) (C.t n+C.h) :=
    ⟨ht.1,by linarith [ht.2,C.h_pos]⟩
  rw [C.switchSum_eq_two n ht']
  unfold cutWave
  rw [C.cut_one n (by linarith [ht.1,C.h_small,C.h_pos]) ht.2.le,one_mul]
  unfold cut
  rw [C.rightRamp_one (n+1) (by linarith [C.time_succ n,ht.2,C.L_pos]),mul_one]

theorem switchSum_eq_right (C : NativeModeChain M) (n : ℕ) {z : Vec3}
    (ht : -Real.log (z 0)∈Ioo (C.t n-C.h/2) (C.t n+C.h)) :
    C.switchSum z=C.rightRamp n (-Real.log (z 0))*(C.aligned n).wave z+(C.aligned (n+1)).wave z := by
  have ht' : -Real.log (z 0)∈Ioo (C.t n-C.h) (C.t n+C.h) :=
    ⟨by linarith [ht.1,C.h_pos],ht.2⟩
  rw [C.switchSum_eq_two n ht']
  unfold cutWave
  rw [C.cut_one (n+1) (by linarith [C.time_succ n,ht.1]) (by linarith [C.time_succ n,ht.2,C.h_small,C.h_pos]),
    one_mul]
  unfold cut
  rw [C.leftRamp_one n (by linarith [ht.1,C.L_pos]),one_mul]

theorem switchSum_eq_middle (C : NativeModeChain M) (n : ℕ) {z : Vec3}
    (ht : -Real.log (z 0)∈Ioo (C.t n+3*C.h/4) (C.t (n+1)-3*C.h/4)) :
    C.switchSum z=(C.aligned (n+1)).wave z := by
  have ht' : -Real.log (z 0)∈Ioo (C.t n-C.h/4) (C.t (n+1)+C.h/4) :=
    ⟨by linarith [ht.1,C.h_pos],by linarith [ht.2,C.h_pos]⟩
  rw [C.switchSum_eq_three n ht']
  rw [Finset.sum_insert (by simp),Finset.sum_insert (by simp),Finset.sum_singleton]
  unfold cutWave
  rw [C.cut_zero_right n ht.1.le,C.cut_zero_left (n+2) (by
      linarith [ht.2,C.time_succ (n+1)]),
    C.cut_one (n+1) (by linarith [C.time_succ n,ht.1,C.h_pos]) (by linarith [ht.2,C.h_pos])]
  ring

theorem switchSum_eq_center (C : NativeModeChain M) (n : ℕ) {z : Vec3}
    (ht : -Real.log (z 0)∈Ioo (C.t n-C.h/2) (C.t n+C.h/2)) :
    C.switchSum z=(C.aligned n).wave z+(C.aligned (n+1)).wave z := by
  have h := C.switchSum_eq_left n (z := z) ⟨by linarith [ht.1,C.h_pos],ht.2⟩
  rw [C.leftRamp_one (n+1) (by linarith [ht.1,C.time_succ n]),one_mul] at h
  exact h

/-- The cover by left/right patch intervals and by the two exact-mode
regions. All inequalities use open domains so equality at a cutoff
endpoint never creates a differentiability issue. -/
theorem switching_cover (C : NativeModeChain M) {t : ℝ} (ht : C.t 0≤t) :
    (∃ n, t∈Ioo (C.t n-C.h) (C.t n-C.h/4)) ∨
    (∃ n, t∈Ioo (C.t n+C.h/4) (C.t n+C.h)) ∨
    (∃ n, t∈Ioo (C.t n-C.h/2) (C.t n+C.h/2)) ∨
    ∃ n, t∈Ioo (C.t n+3*C.h/4) (C.t (n+1)-3*C.h/4) := by
  obtain ⟨n,hn1,hn2⟩ := C.time_exists_cell ht
  have hh := C.h_pos
  by_cases h1 : t<C.t n+C.h/2
  · exact Or.inr (Or.inr (Or.inl ⟨n,⟨by linarith,h1⟩⟩))
  by_cases h2 : t<C.t n+C.h
  · exact Or.inr (Or.inl ⟨n,⟨by linarith [le_of_not_gt h1],h2⟩⟩)
  by_cases h3 : t<C.t (n+1)-3*C.h/4
  · exact Or.inr (Or.inr (Or.inr ⟨n,⟨by linarith [le_of_not_gt h2],h3⟩⟩))
  by_cases h4 : t<C.t (n+1)-C.h/4
  · exact Or.inl ⟨n+1,⟨by linarith [le_of_not_gt h3],h4⟩⟩
  · exact Or.inr (Or.inr (Or.inl ⟨n+1,⟨by linarith [le_of_not_gt h4],by linarith⟩⟩))

end NativeModeChain

private theorem partial_congr_local {f g : Vec3→ℝ} {z : Vec3}
    (h : f=ᶠ[𝓝 z] g) (i : Fin 3) : pderiv3 i f z=pderiv3 i g z := by
  change fderiv ℝ f z (basisVec3 i)=fderiv ℝ g z (basisVec3 i)
  rw [h.fderiv_eq]

private theorem partial_congr_eventually {f g : Vec3→ℝ} {z : Vec3}
    (h : f=ᶠ[𝓝 z] g) (i : Fin 3) : pderiv3 i f=ᶠ[𝓝 z] pderiv3 i g := by
  exact h.fderiv (𝕜 := ℝ) |>.mono fun w hw => congrArg (fun L => L (basisVec3 i)) hw

theorem native_applyP0_congr_local (M : DegenerateHorizonModelOpData) {f g : Vec3→ℝ} {z : Vec3}
    (h : f=ᶠ[𝓝 z] g) : M.applyP0 f z=M.applyP0 g z := by
  unfold DegenerateHorizonModelOpData.applyP0
  simp only [Fin.sum_univ_two]
  simp_rw [partial_congr_local (partial_congr_eventually h _) _,partial_congr_local h _]

theorem native_carre_congr_local (M : DegenerateHorizonModelOpData) {f g v w : Vec3→ℝ} {z : Vec3}
    (hf : f=ᶠ[𝓝 z] g) (hv : v=ᶠ[𝓝 z] w) :
    M.carreDuChamp f v z=M.carreDuChamp g w z := by
  unfold DegenerateHorizonModelOpData.carreDuChamp
  simp_rw [partial_congr_local hf _,partial_congr_local hv _]

theorem native_applyP0_zero (M : DegenerateHorizonModelOpData) (z : Vec3) :
    M.applyP0 (fun _ => 0) z=0 := by
  have h (i : Fin 3) : pderiv3 i (fun _ => 0)=fun _ => 0 := by
    funext w
    simp [pderiv3,TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong]
  simp [DegenerateHorizonModelOpData.applyP0,h]

theorem native_carre_zero_left (M : DegenerateHorizonModelOpData) (f : Vec3→ℝ) (z : Vec3) :
    M.carreDuChamp (fun _ => 0) f z=0 := by
  simp [DegenerateHorizonModelOpData.carreDuChamp,pderiv3,TruthMines.Core.Geometry.Lorentzian.Coordinate.partialAlong]

/-- A patch is exactly inactive wherever the uncorrected switched sum
already solves the true PDE in a whole neighborhood. -/
theorem nodal_patch_inactive (M : DegenerateHorizonModelOpData) (A F : Vec3→ℝ) (z : Vec3)
    (h : M.applyP0 (fun y => A y*F y)=ᶠ[𝓝 z] fun _ => 0) :
    nodalU M A F z=A z*F z ∧ nodalW M A F z=0 := by
  have hH : nodalH M A F=ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [h] with w hw
    simp [nodalH,hw]
  have hAH : (fun w => A w*nodalH M A F w)=ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hH] with w hw
    simp [hw]
  have hP : M.applyP0 (fun w => A w*nodalH M A F w) z=0 :=
    (native_applyP0_congr_local M hAH).trans (native_applyP0_zero M z)
  have hC : M.carreDuChamp (fun w => A w*nodalH M A F w) F z=0 :=
    (native_carre_congr_local M hAH EventuallyEq.rfl).trans (native_carre_zero_left M F z)
  constructor
  · simp [nodalU,hH.eq_of_nhds]
  · simp [nodalW,h.eq_of_nhds,hH.eq_of_nhds,hP,hC]

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
