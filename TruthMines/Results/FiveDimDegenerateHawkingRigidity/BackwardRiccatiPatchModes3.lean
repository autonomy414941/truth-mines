/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiDecay3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace BackwardRiccati

namespace NativeModeChain
variable {M : DegenerateHorizonModelOpData}

/-- A false flag is the rising (left) transition; a true flag is the
falling (right) transition. Both use the exact native paired modes. -/
def patchBand (C : NativeModeChain M) (right : Bool) (n : ℕ) : Set ℝ :=
  if right then C.rightBand n else C.leftBand n

def majorIndex (right : Bool) (n : ℕ) : ℕ := if right then n+1 else n

def minorIndex (right : Bool) (n : ℕ) : ℕ := if right then n else n+1

theorem patchBand_open (C : NativeModeChain M) (right : Bool) (n : ℕ) :
    IsOpen (C.patchBand right n) := by
  cases right <;> exact isOpen_Ioo

theorem patchBand_sub (C : NativeModeChain M) (right : Bool) (n : ℕ) :
    C.patchBand right n⊆C.timeBand n := by
  cases right
  · exact (C.leftBand_subset n).1
  · exact (C.rightBand_subset n).1

theorem patchBand_sub_succ (C : NativeModeChain M) (right : Bool) (n : ℕ) :
    C.patchBand right n⊆C.timeBand (n+1) := by
  cases right
  · exact (C.leftBand_subset n).2
  · exact (C.rightBand_subset n).2

theorem patchBand_sub_major (C : NativeModeChain M) (right : Bool) (n : ℕ) :
    C.patchBand right n⊆C.timeBand (majorIndex right n) := by
  cases right
  · exact C.patchBand_sub false n
  · exact C.patchBand_sub_succ true n

theorem patchBand_sub_minor (C : NativeModeChain M) (right : Bool) (n : ℕ) :
    C.patchBand right n⊆C.timeBand (minorIndex right n) := by
  cases right
  · exact C.patchBand_sub_succ false n
  · exact C.patchBand_sub true n

def patchTube (C : NativeModeChain M) (right : Bool) (n : ℕ) : Set Vec3 :=
  nativeTube (C.patchBand right) n

theorem patchTube_open (C : NativeModeChain M) (right : Bool) (n : ℕ) :
    IsOpen (C.patchTube right n) := nativeTube_open (C.patchBand_open right) n

def majorAmplitude (C : NativeModeChain M) (right : Bool) (n : ℕ) (z : Vec3) : ℝ :=
  ‖(C.aligned (majorIndex right n)).f (-Real.log (z 0))‖

def majorUnit (C : NativeModeChain M) (right : Bool) (n : ℕ) : Vec3→ℝ :=
  (C.aligned (majorIndex right n)).unitWave

def minorRelative (C : NativeModeChain M) (right : Bool) (n : ℕ) : Vec3→ℝ :=
  nativeWave (C.m (minorIndex right n)) (fun r =>
    (C.aligned (minorIndex right n)).f (-Real.log r)/
      (‖(C.aligned (majorIndex right n)).f (-Real.log r)‖:ℂ))

def patchRamp (C : NativeModeChain M) (right : Bool) (n : ℕ) (z : Vec3) : ℝ :=
  if right then C.rightRamp n (-Real.log (z 0)) else C.leftRamp (n+1) (-Real.log (z 0))

def patchProfile (C : NativeModeChain M) (right : Bool) (n : ℕ) (z : Vec3) : ℝ :=
  C.majorUnit right n z+C.patchRamp right n z*C.minorRelative right n z

theorem majorAmplitude_pos (C : NativeModeChain M) (right : Bool) (n : ℕ) (z : Vec3) :
    0<C.majorAmplitude right n z :=
  norm_pos_iff.mpr ((C.aligned (majorIndex right n)).nonzero_f _)

theorem majorAmplitude_smooth (C : NativeModeChain M) (right : Bool) (n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (C.majorAmplitude right n) (C.patchTube right n) := by
  intro z hz
  have ht := C.patchBand_sub_major right n hz.1
  have hf := (C.aligned (majorIndex right n)).smooth_f.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have hl : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec3 => -Real.log (z 0)) z :=
    (Real.contDiffAt_log.mpr hz.2.ne').neg.comp z
    (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).contDiff.contDiffAt
  exact (ContDiffAt.norm ℂ (hf.comp z hl) ((C.aligned (majorIndex right n)).nonzero_f _)).contDiffWithinAt

theorem majorUnit_symbol (C : NativeModeChain M) (right : Bool) :
    SmoothSymbol (C.patchTube right) (C.majorUnit right) := by
  obtain ⟨B,P,hB,hP,hm⟩ := C.frequencyBound
  cases right
  · have hs := C.unitPhase_symbol.restrict (C.patchBand_sub false)
    exact C.lift_native_wave (C.patchBand_open false) (C.patchBand_sub false) (fun _ => zero_le_one)
      hs C.m hB hP hm
  · have hs := C.unitPhase_symbol.shift (C.patchBand_sub_succ true)
    apply C.lift_native_wave (C.patchBand_open true) (C.patchBand_sub true) (fun _ => zero_le_one)
      hs (fun n => C.m (n+1)) (B := B*P) (P := P) (one_le_mul_of_one_le_of_one_le hB hP) hP
    intro n i
    convert hm (n+1) i using 1
    rw [pow_succ]
    ring

theorem minorRelative_symbol (C : NativeModeChain M) (right : Bool) :
    WeightedSymbol (C.patchTube right) C.switchWeight (C.minorRelative right) := by
  obtain ⟨B,P,hB,hP,hm⟩ := C.frequencyBound
  have hw n := (C.switchWeight_pos n).le
  cases right
  · apply C.lift_native_wave (C.patchBand_open false) (C.patchBand_sub false) hw
      ⟨C.leftRelative_smooth,C.leftRelative_jets⟩ (fun n => C.m (n+1))
      (B := B*P) (P := P) (one_le_mul_of_one_le_of_one_le hB hP) hP
    intro n i
    convert hm (n+1) i using 1
    rw [pow_succ]
    ring
  · exact C.lift_native_wave (C.patchBand_open true) (C.patchBand_sub true) hw
      ⟨C.rightRelative_smooth,C.rightRelative_jets⟩ C.m hB hP hm

theorem patchRamp_symbol (C : NativeModeChain M) (right : Bool) :
    SmoothSymbol (C.patchTube right) (C.patchRamp right) := by
  have hU := C.patchTube_open right
  have htime := C.tube_time_symbol (C.patchBand_open right) (C.patchBand_sub right)
  let B := 1+|C.t 0|+C.L
  have hB : 1≤B := by dsimp [B]; linarith [abs_nonneg (C.t 0),C.L_pos]
  have hT : SmoothSymbol (C.patchTube right) (fun n _ => C.t n) := by
    apply SmoothSymbol.const C.t (B := B) (P := 2) hB (by norm_num)
    intro n
    rw [Real.norm_eq_abs,C.time_eq n]
    have hn : (n:ℝ)≤2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have hp : 1≤(2:ℝ)^n := one_le_pow₀ (by norm_num)
    calc
      _ ≤ |C.t 0|+ (n:ℝ)*C.L := by
        exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) C.L_pos.le)])
      _ ≤ |C.t 0| * 2^n+2^n*C.L := add_le_add
        (le_mul_of_one_le_right (abs_nonneg _) hp) (mul_le_mul_of_nonneg_right hn C.L_pos.le)
      _ ≤ B*2^n := by dsimp [B]; nlinarith [show 0≤(2:ℝ)^n by positivity]
  have hd := SmoothSymbol.sub hU htime hT
  let V := fun _ : ℕ => Ioo (-2*C.h) (2*C.h)
  have hV : ∀ n, IsOpen (V n) := fun _ => isOpen_Ioo
  have hmaps : ∀ n, MapsTo (fun z : Vec3 => -Real.log (z 0)-C.t n) (C.patchTube right n) (V n) := by
    intro n z hz
    have ht := hz.1
    cases right
    · change C.t n-C.h< -Real.log (z 0) ∧ -Real.log (z 0)<C.t n-C.h/4 at ht
      exact ⟨by linarith [ht.1,C.h_pos],by linarith [ht.2,C.h_pos]⟩
    · change C.t n+C.h/4< -Real.log (z 0) ∧ -Real.log (z 0)<C.t n+C.h at ht
      exact ⟨by linarith [ht.1,C.h_pos],by linarith [ht.2,C.h_pos]⟩
  let hfun (s : ℝ) := if right then 1-Real.smoothTransition (4*s/C.h-2)
    else Real.smoothTransition (4*s/C.h+3)
  have hs : ContDiff ℝ (⊤ : ℕ∞) hfun := by
    cases right
    · exact Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).div_const _).add contDiff_const)
    · exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const))
  have hsym := SmoothSymbol.fixed_on_compact hV isCompact_Icc
    (fun _ _ hx => ⟨hx.1.le,hx.2.le⟩) hfun (fun _ _ => hs.contDiffAt)
  refine SmoothSymbol.congr hU (SmoothSymbol.comp hU hV hsym hd hmaps) ?_
  intro n z _hz
  cases right
  · simp only [hfun,patchRamp,Bool.false_eq_true,ite_false,leftRamp,C.time_succ]
    congr 2
    ring
  · rfl

theorem patchRamp_val (C : NativeModeChain M) (right : Bool) (n : ℕ) (z : Vec3) :
    C.patchRamp right n z∈Icc (0:ℝ) 1 := by
  cases right
  · exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  · exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      by have h := Real.smoothTransition.nonneg (4*(-Real.log (z 0)-C.t n)/C.h-2); simpa [patchRamp,rightRamp] using h⟩

theorem patchProfile_symbol (C : NativeModeChain M) (right : Bool) :
    SmoothSymbol (C.patchTube right) (C.patchProfile right) :=
  SmoothSymbol.add (C.patchTube_open right) (C.majorUnit_symbol right)
    (SmoothSymbol.mul (C.patchTube_open right) (C.patchRamp_symbol right)
      ((C.minorRelative_symbol right).weight_mono C.switchWeight_le_one))

theorem patchProfile_error_symbol (C : NativeModeChain M) (right : Bool) :
    WeightedSymbol (C.patchTube right) C.switchWeight
      (fun n z => C.patchProfile right n z-C.majorUnit right n z) := by
  have hU := C.patchTube_open right
  refine WeightedSymbol.congr (WeightedSymbol.smul_left hU (fun n => (C.switchWeight_pos n).le)
    (C.patchRamp_symbol right) (C.minorRelative_symbol right)) hU ?_
  intro n z _hz
  unfold patchProfile
  ring

theorem majorUnit_bounded (C : NativeModeChain M) (right : Bool) (n : ℕ) (z : Vec3) :
    |C.majorUnit right n z|≤1 := by
  unfold majorUnit NativeExactMode.unitWave nativeWave
  exact (Complex.abs_re_le_norm _).trans_eq ((C.aligned (majorIndex right n)).unitWave_norm_phase z)

theorem real_scaled_wave (m : Fin 2→ℤ) (f : ℝ→ℂ) (A : ℝ→ℝ) (z : Vec3) (hA : A (z 0)≠0) :
    A (z 0)*nativeWave m (fun r => f r/(A r:ℂ)) z=nativeWave m f z := by
  unfold nativeWave
  have h : (A (z 0):ℂ)*(f (z 0)/(A (z 0):ℂ)*phaseFactor m z)=f (z 0)*phaseFactor m z := by
    field_simp [Complex.ofReal_ne_zero.mpr hA]
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using congrArg Complex.re h

theorem majorAmplitude_mul_unit (C : NativeModeChain M) (right : Bool) (n : ℕ) (z : Vec3) :
    C.majorAmplitude right n z*C.majorUnit right n z=(C.aligned (majorIndex right n)).wave z := by
  unfold majorUnit NativeExactMode.unitWave NativeExactMode.unitRadial NativeExactMode.unitPhase
  exact real_scaled_wave (C.m (majorIndex right n))
    (fun r => (C.aligned (majorIndex right n)).f (-Real.log r))
    (fun r => ‖(C.aligned (majorIndex right n)).f (-Real.log r)‖) z
    (C.majorAmplitude_pos right n z).ne'

theorem majorAmplitude_mul_relative (C : NativeModeChain M) (right : Bool) (n : ℕ) (z : Vec3) :
    C.majorAmplitude right n z*C.minorRelative right n z=(C.aligned (minorIndex right n)).wave z := by
  unfold minorRelative
  exact real_scaled_wave (C.m (minorIndex right n))
    (fun r => (C.aligned (minorIndex right n)).f (-Real.log r))
    (fun r => ‖(C.aligned (majorIndex right n)).f (-Real.log r)‖) z
    (C.majorAmplitude_pos right n z).ne'

theorem patchProfile_product (C : NativeModeChain M) (right : Bool) (n : ℕ) {z : Vec3}
    (hz : z∈C.patchTube right n) :
    C.majorAmplitude right n z*C.patchProfile right n z=C.switchSum z := by
  unfold patchProfile
  rw [mul_add,show C.majorAmplitude right n z*(C.patchRamp right n z*C.minorRelative right n z)=
    C.patchRamp right n z*(C.majorAmplitude right n z*C.minorRelative right n z) by ring,
    C.majorAmplitude_mul_unit,C.majorAmplitude_mul_relative]
  have ht := hz.1
  cases right
  · change C.t n-C.h< -Real.log (z 0) ∧ -Real.log (z 0)<C.t n-C.h/4 at ht
    exact (C.switchSum_eq_left n ⟨ht.1,by linarith [ht.2,C.h_pos]⟩).symm
  · change C.t n+C.h/4< -Real.log (z 0) ∧ -Real.log (z 0)<C.t n+C.h at ht
    rw [C.switchSum_eq_right n ⟨by linarith [ht.1,C.h_pos],ht.2⟩]
    change (C.aligned (n+1)).wave z+C.rightRamp n (-Real.log (z 0))*(C.aligned n).wave z=_
    ring

end NativeModeChain

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
