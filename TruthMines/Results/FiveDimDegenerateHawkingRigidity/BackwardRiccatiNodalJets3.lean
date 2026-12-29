/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiResidual3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace BackwardRiccati

/-- Compose a globally smooth scalar function with a moderate symbol
whose values remain in a fixed bounded interval. -/
theorem bounded_symbol_comp {U : ℕ→Set Vec3} {f : ℕ→Vec3→ℝ} {R : ℝ}
    (hU : ∀ n, IsOpen (U n)) (hf : SmoothSymbol U f)
    (hb : ∀ n z, z∈U n → |f n z|≤R) (g : ℝ→ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : SmoothSymbol U (fun n z => g (f n z)) := by
  let V := fun _ : ℕ => Ioo (-R-1) (R+1)
  have hV : ∀ n, IsOpen (V n) := fun _ => isOpen_Ioo
  have hG := SmoothSymbol.fixed_on_compact hV isCompact_Icc (fun _ _ hx => ⟨hx.1.le,hx.2.le⟩)
    g (fun _ _ => hg.contDiffAt)
  exact SmoothSymbol.comp hU hV hG hf (fun n z hz =>
    ⟨by linarith [(abs_le.mp (hb n z hz)).1],by linarith [(abs_le.mp (hb n z hz)).2]⟩)

namespace NativeModeChain
variable {M : DegenerateHorizonModelOpData}

def latePatchBand (C : NativeModeChain M) (right : Bool) (N n : ℕ) : Set ℝ :=
  if N≤n then C.patchBand right n else ∅

def latePatchTube (C : NativeModeChain M) (right : Bool) (N : ℕ) : ℕ→Set Vec3 :=
  nativeTube (C.latePatchBand right N)

theorem latePatchBand_open (C : NativeModeChain M) (right : Bool) (N n : ℕ) :
    IsOpen (C.latePatchBand right N n) := by
  unfold latePatchBand
  split <;> simp [C.patchBand_open]

theorem latePatchBand_sub (C : NativeModeChain M) (right : Bool) (N n : ℕ) :
    C.latePatchBand right N n⊆C.patchBand right n := by
  unfold latePatchBand
  split <;> simp

theorem latePatchTube_open (C : NativeModeChain M) (right : Bool) (N n : ℕ) :
    IsOpen (C.latePatchTube right N n) := nativeTube_open (C.latePatchBand_open right N) n

theorem latePatchTube_mem (C : NativeModeChain M) (right : Bool) (N n : ℕ) {z : Vec3}
    (hz : z∈C.latePatchTube right N n) : N≤n ∧ z∈C.patchTube right n := by
  have hn : N≤n := by
    by_contra h
    have ht := hz.1
    simp [latePatchBand,h] at ht
  exact ⟨hn,C.latePatchBand_sub right N n hz.1,hz.2⟩

def patchH (C : NativeModeChain M) (right : Bool) (n : ℕ) : Vec3→ℝ :=
  nodalH M (C.majorAmplitude right n) (C.patchProfile right n)

def patchU (C : NativeModeChain M) (right : Bool) (n : ℕ) : Vec3→ℝ :=
  nodalU M (C.majorAmplitude right n) (C.patchProfile right n)

def patchW (C : NativeModeChain M) (right : Bool) (n : ℕ) : Vec3→ℝ :=
  nodalW M (C.majorAmplitude right n) (C.patchProfile right n)

def patchPrincipal (C : NativeModeChain M) (right : Bool) (n : ℕ) : Vec3→ℝ :=
  M.carreDuChamp (C.patchProfile right n) (C.patchProfile right n)

def GoodPatch (C : NativeModeChain M) (right : Bool) (N : ℕ) : Prop :=
  ∀ n≥N, ∀ z∈C.patchTube right n,
    |C.patchProfile right n z|≤2 ∧ |C.residualRatio right n z|≤1 ∧
    (|C.patchProfile right n z|≤5/8 → 1≤C.patchPrincipal right n z)

theorem patchGood_exists (C : NativeModeChain M) (right : Bool) : ∃ N, C.GoodPatch right N :=
  C.patch_eventually_good right

theorem patchGood_exact (C : NativeModeChain M) (right : Bool) {N : ℕ} (hG : C.GoodPatch right N) (n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (C.patchU right n) (C.latePatchTube right N n) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (C.patchW right n) (C.latePatchTube right N n) ∧
    (∀ z∈C.latePatchTube right N n,
      M.applyP0 (C.patchU right n) z+C.patchW right n z*C.patchU right n z=0) ∧
    (∀ z∈C.latePatchTube right N n, 3/4≤1+C.patchH right n z*C.patchProfile right n z) := by
  let U := C.latePatchTube right N n
  have hps : U⊆C.patchTube right n := fun _ hz => (C.latePatchTube_mem right N n hz).2
  apply native_nodal_patch M (C.latePatchTube_open right N n)
    (fun z hz => (C.capRadius_native
      ⟨(C.tube_radial_small (C.patchBand_sub right) n (hps hz)).1.le,
        (C.tube_radial_small (C.patchBand_sub right) n (hps hz)).2.le⟩).1)
    ((C.majorAmplitude_smooth right n).mono hps) (((C.patchProfile_symbol right).1 n).mono hps)
    (fun z _ => C.majorAmplitude_pos right n z)
  · intro z hz hn
    have h := (hG n (C.latePatchTube_mem right N n hz).1 z (hps hz)).2.2
      (hn.trans (by norm_num))
    exact zero_lt_one.trans_le h
  · intro z hz hn
    rw [C.patch_profile_residual right n (hps hz),abs_mul,abs_of_pos (C.majorAmplitude_pos right n z)]
    have h := hG n (C.latePatchTube_mem right N n hz).1 z (hps hz)
    exact mul_le_mul_of_nonneg_left (h.2.1.trans (h.2.2 (hn.trans (by norm_num))))
      (C.majorAmplitude_pos right n z).le

theorem patchH_small_symbol (C : NativeModeChain M) (right : Bool) {N : ℕ}
    (hG : C.GoodPatch right N) :
    WeightedSymbol (C.latePatchTube right N) C.switchWeight (C.patchH right) := by
  let U := C.latePatchTube right N
  let F := C.patchProfile right
  let P := C.patchPrincipal right
  have hU := C.latePatchTube_open right N
  have hsub : ∀ n, U n⊆C.patchTube right n := fun n _ hz => (C.latePatchTube_mem right N n hz).2
  have hF : SmoothSymbol U F := (C.patchProfile_symbol right).restrict hsub
  have hP : SmoothSymbol U P := by
    have h := C.tube_carre_symbol (C.patchBand_open right) (C.patchBand_sub right)
      (fun _ => zero_le_one) (fun _ => zero_le_one) (C.patchProfile_symbol right) (C.patchProfile_symbol right)
    have h' : WeightedSymbol (nativeTube (C.patchBand right)) (fun _ => 1)
        (fun n => M.carreDuChamp (C.patchProfile right n) (C.patchProfile right n)) := by
      simpa only [one_mul] using h
    exact h'.restrict hsub
  have hR := (C.residualRatio_symbol right).restrict hsub
  let V := fun n => {z∈U n | |F n z|<5/8}
  have hV : ∀ n, IsOpen (V n) := by
    intro n
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have h := ((hF.1 n).contDiffAt ((hU n).mem_nhds hz.1)).continuousAt.abs
    exact inter_mem ((hU n).mem_nhds hz.1) (h.preimage_mem_nhds (Iio_mem_nhds hz.2))
  have hVU : ∀ n, V n⊆U n := fun _ _ hz => hz.1
  have hPpos (n : ℕ) (z : Vec3) (hz : z∈V n) : 1≤P n z :=
    (hG n (C.latePatchTube_mem right N n hz.1).1 z (hsub n hz.1)).2.2 hz.2.le
  have hInv := SmoothSymbol.inv hV (hP.restrict hVU) (fun n z hz => zero_lt_one.trans_le (hPpos n z hz))
    (B := 1) (P := 1) le_rfl le_rfl (fun n z hz => by
      simpa only [one_pow,mul_one] using inv_le_one_of_one_le₀ (hPpos n z hz))
  have hcut := bounded_symbol_comp hV (hF.restrict hVU)
    (fun n z hz => (hG n (C.latePatchTube_mem right N n hz.1).1 z (hsub n hz.1)).1)
    nodalCut nodalCut_smooth
  have hw n := (C.switchWeight_pos n).le
  have hQ := WeightedSymbol.neg (WeightedSymbol.smul_left hV hw hcut (hR.restrict hVU))
  have hQ' := WeightedSymbol.smul_right hV hw hQ
    (SmoothSymbol.mul hV (SmoothSymbol.fixed (1/2:ℝ)) hInv)
  have hH : WeightedSymbol V C.switchWeight (C.patchH right) := by
    refine WeightedSymbol.congr hQ' hV ?_
    intro n z hz
    unfold patchH nodalH
    rw [C.patch_profile_residual right n (hsub n hz.1)]
    have hA := (C.majorAmplitude_pos right n z).ne'
    have hp : P n z≠0 := (zero_lt_one.trans_le (hPpos n z hz)).ne'
    change -(nodalCut (F n z)*C.residualRatio right n z)*(1/2*(P n z)⁻¹)=
      -(nodalCut (F n z)*(C.majorAmplitude right n z*C.residualRatio right n z))/
        (2*C.majorAmplitude right n z*P n z)
    field_simp [hA,hp]
  have hout (n : ℕ) {z : Vec3} (hz : z∈U n) (hout : 1/2 < |F n z|) :
      C.patchH right n=ᶠ[𝓝 z]fun _ => 0 := by
    have hc := ((hF.1 n).contDiffAt ((hU n).mem_nhds hz)).continuousAt.abs
    filter_upwards [hc.preimage_mem_nhds (Ioi_mem_nhds hout)] with y hy
    have hzero : nodalCut (C.patchProfile right n y)=0 := nodalCut_zero
      (show 1/2≤|F n y| from hy.le)
    change nodalH M (C.majorAmplitude right n) (C.patchProfile right n) y=0
    simp [nodalH,hzero]
  refine ⟨?_,?_⟩
  · intro n z hz
    by_cases hn : |F n z|<5/8
    · exact ((hH.1 n).contDiffAt ((hV n).mem_nhds ⟨hz,hn⟩)).contDiffWithinAt
    · exact ((contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        (hout n hz (by linarith [le_of_not_gt hn]))).contDiffWithinAt
  · intro k
    obtain ⟨B,Q,hB,hQ,hbound⟩ := hH.2 k
    refine ⟨B,Q,hB,hQ,?_⟩
    intro n z hz j hj
    by_cases hn : |F n z|<5/8
    · exact hbound n z ⟨hz,hn⟩ j hj
    · rw [((hout n hz (by linarith [le_of_not_gt hn])).iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
      rw [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
      exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (hw n)

end NativeModeChain

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
