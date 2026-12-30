/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKRadialBound5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryBoostFrame5

@[expose] public noncomputable section

open Finset Matrix Set
open scoped ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive

/-- The true IK radial derivative of the actual affine defining
function is exactly one; hence the radial weight term is bounded. -/
theorem nativeIKRadialRate_eq_one5 (S : CompactT2HorizonShell3) {x : Vec5}
    (hx : x∈S.collarDomain5) :
    nativeIKRadialRate5 S.radialDir5 (fun z=>S.r_fn (proj4 z)) x=1 :=
  radialDeriv5_r_fn S hx

/-- All three physically weighted radial background coefficients are
uniformly bounded in the true co-rotating stationary boost frame.
No uniform bound on the singular Jacobian is assumed. -/
theorem nativeStationaryBoost_uniform_radial5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hAs : ContDiffOn ℝ ∞ A S.collarDomain5) (hBs : ∀ i,ContDiffOn ℝ ∞ (B i) S.collarDomain5)
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z) :
    ∃ δ C : ℝ,0<δ ∧ 1≤C ∧ ∀ x∈S.collarDomain5,x 0=0→
      0 < |S.r_fn (proj4 x)| → |S.r_fn (proj4 x)| ≤ δ →
      let M:=nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x
      let G:=stationaryChartMetric5 Ω₁ Ω₂ g
      let r:=S.r_fn (proj4 x)
      M.det≠0 ∧
      (∀ k i,|r*frameTensor M (nativeRadialTensor5 S x) k i|≤C) ∧
      (∀ k i,|r*frameTensor M (nativeRadialDerivTensor5 S G x) k i|≤C) ∧
      (∀ k i,|r*frameTensor M (nativeRadialDeriv2Tensor5 S G x) k i|≤C) := by
  obtain ⟨δ,C,hδ,hC,hb⟩ := nativeBoost_uniform_radial5 D hAs hBs hA hB
  refine ⟨δ,max C 1,hδ,le_max_right _ _,fun x hx ht hr hδx=>?_⟩
  let F:=stationaryChart5 Ω₁ Ω₂
  let G:=stationaryChartMetric5 Ω₁ Ω₂ g
  let J:=jacobianMat5 F x
  let M:=nativeBoostFrameMatrix5 S g x
  let N:=nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x
  have hId : F x=x := by
    unfold F stationaryChart5
    rw [ht,zero_mul,zero_mul,rotT2_4_zero,←ht,embed4_5_proj4]
  obtain ⟨hdM,hL,hdL,hddL⟩ := hb x hx ht hr hδx
  have hdM' : M.det≠0 := hdM
  have hJN : J*N=M := by
    have he:=nativeStationaryBoost_intertwines5 D hx
    change J*N=nativeBoostFrameMatrix5 S g (F x) at he
    rwa [hId] at he
  have hdN : N.det≠0 := by
    have he := congrArg Matrix.det hJN
    rw [Matrix.det_mul] at he
    exact (mul_ne_zero_iff.mp (he.trans_ne hdM')).2
  have hdNi : N⁻¹.det≠0 := by
    rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv']
    exact inv_ne_zero hdN
  have hJ : J=M*N⁻¹ := by
    rw [←hJN,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdN),Matrix.mul_one]
  have hG := stationaryChartMetric5_vacuum D.vacuum Ω₁ Ω₂
  obtain ⟨hI₀,hI₁,hI₂⟩ := nativeRadialTensor_intertwines5 S D.vacuum
    (stationaryChart5_smooth Ω₁ Ω₂).contDiffOn (stationaryChart5_maps S Ω₁ Ω₂)
    hG.smooth (fun z hz=>(hG.lorentzian z hz).det_neg.ne) 1
    (fun z hz=>by simpa using stationaryChart5_push_radial S Ω₁ Ω₂ hz) hx
  change (∀ k i,vectorPush (fun a b=>J a b) (nativeRadialTensor5 S x) k i =
    lowerPull (fun a b=>J a b) (fun s j=>1*nativeRadialTensor5 S (F x) s j) k i) at hI₀
  change (∀ k i,vectorPush (fun a b=>J a b) (nativeRadialDerivTensor5 S G x) k i =
    lowerPull (fun a b=>J a b) (fun s j=>1*nativeRadialDerivTensor5 S g (F x) s j) k i) at hI₁
  change (∀ k i,vectorPush (fun a b=>J a b) (nativeRadialDeriv2Tensor5 S G x) k i =
    lowerPull (fun a b=>J a b) (fun s j=>1*nativeRadialDeriv2Tensor5 S g (F x) s j) k i) at hI₂
  simp only [hId,one_mul] at hI₀ hI₁ hI₂
  have htransfer {n : ℕ} (T U : IKTensor5 n)
      (he : ∀ k i,vectorPush (fun a b=>J a b) T k i =
        lowerPull (fun a b=>J a b) U k i) :
      frameTensor M U=frameTensor N T := by
    rw [frameTensor_transfer M N⁻¹ J T U hdM' hdNi hJ
      (funext fun k=>funext (he k)),Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdN)]
    unfold frameTensor mixedPull
    exact (vectorPush_lowerPull_comm N⁻¹ N T).symm
  have he₀ := htransfer (nativeRadialTensor5 S x) (nativeRadialTensor5 S x) hI₀
  have he₁ := htransfer (nativeRadialDerivTensor5 S G x) (nativeRadialDerivTensor5 S g x) hI₁
  have he₂ := htransfer (nativeRadialDeriv2Tensor5 S G x) (nativeRadialDeriv2Tensor5 S g x) hI₂
  refine ⟨hdN,fun k i=>?_,fun k i=>?_,fun k i=>?_⟩
  · rw [←he₀]
    exact (hL k i).trans (le_max_left _ _)
  · rw [←he₁]
    exact (hdL k i).trans (le_max_left _ _)
  · rw [←he₂]
    exact (hddL k i).trans (le_max_left _ _)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
