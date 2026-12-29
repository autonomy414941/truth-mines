/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiTubeJets3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace BackwardRiccati

namespace NativeModeChain
variable {M : DegenerateHorizonModelOpData}

/-- The exact coefficients of the native operator, not a truncation,
have moderate all-order derivative bounds on every physical band. -/
theorem tube_operator_coefficients (C : NativeModeChain M) {V : ℕ→Set ℝ}
    (hV : ∀ n, IsOpen (V n)) (hsub : ∀ n, V n⊆C.timeBand n) :
    SmoothSymbol (nativeTube V) (fun _ z => M.a (z 0)*(z 0)^2) ∧
    SmoothSymbol (nativeTube V) (fun _ z => M.Ω₁+z 0*M.b₁ (z 0)) ∧
    SmoothSymbol (nativeTube V) (fun _ z => M.Ω₂+z 0*M.b₂ (z 0)) ∧
    SmoothSymbol (nativeTube V) (fun _ z => M.c₀ (z 0)*z 0) ∧
    (∀ i j, SmoothSymbol (nativeTube V) (fun _ z => M.γInv (z 0) i j)) := by
  have hU := nativeTube_open hV
  have hR := C.tube_projection_symbol hsub
  have hA := C.tube_radial_coefficient hV hsub M.a
    (fun r hr => M.smooth_a.contDiffAt (isOpen_Ioo.mem_nhds (C.capRadius_native hr).1))
  have hB₁ := C.tube_radial_coefficient hV hsub M.b₁
    (fun r hr => M.smooth_b₁.contDiffAt (isOpen_Ioo.mem_nhds (C.capRadius_native hr).1))
  have hB₂ := C.tube_radial_coefficient hV hsub M.b₂
    (fun r hr => M.smooth_b₂.contDiffAt (isOpen_Ioo.mem_nhds (C.capRadius_native hr).1))
  have hc := C.tube_radial_coefficient hV hsub M.c₀
    (fun r hr => M.smooth_c₀.contDiffAt (isOpen_Ioo.mem_nhds (C.capRadius_native hr).1))
  refine ⟨?_,SmoothSymbol.add hU (SmoothSymbol.fixed M.Ω₁) (SmoothSymbol.mul hU hR hB₁),
    SmoothSymbol.add hU (SmoothSymbol.fixed M.Ω₂) (SmoothSymbol.mul hU hR hB₂),
    SmoothSymbol.mul hU hc hR,?_⟩
  · simpa only [pow_two] using SmoothSymbol.mul hU hA (SmoothSymbol.mul hU hR hR)
  · intro i j
    exact C.tube_radial_coefficient hV hsub _ (fun r hr =>
      (M.smooth_γInv i j).contDiffAt (isOpen_Ioo.mem_nhds (C.capRadius_native hr).1))

theorem tube_applyP0_symbol (C : NativeModeChain M) {V : ℕ→Set ℝ}
    (hV : ∀ n, IsOpen (V n)) (hsub : ∀ n, V n⊆C.timeBand n)
    {f : ℕ→Vec3→ℝ} {w : ℕ→ℝ} (hw : ∀ n, 0≤w n)
    (hf : WeightedSymbol (nativeTube V) w f) :
    WeightedSymbol (nativeTube V) w (fun n => M.applyP0 (f n)) := by
  have hU := nativeTube_open hV
  obtain ⟨hA,hB₁,hB₂,hc,hG⟩ := C.tube_operator_coefficients hV hsub
  have hd (i : Fin 3) := WeightedSymbol.pderiv hU hw hf i
  have hdd (i j : Fin 3) := WeightedSymbol.pderiv hU hw (hd j) i
  have h₀ := WeightedSymbol.smul_left hU hw hA (hdd 0 0)
  have h₁ := WeightedSymbol.smul_left hU hw
    (SmoothSymbol.mul hU (SmoothSymbol.fixed (2:ℝ)) hB₁) (hdd 1 0)
  have h₂ := WeightedSymbol.smul_left hU hw
    (SmoothSymbol.mul hU (SmoothSymbol.fixed (2:ℝ)) hB₂) (hdd 2 0)
  have h₃ := WeightedSymbol.smul_left hU hw hc (hd 0)
  have hsum : WeightedSymbol (nativeTube V) w
      (fun n z => ∑ i : Fin 2, ∑ j : Fin 2, M.γInv (z 0) i j*
        pderiv3 i.succ (pderiv3 j.succ (f n)) z) :=
    WeightedSymbol.sum Finset.univ hU hw fun i _ =>
      WeightedSymbol.sum Finset.univ hU hw fun j _ =>
        WeightedSymbol.smul_left hU hw (hG i j) (hdd i.succ j.succ)
  exact WeightedSymbol.add hU hw
    (WeightedSymbol.add hU hw (WeightedSymbol.add hU hw (WeightedSymbol.add hU hw h₀ h₁) h₂) h₃) hsum

theorem tube_carre_symbol (C : NativeModeChain M) {V : ℕ→Set ℝ}
    (hV : ∀ n, IsOpen (V n)) (hsub : ∀ n, V n⊆C.timeBand n)
    {f g : ℕ→Vec3→ℝ} {w v : ℕ→ℝ} (hw : ∀ n, 0≤w n) (hv : ∀ n, 0≤v n)
    (hf : WeightedSymbol (nativeTube V) w f) (hg : WeightedSymbol (nativeTube V) v g) :
    WeightedSymbol (nativeTube V) (fun n => w n*v n)
      (fun n => M.carreDuChamp (f n) (g n)) := by
  have hU := nativeTube_open hV
  have hwv n := mul_nonneg (hw n) (hv n)
  obtain ⟨hA,hB₁,hB₂,_hc,hG⟩ := C.tube_operator_coefficients hV hsub
  have hd (i : Fin 3) (j : Fin 3) := WeightedSymbol.mul hU hw hv
    (WeightedSymbol.pderiv hU hw hf i) (WeightedSymbol.pderiv hU hv hg j)
  have h₀ := WeightedSymbol.smul_left hU hwv hA (hd 0 0)
  have h₁ := WeightedSymbol.smul_left hU hwv hB₁ (WeightedSymbol.add hU hwv (hd 0 1) (hd 1 0))
  have h₂ := WeightedSymbol.smul_left hU hwv hB₂ (WeightedSymbol.add hU hwv (hd 0 2) (hd 2 0))
  have hsum : WeightedSymbol (nativeTube V) (fun n => w n*v n)
      (fun n z => ∑ i : Fin 2, ∑ j : Fin 2, M.γInv (z 0) i j*
        pderiv3 i.succ (f n) z*pderiv3 j.succ (g n) z) := by
    refine WeightedSymbol.sum Finset.univ hU hwv fun i _ =>
      WeightedSymbol.sum Finset.univ hU hwv fun j _ => ?_
    simpa only [mul_assoc] using WeightedSymbol.smul_left hU hwv (hG i j) (hd i.succ j.succ)
  have h := WeightedSymbol.add hU hwv (WeightedSymbol.add hU hwv (WeightedSymbol.add hU hwv h₀ h₁) h₂) hsum
  refine WeightedSymbol.congr h hU ?_
  intro n z _hz
  unfold DegenerateHorizonModelOpData.carreDuChamp
  simp only [mul_assoc]

end NativeModeChain

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
