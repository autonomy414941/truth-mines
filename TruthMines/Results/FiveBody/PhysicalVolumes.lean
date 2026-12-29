module

public import TruthMines.Results.FiveBody.PhaseSlices

/-!
# Incoming-slab estimates in the original thirty variables

The energy and angular constraints here refer to the physical state.
Within each exterior fiber the aiming test, when used, must have a
fixed line. All constants for coordinate conversion are scale independent.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real

set_option synthInstance.maxSize 4096

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (h : Grouping) (e : Arrangement)

def limitEnergy (E : ℝ) (w : PairPhase) :=
  let m := labelMasses M hm p
  energyStart m h (firstOuter m h e) (lastOuter m h e) e w E

def width (E : ℝ) := 4 * (labelMasses M hm p).pair.μ * E

omit [Fintype ι] in
lemma width_nonneg {E : ℝ} (he : 0 ≤ E) : 0 ≤ width hm p E := by
  have := (labelMasses M hm p).pair.μ_pos
  unfold width
  positivity

lemma inner_test {s : FullPhase ι} {w : PairPhase} {o : Exterior} {y u x z : Space}
    {E r N L : ℝ} (hc : jacobi hm p h e s = (w,o,(y,u),x,z))
    (he : |totalEnergy M s.1 s.2| ≤ E) (hr : ‖x‖ ≤ r) (hn : ‖x‖*‖z‖ ≤ N)
    (hl : ‖spin x z + spin y u‖ ≤ L) :
    internalWindow r N L (width hm p E) (limitEnergy hm p h e E w o y u) y u x z :=
  ⟨hr,hn,hl,energy_window hm p h (firstOuter _ _ _) (lastOuter _ _ _) e hc he⟩

lemma outer_test {s : FullPhase ι} {w : PairPhase} {o : Exterior} {y u x z : Space}
    {H L : ℝ} (hc : jacobi hm p h e s = (w,o,(y,u),x,z))
    (he : ‖totalSpin M s.1 s.2 - spinTerm (labelMasses M hm p).total w‖ ≤ H)
    (hl : ‖spin x z + spin y u‖ ≤ L) : ‖outerSpin o - 0‖ ≤ H + L := by
  have ha := angular_coordinates hm p h e s
  dsimp only at ha
  rw [hc] at ha
  rw [ha,add_sub_cancel_left] at he
  exact spin_tolerance he hl

def jacFactor (Z : Set PairPhase) := jacobian (jacobi hm p h e) * volume Z

set_option maxHeartbeats 600000 in
theorem physical_incoming {V Q R B H r N L E D U : ℝ}
    (hV : 0 ≤ V) (hQ : 0 < Q) (hR : 0 < R) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hr : 0 < r) (hN : 0 ≤ N) (hL : 0 ≤ L) (hE : 0 ≤ E) (hD : 0 < D) (hU : 0 ≤ U)
    {Z : Set PairPhase} (hZ : MeasurableSet Z) {s : Set (FullPhase ι)} (hs : MeasurableSet s)
    (hz : ∀ a ∈ s, (jacobi hm p h e a).1 ∈ Z)
    (ht : ∀ a ∈ s, ∀ w o y u x z, jacobi hm p h e a = (w,o,(y,u),x,z) →
      |totalEnergy M a.1 a.2| ≤ E ∧
      ‖totalSpin M a.1 a.2 - spinTerm (labelMasses M hm p).total w‖ ≤ H ∧
      ‖o.1‖ ≤ R ∧ ‖o.2.1.1‖ ≤ Q ∧ ‖o.2.1.2‖ ≤ V ∧ ‖o.2.2‖ ≤ V ∧
      ‖spin o.2.1.1 o.2.1.2‖ ≤ B ∧ D/2 ≤ ‖y‖ ∧ ‖y‖ ≤ D ∧ ‖u‖ ≤ U ∧
      ‖x‖ ≤ r ∧ ‖x‖*‖z‖ ≤ N ∧ ‖spin x z + spin y u‖ ≤ L) :
    volume s ≤ jacFactor hm p h e Z *
      ENNReal.ofReal (524288 * V^2 * (H+L)^3 * B * Q * R *
        (256*D*U*(L+N)^2 * (64 * min N L * width hm p E * π * r^2))) := by
  let j := jacobi hm p h e
  apply slice_volume j hZ hs hz
  intro w _
  refine incoming_volume hV hQ hR hB (add_nonneg hH hL) hr hN hL
    (width_nonneg hm p hE) hD hU (measurable_fiber j hs w) (limitEnergy hm p h e E w) ?_ ?_
  · rintro o ⟨⟨y,u⟩,x,z⟩ ha
    have hc := j.apply_symm_apply (w,o,(y,u),x,z)
    obtain ⟨_,hg,h₁,h₂,h₃,h₄,h₅,_,_,_,_,_,hl⟩ := ht _ ha _ _ _ _ _ _ hc
    exact ⟨h₁,h₂,h₃,h₄,h₅,outer_test hm p h e hc hg hl⟩
  · intro o y u x z ha
    have hc := j.apply_symm_apply (w,o,(y,u),x,z)
    obtain ⟨he,_,_,_,_,_,_,h₁,h₂,h₃,h₄,h₅,hl⟩ := ht _ ha _ _ _ _ _ _ hc
    exact ⟨h₁,h₂,h₃,inner_test hm p h e hc he h₄ h₅ hl⟩

end PhaseChange
end TruthMines.FiveBody
