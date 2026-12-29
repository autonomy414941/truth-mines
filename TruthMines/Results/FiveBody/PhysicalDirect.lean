module

public import TruthMines.Results.FiveBody.PhysicalVolumes
public import TruthMines.Results.FiveBody.DoubleBinary

/-!
# Direct costs with full phase coordinates

Both the angular shift and the kinetic window are deduced from conserved
quantities of the physical state.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange

set_option synthInstance.maxSize 4096

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (h : Grouping) (e : Arrangement)

def directJacobi :=
  (jacobi hm p h e).trans ((LinearEquiv.refl ℝ PairPhase).prodCongr directOrder)

def physicalTest (V Q R H r N E : ℝ) (s : FullPhase ι) (w : PairPhase) (o : Exterior)
    (x z : Space) : Prop :=
  |totalEnergy M s.1 s.2| ≤ E ∧
  ‖totalSpin M s.1 s.2 - spinTerm (labelMasses M hm p).total w‖ ≤ H ∧
  ‖o.1‖ ≤ R ∧ ‖o.2.1.1‖ ≤ Q ∧ ‖o.2.1.2‖ ≤ V ∧ ‖o.2.2‖ ≤ V ∧ ‖x‖ ≤ r ∧ ‖x‖*‖z‖ ≤ N

lemma direct_test {V Q R H r N E : ℝ} (hQ : 0 < Q)
    {s : FullPhase ι} {w : PairPhase} {o : Exterior} {y u x z : Space}
    (hc : directJacobi hm p h e s = (w,(y,u),o,x,z))
    (ht : physicalTest hm p V Q R H r N E s w o x z) :
    directWindow V Q R (H+N) r N (width hm p E)
      (fun a => limitEnergy hm p h e E w a y u) y u o x z := by
  have hh : jacobi hm p h e s = (w,o,(y,u),x,z) :=
    congrArg (fun b : PairPhase × DirectPhase => (b.1,b.2.2.1,b.2.1,b.2.2.2)) hc
  obtain ⟨he,hg,hr,hq,h₁,h₂,h₃,h₄⟩ := ht
  have ha := angular_coordinates hm p h e s
  dsimp only at ha
  rw [hh] at ha
  rw [ha,add_sub_cancel_left] at hg
  exact ⟨⟨hr,hq,h₁,h₂,(norm_spin_le _ _).trans (mul_le_mul hq h₁ (norm_nonneg _) hQ.le),
    direct_tolerance hg h₄⟩,h₃,h₄,
    energy_window hm p h (firstOuter _ _ _) (lastOuter _ _ _) e hh he⟩

set_option maxHeartbeats 600000 in
theorem physical_direct {V Q R H r N E D U : ℝ}
    (hV : 0 ≤ V) (hQ : 0 < Q) (hR : 0 < R) (hH : 0 ≤ H)
    (hr : 0 < r) (hN : 0 ≤ N) (hE : 0 ≤ E) (hD : 0 ≤ D) (hU : 0 ≤ U)
    {Z : Set PairPhase} (hZ : MeasurableSet Z) {s : Set (FullPhase ι)} (hs : MeasurableSet s)
    (hz : ∀ a ∈ s, (directJacobi hm p h e a).1 ∈ Z)
    (ht : ∀ a ∈ s, ∀ w y u o x z, directJacobi hm p h e a = (w,(y,u),o,x,z) →
      ‖y‖ ≤ D ∧ ‖u‖ ≤ U ∧ physicalTest hm p V Q R H r N E a w o x z) :
    volume s ≤ jacobian (directJacobi hm p h e) * volume Z *
      ENNReal.ofReal (64*D^3*U^3*directFactor V Q R (H+N) r N (width hm p E)) := by
  let j := directJacobi hm p h e
  apply slice_volume j hZ hs hz
  intro w _
  refine direct_volume hV hQ hR (add_nonneg hH hN) hr hN (width_nonneg hm p hE) hD hU
    (measurable_fiber j hs w) (fun y u a => limitEnergy hm p h e E w a y u) ?_
  intro y u o x z ha
  have hc := j.apply_symm_apply (w,(y,u),o,x,z)
  obtain ⟨hy,hu,he⟩ := ht _ ha _ _ _ _ _ _ hc
  exact ⟨hy,hu,direct_test hm p h e hQ hc he⟩

end PhaseChange
end TruthMines.FiveBody
