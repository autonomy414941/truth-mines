module

public import TruthMines.Results.FiveBody.PhysicalVolumes
public import TruthMines.Results.FiveBody.Aiming

/-!
# The aiming alternative in the original thirty variables
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace PhaseChange
open Real NormedSpace

set_option synthInstance.maxSize 4096

variable {ι : Type*} [Fintype ι] {M : ι → ℝ} (hm : ∀ i, 0 < M i)
    (p : Fin 5 ≃ ι) (h : Grouping) (e : Arrangement)

set_option maxHeartbeats 600000 in
theorem physical_aimed {V Q R H r N L E D U J lam : ℝ}
    (hV : 0 ≤ V) (hQ : 0 < Q) (hR : 0 < R) (hH : 0 ≤ H)
    (hr : 0 < r) (hN : 0 ≤ N) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hD : 0 ≤ D) (hU : 0 < U) (hJ : 0 ≤ J)
    {Z : Set PairPhase} (hZ : MeasurableSet Z) {s : Set (FullPhase ι)} (hs : MeasurableSet s)
    (hz : ∀ a ∈ s, (jacobi hm p h e a).1 ∈ Z) (X W : Exterior → Space)
    (ht : ∀ a ∈ s, ∀ w o y u x z, jacobi hm p h e a = (w,o,(y,u),x,z) →
      |totalEnergy M a.1 a.2| ≤ E ∧
      ‖totalSpin M a.1 a.2 - spinTerm (labelMasses M hm p).total w‖ ≤ H ∧
      ‖o.1‖ ≤ R ∧ ‖o.2.1.1‖ ≤ Q ∧ ‖o.2.1.2‖ ≤ V ∧ ‖o.2.2‖ ≤ V ∧
      X o ≠ 0 ∧ aimed (X o) (W o) u lam J ∧ y ≠ 0 ∧ ‖y‖ ≤ D ∧ U/2 ≤ ‖u‖ ∧ ‖u‖ ≤ U ∧
      ‖x‖ ≤ r ∧ ‖x‖*‖z‖ ≤ N ∧ ‖spin x z + spin y u‖ ≤ L) :
    volume s ≤ jacFactor hm p h e Z *
      ENNReal.ofReal (524288 * V^3 * (H+L)^3 * Q^2 * R *
        (256*D*(L+N)^2*J^2/U * (64 * min N L * width hm p E * π * r^2))) := by
  let j := jacobi hm p h e
  apply slice_volume j hZ hs hz
  intro w _
  refine aimed_incoming_volume hV hQ hR (add_nonneg hH hL) hr hN hL
    (width_nonneg hm p hE) hD hU hJ (measurable_fiber j hs w) (limitEnergy hm p h e E w) ?_ ?_
  · rintro o ⟨⟨y,u⟩,x,z⟩ ha
    have hc := j.apply_symm_apply (w,o,(y,u),x,z)
    obtain ⟨_,hg,h₁,h₂,h₃,h₄,_,_,_,_,_,_,_,_,hl⟩ := ht _ ha _ _ _ _ _ _ hc
    exact ⟨h₁,h₂,h₃,h₄,(norm_spin_le _ _).trans (mul_le_mul h₂ h₃ (norm_nonneg _) hQ.le),
      outer_test hm p h e hc hg hl⟩
  · intro o
    by_cases hX : X o = 0
    · obtain ⟨v,hv⟩ := exists_ne (0 : Space)
      refine ⟨normalize v,0,norm_normalize_eq_one_iff.mpr hv,?_⟩
      intro y u x z ha
      have hc := j.apply_symm_apply (w,o,(y,u),x,z)
      obtain ⟨_,_,_,_,_,_,hn,_⟩ := ht _ ha _ _ _ _ _ _ hc
      exact (hn hX).elim
    · refine ⟨normalize (X o),spin (normalize (X o)) ((-lam⁻¹) • W o),
        norm_normalize_eq_one_iff.mpr hX,?_⟩
      intro y u x z ha
      have hc := j.apply_symm_apply (w,o,(y,u),x,z)
      obtain ⟨he,_,_,_,_,_,_,htube,h₁,h₂,h₃,h₄,h₅,h₆,hl⟩ := ht _ ha _ _ _ _ _ _ hc
      exact ⟨h₁,h₂,h₃,h₄,htube,inner_test hm p h e hc he h₅ h₆ hl⟩

end PhaseChange
end TruthMines.FiveBody
