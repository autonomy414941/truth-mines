module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinaryCumulantElimination

/-! # Small positive surplus in the native nullity elimination

The generic high-surplus prefactor cannot simply be extrapolated to
surplus one. The true component bounds instead force one binary
degree of freedom and one component throughout surplus zero to three.
-/

@[expose] public section

noncomputable section
open Finset Module
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.BinarySupport

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L : Fin 4 → ℕ} [∀ i,NeZero (L i)]

/-- If the total actual surplus is at most three, a nonzero fundamental
cumulant on a nonempty even support has exactly one component and
one binary degree of freedom. -/
theorem smallSurplus_nullity (A : Finset (Plaquette4D L)) (hL : ∀ i,4≤L i)
    (hA : (1 : A → F₂) ∈ binaryKernel A) (hAn : A.Nonempty) (β : ℝ)
    (hne : fundamentalCumulant β A ≠ 0) (hsmall : singularitySurplus A≤3) :
    finrank F₂ (binaryKernel A)=1 ∧ Fintype.card (MatroidComponents A hA)=1 := by
  classical
  obtain ⟨hc,hkc,hcut,hinside,hde⟩ := actual_nullity_parameters A hL hA hAn β hne
  have hc1 : Fintype.card (MatroidComponents A hA)=1 := by
    rcases hcut with h | h
    · exact h
    · omega
  have hk : finrank F₂ (binaryKernel A)=Fintype.card (MatroidComponents A hA) := by
    rw [finrank_binaryKernel_eq_sum A hA]
    have hconst (c : MatroidComponents A hA) :
        finrank F₂ (componentKernel (binaryKernel A) hA c)=1 := by
      have hp := componentKernel_finrank_pos (binaryKernel A) hA c
      by_contra hn
      have hd := (component_nullity_bound A hL hA c (by omega)).1
      have hle : singularitySurplus (matroidPart A hA c) ≤ internalSurplus A hA := by
        exact single_le_sum (fun (d : MatroidComponents A hA) _ => Nat.zero_le
          (singularitySurplus (matroidPart A hA d))) (mem_univ c)
      omega
    simp [hconst]
  exact ⟨hk.trans hc1,hc1⟩

open SU2WilsonBessel

/-- The genuine small-surplus numerical deduction from the independent
coefficient bound. It never uses the invalid high-surplus prefactor
at surplus one. -/
theorem fundamental_small_surplus_of_all_nullity_bound (A : Finset (Plaquette4D L))
    (hL : ∀ i,4≤L i) (hA : (1 : A → F₂) ∈ binaryKernel A)
    (hAn : A.Nonempty) (β : ℝ) (hne : fundamentalCumulant β A ≠ 0)
    (hsmall : singularitySurplus A≤3) {r x : ℝ}
    (hInput : ‖fundamentalCumulant β A‖ ≤
      (2:ℝ)^(finrank F₂ (binaryKernel A)+1)*r^(finrank F₂ (binaryKernel A)-
      Fintype.card (MatroidComponents A hA))*x^(singularitySurplus A)*
      (wilsonNormalizedCoeff 1 β)^A.card) :
    ‖fundamentalCumulant β A‖ ≤ 4*x^(singularitySurplus A)*(wilsonNormalizedCoeff 1 β)^A.card := by
  obtain ⟨hk,hc⟩ := smallSurplus_nullity A hL hA hAn β hne hsmall
  norm_num [hk,hc] at hInput
  exact hInput

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
