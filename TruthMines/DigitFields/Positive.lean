module

public import TruthMines.DigitFields.Edge

/-!
# Positive local rates and transcendence in the residue field

The residues whose entire interval is positive are closed under
addition, multiplication and scaling by the field of rate zero.
They cannot contain one. In particular any nonzero such residue
is transcendental over that field.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitFields

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence LowComplexityNumbers MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open MahlerPeriods.Digits BetaExpansions

variable [Sampling] {w : Place ℚ} {C : ℝ} {r s : Leading}

def Positive (w : Place ℚ) (C : ℝ) (r : Leading) :=
  ∃ L H : ℝ, 0 < L ∧ Edge w C r L H

namespace Positive

theorem add (h : Positive w C r) (g : Positive w C s) : Positive w C (r+s) := by
  obtain ⟨L,H,hL,he⟩ := h
  obtain ⟨L',H',hL',he'⟩ := g
  exact ⟨min L L',max H H',lt_min hL hL',
    (he.widen (min_le_left ..) (le_max_left ..)).add
      (he'.widen (min_le_right ..) (le_max_right ..))⟩

theorem mul (h : Positive w C r) (g : Positive w C s) : Positive w C (r*s) := by
  obtain ⟨L,H,hL,he⟩ := h
  obtain ⟨L',H',hL',he'⟩ := g
  exact ⟨L+L',H+H',add_pos hL hL',he.mul he'⟩

theorem scale (h : Positive w C r) (g : s ∈ basal w C) : Positive w C (r*s) := by
  obtain ⟨L,H,hL,he⟩ := h
  exact ⟨L,H,hL,by simpa using he.mul (show Edge w C s 0 0 from g)⟩

theorem not_one (hC : 0 ≤ C) : ¬Positive w C 1 := by
  rintro ⟨L,H,hL,x,hx,d,u,v,hd,gd,he⟩
  have ht : reduce (1-x) = 0 := by rw [map_sub,map_one,hx,sub_self]
  have hs : Small 0 (1-x.val) := reduce_zero.mp ht
  apply gd.separate he hC (by linarith) hd
  simpa only [add_zero,mul_sub,mul_one] using hd.upper.small_mul hs

theorem transcendental (hC : 0 ≤ C) (h : Positive w C r) (hn : r ≠ 0) :
    Transcendental (basal w C) r := by
  intro ha
  let F := basal w C
  have hm : r⁻¹ ∈ Algebra.adjoin F ({r} : Set Leading) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ha]
    exact IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self F r)
  have he : ∀ s ∈ Algebra.adjoin F ({r} : Set Leading), ∀ z, Positive w C z → Positive w C (z*s) := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem u hu =>
      obtain rfl := Set.mem_singleton_iff.mp hu
      exact fun _ g => g.mul h
    | algebraMap a => exact fun _ g => g.scale a.2
    | add _ _ _ _ ih ih' =>
      intro z g
      rw [mul_add]
      exact (ih z g).add (ih' z g)
    | mul _ _ _ _ ih ih' =>
      intro z g
      rw [← mul_assoc]
      exact ih' _ (ih _ g)
  have hu := he _ hm r h
  rw [mul_inv_cancel₀ hn] at hu
  exact not_one hC hu

end Positive

end TruthMines.DigitFields
