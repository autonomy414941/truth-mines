module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Polyakov
public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Twist

/-!
# Actual center-odd Polyakov expectation

Unlike a seam on one time slice, the full transverse center sheet is closed
on the periodic torus. Its central multiplication preserves product Haar
and every actual plaquette. The winding loop through the sheet changes sign.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.YangMills4DMassGap.PolyakovCeiling

open _root_.MeasureTheory
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The center sign on a complete transverse sheet, including every time slice. -/
def fullCenterSheet (d : Fin 4) (v : ZMod (L d)) (e : Link4D L) : Bool :=
  decide (e.2 = d ∧ e.1 d = v)

omit [∀ μ, NeZero (L μ)] in
theorem fullCenterSheet_boundary (d : Fin 4) (v : ZMod (L d)) (p : Plaquette4D L) :
    boundarySign (fullCenterSheet d v) p = false := by
  rcases p with ⟨⟨x, μ, ν⟩, hp⟩
  have hne : μ ≠ ν := ne_of_lt hp
  by_cases hm : μ = d
  · subst μ
    simp [boundarySign, fullCenterSheet, hne, Ne.symm hne, shiftSite]
  · by_cases hn : ν = d
    · subst ν
      simp [boundarySign, fullCenterSheet, hm, Ne.symm hm, shiftSite]
    · simp [boundarySign, fullCenterSheet, hm, hn]

theorem windingTrace_fullCenterSheet (d : Fin 4) (x : Site4D L) (U : GaugeConfig 2 L) :
    windingTrace d x (flipConfig (fullCenterSheet d (x d)) U) = - windingTrace d x U := by
  have hpos : 0 < L d := NeZero.pos _
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have unchanged : straightHolonomy (flipConfig (fullCenterSheet d (x d)) U) d n
      (shiftSite x d) = straightHolonomy U d n (shiftSite x d) := by
    apply straightHolonomy_congr_slots
    intro j hj
    have hj' : j + 1 < L d := by omega
    have hc : ((j + 1 : ℕ) : ZMod (L d)) ≠ 0 := by
      intro he
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt hj', ZMod.val_zero] at hv
      omega
    have hcoord : shiftSiteN (shiftSite x d) d j d ≠ x d := by
      rw [← shiftSiteN_succ, shiftSiteN_coord, ite_eq_left rfl]
      intro h
      apply hc
      simpa using (add_left_cancel
        (show x d + ((j+1 : ℕ) : ZMod (L d)) = x d + 0 by simpa using h))
    simp [flipConfig, fullCenterSheet, hcoord]
  unfold windingTrace
  rw [hn, straightHolonomy, straightHolonomy, unchanged]
  have hfirst : flipConfig (fullCenterSheet d (x d)) U (x,d) = flip true (U (x,d)) := by
    simp [flipConfig, fullCenterSheet]
  rw [hfirst]
  unfold halfTrace
  simp [Submonoid.coe_mul]; ring

/-- Exact center-odd mean zero in every finite periodic Wilson Gibbs law. -/
theorem windingTrace_expectation_zero (β : ℝ) (d : Fin 4) (x : Site4D L) :
    wilsonExpectation 2 L β (windingTrace d x) = 0 := by
  let s := fullCenterSheet d (x d)
  let c : GaugeConfig 2 L := fun e => signElement (s e)
  have hw (U : GaugeConfig 2 L) :
      boltzmannWeight β (flipConfig s U) = boltzmannWeight β U := by
    rw [← twistedWeight_false, twistedWeight_flipConfig]
    simp only [s, fullCenterSheet_boundary, Bool.false_xor, twistedWeight_false]
  have h := integral_mul_left_eq_self (μ := configHaar 2 L)
    (fun U => windingTrace d x U * boltzmannWeight β U) c
  change (∫ U, windingTrace d x (flipConfig s U) * boltzmannWeight β (flipConfig s U)
    ∂configHaar 2 L) = _ at h
  simp only [s, windingTrace_fullCenterSheet, hw, neg_mul, integral_neg] at h
  have hz : (∫ U, windingTrace d x U * boltzmannWeight β U ∂configHaar 2 L) = 0 := by
    linarith
  unfold wilsonExpectation
  rw [hz, zero_div]

end TruthMines.Results.YangMills4DMassGap.PolyakovCeiling
