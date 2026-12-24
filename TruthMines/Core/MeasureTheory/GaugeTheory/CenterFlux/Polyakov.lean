module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Electric
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockSpin.Holonomy
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Haar

/-!
# Tomboulis–Yaffe's static-quark electric-flux bound

For a pair of actual winding fundamental Polyakov traces on the opposite
reflection planes the adjacent-sheet link change hits one loop once and the
other not at all. The reflected bound is thus an unconditional theorem about
finite four-dimensional pure Wilson theory, not a postulate about line
operators or an assertion of infinite-volume confinement.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux

open SU2WilsonBessel

variable {L : Fin 4 → ℕ}

/-- Fundamental normalized Polyakov trace winding once in direction `d`. -/
noncomputable def windingTrace (d : Fin 4) (x : Site4D L) (U : GaugeConfig 2 L) : ℝ :=
  halfTrace (straightHolonomy U d (L d) x)

theorem continuous_windingTrace (d : Fin 4) (x : Site4D L) :
    Continuous (windingTrace d x) :=
  continuous_halfTrace.comp (continuous_straightHolonomy d (L d) x)

theorem abs_windingTrace_le (d : Fin 4) (x : Site4D L) (U : GaugeConfig 2 L) :
    |windingTrace d x U| ≤ 1 := by
  let a := straightHolonomy U d (L d) x
  have h := abs_re_trace_le_dim_of_mem_unitaryGroup (Matrix.mem_specialUnitaryGroup_iff.mp a.2).1
  change |a.1.trace.re / 2| ≤ 1
  simpa only [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), div_le_one (by norm_num : (0:ℝ)<2),
    Nat.cast_ofNat] using h

private theorem flip_winding_zero [∀ μ, NeZero (L μ)] (d : Fin 4) (x : Site4D L)
    (hx : x 0 = 0) (U : GaugeConfig 2 L) :
    windingTrace d x (flipConfig (seam d (x d)) U) = - windingTrace d x U := by
  have hpos : 0 < L d := NeZero.pos _
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have unchanged : straightHolonomy (flipConfig (seam d (x d)) U) d n (shiftSite x d) =
      straightHolonomy U d n (shiftSite x d) := by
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
      intro H
      apply hc
      simpa using (add_left_cancel (show x d + ((j+1 : ℕ) : ZMod (L d)) = x d + 0 by simpa using H))
    simp [flipConfig, seam, hcoord]
  unfold windingTrace
  rw [hn, straightHolonomy, straightHolonomy, unchanged]
  have hfirst : flipConfig (seam d (x d)) U (x,d) = flip true (U (x,d)) := by
    simp [flipConfig, seam, hx]
  rw [hfirst]
  unfold halfTrace
  simp [Submonoid.coe_mul]; ring

private theorem flip_winding_away (d : Fin 4) (hd : d ≠ 0) (v : ZMod (L d))
    (x : Site4D L) (hx : x 0 ≠ 0) (U : GaugeConfig 2 L) :
    windingTrace d x (flipConfig (seam d v) U) = windingTrace d x U := by
  apply congrArg halfTrace
  apply straightHolonomy_congr_slots
  intro j _
  simp [flipConfig, seam, shiftSiteN_coord, Ne.symm hd, hx]

theorem winding_support (d : Fin 4) (hd : d ≠ 0) {M : ℕ} (x : Site4D L)
    (hx : (x 0).val ≤ M) (U V : GaugeConfig 2 L)
    (h : ∀ e, IsClosedPosHalfLink M e → U e = V e) :
    windingTrace d x U = windingTrace d x V := by
  apply congrArg halfTrace
  apply straightHolonomy_congr_slots
  intro j _
  exact h _ (by simpa [IsClosedPosHalfLink, hd, shiftSiteN_coord, Ne.symm hd] using hx)

variable [∀ μ, NeZero (L μ)]

private theorem winding_fixed {M : ℕ} (he : L 0 = 2*M) (d : Fin 4) (hd : d ≠ 0)
    (x : Site4D L) (hx : (x 0).val = 0 ∨ (x 0).val = M) (U : GaugeConfig 2 L) :
    windingTrace d x (siteReflectConfig U) = windingTrace d x U := by
  apply congrArg halfTrace
  apply straightHolonomy_congr_slots
  intro j _
  apply siteReflectConfig_eq_self_of_isBoundaryLink he
  exact ⟨hd, by simpa [shiftSiteN_coord, Ne.symm hd] using hx⟩

/-- **Tomboulis–Yaffe (1985), Appendix I, (A1.8)** in squared form:
the two static fundamental charges on opposite planes are controlled by the
odd electric-flux sector. The winding direction and its period are arbitrary,
and the two base sites may have different transverse coordinates. -/
theorem tomboulisYaffe_half_period_sq {M : ℕ} (he : L 0 = 2*M) (β : ℝ)
    (d : Fin 4) (hd : d ≠ 0) (x y : Site4D L) (hx : x 0 = 0) (hy : (y 0).val = M) :
    wilsonExpectation 2 L β (fun U => windingTrace d x U * windingTrace d y U) ^ 2 ≤
      4 * electricFlux β d (x d) := by
  have hm : 0 < M := by have := NeZero.pos (L 0); omega
  have hy' : y 0 ≠ 0 := by intro h; simp [h] at hy; omega
  have hx' : (x 0).val = 0 := by simp [hx]
  apply electricFlux_boundary_sq he β d hd (x d)
    (fun U => windingTrace d x U * windingTrace d y U)
    ((continuous_windingTrace d x).mul (continuous_windingTrace d y))
  · intro U
    rw [abs_mul]
    simpa using mul_le_mul (abs_windingTrace_le d x U) (abs_windingTrace_le d y U)
      (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  · intro U V h
    rw [winding_support d hd x (by omega) U V h, winding_support d hd y (by omega) U V h]
  · intro U
    rw [winding_fixed he d hd x (Or.inl hx') U, winding_fixed he d hd y (Or.inr hy) U]
  · intro U
    rw [flip_winding_zero d x hx U, flip_winding_away d hd (x d) y hy' U, neg_mul]

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux
