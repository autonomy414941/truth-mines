module

public import TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge.ReflectionTensor
public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Polyakov

/-! # Reflection of half-winding temporal lines in the actual even-period Wilson lattice -/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem fixed_boundary {H : ℕ} (he : L 0 = 2*H) (x : Site4D L)
    (hx : (x 0).val = 0 ∨ (x 0).val = H) : siteReflect x = x := by
  funext k
  by_cases hk : k = 0
  · subst k; simpa [siteReflect] using zmod_neg_eq_self_of_val_zero_or_half he hx
  · simp [siteReflect, hk]

theorem boundary_space {H : ℕ} (he : L 0 = 2*H) (U : GaugeConfig 2 L) {d : Fin 4}
    (hd : d ≠ 0) (J : ℕ) (x : Site4D L) (hx : (x 0).val = 0 ∨ (x 0).val = H) :
    straightHolonomy (siteReflectConfig U) d J x = straightHolonomy U d J x := by
  rw [straightHolonomy_siteReflect_space U hd, fixed_boundary he x hx]

theorem halfLine_end {H : ℕ} (he : L 0 = 2*H) (x : Site4D L) (hx : x 0 = 0) :
    ((shiftSiteN x 0 H) 0).val = H := by
  have hp := NeZero.pos (L 0)
  simp [shiftSiteN_coord, hx, ZMod.val_natCast_of_lt (by omega : H < L 0)]

theorem halfLine_winds {H : ℕ} (he : L 0 = 2*H) (x : Site4D L) (hx : x 0 = 0)
    (U : GaugeConfig 2 L) :
    straightHolonomy U 0 H x * (straightHolonomy (siteReflectConfig U) 0 H x)⁻¹ =
      straightHolonomy U 0 (L 0) x := by
  rw [straightHolonomy_siteReflect_time, fixed_boundary he _ (Or.inr (halfLine_end he x hx)),
    inv_inv, ← straightHolonomy_add]
  rw [he, two_mul]

theorem halfLine_local {H : ℕ} (he : L 0 = 2*H) (x : Site4D L) (hx : x 0 = 0)
    (U V : GaugeConfig 2 L) (h : ∀ e, IsClosedPosHalfLink H e → U e = V e) :
    straightHolonomy U 0 H x = straightHolonomy V 0 H x := by
  apply straightHolonomy_congr_slots
  intro j hj; apply h
  have hp := NeZero.pos (L 0)
  simpa [IsClosedPosHalfLink, shiftSiteN_coord, hx, ZMod.val_natCast_of_lt (by omega : j < L 0)] using hj

omit [∀ μ, NeZero (L μ)] in
theorem boundary_space_local {H : ℕ} {d : Fin 4} (hd : d ≠ 0) (J : ℕ)
    (x : Site4D L) (hx : (x 0).val ≤ H) (U V : GaugeConfig 2 L)
    (h : ∀ e, IsClosedPosHalfLink H e → U e = V e) :
    straightHolonomy U d J x = straightHolonomy V d J x := by
  apply straightHolonomy_congr_slots
  intro j _; apply h
  simpa [IsClosedPosHalfLink, shiftSiteN_coord, hd, Ne.symm hd] using hx

end TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge
