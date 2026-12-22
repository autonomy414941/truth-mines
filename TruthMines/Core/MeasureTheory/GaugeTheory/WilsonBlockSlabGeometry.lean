module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TimeShift

/-!
# Geometry of closed Wilson slabs
An even number of width-k slabs fills the periodic time axis. This file
identifies the coarse additive shift, the local midplane reflection, and
how the first half of the slabs lies in the fine Osterwalder–Seiler half.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-- The additive map from coarse blocks to the corresponding fine coordinate. -/
def wilsonAxisBlockShift {l M k : ℕ} (h : l = 2 * (M * k)) : ZMod (2 * M) →+ ZMod l :=
  ZMod.lift (2 * M) ⟨(AddMonoidHom.mulRight (k : ZMod l)).comp (Int.castAddHom (ZMod l)), by
    change ((((2 * M : ℕ) : ℤ) : ZMod l)) * (k : ZMod l) = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, Nat.mul_assoc, ← h, ZMod.natCast_self]⟩

/-- Translation by a coarse step of width k in the temporal coordinate. -/
abbrev wilsonBlockShift {L : Fin 4 → ℕ} {M k : ℕ}
    (hL : L 0 = 2 * (M * k)) := wilsonAxisBlockShift hL

theorem wilsonBlockShift_natCast {L : Fin 4 → ℕ} {M k : ℕ}
    (hL : L 0 = 2 * (M * k)) (t : ℕ) :
    wilsonBlockShift hL (t : ZMod (2 * M)) = ((t * k : ℕ) : ZMod (L 0)) := by
  rw [← Int.cast_natCast (R := ZMod (2 * M)) t, wilsonBlockShift, wilsonAxisBlockShift, ZMod.lift_coe]
  change ((t : ℤ) : ZMod (L 0)) * (k : ZMod (L 0)) = _
  simp only [Int.cast_natCast, Nat.cast_mul]

theorem wilsonBlockShift_val {L : Fin 4 → ℕ} {M k : ℕ} [NeZero M]
    (hL : L 0 = 2 * (M * k)) (hk : 0 < k) (t : ZMod (2 * M)) :
    (wilsonBlockShift hL t).val = t.val * k := by
  calc
    _ = (wilsonBlockShift hL (t.val : ZMod (2 * M))).val := by rw [ZMod.natCast_zmod_val]
    _ = _ := by
      rw [wilsonBlockShift_natCast, ZMod.val_natCast_of_lt]
      rw [hL, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt t) hk

/-- The positive coarse slabs lie in the actual fine closed positive half. -/
theorem isClosedPosHalfLink_wilsonBlockShift {L : Fin 4 → ℕ} {M k : ℕ}
    [∀ i, NeZero (L i)] [NeZero M] (hL : L 0 = 2 * (M * k)) (hk : 0 < k)
    {t : ZMod (2 * M)} (ht : t.val < M) {e : Link4D L} (he : IsClosedPosHalfLink k e) :
    IsClosedPosHalfLink (M * k)
      (timeShiftSite (wilsonBlockShift hL t) e.1, e.2) := by
  rcases e with ⟨x, ν⟩
  have hpos : 0 < M * k := Nat.mul_pos (NeZero.pos M) hk
  have hx : (x 0).val ≤ k := by
    by_cases hν : ν = 0
    · have hlt : (x 0).val < k := by simpa [IsClosedPosHalfLink, hν] using he
      exact hlt.le
    · simpa [IsClosedPosHalfLink, hν] using he
  have hnext : (t.val + 1) * k ≤ M * k := Nat.mul_le_mul_right k (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hnext
  have hsum : (x 0).val + t.val * k ≤ M * k := by omega
  have hcoord : (timeShiftSite (wilsonBlockShift hL t) x 0).val = (x 0).val + t.val * k := by
    simp only [timeShiftSite, Function.update_self]
    have hcast : x 0 + wilsonBlockShift hL t =
        (((x 0).val + t.val * k : ℕ) : ZMod (L 0)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      congr 1
      calc
        _ = wilsonBlockShift hL (t.val : ZMod (2 * M)) := by rw [ZMod.natCast_zmod_val]
        _ = _ := wilsonBlockShift_natCast hL _
    have hlt : (x 0).val + t.val * k < L 0 := by omega
    rw [hcast, ZMod.val_natCast_of_lt hlt]
  by_cases hν : ν = 0
  · have hlt : (x 0).val < k := by simpa [IsClosedPosHalfLink, hν] using he
    simp only [IsClosedPosHalfLink, hν, ↓reduceIte, hcoord]
    omega
  · simpa only [IsClosedPosHalfLink, hν, ↓reduceIte, hcoord] using hsum

/-- Reflect an observable in the middle of the width k closed site slab. -/
noncomputable def wilsonBlockSlabReflect {N : ℕ} {L : Fin 4 → ℕ} (k : ℕ)
    (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) : ℝ :=
  f (timeShiftConfig (-(k : ZMod (L 0))) (siteReflectConfig U))

theorem wilsonBlockSlabReflect_involutive {N : ℕ} {L : Fin 4 → ℕ} (k : ℕ)
    (f : GaugeConfig N L → ℝ) :
    wilsonBlockSlabReflect k (wilsonBlockSlabReflect k f) = f := by
  funext U
  unfold wilsonBlockSlabReflect
  rw [siteReflectConfig_timeShiftConfig, neg_neg, timeShiftConfig_add, add_neg_cancel,
    timeShiftConfig_zero, siteReflectConfig_involutive]

private theorem blockHalfLink_reflect {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    {k : ℕ} (hkL : k < L 0) {e : Link4D L} (he : IsClosedPosHalfLink k e) :
    IsClosedPosHalfLink k
      (reflectPartnerLink (timeShiftSite (-(k : ZMod (L 0))) e.1, e.2)) := by
  rcases e with ⟨x, ν⟩
  by_cases hν : ν = 0
  · subst ν
    have hx : (x 0).val < k := by simpa [IsClosedPosHalfLink] using he
    have ht : (siteReflectShift (timeShiftSite (-(k : ZMod (L 0))) x)) 0 =
        (((k - ((x 0).val + 1) : ℕ)) : ZMod (L 0)) := by
      simp only [siteReflectShift, timeShiftSite, Function.update_self]
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      ring
    simp only [reflectPartnerLink, ↓reduceIte, IsClosedPosHalfLink, ht,
      ZMod.val_natCast_of_lt (by omega : k - ((x 0).val + 1) < L 0)]
    omega
  · have hx : (x 0).val ≤ k := by simpa [IsClosedPosHalfLink, hν] using he
    have ht : (siteReflect (timeShiftSite (-(k : ZMod (L 0))) x)) 0 =
        (((k - (x 0).val : ℕ)) : ZMod (L 0)) := by
      simp only [siteReflect, timeShiftSite, Function.update_self]
      rw [Nat.cast_sub hx, ZMod.natCast_zmod_val]
      ring
    simp only [reflectPartnerLink, hν, ↓reduceIte, IsClosedPosHalfLink, ht,
      ZMod.val_natCast_of_lt (by omega : k - (x 0).val < L 0)]
    omega

theorem wilsonBlockSlabReflect_supp {N : ℕ} {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    {k : ℕ} (hkL : k < L 0) {f : GaugeConfig N L → ℝ}
    (hf : ∀ U₁ U₂, (∀ e, IsClosedPosHalfLink k e → U₁ e = U₂ e) → f U₁ = f U₂) :
    ∀ U₁ U₂, (∀ e, IsClosedPosHalfLink k e → U₁ e = U₂ e) →
      wilsonBlockSlabReflect k f U₁ = wilsonBlockSlabReflect k f U₂ := by
  intro U₁ U₂ hU
  apply hf
  intro e he
  rw [timeShiftConfig_apply, timeShiftConfig_apply]
  unfold siteReflectConfig
  rw [hU _ (blockHalfLink_reflect hkL he)]

/-- The fine site reflection pairs coarse slab t with -t-1 and reverses its local coordinate. -/
theorem wilsonBlockSlabReflect_timeShift {N : ℕ} {L : Fin 4 → ℕ} {M k : ℕ}
    (hL : L 0 = 2 * (M * k)) (f : GaugeConfig N L → ℝ)
    (s : ZMod (2 * M)) (U : GaugeConfig N L) :
    wilsonBlockSlabReflect k f (timeShiftConfig (wilsonBlockShift hL s) (siteReflectConfig U)) =
      f (timeShiftConfig (wilsonBlockShift hL (-s - 1)) U) := by
  unfold wilsonBlockSlabReflect
  rw [siteReflectConfig_timeShiftConfig, siteReflectConfig_involutive, timeShiftConfig_add]
  have h1 : wilsonBlockShift hL (1 : ZMod (2 * M)) = (k : ZMod (L 0)) := by
    simpa only [Nat.cast_one, one_mul] using wilsonBlockShift_natCast hL 1
  rw [map_sub, map_neg, h1, sub_eq_add_neg]

end TruthMines.Core.MeasureTheory.GaugeTheory
