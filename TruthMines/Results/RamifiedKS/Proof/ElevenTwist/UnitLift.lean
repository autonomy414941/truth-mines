module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.LocalShape
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.TwoPrimes

/-!
# Lifting the two unit squares for the local Clifford calculation

The entry b of the obstruction quaternion is a uniformizer.
The two square tests use only units, so simple Hensel lifting
applies without any assumption on the full local squareclass group.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

open Local

variable {p : ℕ} [Fact p.Prime]

theorem unit_norm (z : ℤ) (h : (z : ZMod p) ≠ 0) : ‖(z : ℚ_[p])‖ = 1 := by
  rw [← PadicInt.coe_intCast,norm_one_of_residue]
  rwa [map_intCast]

theorem small (z : ℤ) (h : (z : ZMod p) = 0) : ‖(z : ℚ_[p])‖ < 1 := by
  obtain ⟨w,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h
  rw [Int.cast_mul,Int.cast_natCast,norm_mul,Padic.norm_p]
  have hw : ‖(w : ℚ_[p])‖ ≤ 1 := Padic.norm_int_le_one w
  calc
    _ ≤ (p : ℝ)⁻¹ * 1 := by gcongr
    _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ (p_gt_one p)

theorem uniformizer {z : ℤ} (h : (z : ZMod p) = 0) (h' : (z : ZMod (p^2)) ≠ 0) :
    ‖(z : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
  obtain ⟨w,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h
  have hw : (w : ZMod p) ≠ 0 := by
    intro e
    obtain ⟨k,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w p).mp e
    apply h'
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,sq,← mul_assoc]
    exact dvd_mul_right _ _
  rw [Int.cast_mul,Int.cast_natCast,norm_mul,Padic.norm_p,unit_norm w hw,mul_one]

theorem square_unit (h₂ : (2 : ZMod p) ≠ 0) {z : ℤ}
    (hn : (z : ZMod p) ≠ 0) (hs : IsSquare (z : ZMod p)) :
    ∃ t : ℚ_[p], t^2 = (z : ℚ_[p]) := by
  obtain ⟨x,hx⟩ := hs.exists_sq
  let y : ℤ := x.val
  have hy : (y : ZMod p) = x := by simp [y]
  have hy₀ : (y : ZMod p) ≠ 0 := by
    rw [hy]
    intro e
    exact hn (by simp [hx,e])
  have hu := unit_norm y hy₀
  have hy' : (y : ℚ_[p]) ≠ 0 := by intro h; simp [h] at hu
  have h₀ : ‖(2 : ℚ_[p])‖ = 1 := by
    simpa using unit_norm (p := p) 2 (by simpa using h₂)
  have ht : ‖1-(z : ℚ_[p])/y^2‖ < 1 := by
    rw [show (1-(z : ℚ_[p])/y^2) = ((↑(y^2-z) : ℚ_[p]))/y^2 by
      push_cast;field_simp,norm_div,norm_pow,hu,one_pow,div_one]
    apply small
    rw [Int.cast_sub,Int.cast_pow,hy,hx,sub_self]
  obtain ⟨t,he⟩ := square_of_near_one h₀ ht
  exact ⟨t*y,by rw [mul_pow,he,div_mul_cancel₀ _ (pow_ne_zero _ hy')]⟩

theorem local_division {h k : ℕ} (h₂ : ¬ IsSquare (2 : ZMod p))
    (hb : ‖(coeff h : ℚ_[p])‖ = (p : ℝ)⁻¹)
    (hr : ∃ r : ℚ_[p], 2*r^2 = 11)
    (hw : ∃ w : ℚ_[p], w^2 = -95 * (factor k : ℚ_[p])) :
    Spin.Ramified p (coeff h) (Q h k) := by
  obtain ⟨r,hr⟩ := hr
  obtain ⟨w,hw⟩ := hw
  obtain ⟨e⟩ := pencil_normal h k hr hw
  have h₀ : (coeff h : ℚ_[p]) ≠ 0 := by
    intro h₀
    rw [h₀,norm_zero] at hb
    have hp : (p : ℝ) ≠ 0 := (zero_lt_one.trans (p_gt_one p)).ne'
    exact inv_ne_zero hp hb.symm
  have hs : Spin.Ramified p (coeff h) (normal (coeff h) (2*coeff h)) := by
    apply Spin.ramified_of_normal ⟨QuadraticMap.IsometryEquiv.refl _⟩ h₂ hb h₀ (one_ne_zero)
    push_cast
    ring
  obtain ⟨⟨i⟩,hu⟩ := hs.scale (by decide : (-48 : ℤ) ≠ 0)
  exact ⟨⟨(Spin.evenEquiv e).trans i⟩,hu⟩

end Pencil

end Bend

end

end TruthMines.ElevenTwist
