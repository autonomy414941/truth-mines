module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Height
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.UnitLift

/-!
# Division at any prescribed set of auxiliary primes, together with three

The same coefficient realizes the division quaternion in every
one of these completions. The prime eleven is treated separately.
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

theorem unit_factor {k : ℕ} (h : (factor k : ZMod p) = 1) (h₂ : (2 : ZMod p) ≠ 0) :
    ∃ w : ℚ_[p], w^2 = (factor k : ℚ_[p]) := by
  have e : ((↑(factor k) : ℤ) : ZMod p) = 1 := by simpa using h
  simpa using square_unit h₂ (z := ↑(factor k)) (by rw [e];exact one_ne_zero)
    (by rw [e];exact IsSquare.one)

theorem obstruction {h k : ℕ} (h₂ : ¬ IsSquare (2 : ZMod p)) (hunit : (2 : ZMod p) ≠ 0)
    (hscale : (22 : ZMod p) ≠ 0) (h₁ : IsSquare (22 : ZMod p))
    (hdisc : (-95 : ZMod p) ≠ 0) (h₂' : IsSquare (-95 : ZMod p))
    (hb : ‖(coeff h : ℚ_[p])‖ = (p : ℝ)⁻¹) (hf : (factor k : ZMod p) = 1) :
    Spin.Ramified p (coeff h) (Q h k) := by
  obtain ⟨r,hr⟩ := square_unit hunit (z := 22) (by simpa using hscale) (by simpa using h₁)
  obtain ⟨v,hv⟩ := square_unit hunit (z := -95) (by simpa using hdisc) (by simpa using h₂')
  obtain ⟨w,hw⟩ := unit_factor hf hunit
  apply local_division h₂ hb
  · exact ⟨r/2,by rw [div_pow,hr];norm_num⟩
  · exact ⟨v*w,by rw [mul_pow,hv,hw];norm_num⟩

theorem auxiliary {t : ℕ} (n : ℕ) (h : Progression p) (e : Exact p t) :
    Spin.Ramified p (coeff (height t)) (Q (height t) (n^2*height t)) := by
  have hp := h.bound
  have k := h.characters
  apply obstruction k.two k.unit _ k.scale _ k.disc
  · have hz : ‖(height t : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
      simpa using uniformizer (p := p) (z := ↑(height t)) (by simpa using e.1) (by simpa using e.2)
    have hu : (-627 : ZMod p) ≠ 0 := by
      rw [show (-627 : ZMod p) = -(33*19) by norm_num]
      exact neg_ne_zero.mpr (mul_ne_zero
        (by simpa using small_unit (a := 33) (p := p) (by decide) (by omega))
        (by simpa using small_unit (a := 19) (p := p) (by decide) (by omega)))
    have hv : ‖(-627 : ℚ_[p])‖ = 1 := by
      simpa using unit_norm (p := p) (-627) (by simpa using hu)
    rw [coeff,Int.cast_mul,Int.cast_natCast,Int.cast_neg,Int.cast_ofNat,norm_mul,hv,hz,one_mul]
  · simp [factor,e.1]
  · simpa using small_unit (a := 22) (p := p) (by decide) (by omega)
  · rw [show (-95 : ZMod p) = -(5*19) by norm_num]
    exact neg_ne_zero.mpr (mul_ne_zero
      (by simpa using small_unit (a := 5) (p := p) (by decide) (by omega))
      (by simpa using small_unit (a := 19) (p := p) (by decide) (by omega)))

theorem three (t k : ℕ) : Spin.Ramified 3 (coeff (height t)) (Q (height t) k) := by
  refine obstruction residue_three (by decide) (by decide) ⟨1,by decide⟩
    (by decide) ⟨1,by decide⟩ ?_ ?_
  · have hu : (height t : ZMod 3) = 1 := by
      rw [height_mod,show (480 : ZMod 3) = 0 by decide,show (79380 : ZMod 3) = 0 by decide]
      ring
    have e : (coeff (height t) : ℚ_[3]) = 3*((-209*(height t : ℤ) : ℤ) : ℚ_[3]) := by
      unfold coeff
      push_cast
      ring
    rw [e,norm_mul,norm_three,unit_norm _ (by
      push_cast
      rw [hu]
      decide),mul_one]
    norm_num
  · unfold factor
    push_cast
    rw [show (12177 : ZMod 3) = 0 by decide,show (18435681 : ZMod 3) = 0 by decide]
    ring

end Pencil

end Bend

end

end TruthMines.ElevenTwist
