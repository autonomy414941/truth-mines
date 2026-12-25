module

public import TruthMines.Results.SevenQuadratics.Ambiguity

/-!
Sample additive characters on the integers. Splitting a frequency into
a reduced rational and a residual frequency is an exact identity.
-/

@[expose] public section

open Finset ZMod
open scoped Classical
noncomputable section

namespace TruthMines.Results.SevenQuadratics

variable {L q X : ℕ}

@[simp] lemma card_interval (X : ℕ) : #(interval X) = X := by
  simp [interval,Int.card_Icc]

lemma abs_interval {x : ℤ} (hx : x ∈ interval X) : |x| ≤ (X:ℤ) := by
  have := mem_Icc.mp hx
  rw [abs_le]; omega

variable [NeZero L]

def wave (k : ZMod L) : AddChar ℤ ℂ :=
  (stdAddChar.mulShift k).compAddMonoidHom (Int.castRingHom (ZMod L)).toAddMonoidHom

lemma wave_apply (k : ZMod L) (x : ℤ) :
    wave k x = stdAddChar (k*(x : ZMod L)) := rfl

lemma wave_exp (a x : ℤ) : wave (a : ZMod L) x =
    Complex.exp (2 * Real.pi * Complex.I * a * x / L) := by
  rw [wave_apply, ← Int.cast_mul,stdAddChar_coe, Int.cast_mul]
  ring_nf

lemma wave_norm (k : ZMod L) (x : ℤ) : ‖wave k x‖ = 1 :=
  by rw [wave_apply,AddChar.norm_apply]

lemma wave_change (a x : ℤ) :
    ‖wave (a : ZMod L) x - 1‖ ≤ 16 * |(a:ℝ)| * |(x:ℝ)| / L := by
  let z : ℂ := 2 * Real.pi * Complex.I * a * x / L
  have hz : ‖z‖ ≤ 8 * |(a:ℝ)| * |(x:ℝ)| / L := by
    simp only [z,norm_div,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_intCast,Complex.norm_natCast,Complex.norm_ofNat,mul_one,
      abs_of_pos Real.pi_pos, ← Int.cast_abs]
    have hπ := Real.pi_le_four
    gcongr
    linarith
  rw [show 16 * |(a:ℝ)| * |(x:ℝ)| / L = 2 * (8 * |(a:ℝ)| * |(x:ℝ)| / L) by ring]
  by_cases he : ‖z‖ ≤ 1
  · rw [wave_exp]
    refine (Complex.norm_exp_sub_one_le he).trans ?_
    linarith
  · refine (norm_sub_le _ _).trans ?_
    rw [wave_norm,norm_one]
    linarith

lemma wave_split [NeZero q] (k : ZMod L) (r : ℕ) (d : ℤ)
    (he : (q:ℤ) * k.val = r * (L:ℤ) + d) (x : ℤ) :
    wave k x = wave (r : ZMod q) x * wave (d : ZMod (q*L)) x := by
  have hc : (q:ℂ) * k.val = r * (L:ℂ) + d := by exact_mod_cast he
  conv_lhs => rw [← natCast_zmod_val k, ← Int.cast_natCast, wave_exp]
  conv_rhs => rw [← Int.cast_natCast, wave_exp,wave_exp,← Complex.exp_add]
  push_cast
  congr 1
  have hL : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hq : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [show (d:ℂ) = q * (k.val:ℂ) - r * (L:ℂ) by linear_combination -hc]
  field_simp
  ring

lemma wave_bin [NeZero X] {m : ℕ} [NeZero m] (a b : ℕ) (e x : ℤ)
    (he : (a:ℤ) = m * (b:ℤ) + e) :
    wave (a : ZMod (m*X)) x = wave (b : ZMod X) x * wave (e : ZMod (m*X)) x := by
  have hc : (a:ℂ) = m * (b:ℂ) + e := by exact_mod_cast he
  rw [← Int.cast_natCast,← Int.cast_natCast b, wave_exp, wave_exp, wave_exp,← Complex.exp_add]
  push_cast
  congr 1
  have hm : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hX : (X:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne X)
  field_simp
  rw [hc]
  ring

end TruthMines.Results.SevenQuadratics
