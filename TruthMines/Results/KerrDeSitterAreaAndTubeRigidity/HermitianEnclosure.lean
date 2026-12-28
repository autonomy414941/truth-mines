module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.DyadicSoundness
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HermitianMargin
import Mathlib.Tactic

/-! # The Hermitian minor tests are sound for real and complex fields -/

@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure

namespace CI
def Holds (C : CI) (z : ℂ) : Prop := C.re.Holds z.re ∧ C.im.Holds z.im

theorem holds_add {a b : CI} {x y : ℂ} (ha : a.Holds x) (hb : b.Holds y) :
    (a.add b).Holds (x+y) := ⟨I.holds_add ha.1 hb.1,I.holds_add ha.2 hb.2⟩

theorem holds_smul {a : CI} {x : ℂ} (ha : a.Holds x) (k : ℤ) :
    (a.smul k).Holds ((k:ℂ)*x) := by
  simpa [Holds,smul,Complex.mul_re,Complex.mul_im] using
    And.intro (I.holds_smul ha.1 k) (I.holds_smul ha.2 k)

theorem holds_divide {a : CI} {x : ℂ} (ha : a.Holds x) {k : ℤ} (hk : 0 < k) :
    (a.divide k).Holds (x/(k:ℂ)) := by
  have ec : (k:ℂ) = (↑(k:ℝ):ℂ) := by simp
  rw [ec,div_eq_mul_inv,← Complex.ofReal_inv]
  change (a.re.divide k).Holds (x*(↑((k:ℝ)⁻¹):ℂ)).re ∧
    (a.im.divide k).Holds (x*(↑((k:ℝ)⁻¹):ℂ)).im
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_add]
  simpa only [div_eq_mul_inv] using And.intro (I.holds_divide ha.1 hk) (I.holds_divide ha.2 hk)

theorem holds_conj {a : CI} {x : ℂ} (ha : a.Holds x) : a.conj.Holds (conj x) :=
  ⟨ha.1,I.holds_neg ha.2⟩

theorem holds_mul {a b : CI} {x y : ℂ} (ha : a.Holds x) (hb : b.Holds y) :
    (a.mul b).Holds (x*y) := by
  simpa only [Holds,mul,Complex.mul_re,Complex.mul_im] using And.intro
    (I.holds_sub (I.holds_mul ha.1 hb.1) (I.holds_mul ha.2 hb.2))
    (I.holds_add (I.holds_mul ha.1 hb.2) (I.holds_mul ha.2 hb.1))

theorem holds_norm2 {a : CI} {x : ℂ} (ha : a.Holds x) :
    a.norm2.Holds (Complex.normSq x) := by
  simpa [norm2,Complex.normSq_apply,pow_two] using
    I.holds_add (I.holds_sq ha.1) (I.holds_sq ha.2)
end CI

private theorem minor_bounds {uu vv w : I} {x y k : ℝ}
    (hx : uu.Holds x) (hy : vv.Holds y) (hk : w.Holds k)
    (hu : 0 < uu.lo) (hv : 0 < vv.lo) (hm : scale*w.hi < 4*uu.lo*vv.lo) :
    0<x ∧ 0<y ∧ k<4*x*y := by
  have ux : (0:ℝ) < uu.lo := by exact_mod_cast hu
  have vy : (0:ℝ) < vv.lo := by exact_mod_cast hv
  have r : S*(w.hi:ℝ) < 4*(uu.lo:ℝ)*(vv.lo:ℝ) := by
    have hh : ((scale*w.hi : ℤ):ℝ) < ((4*uu.lo*vv.lo:ℤ):ℝ) := by exact_mod_cast hm
    norm_num [scale] at hh
    exact hh
  have p := mul_le_mul hx.1 hy.1 vy.le (ux.le.trans hx.1)
  exact ⟨by linarith [hx.1],by linarith [hy.1],by nlinarith [hk.2]⟩

theorem direct_sound {LI HI BI : CI} {n : I} {L H B : ℂ} {n₂ : ℝ}
    (hl : LI.Holds L) (hh : HI.Holds H) (hb : BI.Holds B) (hn : n.Holds n₂)
    (test : directTest LI HI BI n = true) : FourCurrent.Margin (1/128) n₂ L H B := by
  have a := FourCurrent.typeD_coefficients n₂ L H B
  unfold FourCurrent.Margin
  simp only [a.1,a.2.1,a.2.2]
  unfold directTest at test
  simp only [Bool.and_eq_true,decide_eq_true_eq] at test
  have t₁ := I.holds_sub (I.holds_sub (I.holds_smul hn 18) (I.holds_smul (CI.holds_norm2 hb) 3))
    (I.holds_divide (CI.holds_norm2 (CI.holds_add hh (CI.holds_smul hb 3))) (by decide : (0:ℤ)<20))
  have t₂ := I.holds_sub (I.holds_sub (I.holds_divide (I.holds_smul hn 15) (by decide : (0:ℤ)<2))
    (I.holds_divide (I.holds_smul (CI.holds_norm2 hb) 5) (by decide : (0:ℤ)<4)))
    (I.holds_divide (CI.holds_norm2 (CI.holds_add (CI.holds_smul hh 5) (CI.holds_smul hb 11)))
      (by decide : (0:ℤ)<192))
  have tk := CI.holds_norm2 (CI.holds_add
    (CI.holds_mul hl (CI.holds_add (CI.holds_smul hh 11) (CI.holds_smul hb 5)))
    (CI.holds_mul (CI.holds_conj hb) (CI.holds_divide
      (CI.holds_add (CI.holds_smul (CI.holds_conj hh) 5) (CI.holds_smul (CI.holds_conj hb) 3))
      (by decide : (0:ℤ)<4))))
  have h := minor_bounds (I.holds_sub t₁ (I.holds_divide (I.holds_smul hn 12) (by decide : (0:ℤ)<128)))
    (I.holds_sub t₂ (I.holds_divide (I.holds_smul hn 5) (by decide : (0:ℤ)<128)))
    tk test.1.1 test.1.2 test.2
  norm_num at h ⊢
  convert h using 2 <;> ring

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure
