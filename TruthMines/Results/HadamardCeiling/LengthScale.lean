module

public import TruthMines.Results.HadamardCeiling.Join
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace TruthMines.Results.HadamardCeiling

open Finset
open scoped BigOperators Classical

/-!
At a stage indexed by z=2^i, the mask has z^16-1 bits.
The large-child and small-child costs are treated separately.
Only the large-child multiplier needs to stay near one.
-/

namespace Length

variable {z B C D M K r s w : ℝ}

private theorem scale_large (hz : 32 ≤ z) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hM : 1 ≤ M) (hr : 0 < r) (hs : 0 < s)
    (hprice : B ≤ (1+1/z^2)*z^8) (hwork : z^8*D*s ≤ M*K)
    (ht : w ≤ (1+4/z^2)*r*s) :
    B*(D/r)*w ≤ (1+9/z^2)*M*K := by
  have hz' : 0 < z := by linarith
  have hB' : 0 < B := by linarith
  have hM' : 0 < M := by linarith
  have hp : (1+1/z^2)*(1+4/z^2) ≤ 1+9/z^2 := by
    field_simp
    nlinarith
  calc
    _ ≤ ((1+1/z^2)*z^8)*(D/r)*((1+4/z^2)*r*s) := by
      exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ B*(D/r))).trans
        (by gcongr)
    _ = ((1+1/z^2)*(1+4/z^2))*(z^8*D*s) := by field_simp
    _ ≤ (1+9/z^2)*(M*K) := by gcongr
    _ = _ := by ring

private theorem scale_small (hz : 32 ≤ z) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hM : 1 ≤ M) (hK : z^28 ≤ K) (hw : 0 ≤ w)
    (hprice : B ≤ (1+1/z^2)*z^8) (hwork : C ≤ M*z^8) (ht : w ≤ z^3) :
    (B*2+(2+2*B)*(C+2))*w ≤ (1/z^2)*M*K := by
  have hz' : 0 < z := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hz8 : 1 ≤ z^8 := one_le_pow₀ hz1
  have hM' : 0 < M := by linarith
  have hM8 : 1 ≤ M*z^8 := one_le_mul_of_one_le_of_one_le hM hz8
  have hB' : 0 < B := by linarith
  have hb : B ≤ 2*z^8 := hprice.trans (mul_le_mul_of_nonneg_right
    (by have : 1/z^2 ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ hz1)
        linarith) (by positivity))
  have hx : B*2 ≤ (4*z^8)*(M*z^8) :=
    (show B*2 ≤ 4*z^8 by linarith).trans (le_mul_of_one_le_right (by positivity) hM8)
  have hy : (2+2*B)*(C+2) ≤ (6*z^8)*(3*(M*z^8)) := by
    apply mul_le_mul _ _ (by positivity) (by positivity) <;> linarith
  have h22 : 22 ≤ z^7 := by
    exact (show (22:ℝ) ≤ z^1 by simpa using (by linarith : (22:ℝ) ≤ z)).trans
      (pow_le_pow_right₀ hz1 (by decide))
  calc
    _ ≤ ((4*z^8)*(M*z^8)+(6*z^8)*(3*(M*z^8)))*z^3 := by gcongr
    _ = (1/z^2)*M*(22*z^21) := by field_simp; ring
    _ ≤ (1/z^2)*M*(z^7*z^21) := by gcongr
    _ = (1/z^2)*M*z^28 := by ring
    _ ≤ _ := by gcongr


theorem scale_join (hz : 32 ≤ z) (hB : 1 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hM : 1 ≤ M) (hK : z^28 ≤ K) (hw : 0 ≤ w) (hr : 0 < r) (hs : 0 < s)
    (hprice : B ≤ (1+1/z^2)*z^8) (hd : z^8*D*s ≤ M*K) (hc : C ≤ M*z^8)
    (h1 : w ≤ (1+4/z^2)*r*s) (h2 : w ≤ z^3) :
    1 ≤ joinCost B r C D ∧ joinCost B r C D * w ≤ (1+10/z^2)*M*K := by
  have hz' : 0 < z := by linarith
  have hB' : 0 < B := by linarith
  unfold joinCost
  constructor
  · exact le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le hB
      (by linarith [show 0 ≤ D/r by positivity])) (by positivity)
  have ha := scale_large hz hB hD hM hr hs hprice hd h1
  have hb := scale_small hz hB hC hM hK hw hprice hc h2
  simp only [div_eq_mul_inv] at ha hb ⊢
  linarith only [ha,hb]

theorem rate_bound {i m : ℕ} (hz : 32 ≤ z) (hi : (i:ℝ) ≤ z)
    (he : (m:ℝ)+1 = z^16) :
    rate m (8+32*i) ≤ (1+1/z^2)*z^8 := by
  have hz' : 0 < z := by linarith
  have hs : Real.sqrt ((m:ℝ)+1) = z^8 := by
    rw [he, show z^16 = (z^8)^2 by ring, Real.sqrt_sq (by positivity)]
  have hp : 1233 ≤ z^5 :=
    (show (1233:ℝ) ≤ 32^5 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hz 5)
  have hq : 1233*z ≤ z^6 := by
    rw [show z^6 = z^5*z by ring]
    gcongr
  unfold rate
  rw [hs, show (1+1/z^2)*z^8 = z^8 + z^6 by field_simp]
  push_cast
  linarith

theorem allowed (hz : 32 ≤ z) (hM : 1 ≤ M) (hK : 0 ≤ K) :
    (1+10/z^2)*((2-2/z)*M)*K ≤ (2-1/z)*M*K := by
  have hz' : 0 < z := by linarith
  have hM' : 0 < M := by linarith
  have h : (1+10/z^2)*(2-2/z) ≤ 2-1/z := by
    field_simp
    nlinarith
  rw [← mul_assoc]
  gcongr


theorem fill {z s t : ℕ} (hz : 32 ≤ z) (hs : 0 < s) (hs' : 4*s ≤ z^3) (ht : t ≤ z) :
    ∃ r : ℕ, 0 < r ∧ r*s+t ≤ z^3 ∧
      (r:ℝ)*s+t ≤ (1+4/(z:ℝ)^2)*r*s := by
  let r := z^3 / (4*s) + 1
  have h1 : z^3 ≤ 4*(r*s) := by
    have h := Nat.lt_mul_div_succ (z^3) (show 0 < 4*s by positivity)
    unfold r
    nlinarith only [h]
  have h2 : 4*(r*s) ≤ z^3 + 4*s := by
    have h := Nat.div_mul_le_self (z^3) (4*s)
    unfold r
    nlinarith only [h]
  refine ⟨r, Nat.succ_pos _, ?_, ?_⟩
  · have hx : 2*t ≤ z^3 := by
      have hzz : 2 ≤ z^2 := by nlinarith
      nlinarith [Nat.mul_le_mul_right z hzz]
    omega
  have hz' : 0 < (z:ℝ) := by exact_mod_cast (by omega : 0 < z)
  have h : (t:ℝ)*z^2 ≤ 4*((r:ℝ)*s) := by
    exact_mod_cast (show t*z^2 ≤ 4*(r*s) from
      (Nat.mul_le_mul_right _ ht).trans ((by ring : z*z^2 = z^3).le.trans h1))
  field_simp
  linarith

end Length
end TruthMines.Results.HadamardCeiling
