module

public import TruthMines.Results.HadamardCeiling.LengthScale
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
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
The window of index i permits k ≤ 2^(64 i), with at most 2^(3 i)
rounds. For k outside the previous window choose m+1 = 2^(16 i)
and n = floor(k/(m+1)). Keep k-m-n additional bits in the matrix.
-/

namespace Length

def cap (i : ℕ) : ℕ := (2^i)^64

def allowance (M : ℝ) (i : ℕ) := (2 - 1/(2:ℝ)^i) * M

theorem allowance_le {M : ℝ} (hM : 1 ≤ M) {i j : ℕ} (h : i ≤ j) :
    allowance M i ≤ allowance M j := by
  unfold allowance
  have : 0 < M := by linarith
  gcongr
  norm_num

theorem allowance_ge {M : ℝ} (hM : 1 ≤ M) (i : ℕ) : M ≤ allowance M i := by
  have h := allowance_le hM (Nat.zero_le i)
  norm_num [allowance] at h ⊢
  exact h

theorem allowance_hi {M : ℝ} (hM : 1 ≤ M) (i : ℕ) : allowance M i ≤ 2*M := by
  unfold allowance
  have : 0 < M := by linarith
  gcongr
  exact sub_le_self _ (by positivity)

private theorem selection {i k : ℕ} (hi : 9 ≤ i)
    (hlo : cap (i-1) < k) (hhi : k ≤ cap i) :
    ∃ m n l : ℕ, 1 ≤ m ∧ 1 ≤ n ∧ m+1 = (2^i)^16 ∧ k = n+l+m ∧ l ≤ m*n ∧
      (2^i)^16*n ≤ k ∧ m ≤ cap (i/3) ∧ n ≤ cap (i-1) ∧ (2^i)^56 ≤ k := by
  let z := (2:ℕ)^i
  have hz : 32 ≤ z := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ i by omega)
  have ht : z^56 ≤ cap (i-1) := by
    unfold z cap
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : z^16 ≤ k := (Nat.pow_le_pow_right (by omega : 0 < z)
    (by decide : 16 ≤ 56)).trans (ht.trans hlo.le)
  have h2 : 2 ≤ z^16 :=
    (show 2 ≤ z^1 by simpa using (by omega : 2 ≤ z)).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  let m := z^16-1
  let n := k/z^16
  have hm : m+1 = z^16 := Nat.sub_add_cancel (by omega)
  have hn : 1 ≤ n := Nat.div_pos h1 (by omega)
  have hnk : z^16*n ≤ k := Nat.mul_div_le _ _
  have hm' : 1 ≤ m := by omega
  have hmk : m+n ≤ k := by
    rw [← hm] at hnk
    nlinarith only [hm', hn, hnk]
  have hx : k < z^16*(n+1) := Nat.lt_mul_div_succ _ (by omega)
  refine ⟨m,n,k-(m+n),hm',hn,hm,by omega,?_,hnk,?_,?_,ht.trans hlo.le⟩
  · rw [← hm, add_mul, one_mul, mul_add, mul_one] at hx
    omega
  · refine (show m ≤ z^16 by omega).trans ?_
    unfold cap z
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have hh : z^48 ≤ cap (i-1) := by
      unfold cap z
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.div_le_of_le_mul
      (hhi.trans_eq (show cap i = z^16*z^48 from pow_add z 16 48))).trans hh


private theorem geometry {k m n z : ℕ} (he : m+1 = z^16)
    (h1 : z^16*n ≤ k) (h2 : z^56 ≤ k) :
    Real.sqrt m ≤ (z:ℝ)^8 ∧ (z:ℝ)^8 * Real.sqrt n ≤ Real.sqrt k ∧
      (z:ℝ)^28 ≤ Real.sqrt k := by
  refine ⟨Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩,?_,?_⟩
  · rw [← pow_mul]
    exact_mod_cast (show m ≤ z^16 by omega)
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← pow_mul]
    exact_mod_cast h1
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [← pow_mul, Real.sq_sqrt (by positivity)]
    exact_mod_cast h2

private theorem schedule {i t s : ℕ} (hi : 9 ≤ i) (ht : t ≤ (2^(i/3))^3)
    (hs : 0 < s) (hs' : s ≤ (2^(i-1))^3) :
    ∃ r : ℕ, 0 < r ∧ r*s+t ≤ (2^i)^3 ∧
      (r:ℝ)*s+t ≤ (1+4/((2:ℝ)^i)^2)*r*s := by
  have hz : 32 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ i by omega)
  have ht' : t ≤ 2^i := by
    rw [← pow_mul] at ht
    exact ht.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h : 4*s ≤ (2^i)^3 := by
    have hh : (2:ℕ)^i = 2^(i-1)*2 := by
      nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ i)]
      rw [pow_succ]
    rw [hh, mul_pow]
    omega
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using fill hz hs h ht'

private theorem coefficients {i m : ℕ} (hi : 9 ≤ i) (hm : m+1 = (2^i)^16) :
    256*((m:ℝ)+1)^2 ≤ 2^(8+32*i) ∧
      rate m (8+32*i) ≤ (1+1/((2:ℝ)^i)^2)*((2:ℝ)^i)^8 := by
  have he : (m:ℝ)+1 = (2^i)^16 := by exact_mod_cast hm
  have hz : 32 ≤ (2:ℝ)^i :=
    (by norm_num : (32:ℝ) ≤ 2^5).trans
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (show 5 ≤ i by omega))
  refine ⟨?_, rate_bound hz (by exact_mod_cast (Nat.lt_two_pow_self (n := i)).le) he⟩
  rw [he, ← pow_mul, ← pow_mul, pow_add, show i * (16*2) = 32*i by omega]
  norm_num


def Fits (M : ℝ) (i k : ℕ) : Prop := ∃ s : ℕ, ∃ C : ℝ,
  0 < s ∧ s ≤ (2^i)^3 ∧ 1 ≤ C ∧ Diagram k s C ∧ C*s ≤ allowance M i * Real.sqrt k

theorem fits_next {M : ℝ} (hM : 1 ≤ M) {i k : ℕ} (hi : 9 ≤ i)
    (hlo : cap (i-1) < k) (hhi : k ≤ cap i)
    (ih : ∀ j, j < i → ∀ b, 1 ≤ b → b ≤ cap j → Fits M j b) :
    Fits M i k := by
  obtain ⟨m,n,l,hm,hn,he,hk,hl,h1,h2,h3,h4⟩ := selection hi hlo hhi
  obtain ⟨t,C,ht,ht',hC,hc,hct⟩ := ih (i/3) (by omega) m hm h2
  obtain ⟨s,D,hs,hs',hD,hd,hds⟩ := ih (i-1) (by omega) n hn h3
  obtain ⟨r,hr,hw,hw'⟩ := schedule hi ht' hs hs'
  obtain ⟨h5,h6,h7⟩ := geometry he h1 h4
  obtain ⟨ha,hb⟩ := coefficients hi he
  have hC' : 0 ≤ C := by linarith
  have hD' : 0 ≤ D := by linarith
  have hE := join_diagram hk hl ha hr hC' hD' hc hd
  have hz : 32 ≤ (2:ℝ)^i := (by norm_num : (32:ℝ) ≤ 2^5).trans
    (pow_le_pow_right₀ (by norm_num) (show 5 ≤ i by omega))
  have hA : 1 ≤ allowance M (i-1) := hM.trans (allowance_ge hM _)
  have hA' : 0 < allowance M (i-1) := by linarith
  have hu : C ≤ allowance M (i-1) * ((2:ℝ)^i)^8 := by
    have htx : (1:ℝ) ≤ t := by exact_mod_cast ht
    refine (le_mul_of_one_le_right hC' htx).trans (hct.trans ?_)
    exact mul_le_mul (allowance_le hM (by omega : i/3 ≤ i-1)) (by exact_mod_cast h5)
      (Real.sqrt_nonneg _) hA'.le
  have hv : ((2:ℝ)^i)^8 * D * s ≤ allowance M (i-1) * Real.sqrt k := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hds (by positivity : 0 ≤ ((2:ℝ)^i)^8)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h6) hA'.le
  push_cast at h7
  have hx := scale_join hz (rate_one m (8+32*i)) hC' hD' hA h7 (show 0 ≤ (r:ℝ)*s+t by positivity)
    (by exact_mod_cast hr : 0 < (r:ℝ)) (by exact_mod_cast hs : 0 < (s:ℝ)) hb hv hu hw'
    (by exact_mod_cast hw)
  refine ⟨r*s+t,_,by positivity,hw,hx.1,hE,?_⟩
  push_cast
  refine hx.2.trans ?_
  have heq : allowance M (i-1) = (2-2/(2:ℝ)^i)*M := by
    have hz2 : (2:ℝ)^i = 2^(i-1)*2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ i)]
    unfold allowance
    rw [hz2]
    field_simp
  rw [heq]
  exact allowed hz hM (Real.sqrt_nonneg _)

end Length
end TruthMines.Results.HadamardCeiling
