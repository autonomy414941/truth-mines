module

public import TruthMines.CollatzNonDescent.Windows

/-!
# Multiplicity of the middle parity word at a fixed endpoint

B and C together fix the intermediate state Tʳ(x) modulo 2ᵇ⁺ᶜ.
Its quotient by that modulus and x modulo r+1 identify the start.
-/

@[expose] public section

noncomputable section

namespace TruthMines.CollatzNonDescent

open Finset Function Real
open scoped Classical

variable {r b c a j x y : ℕ} {S : Finset ℕ}

namespace Slice

private theorem close (s : Slice r b c a j S) (hx : x ∈ S) (hy : y ∈ S)
    (he : T^[r] x = T^[r] y) : x ≤ y+r := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^a)
  exact (s.first_bound hx).1.trans (he ▸ (s.first_bound hy).2)

private theorem quotient (s : Slice r b c a j S) (hx : x ∈ S) :
    T^[r] x / 2^(b+c) ≤ (2*3^a) / 2^c := by
  have hr : r ≤ 2^(r+b) := (Nat.le_add_right r b).trans Nat.lt_two_pow_self.le
  have hu : x+r ≤ 2*2^(r+b) := by have := s.small _ hx; omega
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(r+b))
  calc
    _ = 2^r * (2^(b+c) * (T^[r] x / 2^(b+c))) := by simp only [pow_add]; ring
    _ ≤ 2^r * T^[r] x := Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
    _ ≤ _ := (s.first_bound hx).2
    _ ≤ 3^a * (2*2^(r+b)) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

private theorem identify (s : Slice r b c a j S) (hx : x ∈ S) (hy : y ∈ S)
    (hB : middle r b x = middle r b y) (hC : lastWord r b c x = lastWord r b c y)
    (he : T^[r] x / 2^(b+c) = T^[r] y / 2^(b+c)) (hm : x % (r+1) = y % (r+1)) :
    x = y := by
  have hv : T^[r] x % 2^(b+c) = T^[r] y % 2^(b+c) := by
    apply (append_iff (b := c) (r := b) hB).mp
    unfold lastWord at hC
    rwa [add_comm,iterate_add_apply,iterate_add_apply] at hC
  have hxy : T^[r] x = T^[r] y := by
    calc
      _ = _ := (Nat.mod_add_div (T^[r] x) (2^(b+c))).symm
      _ = _ := by rw [he,hv,Nat.mod_add_div]
  rcases lt_trichotomy x y with h|h|h
  · have hd := (Nat.modEq_iff_dvd' h.le).mp hm
    have := Nat.le_of_dvd (by omega : 0 < y-x) hd
    have := s.close hy hx hxy.symm
    omega
  · exact h
  · have hd := (Nat.modEq_iff_dvd' h.le).mp hm.symm
    have := Nat.le_of_dvd (by omega : 0 < x-y) hd
    have := s.close hx hy hxy
    omega

private theorem list_bound (s : Slice r b c a j S) (v : Word c) (u : Word b) :
    ((part S (lastWord r b c) v).filter fun x ↦ middle r b x = u).card ≤
      ((2*3^a) / 2^c + 1)*(r+1) := by
  let F := (part S (lastWord r b c) v).filter fun x ↦ middle r b x = u
  let f (x : ℕ) := (T^[r] x / 2^(b+c), x % (r+1))
  have h : F.card ≤ ((range ((2*3^a) / 2^c + 1)) ×ˢ (range (r+1))).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      have hx' := (mem_part.mp (mem_filter.mp hx).1).1
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (s.quotient hx')),
        mem_range.mpr (Nat.mod_lt _ (by omega))⟩
    · intro x hx y hy he
      simp only [F,SetLike.mem_coe,mem_filter,mem_part] at hx hy
      exact s.identify hx.1.1 hy.1.1 (hx.2.trans hy.2.symm)
        (hx.1.2.trans hy.1.2.symm) (congrArg Prod.fst he) (congrArg Prod.snd he)
  simpa only [card_product,card_range] using h

/-- Only exponential losses enter the maximum. The remaining logarithm
accounts for the lift and the possible bounded displacement of a start. -/
theorem multiplicity (s : Slice r b c a j S)
    (hc : ((a:ℝ)+j)*log 3 ≤ ((r:ℝ)+c)*log 2) (v : Word c) (u : Word b) :
    (((part S (lastWord r b c) v).filter fun x ↦ middle r b x = u).card : ℝ) ≤
      exp (log (3*((r:ℝ)+1)) + max 0 (r*log 2-j*log 3)) := by
  let t := max 0 (r*log 2-j*log 3)
  have ht : 1 ≤ exp t := one_le_exp (le_max_left ..)
  have hq : (3:ℝ)^a / 2^c ≤ exp t := by
    have he : a*log 3-c*log 2 ≤ t := le_trans (by linarith) (le_max_right ..)
    simpa only [exp_sub,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<3),
      exp_log (by norm_num : (0:ℝ)<2)] using exp_le_exp.mpr he
  rw [exp_add,exp_log (by positivity)]
  have hh := Nat.cast_le (α := ℝ) |>.mpr (s.list_bound v u)
  rw [Nat.cast_mul,Nat.cast_add] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right (add_le_add_left Nat.cast_div_le _)
    (Nat.cast_nonneg _)).trans ?_)
  push_cast
  rw [mul_div_assoc]
  calc
    _ ≤ (2*exp t+exp t)*((r:ℝ)+1) := by gcongr
    _ = _ := by unfold t; ring

end Slice

end TruthMines.CollatzNonDescent
