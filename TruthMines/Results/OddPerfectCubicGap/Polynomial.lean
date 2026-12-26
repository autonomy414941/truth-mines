module

public import TruthMines.Results.OddPerfectCubicGap.Counting

/-!
# A polynomial bit bound from the two alternatives

We retain explicit constants. The larger degree comes from the moderate
base, where `R` costs six powers of the budget and the length bound costs
twenty-five.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectCubicGap
open Finset
variable {F : Frame}

private theorem moderate_bits {b R D : ℕ} (hb : 10 ≤ b) (hr : R ≤ (40*b)^6)
    (hd : D ≤ 8192*b*(64*(R+1) + 2*b+1)^4) : (R+1)*D ≤ (256*b)^31 := by
  have hb' : b ≤ b^6 := Nat.le_self_pow (by decide) _
  have hx : 64*(R+1) + 2*b+1 ≤ (128*b)^6 := by
    rw [mul_pow] at hr ⊢
    norm_num at hr ⊢
    omega
  have hy : R+1 ≤ (128*b)^6 := by omega
  refine (Nat.mul_le_mul hy
    (hd.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)))).trans ?_
  calc
    _ = (128^6*8192*128^24)*b^31 := by ring
    _ ≤ _ := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (by norm_num)

private theorem resolve_log {b D : ℕ} (hb : 10 ≤ b) (hd : 0 < D)
    (h : D ≤ 8192*b*(25*(3*b + Nat.log 2 D + 2))^4) : D ≤ (256*b)^7 := by
  let L := Nat.log 2 D
  have h₁ : b ≤ 2^b := Nat.lt_two_pow_self.le
  have h₂ : L/8+1 ≤ 2^(L/8) := Nat.lt_two_pow_self
  have h₃ : 25*(3*b+L+2) ≤ 2^(9+(L/8+b)) := by
    rw [pow_add _ 9]
    have h₄ := h₁.trans (Nat.pow_le_pow_right (by decide) (by omega : b ≤ L/8+b))
    have h₅ := h₂.trans (Nat.pow_le_pow_right (by decide) (by omega : L/8 ≤ L/8+b))
    omega
  have hL : L ≤ 13 + b + (9+(L/8+b))*4 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add,pow_add _ 13,pow_mul]
    exact (Nat.pow_log_le_self _ hd.ne').trans (h.trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 8192 h₁) (Nat.pow_le_pow_left h₃ _)))
  have ht : 25*(3*b+L+2) ≤ 600*b := by omega
  refine h.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)).trans ?_)
  calc
    _ = (8192*600^4)*b^5 := by ring
    _ ≤ _ := by
      rw [mul_pow]
      exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by omega) (by decide))

private theorem large_bits {b R D : ℕ} (hb : 10 ≤ b) (hD : 0 < D)
    (hr : R ≤ 32*b*D^2) (hd : D ≤ 8192*b*(25*(3*b + Nat.log 2 D + 2))^4) :
    (R+1)*D ≤ (256*b)^31 := by
  have hh := resolve_log hb hD hd
  have he : R+1 ≤ (256*b)^1 * D^2 := by
    have h₁ : 0 < b * D^2 := by positivity
    rw [pow_one]
    nlinarith only [h₁,hr]
  calc
    _ ≤ (256*b)^1 * D^2 * D := Nat.mul_le_mul_right _ he
    _ = (256*b)^1 * D^3 := by ring
    _ ≤ (256*b)^1 * ((256*b)^7)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by decide)

/-- The bit length of the selected prime, assuming the accounting
identities of the family. -/
theorem prime_bits (T : Finset (Row F)) (hin : Set.InjOn Row.p (T : Set (Row F)))
    (hw : ∏ P ∈ T, P.k ≤ F.W) (hs : F.D ≤ F.b+1 + ∑ P ∈ T, P.a)
    (hempty : T = ∅ → F.R ≤ F.b) : F.q ≤ 2^((256*F.b)^31) := by
  have hsize : (F.R+1)*F.D ≤ (256*F.b)^31 := by
    rcases T.eq_empty_or_nonempty with h | h
    · have hR := hempty h
      rw [h,sum_empty,add_zero] at hs
      have hb := F.b10
      calc
        _ ≤ (256*F.b)*(256*F.b) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ _ := by
          rw [← sq]
          exact Nat.pow_le_pow_right (by omega) (by decide)
    rcases alternatives T h hin hw hs with ⟨hr,hd⟩ | hd
    · exact moderate_bits F.b10 hr hd
    obtain ⟨P,-⟩ := h
    exact large_bits F.b10 F.hD P.r_bits hd
  calc
    _ ≤ F.S*F.q := Nat.le_mul_of_pos_left _ F.hS
    _ = series F.r F.D := F.equation.symm
    _ ≤ (F.r-1)*series F.r F.D+1 :=
      (Nat.le_mul_of_pos_left _ (show 0 < F.r-1 by have := F.r2; omega)).trans (Nat.le_succ _)
    _ = F.r^F.D := series_eq F.r2.le _
    _ ≤ (2^(F.R+1))^F.D := Nat.pow_le_pow_left F.r_lt.le _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hsize

end TruthMines.Results.OddPerfectCubicGap
