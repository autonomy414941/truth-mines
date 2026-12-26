module

public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Central
public import TruthMines.Results.OddPerfectCubicGap.Groups
public import TruthMines.Results.OddPerfectCubicGap.Concentration

/-!
# The cost of the available prime lengths

When `X ≤ n < 2X`, the prime length `n+1` divides the central binomial
coefficient. From `n ≥ R` onwards we can bound all lengths together using
`r-1`. Only logarithmically many intervals in the cofactor budget are needed.
This step lets us save more than any fixed power of the logarithm.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectCubicGap
open Finset
variable {F : Frame}

private theorem one_interval {X w m : ℕ} (hw : 11 ≤ w) (hX : 2^w ≤ X)
    (hm : 0 < m) (hm' : m ≤ 2^(2*X))
    (T : Finset (Row F)) (hin : Set.InjOn Row.p (T : Set (Row F)))
    (hk : ∀ P ∈ T, P.k = 1) (hx : ∀ P ∈ T, X ≤ P.n)
    (hd : ∀ P ∈ T, P.n+1 ∣ m) (ha : ∀ P ∈ T, 4*P.a*P.n ≤ 9*F.D) :
    5*w*(∑ P ∈ T, P.a) ≤ 24*F.D := by
  have hn : (2*16+1)^2 ≤ X :=
    (show (2*16+1)^2 ≤ (2:ℕ)^11 by decide).trans
      ((Nat.pow_le_pow_right (by decide) hw).trans hX)
  have he : ∀ P ∈ T, 4*X*P.a ≤ 9*F.D := by
    intro P hP
    nlinarith only [Nat.mul_le_mul_right P.a (hx P hP),ha P hP]
  have h := sum_pure T hin hk (fun P hP => (hX.trans (hx P hP)).trans (Nat.le_succ _))
    (by decide : 1 < 16) (le_refl 1) (fun P hP => Or.inl (hn.trans (hx P hP))) hm hm' hd he
  apply Nat.le_of_mul_le_mul_left _ (show 0 < X by omega)
  nlinarith only [h]

private theorem intervals {X w i : ℕ} (hw : 11 ≤ w) (hX : 2^w ≤ X) (hi : F.R ≤ 2^i*X)
    (T : Finset (Row F)) (hin : Set.InjOn Row.p (T : Set (Row F)))
    (hk : ∀ P ∈ T, P.k = 1) (hx : ∀ P ∈ T, X ≤ P.n)
    (ha : ∀ P ∈ T, 4*P.a*P.n ≤ 9*F.D) :
    5*w*(∑ P ∈ T, P.a) ≤ (i+1)*(24*F.D) := by
  classical
  induction i generalizing X T with
  | zero =>
    rw [pow_zero,one_mul] at hi
    have hm : 0 < F.r-1 := by have := F.r2; omega
    have hu : F.r-1 ≤ 2^(2*X) := (Nat.sub_le _ _).trans (F.r_lt.le.trans
      (Nat.pow_le_pow_right (by decide) (by have := F.Rpos; omega)))
    exact (one_interval hw hX hm hu T hin hk hx (fun P hP => P.pure_dvd (hk P hP)) ha).trans_eq
      (by simp)
  | succ i ih =>
    let s := {P ∈ T | P.n < 2*X}
    let t := {P ∈ T | ¬P.n < 2*X}
    have hs : s ⊆ T := filter_subset _ _
    have ht : t ⊆ T := filter_subset _ _
    have hd : ∀ P ∈ s, P.n+1 ∣ X.centralBinom := by
      intro P hP
      have h := (mem_filter.mp hP).2
      have h' := hx P (hs hP)
      rw [Nat.centralBinom_eq_two_mul_choose,two_mul]
      exact (P.pure_prime (hk P (hs hP))).dvd_choose_add (by omega) (by omega) (by omega)
    have hu : X.centralBinom ≤ 2^(2*X) := by rw [pow_mul]; exact X.centralBinom_le_four_pow
    have h₁ := one_interval hw hX X.centralBinom_pos hu s (hin.mono hs)
      (fun P hP => hk _ (hs hP)) (fun P hP => hx _ (hs hP)) hd (fun P hP => ha _ (hs hP))
    rw [pow_succ,mul_assoc] at hi
    have h₂ := ih (by omega : 2^w ≤ 2*X) hi t (hin.mono ht) (fun P hP => hk _ (ht hP))
      (fun _ hP => Nat.le_of_not_gt (mem_filter.mp hP).2) (fun P hP => ha _ (ht hP))
    rw [← sum_filter_add_sum_filter_not T (fun P => P.n < 2*X),mul_add]
    exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- Beyond this polynomial threshold, a fixed fraction must be supplied
by exceptional rows. -/
theorem large_total (T : Finset (Row F)) (hin : Set.InjOn Row.p (T : Set (Row F)))
    (hk : ∀ P ∈ T, P.k = 1) (he : ∀ P ∈ T, ¬P.p ∣ F.W*(F.D+F.S))
    (h : (40*F.b)^6 < F.R) : 25 * (∑ P ∈ T, P.a) ≤ 24*F.D := by
  let i := Nat.log 2 (10*F.b)+1
  let w := 5*(i+1)
  have hb := F.b10
  have hi : 10*F.b < 2^i := Nat.lt_pow_succ_log_self (by decide) _
  have hw : 11 ≤ w := by
    have hl := Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) (show (2:ℕ)^2 ≤ 10*F.b by omega)
    unfold w i
    omega
  have hu : 2^(i+1) ≤ 40*F.b := by
    unfold i
    rw [pow_succ,pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : 10*F.b ≠ 0)
    omega
  have hw' : 2^w*(5*F.b) ≤ F.R := by
    apply le_trans _ h.le
    rw [pow_succ _ 5, show w = (i+1)*5 by unfold w; ring, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hu _) (by omega)
  let X := F.R/(5*F.b)
  have hX : 2^w ≤ X := (Nat.le_div_iff_mul_le (by omega)).mpr hw'
  have hix : F.R ≤ 2^i*X := by
    have hx : 0 < X := (pow_pos (by decide : 0 < 2) w).trans_le hX
    have hd : F.R < 5*F.b*(X+1) := Nat.lt_mul_div_succ _ (by omega)
    nlinarith only [hd,Nat.mul_le_mul_left F.b hx,Nat.mul_le_mul_right X hi.le]
  have hr : (4*F.W*F.S)^9 ≤ F.r := by
    have h₁ : 4*F.W*F.S ≤ 2^(2+F.b) := by
      rw [pow_add,show 4*F.W*F.S = 4*(F.S*F.W) by ring]
      exact Nat.mul_le_mul_left _ F.budget
    refine (Nat.pow_le_pow_left h₁ _).trans (le_trans ?_ F.Rle)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have := (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans h.le
    omega
  have hx : ∀ P ∈ T, X ≤ P.n := by
    intro P hP
    exact Nat.le_of_mul_le_mul_left
      ((Nat.mul_div_le _ _).trans (P.long_length (hk P hP) (he P hP))) (by omega)
  have hsum := intervals hw hX hix T hin hk hx
    (fun P hP => P.large_base (hk P hP) (he P hP) hr)
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos i)
  unfold w at hsum
  nlinarith only [hsum]

end TruthMines.Results.OddPerfectCubicGap
