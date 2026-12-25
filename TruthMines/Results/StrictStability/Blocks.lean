module

public import TruthMines.Results.StrictStability.Probes

/-! Arithmetic inside blocks between returns to a dyadic residue class.
The orientation of the paper folds is left entirely free. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

theorem Near.of_nat_zero {x k : ℕ} : Near k x 0 ↔ (2:ℕ)^k ∣ x := by
  simpa [Nat.modEq_zero_iff_dvd] using (Near.of_nat (k := k) (m := x) (n := 0))

theorem Near.exists_nat (k : ℕ) (x : Z) : ∃ n : ℕ, 0 < n ∧ Near k n x := by
  refine ⟨x.appr k + 2^k, by positivity, ?_⟩
  push_cast
  exact Near.trans (by simpa using Near.shift k (x.appr k) 1) (Near.appr k x).symm

theorem Dir.nat_small {r k : ℕ} (h : 0 < r) (h' : r < 2^k) :
    ∃ j e, j < k ∧ Dir j e r := by
  obtain ⟨j,e,hj⟩ := Dir.exists_dir (x := r) (by exact_mod_cast h.ne')
  refine ⟨j,e,?_,hj⟩
  by_contra! hkj
  exact (Nat.not_le_of_lt h') (Nat.le_of_dvd h (Near.of_nat_zero.mp (hj.close.lower hkj)))

theorem Near.residue {k : ℕ} (x : Z) :
    ∃ r : ℕ, r < 2^k ∧ Near k r x := ⟨_,x.appr_lt _, (Near.appr _ _).symm⟩

theorem Near.lift_bit {x y : Z} {k : ℕ} (h : Near k x y) :
    Near (k+1) x y ∨ Near (k+1) x (y+2^k) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨r,hr,⟨u,hu⟩⟩ := Near.residue (k := 1) t
  interval_cases r
  · left
    refine ⟨-u, ?_⟩
    simp at hu
    rw [ht, pow_succ]
    linear_combination -(2:Z)^k * hu
  · right
    refine ⟨-u, ?_⟩
    simp at hu
    rw [pow_succ]
    linear_combination ht - (2:Z)^k * hu

theorem Dir.nat_add {j : ℕ} {e : Bool} {a : Z} {n r : ℕ}
    (h : Dir j e r) (hn : Near (j+2) n a) : Dir j e (↑(n+r) - a) := by
  refine h.move ?_
  push_cast
  simpa [Near,add_sub_right_comm] using hn

theorem Dir.nat_unit (j : ℕ) : Dir j false ((↑((2:ℕ)^j)) : Z) := by
  simpa using Dir.model j false

theorem Dir.nat_three (j : ℕ) : Dir j true ((↑(3*(2:ℕ)^j)) : Z) := by
  push_cast
  convert Dir.of_form j true 1 using 1
  simp
  ring

theorem Dir.nat_two (j : ℕ) : Dir (j+1) false ((↑(2*(2:ℕ)^j)) : Z) := by
  rw [mul_comm, ← pow_succ]
  exact Dir.nat_unit _

theorem Near.nat_mul {a : Z} {k n : ℕ} (h : Near k n a) (l : ℕ) :
    Near k (↑(n+l*2^k)) a := by
  push_cast
  rw [mul_comm (l : Z)]
  exact (Near.shift _ _ _).trans h

theorem Near.nat_add {a : Z} {k n : ℕ} (h : Near k n a) : Near k (↑(n+2^k)) a := by
  simpa using h.nat_mul 1

theorem sgn_sq (e : Bool) : sgn e * sgn e = 1 := by cases e <;> simp

/-- Each increment of the auxiliary time is 2 on a plus sign and 1 on a
minus sign. Multiplying by two keeps the centered increments integral. -/
def Slow (A : Clock) (v : ℕ → Z) : Prop :=
  ∀ t : ℕ, 0 < t → ∀ ⦃j : ℕ⦄ ⦃e : Bool⦄, Dir j e (t - A.origin) →
    2 * (v t - v (t-1)) = 3 + sgn (A.bit j ^^ e)

/-- Sums of the centered increments. -/
def height (v : ℕ → Z) (t : ℕ) : Z := 2*v t - 3*t

variable {A : Clock} {v : ℕ → Z} {n m k j : ℕ}

theorem Slow.inc (h : Slow A v) {r : ℕ} (hr : 0 < r) {e : Bool}
    (hd : Dir j e (r - A.origin)) :
    height v r = height v (r-1) + sgn (A.bit j ^^ e) := by
  unfold height
  rw [Nat.cast_sub hr, Nat.cast_one]
  linear_combination h r hr hd

/-- Every prefix shorter than half the block has the same increments. -/
theorem Slow.same (h : Slow A v) (hn : Near (k+1) n A.origin)
    (hm : Near (k+1) m A.origin) (r : ℕ) (hr : r < 2^k) :
    height v (n+r) - height v n = height v (m+r) - height v m := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨i,e,hi,hu⟩ := Dir.nat_small (by omega : 0 < r+1) hr
    rw [h.inc (by omega) (hu.nat_add (hn.lower (by omega))),
        h.inc (by omega) (hu.nat_add (hm.lower (by omega)))]
    simp only [Nat.add_succ, Nat.succ_sub_one]
    linear_combination ih (by omega)

theorem Slow.interior (h : Slow A v) (k : ℕ) (n : ℕ) (hn : Near (k+1) n A.origin) :
    height v (n + 2^(k+1)-1) - height v n =
      height v (n + 2^k) - height v (n + 2^k - 1) := by
  induction k generalizing n with
  | zero =>
    simp [show n+2-1=n+1 by omega]
  | succ k ih =>
    have h₁ := ih n (hn.lower (by omega))
    have h₂ := ih (n + 2^(k+1)) (hn.lower (show k+1 ≤ k+1+1 by omega)).nat_add
    have hu := h.inc (r := n+2^k) (by positivity) ((Dir.nat_unit k).nat_add hn)
    have hw := h.inc (r := n+3*2^k) (by positivity) ((Dir.nat_three k).nat_add hn)
    simp only [Bool.xor_false, Bool.xor_true, sgn_not] at hu hw
    rw [show n+2^(k+1)+2^k = n+3*2^k by rw [pow_succ]; omega] at h₂
    rw [pow_succ _ (k+1), show n+2^(k+1)*2=n+2^(k+1)+2^(k+1) by omega]
    linear_combination h₁+h₂+hu+hw

end TruthMines.Results.StrictStability
