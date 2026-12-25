module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The first bit sequence repeats a run of p ones and q zeros.
Pell's equation lets the two kinds of positions have different
minimum increments in the integer-valued score.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.TournamentProduct


structure Scale where
  p : ℕ
  q : ℕ
  pos : 0 < p
  norm : p*p = (2*p+q)*q + 1
  odd : (3*p+q)%2 = 1

namespace Scale

/-- Required gain between matching positions. -/
def R (s : Scale) := 3*s.p + s.q

/-- The length of a run of the second bit sequence. -/
def L (s : Scale) := s.p * (s.p + 4)

variable (s : Scale)

theorem r_pos : 0 < s.R := by unfold R; have := s.pos; omega
theorem l_pos : 0 < s.L := by unfold L; have := s.pos; positivity

theorem q_le : s.q ≤ s.p := by
  by_contra! h
  nlinarith [s.norm]

theorem budget : s.p*s.p + s.R ≤ s.L := by
  unfold L R
  nlinarith [s.q_le]

def fast (x : ℕ) : Bool := decide (x % (s.p+s.q) < s.p)

def bonus (x : ℕ) : ℕ :=
  let u := x % (s.p+s.q)
  if u < s.p then s.q*u else (2*s.p+s.q)*(u-s.p)

def first (x : ℕ) := s.p*x + s.bonus x

theorem bonus_le (x : ℕ) : s.bonus x ≤ s.p*s.p := by
  have ht := Nat.mod_lt x (show 0 < s.p+s.q from by have := s.pos; omega)
  unfold bonus
  dsimp only
  split
  · exact Nat.mul_le_mul s.q_le (by omega)
  · exact (Nat.mul_le_mul_left _ (show x % (s.p+s.q) - s.p ≤ s.q by omega)).trans
      (by have := s.norm; omega)

private theorem ordered {x u m : ℕ} (h : x < u) :
    x/m < u/m ∨ (x/m = u/m ∧ x%m < u%m) := by
  have hle : x/m ≤ u/m := Nat.div_le_div_right h.le
  rcases hle.lt_or_eq with he | he
  · exact .inl he
  · have hx := Nat.div_add_mod x m
    have hu := Nat.div_add_mod u m
    rw [he] at hx
    exact .inr ⟨he, by omega⟩

private theorem major_value (x : ℕ) (h : s.fast x = true) :
    s.first x = (s.p+s.q) * (s.p*(x/(s.p+s.q)) + x%(s.p+s.q)) := by
  simp only [fast, decide_eq_true_eq] at h
  simp only [first, bonus, ite_eq_left h]
  have e := Nat.div_add_mod x (s.p+s.q)
  calc
    _ = s.p * ((s.p+s.q)*(x/(s.p+s.q)) + x%(s.p+s.q)) + s.q*(x%(s.p+s.q)) := by rw [e]
    _ = _ := by ring

private theorem minor_value (x : ℕ) (h : s.fast x = false) :
    s.first x = s.R * (s.q*(x/(s.p+s.q)) + (x%(s.p+s.q)-s.p)) +
      x/(s.p+s.q) + s.p*s.p := by
  simp only [fast, decide_eq_false_iff_not] at h
  simp only [first, bonus, ite_eq_right h, R]
  let d := x/(s.p+s.q)
  let a := x%(s.p+s.q)-s.p
  have e : x = (s.p+s.q)*d + (a+s.p) := by
    unfold a d
    rw [Nat.sub_add_cancel (by omega), Nat.div_add_mod]
  change s.p*x + (2*s.p+s.q)*a = (3*s.p+s.q)*(s.q*d+a) + d + s.p*s.p
  calc
    _ = s.p*((s.p+s.q)*d + (a+s.p)) + (2*s.p+s.q)*a := by rw [← e]
    _ = _ := by nlinarith only [congrArg (· * d) s.norm]

theorem major_gap {x u : ℕ} (h : x < u) (hx : s.fast x = true) (hu : s.fast u = true) :
    s.first x + (s.p+s.q) ≤ s.first u := by
  rw [s.major_value x hx, s.major_value u hu, ← Nat.mul_succ]
  apply Nat.mul_le_mul_left
  simp only [fast, decide_eq_true_eq] at hx
  rcases ordered (m := s.p+s.q) h with lt | ⟨e,lt⟩
  · have hz := Nat.mul_le_mul_left s.p lt
    rw [Nat.mul_succ] at hz
    omega
  · rw [e]
    omega

theorem minor_gap {x u : ℕ} (h : x < u) (hx : s.fast x = false) (hu : s.fast u = false) :
    s.first x + s.R ≤ s.first u := by
  rw [s.minor_value x hx, s.minor_value u hu]
  have hm : 0 < s.p+s.q := by have := s.pos; omega
  have ht := Nat.mod_lt x hm
  simp only [fast, decide_eq_false_iff_not] at hx hu
  have step : s.q*(x/(s.p+s.q)) + (x%(s.p+s.q)-s.p) + 1 ≤
      s.q*(u/(s.p+s.q)) + (u%(s.p+s.q)-s.p) := by
    rcases ordered (m := s.p+s.q) h with lt | ⟨e,lt⟩
    · have hz := Nat.mul_le_mul_left s.q lt
      rw [Nat.mul_succ] at hz
      omega
    · rw [e]
      omega
  have he := Nat.mul_le_mul_left s.R step
  rw [Nat.mul_succ] at he
  have hh : x/(s.p+s.q) ≤ u/(s.p+s.q) := Nat.div_le_div_right h.le
  omega

end Scale
end TruthMines.Results.TournamentProduct
