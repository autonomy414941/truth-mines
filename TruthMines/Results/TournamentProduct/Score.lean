module

public import TruthMines.Results.TournamentProduct.ShortRuns
import Mathlib.Tactic.Linarith

/-! The second summand of the score rises twice as quickly in a run
of ones, and is constant in a run of zeros. The extra L at each
change of run pays for any drop in the bonus of the first summand. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.TournamentProduct

namespace Scale
variable (s : Scale)

def slow (y : ℕ) : Bool := decide (y/s.L % 2 = 0)

def zig (y : ℕ) : ℕ :=
  if s.slow y then y % s.L else s.L - y % s.L

def second (y : ℕ) := s.p * (y + s.zig y) + s.L * (y/s.L)

def score (x y : ℕ) := s.first x + s.second y

theorem zig_le (y : ℕ) : s.zig y ≤ s.L := by
  have := Nat.mod_lt y s.l_pos
  unfold zig
  split <;> omega

private theorem next_run {y v : ℕ} (h : y/s.L < v/s.L) :
    y + s.zig y ≤ v + s.zig v := by
  have hy := Nat.div_add_mod y s.L
  have hv := Nat.div_add_mod v s.L
  have ry := Nat.mod_lt y s.l_pos
  have rv := Nat.mod_lt v s.l_pos
  by_cases he : y/s.L+1 = v/s.L
  · have hh := congrArg (s.L * ·) he
    rw [Nat.mul_succ] at hh
    simp only [zig, slow, decide_eq_true_eq]
    split_ifs <;> omega
  · have hh := Nat.mul_le_mul_left s.L (show y/s.L+2 ≤ v/s.L by omega)
    rw [Nat.mul_add, Nat.mul_two] at hh
    have := s.zig_le y
    omega

theorem second_gap {y v : ℕ} (h : y/s.L < v/s.L) : s.second y + s.L ≤ s.second v := by
  have hz := Nat.mul_le_mul_left s.p (s.next_run h)
  have he := Nat.mul_le_mul_left s.L h
  rw [Nat.mul_succ] at he
  unfold second
  omega

private theorem second_major {y v : ℕ} (h : y < v) (he : y/s.L = v/s.L)
    (hy : s.slow y = true) : s.second y + 2*s.p ≤ s.second v := by
  have hv : s.slow v = true := by unfold slow; rw [← he]; exact hy
  have ty := Nat.div_add_mod y s.L
  have tv := Nat.div_add_mod v s.L
  rw [he] at ty
  simp only [second, zig, hy, hv, ite_true, he]
  have e := Nat.mul_le_mul_left s.p (show y+y%s.L+2 ≤ v+v%s.L by omega)
  rw [Nat.mul_add, Nat.mul_two] at e
  omega

private theorem second_minor {y v : ℕ} (he : y/s.L = v/s.L)
    (hy : s.slow y = false) : s.second y = s.second v := by
  have hv : s.slow v = false := by unfold slow; rw [← he]; exact hy
  have ty := Nat.div_add_mod y s.L
  have tv := Nat.div_add_mod v s.L
  have ry := Nat.mod_lt y s.l_pos
  have rv := Nat.mod_lt v s.l_pos
  rw [he] at ty
  simp only [second, zig, hy, hv, Bool.false_eq_true, ite_false, he]
  rw [show y+(s.L-y%s.L) = v+(s.L-v%s.L) by omega]

/-- Every strictly increasing step through matching positions gains
at least 3p+q, even when it crosses a run boundary. -/
theorem gain {x u y v : ℕ} (hx : x < u) (hy : y < v)
    (ha : s.fast x = s.slow y) (hb : s.fast u = s.slow v) :
    s.score x y + s.R ≤ s.score u v := by
  unfold score
  have hle : y/s.L ≤ v/s.L := Nat.div_le_div_right hy.le
  rcases hle.lt_or_eq with lt | he
  · have h₁ := s.second_gap lt
    have h₂ := s.bonus_le x
    have h₃ := s.budget
    have h₄ := Nat.mul_le_mul_left s.p hx.le
    unfold first
    omega
  · have eq : s.slow y = s.slow v := by unfold slow; rw [he]
    rw [← eq] at hb
    cases h : s.slow y with
    | true =>
      have h₁ := s.major_gap hx (ha.trans h) (hb.trans h)
      have h₂ := s.second_major hy he h
      unfold R
      omega
    | false =>
      have h₁ := s.minor_gap hx (ha.trans h) (hb.trans h)
      rw [s.second_minor he h]
      omega

end Scale
end TruthMines.Results.TournamentProduct
