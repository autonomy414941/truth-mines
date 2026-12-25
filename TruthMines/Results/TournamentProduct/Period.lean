module

public import TruthMines.Results.TournamentProduct.Score
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Use an odd number of long runs per half-period. One turn of the
doubled strip then advances the score by exactly R times the number
of colors, while a product edge advances it by at most that much
minus R.
-/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.TournamentProduct

namespace Scale
variable (s : Scale)

/-- The construction is available at every odd multiple of L R. -/
def blocks (j : ℕ) := s.R * (2*j+1)
def order (j : ℕ) := s.L * s.blocks j
def colors (j : ℕ) := 2*(s.p+1) * s.L * (2*j+1)

theorem colors_pos (j : ℕ) : 0 < s.colors j := by
  unfold colors
  have := s.l_pos
  positivity

theorem colors_mul (j : ℕ) : s.R * s.colors j = 2*(s.p+1) * s.order j := by
  unfold colors order blocks
  ring

theorem margin (j : ℕ) : s.p*s.p + s.R + s.p*s.L ≤ s.order j := by
  have h : s.p+1 ≤ s.blocks j := by
    have := s.pos
    unfold blocks R
    nlinarith
  have e := Nat.mul_le_mul_right s.L h
  unfold order
  nlinarith only [e, s.budget]

theorem flip (j y : ℕ) : s.slow (y+s.order j) = !(s.slow y) := by
  have h : s.blocks j % 2 = 1 := by
    have e : s.R % 2 = 1 := s.odd
    unfold blocks
    rw [Nat.mul_mod, e]
    omega
  unfold slow order
  rw [Nat.add_mul_div_left y _ s.l_pos]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem period (j x y : ℕ) :
    s.score x (y+2*s.order j) = s.score x y + s.R * s.colors j := by
  have hz : s.zig (y+2*s.order j) = s.zig y := by
    have ht : s.slow (y+2*s.order j) = s.slow y := by
      rw [two_mul, ← Nat.add_assoc, s.flip, s.flip, Bool.not_not]
    unfold zig
    rw [ht, order, show 2*(s.L*s.blocks j) = s.L*(2*s.blocks j) by ring,
      Nat.add_mul_mod_self_left]
  rw [s.colors_mul]
  unfold score second
  rw [hz, order, show 2*(s.L*s.blocks j) = s.L*(2*s.blocks j) by ring,
    Nat.add_mul_div_left y _ s.l_pos]
  ring

theorem upper (j : ℕ) {x u y v : ℕ} (hx : u < x+s.order j) (hy : v < y+s.order j) :
    s.score u v + s.R ≤ s.score x y + s.R * s.colors j := by
  have h₁ := Nat.mul_le_mul_left s.p hx.le
  rw [Nat.mul_add] at h₁
  have h₂ := Nat.mul_le_mul_left s.p (show v+s.zig v ≤ y+s.zig y+s.order j+s.L by
    have := s.zig_le v
    omega)
  rw [Nat.mul_add s.p _ s.L, Nat.mul_add s.p (y+s.zig y)] at h₂
  have h₃ : s.L*(v/s.L) ≤ s.L*(y/s.L) + s.order j := by
    have he := Nat.div_le_div_right (c := s.L) hy.le
    rw [order, Nat.add_mul_div_left y _ s.l_pos] at he
    rw [order, ← Nat.mul_add]
    exact Nat.mul_le_mul_left _ he
  rw [s.colors_mul, Nat.mul_assoc, Nat.add_mul, one_mul]
  have h₄ := s.bonus_le u
  have h₅ := s.margin j
  unfold score first second
  omega

end Scale
end TruthMines.Results.TournamentProduct
