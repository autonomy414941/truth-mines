module

public import TruthMines.Results.TournamentProduct.Lift
public import TruthMines.Results.TournamentProduct.Period
import Mathlib.Data.Nat.ModEq

/-! Quotient by the score increment and wrap the colors around the strip. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.TournamentProduct

namespace Scale
variable (s : Scale)

def paint (j x y : ℕ) : Fin (s.colors j) :=
  ⟨(s.score x y / s.R) % s.colors j, Nat.mod_lt _ (s.colors_pos j)⟩

theorem paint_period (j x y : ℕ) : s.paint j x (y+2*s.order j) = s.paint j x y := by
  apply Fin.ext
  change (s.score x (y+2*s.order j) / s.R) % s.colors j =
    (s.score x y / s.R) % s.colors j
  rw [s.period, Nat.add_mul_div_left _ _ s.r_pos, Nat.add_mod_right]

private theorem distinct {a b d k : ℕ} (hd : 0 < d) (lo : a + d ≤ b)
    (hi : b + d ≤ a + d*k) : a/d % k ≠ b/d % k := by
  have he := Nat.div_le_div_right (c := d) lo
  have hf := Nat.div_le_div_right (c := d) hi
  rw [Nat.add_div_right _ hd] at he
  rw [Nat.add_div_right _ hd, Nat.add_mul_div_left _ _ hd] at hf
  intro h
  have eq : a/d ≡ b/d [MOD k] := h
  exact (not_lt_of_ge (eq.symm.le_of_lt_add hf)) he

theorem separates (j x u y v : ℕ) (ha : s.fast x = s.slow y) (hb : s.fast u = s.slow v)
    (hx : x < u) (hu : u < x+s.order j) (hy : y < v) (hv : v < y+s.order j) :
    s.paint j x y ≠ s.paint j u v := by
  intro e
  exact distinct s.r_pos (s.gain hx hy ha hb) (s.upper j hu hv) (congrArg Fin.val e)

/-- Explicit coloring for all orders up to the strip size. -/
theorem colorable (j : ℕ) {n : ℕ} (hn : n ≤ s.order j) :
    (product (switched n s.fast) (switched n s.slow)).Colorable (s.colors j) :=
  lift_coloring hn (s.flip j) (s.paint j) (s.paint_period j) (s.separates j)

end Scale
end TruthMines.Results.TournamentProduct
