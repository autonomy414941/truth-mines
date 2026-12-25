module

public import TruthMines.Results.Green25.Scales
public import TruthMines.Results.Green25.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral midpoints in a digit box

One extra parity bit per digit ensures that every same-colored pair has
a coordinatewise integral midpoint. The digit encoding then takes the
midpoint identity to an identity of ordinary integers.
-/

@[expose] public section

open Finset Real

namespace TruthMines.Results.Green25
noncomputable section

abbrev Palette (t L d : ℕ) :=
  (Fin d → Bool) × Fin (2^(4*d)) × (Fin L → Fin (labels t L))

variable {t L d : ℕ}

theorem palette_size (hd : d = t*L^2) :
    Fintype.card (Palette t L d) = 2^(9*d) := by
  unfold Palette
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
  rw [Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  unfold labels
  rw [← pow_mul, ← pow_add, ← pow_add, hd]
  congr 1
  ring

private theorem diameter (hd : 0 < d) (x y : Box L d) :
    dist (point x) (point y) < 2^L * √d := by
  have hb (i : Fin d) : dist ((x i).val : ℝ) ((y i).val : ℝ) < (2:ℝ)^L := by
    have hx : ((x i).val : ℝ) < 2^L := by exact_mod_cast (x i).isLt
    have hy : ((y i).val : ℝ) < 2^L := by exact_mod_cast (y i).isLt
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (x i).val,
      Nat.cast_nonneg (α := ℝ) (y i).val]
  have hu : dist (point x) (point y)^2 < ((2:ℝ)^L * √d)^2 := by
    rw [EuclideanSpace.dist_sq_eq]
    have hn : (univ : Finset (Fin d)).Nonempty := ⟨⟨0,hd⟩, mem_univ _⟩
    apply lt_of_lt_of_eq (sum_lt_sum_of_nonempty hn (fun i _ =>
      pow_lt_pow_left₀ (hb i) dist_nonneg (by decide : 2 ≠ 0)))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, Real.sq_sqrt (by positivity),
      mul_comm]
  exact lt_of_not_ge fun h => hu.not_ge (pow_le_pow_left₀ (by positivity) h _)

private def halfDigit {B : ℕ} (x y : Fin B) : Fin B :=
  ⟨(x.val + y.val) / 2, by omega⟩

theorem box_coloring (hL : 0 < L) (hd : d = t*L^2) (hpos : 0 < d) :
    ∃ (E : Finset (Box L d)) (c : Box L d → Palette t L d),
      exp ((t:ℝ)/16) * E.card ≤ 3 * L * (↑(2^L : ℕ) : ℝ)^d ∧
      ∀ x y, x ∉ E → y ∉ E → x ≠ y → c x = c y →
        ∃ z ∈ E, (finFunctionFinEquiv x).val + (finFunctionFinEquiv y).val =
          2 * (finFunctionFinEquiv z).val := by
  obtain ⟨E, b, hb, hc⟩ := all_scales (point (L := L)) hL hd
    (by positivity : 0 < √(d:ℝ))
  obtain ⟨q,hq⟩ := separate_short L d hpos
  let c : Box L d → Palette t L d := fun x => (fun i => decide ((x i).val % 2 = 0), q x, b x)
  refine ⟨E, c, by simpa [Box] using hb, ?_⟩
  intro x y hx hy hn he
  let z := fun i => halfDigit (x i) (y i)
  have hz (i) : (x i).val + (y i).val = (z i).val + (z i).val := by
    have hp := congrFun (congrArg Prod.fst he) i
    simp only [c, decide_eq_decide] at hp
    dsimp [z, halfDigit]
    omega
  have hm : point x + point y = point z + point z := by
    ext i
    change ((x i).val : ℝ) + (y i).val = (z i).val + (z i).val
    exact_mod_cast hz i
  refine ⟨z, hc x y z hx hy (hq x y (congrArg Prod.fst (congrArg Prod.snd he)) hn)
    (diameter hpos x y) (congrArg Prod.snd (congrArg Prod.snd he)) hm, ?_⟩
  rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply, finFunctionFinEquiv_apply,
    ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← add_mul, hz, ← two_mul, mul_assoc]

end
end TruthMines.Results.Green25
