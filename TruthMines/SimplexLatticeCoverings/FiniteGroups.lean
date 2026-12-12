import TruthMines.SimplexLatticeCoverings.Correction

/-!
# One correction in every dimension

The ordinary labels exhaust the nonzero elements of a group of order
`d+1`. We can instead get order `d+2` when the nonzero elements of that
group sum to zero. The last, implicit label then supplies the missing
element. Odd cyclic groups and products of two even cyclic groups suffice.
-/

namespace TruthMines.SimplexLatticeCoverings
open Finset

variable {d : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
private theorem reaches_one (g : Fin d → G) (a : G)
    (h : a = 0 ∨ ∃ j, directions g j = a) : Reaches (directions g) 1 a := by
  rcases h with rfl | ⟨j, rfl⟩
  · exact ⟨[], by simp, by simp⟩
  · exact ⟨[j], by simp, by simp⟩

private theorem labels {ι : Type*} [Fintype ι] (hc : Fintype.card G = Fintype.card ι + 1) :
    ∃ e : Option ι ≃ G, e none = 0 := by
  classical
  let e : Option ι ≃ G := Fintype.equivOfCardEq (by rw [Fintype.card_option, hc])
  exact ⟨e.trans (Equiv.swap (e none) 0), Equiv.swap_apply_left _ _⟩

private theorem ordinary_labels (hc : Fintype.card G = d + 1) :
    ∃ g : Fin d → G, ∀ a, Reaches (directions g) 1 a := by
  obtain ⟨e, he⟩ := labels (G := G) (ι := Fin d) (by simpa using hc)
  refine ⟨fun i => e (some i), fun a => reaches_one _ _ ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective a
  cases j with
  | none => exact Or.inl he
  | some i => exact Or.inr ⟨some i, rfl⟩

private theorem extra_label (hc : Fintype.card G = d + 2) (hs : ∑ a : G, a = 0) :
    ∃ g : Fin d → G, ∀ a, Reaches (directions g) 1 a := by
  obtain ⟨e, he⟩ := labels (G := G) (ι := Option (Fin d)) (by simpa using hc)
  have heq : ∑ i, e i = 0 := (Fintype.sum_equiv e e id (fun _ => rfl)).trans hs
  rw [Fintype.sum_option, he, zero_add, Fintype.sum_option] at heq
  refine ⟨fun i => e (some (some i)), fun a => reaches_one _ _ ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective a
  rcases j with _ | (_ | i)
  · exact Or.inl he
  · exact Or.inr ⟨none, (eq_neg_of_add_eq_zero_left heq).symm⟩
  · exact Or.inr ⟨some i, rfl⟩

private theorem twice_sum_zero (H : Type*) [AddCommGroup H] [Fintype H] :
    (2 : ℕ) • ∑ a : H, a = 0 := by
  have he : (∑ a : H, -a) = ∑ a : H, a :=
    Fintype.sum_equiv (Equiv.neg H) (fun a => -a) id (fun _ => rfl)
  rw [sum_neg_distrib] at he
  rw [two_nsmul]
  exact neg_eq_iff_add_eq_zero.mp he

private theorem odd_sum {n : ℕ} [NeZero n] (ho : n % 2 = 1) :
    ∑ a : ZMod n, a = 0 := by
  let s := ∑ a : ZMod n, a
  have h : n • s = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have h2 : (2 : ℕ) • s = 0 := twice_sum_zero _
  conv_lhs at h => lhs; rw [show n = n / 2 * 2 + 1 by omega]
  rw [add_smul, mul_smul, h2, smul_zero, zero_add,
    one_smul] at h
  exact h

private theorem double_sum {m : ℕ} [NeZero m] (he : m % 2 = 0) :
    ∑ a : ZMod 2 × ZMod m, a = 0 := by
  apply Prod.ext
  · rw [Prod.fst_sum, Fintype.sum_prod_type, sum_comm]
    simp only [sum_const, card_univ, ZMod.card, Prod.fst_zero]
    conv_lhs => lhs; rw [show m = m / 2 * 2 by omega]
    rw [mul_smul, twice_sum_zero, smul_zero]
  · rw [Prod.snd_sum, Fintype.sum_prod_type]
    simp only [sum_const, card_univ, ZMod.card, Prod.snd_zero]
    exact twice_sum_zero _

/-- Order of the finite quotient used for one correction. -/
def quotientOrder (d : ℕ) := if d % 4 = 0 then d + 1 else d + 2

/-- Index and covering radius over both the grid and the reals. -/
theorem one_correction_cover (hd : 0 < d) :
    ∃ L : AddSubgroup (Grid d), L.index = quotientOrder d * (d + 1) ^ (d - 1) ∧
      GridCover L (gridRadius d 1) ∧ SimplexCover L (gridRadius d 1 + d) := by
  unfold quotientOrder
  split
  · obtain ⟨g, hg⟩ := ordinary_labels (G := ZMod (d + 1)) (ZMod.card (d + 1))
    simpa only [ZMod.card] using lift_cover hd 1 g hg
  · rename_i h
    by_cases hodd : (d + 2) % 2 = 1
    · obtain ⟨g, hg⟩ := extra_label (G := ZMod (d + 2)) (ZMod.card (d + 2)) (odd_sum hodd)
      simpa only [ZMod.card] using lift_cover hd 1 g hg
    · let m := (d + 2) / 2
      have : NeZero m := ⟨by unfold m; omega⟩
      have hc : Fintype.card (ZMod 2 × ZMod m) = d + 2 := by
        rw [Fintype.card_prod, ZMod.card, ZMod.card]
        unfold m
        omega
      obtain ⟨g, hg⟩ := extra_label hc (double_sum (by unfold m; omega))
      simpa only [hc] using lift_cover hd 1 g hg

end TruthMines.SimplexLatticeCoverings
