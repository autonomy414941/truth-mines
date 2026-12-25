module

public import TruthMines.Results.LocalDegeneracy.Shearer

/-!
# Positivity in the symmetric local lemma range
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LocalDegeneracy

variable {V : Type*}

namespace Zone

variable {Z : Zone V} {p : V → ℚ} {u : ℚ}

/-- Removing a set of vertices changes the polynomial by a controlled fraction. -/
private theorem estimates (h : 0 ≤ u) (small : u ≤ 1/2)
    (degree : ∀ x, #(Z.near x) * u ≤ 1/2) (cap : ∀ x, 0 ≤ p x ∧ p x ≤ u/2)
    (W : Finset V) :
    0 < Z.poly p W ∧ ∀ S ⊆ W,
      (1-#(W \ S)*u)*Z.poly p S ≤ Z.poly p W ∧ Z.poly p W ≤ Z.poly p S := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    have step {x} (hx : x ∈ W) :
        (1-u)*Z.poly p (W.erase x) ≤ Z.poly p W ∧ Z.poly p W ≤ Z.poly p (W.erase x) := by
      let T := W.erase x
      let R := T \ Z.near x
      have sub : T ⊂ W := erase_ssubset hx
      have sub' : R ⊆ T := sdiff_subset
      have pos := (ih R (lt_of_le_of_lt sub' sub)).1
      have lower := ((ih T sub).2 R sub').1
      have card : #(T \ R) ≤ #(Z.near x) := by
        apply card_le_card
        intro y hy
        obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
        exact by_contra fun e => hn (mem_sdiff.mpr ⟨hy, e⟩)
      have deg := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) h).trans (degree x)
      have ratio : Z.poly p R ≤ 2*Z.poly p T := by
        nlinarith only [lower, mul_le_mul_of_nonneg_right deg pos.le]
      have eq : Z.poly p W = Z.poly p T - p x * Z.poly p R := by
        simpa only [T, R, insert_erase hx] using Z.deletion p T (notMem_erase x W)
      rw [eq]
      change (1-u)*Z.poly p T ≤ _ ∧ _ ≤ Z.poly p T
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_right (cap x).2 pos.le,
          mul_le_mul_of_nonneg_left ratio h]
      · exact sub_le_self _ (mul_nonneg (cap x).1 pos.le)
    constructor
    · by_cases hw : W.Nonempty
      · obtain ⟨x, hx⟩ := hw
        exact lt_of_lt_of_le (mul_pos (by linarith) (ih _ (erase_ssubset hx)).1) (step hx).1
      · simp [not_nonempty_iff_eq_empty.mp hw]
    intro S sub
    by_cases same : W ⊆ S
    · simp [Subset.antisymm sub same]
    obtain ⟨x, hx⟩ := sdiff_nonempty.mpr same
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    have ss : S ⊆ W.erase x := subset_erase.mpr ⟨sub, hn⟩
    obtain ⟨lo, hi⟩ := (ih _ (erase_ssubset hx)).2 S ss
    have card : #(W \ S) = #(W.erase x \ S) + 1 := by
      have := card_sdiff_add_card_eq_card sub
      have := card_sdiff_add_card_eq_card ss
      have := card_erase_add_one hx
      omega
    rw [card, Nat.cast_add, Nat.cast_one]
    exact ⟨by nlinarith only [lo, (step hx).1, mul_le_mul_of_nonneg_left hi h],
      (step hx).2.trans hi⟩

theorem initial (h : 0 ≤ u) (small : u ≤ 1/2)
    (degree : ∀ x, #(Z.near x) * u ≤ 1/2) (cap : ∀ x, 0 ≤ p x ∧ p x ≤ u/2) :
    Z.Safe p := fun W => (estimates h small degree cap W).1

end Zone

end TruthMines.Results.LocalDegeneracy
