module

public import TruthMines.Results.GeneralizedSidon.BlockCounts

/-!
# Four blocks with an alternating second block

The parameters allow the second and third blocks to slide and change length
independently of the final interval. This avoids losing several positions
when the representation budget is not divisible by six.
-/

@[expose] public section

set_option autoImplicit false
namespace TruthMines.Results.GeneralizedSidon
open Finset

/-- Two full intervals flank a block of step two, then a long final interval. -/
def blockUnion4 (a b h c d t l : ℕ) : Finset ℕ :=
  block 0 1 a ∪ (block b 2 h ∪ block c 1 d) ∪ block t 1 l

theorem blockUnion4_size {a b h c d t l : ℕ}
    (hab : a ≤ b) (hbc : b + 2*h ≤ c) (hct : c + d ≤ t) :
    (blockUnion4 a b h c d t l).card = a + h + d + l ∧
    ∀ x ∈ blockUnion4 a b h c d t l, x < t + l := by
  have bounds (x : ℕ) (hx : x ∈ block 0 1 a ∪ (block b 2 h ∪ block c 1 d)) :
      x < t := by
    simp only [mem_union] at hx
    rcases hx with hx | hx | hx <;> have := block_bounds hx <;> omega
  unfold blockUnion4
  constructor
  · rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
        card_block _ _ _ (by decide), card_block _ _ _ (by decide),
        card_block _ _ _ (by decide), card_block _ _ _ (by decide)]
    · omega
    · exact disjoint_left.mpr fun _ hx hy => by
        have := block_bounds hx
        have := block_bounds hy
        omega
    · apply disjoint_left.mpr
      intro x hx hy
      have := block_bounds hx
      rcases mem_union.mp hy with hy | hy <;> have := block_bounds hy <;> omega
    · exact disjoint_left.mpr fun x hx hy => by
        have := bounds x hx
        have := block_bounds hy
        omega
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact (bounds x hx).trans_le (Nat.le_add_right _ _)
    · have := block_bounds hx
      omega

private theorem expand_square (A B : Finset ℕ) (s : ℕ) :
    reps (A ∪ B) (A ∪ B) s ≤ reps A A s + 2 * reps A B s + reps B B s := by
  have ha := reps_union A B A s
  rw [reps_comm (A ∪ B) A, reps_comm B A] at ha
  have hb := reps_union A B B s
  rw [reps_comm (A ∪ B) B] at hb
  have := reps_union A B (A ∪ B) s
  omega

/-- At sums at least `t`, the first interval can only meet the last one. -/
private theorem short_square {a b h c d t s : ℕ}
    (hab : a ≤ b) (hbc : b + 2*h = c) (hct : c + d + a ≤ t) (hs : t ≤ s) :
    let A := block 0 1 a
    let B := block b 2 h
    let C := block c 1 d
    reps (A ∪ (B ∪ C)) (A ∪ (B ∪ C)) s ≤
      reps B B s + 2 * reps B C s + reps C C s := by
  intro A B C
  have hAA := reps_bounds 0 1 a 0 1 a s (by decide)
  have hAB := reps_bounds 0 1 a b 2 h s (by decide)
  have hAC := reps_bounds 0 1 a c 1 d s (by decide)
  have hA := reps_union B C A s
  rw [reps_comm (B ∪ C) A, reps_comm B A, reps_comm C A] at hA
  have h₁ := expand_square A (B ∪ C) s
  have h₂ := expand_square B C s
  dsimp only at hAA hAB hAC
  dsimp only [A, B, C] at *
  omega

private theorem middle_bound {b h c d s : ℕ} (hbc : b + 2*h = c) :
    let B := block b 2 h
    let C := block c 1 d
    reps B B s + 2 * reps B C s + reps C C s ≤ max (2*h) d := by
  have hBB := reps_bounds b 2 h b 2 h s (by decide)
  have hBC := reps_bounds b 2 h c 1 d s (by decide)
  have hCC := reps_bounds c 1 d c 1 d s (by decide)
  dsimp only at *
  by_cases hs : s < 2*c <;> omega

set_option maxHeartbeats 800000 in
/-- Sufficient linear inequalities on the endpoints of the four blocks. -/
theorem blockUnion4_bound {a b h c d t l g : ℕ}
    (hab : a ≤ b) (hbc : b + 2*h = c) (hct : c + d + a ≤ t)
    (hd : a ≤ d) (hd' : d ≤ a + 1) (hl : a + l = c + d)
    (hgap : 2*h ≤ a + 1)
    (hfirst : 2*a + d ≤ g) (hwidth : 2*h + 2*d ≤ g)
    (hjoin : 2*a + 2*(c+d) + 1 ≤ g + t + b)
    (hlast : l + c + 2*d ≤ g + t) (hlg : l ≤ g) (s : ℕ) :
    reps (blockUnion4 a b h c d t l) (blockUnion4 a b h c d t l) s ≤ g := by
  let A := block 0 1 a
  let B := block b 2 h
  let C := block c 1 d
  let T := block t 1 l
  let W := A ∪ (B ∪ C)
  have hmain := expand_square W T s
  have hmix : reps W T s ≤ reps A T s + reps B T s + reps C T s := by
    have := reps_union A (B ∪ C) T s
    have := reps_union B C T s
    dsimp only [W] at *
    omega
  have hAT := reps_bounds 0 1 a t 1 l s (by decide)
  have hBT := reps_bounds b 2 h t 1 l s (by decide)
  have hCT := reps_bounds c 1 d t 1 l s (by decide)
  have hTT := reps_bounds t 1 l t 1 l s (by decide)
  dsimp only at hAT hBT hCT hTT
  have hnoT : s < 2*t → reps T T s = 0 := by
    dsimp only [T]
    clear hAT hBT hCT
    omega
  change reps (W ∪ T) (W ∪ T) s ≤ g
  by_cases hs : s < t
  · have hw : reps W W s ≤ a + (h + d) := by
      apply (reps_le _ _ _).trans
      apply (card_union_le A (B ∪ C)).trans
      apply Nat.add_le_add (card_block 0 1 a (by decide)).le
      exact (card_union_le B C).trans (Nat.add_le_add
        (card_block b 2 h (by decide)).le (card_block c 1 d (by decide)).le)
    have z := hnoT (by omega)
    clear hTT
    dsimp only [W, A, B, C, T] at *
    omega
  have hw := short_square hab hbc hct (le_of_not_gt hs)
  dsimp only at hw
  by_cases hsb : s < t + b
  · have hm := middle_bound (s := s) (d := d) hbc
    dsimp only at hm
    have z := hnoT (by omega)
    have ha := hAT.1
    clear hTT hAT
    dsimp only [W, A, B, C, T] at *
    omega
  have hBB := reps_bounds b 2 h b 2 h s (by decide)
  have hBC := reps_bounds b 2 h c 1 d s (by decide)
  have hCC := reps_bounds c 1 d c 1 d s (by decide)
  dsimp only at hBB hBC hCC
  have hzero : reps B B s = 0 ∧ reps B C s = 0 := by
    dsimp only [B, C] at *
    clear hCC hTT hAT hBT hCT
    omega
  clear hBB hBC
  dsimp only [W, A, B, C, T] at *
  by_cases hsc : s < t + c
  · have z := hnoT (by omega)
    have ha := hAT.1
    clear hAT hTT
    omega
  have hzero' : reps W W s = 0 := by
    dsimp only [W, A, B, C]
    clear hAT hBT hCT hTT
    omega
  dsimp only [W, A, B, C] at hzero'
  clear hw hCC
  by_cases hst : s < 2*t
  · have z := hnoT hst
    have hb := hBT.1
    clear hTT hBT
    omega
  have az : reps A T s = 0 := by
    dsimp only [A, T]
    clear hBT hCT hTT
    omega
  dsimp only [A, T] at az
  clear hAT
  omega

end TruthMines.Results.GeneralizedSidon
