module

public import TruthMines.Results.FiveTermProgressions.Tiles
public import TruthMines.Results.SixTermProgressions.Alphabet
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Five-position digit pairs

One tile of the grid accounts for 32 B² pairs of base-q digits. The
whole pixel is admissible, so the preceding lower digits are arbitrary.
-/

@[expose] public section

open Finset
namespace TruthMines.Results.FiveTermProgressions
open SevenTermProgressions SixTermProgressions

attribute [local irreducible] tiles

def radix (B : ℤ) := 18432000*B
def letters : ℤ := 21911510736000

def block (B : ℤ) (t : ℤ × ℤ) :=
  Ico (32*B*t.1) (32*B*(t.1+1)) ×ˢ Ico (B*t.2) (B*(t.2+1))

def pairs (B : ℤ) := tiles.biUnion (block B)
def alphabet (B : ℤ) := (pairs B).image fun t => t.1+radix B*t.2

variable {B a b s t x : ℤ} {d j : ℕ}

theorem radix_pos (h : 0 < B) : 0 < radix B := by unfold radix; positivity

private theorem slot {q : ℤ} (h : 0 < q) (ha : x ∈ Ico (q*a) (q*(a+1))) :
    x / q = a := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp ha
  have H := (Int.le_ediv_iff_mul_le h).mpr (show a*q ≤ x by rwa [mul_comm])
  have K := (Int.ediv_lt_iff_lt_mul h).mpr (show x < (a+1)*q by rwa [mul_comm])
  omega

private theorem block_index (h : 0 < B) (ha : (s,t) ∈ block B (a,b)) :
    (s/(32*B),t/B) = (a,b) := by
  exact Prod.ext (slot (by positivity) (mem_product.mp ha).1) (slot h (mem_product.mp ha).2)

private theorem pairs_card (h : 0 < B) : (#(pairs B) : ℤ) = letters*B^2 := by
  have dis : (↑tiles : Set (ℤ × ℤ)).PairwiseDisjoint (block B) := by
    rintro ⟨a,b⟩ _ ⟨c,e⟩ _ hne
    apply disjoint_left.mpr
    rintro ⟨s,t⟩ H K
    exact hne ((block_index h H).symm.trans (block_index h K))
  have C (z : ℤ × ℤ) : (#(block B z) : ℤ) = 32*B^2 := by
    unfold block
    rw [card_product,Nat.cast_mul,Int.card_Ico_of_le _ _ (by linarith),
      Int.card_Ico_of_le _ _ (by linarith)]
    ring
  rw [pairs,card_biUnion dis,Nat.cast_sum]
  simp only [C,sum_const,nsmul_eq_mul,tile_count]
  unfold letters
  ring

private theorem ranges (h : 0 < B) (hm : (s,t) ∈ pairs B) :
    0 ≤ s ∧ s < radix B ∧ 0 ≤ t ∧ t < radix B := by
  obtain ⟨⟨a,b⟩,ha,hb⟩ := mem_biUnion.mp hm
  obtain ⟨l,r,u,v⟩ := tile_bounds ha
  simp only [block,mem_product,mem_Ico] at hb
  have hi := mul_le_mul_of_nonneg_left (show a+1 ≤ 192000 by omega) h.le
  have hj := mul_le_mul_of_nonneg_left (show b+1 ≤ 5760000 by omega) h.le
  unfold radix
  exact ⟨(by positivity : 0 ≤ 32*B*a).trans hb.1.1,by linarith,
    (by positivity : 0 ≤ B*b).trans hb.2.1,by linarith⟩

theorem alphabet_card (h : 0 < B) : (#(alphabet B) : ℤ) = letters*B^2 := by
  rw [alphabet,card_image_iff.mpr _, pairs_card h]
  rintro ⟨s,t⟩ H ⟨s',t'⟩ K e
  have a := ranges h H
  have b := ranges h K
  have A := unpack (r := t) a.1 a.2.1
  have C := unpack (r := t') b.1 b.2.1
  change s+radix B*t = s'+radix B*t' at e
  rw [e] at A
  exact Prod.ext (A.1.symm.trans C.1) (A.2.symm.trans C.2)

theorem alphabet_bound (h : 0 < B) : alphabet B ⊆ Ico 0 ((radix B)^2) := by
  intro x hx
  obtain ⟨⟨s,t⟩,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨lo,hi,rl,rh⟩ := ranges h ht
  have hq := radix_pos h
  have he : t+1 ≤ radix B := by omega
  rw [mem_Ico]
  exact ⟨by dsimp; positivity, by dsimp; linarith [mul_le_mul_of_nonneg_left he hq.le]⟩

private theorem locate {p q l i m z : ℤ} (hp : 0 < p) (hq : 0 < q)
    (hi : i ∈ Ico (q*m) (q*(m+1))) (hl : 0 ≤ l ∧ l < p)
    (hz : q*z = l + p*i) : m*p ≤ z ∧ z < (m+1)*p := by
  obtain ⟨li,ri⟩ := mem_Ico.mp hi
  constructor
  · apply le_of_mul_le_mul_left _ hq
    linarith only [hz,hl.1,mul_le_mul_of_nonneg_left li hp.le]
  · apply lt_of_mul_lt_mul_left _ hq.le
    have H := mul_le_mul_of_nonneg_left (show i+1 ≤ q*(m+1) by omega) hp.le
    linarith only [hz,hl.2,H]

theorem valid (h : 0 < B) (hx : x ∈ words ((radix B)^2) (alphabet B) d) (hj : j < d) :
    let q := radix B
    let p := q^(2*d)
    let T := first q d j x
    Allowed p T (second q d j x) ∧ (p ≤ 160000*(T-9*p) ∨ p ≤ 160000*(9*p-T)) := by
  have hq := radix_pos h
  have hm := words_digit (by positivity) (alphabet_bound h) hx hj
  obtain ⟨⟨s,t⟩,H,E⟩ := mem_image.mp hm
  obtain ⟨lo,hi,_⟩ := ranges h H
  change s+radix B*t = _ at E
  rw [two_digits hq] at E
  have he := unpack (r := t) lo hi
  rw [E] at he
  have h₁ := digit_bound hq (2*j) x
  have hf := unpack (r := digit (radix B) (2*j+1) x) h₁.1 h₁.2
  have el := hf.1.symm.trans he.1
  have er := hf.2.symm.trans he.2
  obtain ⟨⟨a,b⟩,ha,hb⟩ := mem_biUnion.mp H
  obtain ⟨hs,ht⟩ := mem_product.mp hb
  dsimp only [block] at hs ht
  dsimp only
  apply tile_allowed (by positivity) ha
  · apply locate (by positivity) (by positivity) hs
      (pref_bound hq (D := 2*d) (k := 2*j) (by omega) x)
    have e := pref_split hq (D := 2*d) (k := 2*j) (by omega) x
    rw [el] at e
    unfold first
    unfold radix at *
    linarith only [e]
  · have g := locate (p := (radix B)^(2*d)) (by positivity) h ht
      (pref_bound hq (D := 2*d) (k := 2*j+1) (by omega) x)
      (z := 288000*(second (radix B) d j x + 4*(radix B)^(2*d))) (by
        have e := pref_split hq (D := 2*d) (k := 2*j+1) (by omega) x
        rw [er] at e
        unfold second
        unfold radix at *
        linarith only [e])
    exact g

end TruthMines.Results.FiveTermProgressions
