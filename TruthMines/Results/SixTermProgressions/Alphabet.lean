module

public import TruthMines.Results.SixTermProgressions.Coordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An alphabet of 149 cells

Each letter consists of two consecutive digits. The first is trimmed
at each end of its cell. The second uses a translation by four units
to put all labels in the ordinary digit interval.
-/

@[expose] public section

open Finset
namespace TruthMines.Results.SixTermProgressions
open SevenTermProgressions

def base (B : ℤ) := 5760000*B
def count : ℤ := 2145573180000

def first (q : ℤ) (d j : ℕ) (x : ℤ) := 36 * pref q (2*d) (2*j+1) x
def second (q : ℤ) (d j : ℕ) (x : ℤ) :=
  64 * pref q (2*d) (2*j+2) x - 4*q^(2*d)

def Margin (p t : ℤ) := ∀ n : ℤ, p ≤ 160000*(t-n*p) ∨ p ≤ 160000*(n*p-t)

def tiles : Finset (ℤ × ℤ) :=
  ((Ico 0 1 ×ˢ Ico 4 13) ∪ (Ico 1 4 ×ˢ Ico 4 16) ∪ (Ico 4 8 ×ˢ Ico 4 20) ∪
   (Ico 8 9 ×ˢ Ico 10 26) ∪ (Ico 9 12 ×ˢ Ico 0 4) ∪ (Ico 9 12 ×ˢ Ico 16 20))

private theorem tile_count : #tiles = 149 := by decide +kernel

private theorem tile_spec {a b : ℤ} (h : (a,b) ∈ tiles) :
    Cell 1 a (b-4) ∧ 0 ≤ a ∧ a < 12 ∧ 0 ≤ b ∧ b < 26 := by
  simp only [tiles, mem_union, mem_product, mem_Ico] at h
  unfold Cell High
  omega

attribute [local irreducible] tiles

def small (B : ℤ) := Ico B (159999*B) ×ˢ Ico 0 (90000*B)
def pair (B : ℤ) (p : (ℤ × ℤ) × (ℤ × ℤ)) :=
  (p.2.1 + (160000*B)*p.1.1, p.2.2 + (90000*B)*p.1.2)
def pack (B : ℤ) (p : (ℤ × ℤ) × (ℤ × ℤ)) :=
  (pair B p).1 + base B * (pair B p).2

def pairAlphabet (B : ℤ) := (tiles ×ˢ small B).image (pack B)

variable {B a b s t x : ℤ} {d j : ℕ}

theorem base_pos (h : 0 < B) : 0 < base B := by unfold base; positivity

private theorem digits_ok (h : 0 < B) (ha : (a,b) ∈ tiles) (hs : (s,t) ∈ small B) :
    let l := s + (160000*B)*a
    let r := t + (90000*B)*b
    0 ≤ l ∧ l < base B ∧ 0 ≤ r ∧ r < base B := by
  obtain ⟨_,a₀,a₁,b₀,b₁⟩ := tile_spec ha
  simp only [small, mem_product, mem_Ico] at hs
  unfold base
  dsimp only
  have H := mul_le_mul_of_nonneg_left (show a ≤ 11 by omega) h.le
  have I := mul_le_mul_of_nonneg_left (show b ≤ 25 by omega) h.le
  constructor
  · have hs0 : 0 ≤ s := by omega
    positivity
  have ht0 : 0 ≤ t := by omega
  refine ⟨by linarith, by positivity, by linarith⟩

theorem unpack {q l r : ℤ} (hl : 0 ≤ l) (hu : l < q) :
    (l+q*r) % q = l ∧ (l+q*r)/q = r := by
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hl hu,
    Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt hl hu, zero_add]
  exact ⟨rfl,rfl⟩

theorem alphabet_card (h : 0 < B) : (#(pairAlphabet B) : ℤ) = count*B^2 := by
  have inj : Set.InjOn (pack B) ↑(tiles ×ˢ small B) := by
    rintro ⟨⟨a,b⟩,s,t⟩ H ⟨⟨a',b'⟩,s',t'⟩ H' e
    change ((a,b),s,t) ∈ tiles ×ˢ small B at H
    change ((a',b'),s',t') ∈ tiles ×ˢ small B at H'
    obtain ⟨ha,hs⟩ := mem_product.mp H
    obtain ⟨ha',hs'⟩ := mem_product.mp H'
    obtain ⟨lo,hi,_⟩ := digits_ok h ha hs
    obtain ⟨lo',hi',_⟩ := digits_ok h ha' hs'
    dsimp only [pack, pair] at e
    have X := unpack (r := t+(90000*B)*b) lo hi
    have X' := unpack (r := t'+(90000*B)*b') lo' hi'
    rw [e] at X
    have f := X.1.symm.trans X'.1
    have g := X.2.symm.trans X'.2
    simp only [small,mem_product,mem_Ico] at hs hs'
    have h₁ := unpack (q := 160000*B) (r := a) (show 0 ≤ s by omega) (by omega)
    rw [f] at h₁
    have h₂ := unpack (q := 160000*B) (r := a') (show 0 ≤ s' by omega) (by omega)
    have h₃ := unpack (q := 90000*B) (r := b) (show 0 ≤ t by omega) (by omega)
    rw [g] at h₃
    have h₄ := unpack (q := 90000*B) (r := b') (show 0 ≤ t' by omega) (by omega)
    exact Prod.ext (Prod.ext (h₁.2.symm.trans h₂.2) (h₃.2.symm.trans h₄.2))
      (Prod.ext (h₁.1.symm.trans h₂.1) (h₃.1.symm.trans h₄.1))
  rw [pairAlphabet, card_image_iff.mpr inj, card_product, tile_count, small, card_product,
    Nat.cast_mul, Nat.cast_mul, Int.card_Ico_of_le _ _ (by omega),
    Int.card_Ico_of_le _ _ (by omega)]
  unfold count
  ring

theorem alphabet_bound (h : 0 < B) : pairAlphabet B ⊆ Ico 0 ((base B)^2) := by
  intro x hx
  obtain ⟨⟨⟨a,b⟩,s,t⟩,H,rfl⟩ := mem_image.mp hx
  obtain ⟨ha,hs⟩ := mem_product.mp H
  obtain ⟨lo,hi,rl,rh⟩ := digits_ok h ha hs
  simp only [pack, pair, mem_Ico]
  have hq := base_pos h
  have he : t+90000*B*b+1 ≤ base B := by omega
  exact ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left he hq.le]⟩

theorem two_digits {q : ℤ} (h : 0 < q) (j : ℕ) (x : ℤ) :
    digit (q^2) j x = digit q (2*j) x + q*digit q (2*j+1) x := by
  have E := split_prefix h 1 (x/q^(2*j))
  simp only [digit, pow_one, Int.ediv_ediv, not_lt.mpr (pow_nonneg h.le (2*j)), false_and, ite_false, sub_zero] at E
  unfold digit
  rw [←pow_mul, pow_succ q (2*j)]
  exact E

private theorem scale_cell {p T U : ℤ} (hp : 0 < p) (h : (a,b) ∈ tiles)
    (ht : a*p ≤ T ∧ T < (a+1)*p)
    (hu : (b-4)*p ≤ U ∧ U < (b-4+1)*p) : Cell p T U := by
  have grow {r z l k : ℤ} (hz : r*p ≤ z ∧ z < (r+1)*p) (hl : l ≤ r) (hk : r < k) :
      l*p ≤ z ∧ z < k*p :=
    ⟨le_trans (mul_le_mul_of_nonneg_right hl hp.le) hz.1,
      hz.2.trans_le (mul_le_mul_of_nonneg_right (by omega) hp.le)⟩
  have h' := (tile_spec h).1
  simp only [Cell,High,mul_one] at h' ⊢
  rcases h' with H|H|H|H|H
  · have l := grow ht H.1 H.2.1
    have r := grow hu H.2.2.1 H.2.2.2
    norm_num at l r
    omega
  · have l := grow ht H.1 H.2.1
    have r := grow hu H.2.2.1 H.2.2.2
    norm_num at l r
    omega
  · have l := grow ht H.1 H.2.1
    have r := grow hu H.2.2.1 H.2.2.2
    norm_num at l r
    omega
  · have l := grow ht H.1 H.2.1
    have r := grow hu H.2.2.1 H.2.2.2
    omega
  · have l := grow ht H.1 H.2.1
    rcases H.2.2 with J|J
    · have r := grow hu J.1 J.2
      norm_num at r
      omega
    · have r := grow hu J.1 J.2
      omega

private theorem placed {p l r T U : ℤ} (hp : 0 < p) (h : 0 < B) (ha : (a,b) ∈ tiles)
    (hs : (s,t) ∈ small B) (lo : 0 ≤ l ∧ l < p) (hi : 0 ≤ r ∧ r < p)
    (ht : base B * T = 36*(l + p*(s + 160000*B*a)))
    (hu : base B * (U+4*p) = 64*(r + p*(t + 90000*B*b))) :
    Cell p T U ∧ Margin p T := by
  simp only [small,mem_product,mem_Ico] at hs
  have A : p ≤ 160000*(T-a*p) := by
    apply le_of_mul_le_mul_left _ h
    unfold base at ht
    linarith only [ht,lo.1,mul_le_mul_of_nonneg_left hs.1.1 hp.le]
  have C : p ≤ 160000*((a+1)*p-T) := by
    apply le_of_mul_le_mul_left _ h
    unfold base at ht
    linarith only [ht,lo.2,mul_le_mul_of_nonneg_left (show s+1 ≤ 159999*B by omega) hp.le]
  constructor
  · apply scale_cell hp ha (by constructor <;> linarith only [A,C,hp])
    unfold base at hu
    constructor
    · apply le_of_mul_le_mul_left _ h
      linarith only [hu,hi.1,mul_nonneg hp.le hs.2.1]
    · apply lt_of_mul_lt_mul_left _ h.le
      linarith only [hu,hi.2,mul_le_mul_of_nonneg_left (show t+1 ≤ 90000*B by omega) hp.le]
  · intro n
    by_cases hn : n ≤ a
    · left; linarith only [A,mul_le_mul_of_nonneg_right hn hp.le]
    · right; linarith only [C,mul_le_mul_of_nonneg_right (show a+1 ≤ n by omega) hp.le]

theorem valid (h : 0 < B) (hx : x ∈ words ((base B)^2) (pairAlphabet B) d) (hj : j < d) :
    Cell ((base B)^(2*d)) (first (base B) d j x) (second (base B) d j x) ∧
    Margin ((base B)^(2*d)) (first (base B) d j x) := by
  have hq := base_pos h
  have hm := words_digit (by positivity) (alphabet_bound h) hx hj
  obtain ⟨⟨⟨a,b⟩,s,t⟩,H,E⟩ := mem_image.mp hm
  obtain ⟨ha,hs⟩ := mem_product.mp H
  obtain ⟨lo,hi,rl,rh⟩ := digits_ok h ha hs
  simp only [pack,pair,two_digits hq] at E
  have he := unpack (r := t+90000*B*b) lo hi
  rw [E] at he
  have h₁ := digit_bound hq (2*j) x
  have hf := unpack (r := digit (base B) (2*j+1) x) h₁.1 h₁.2
  have el := hf.1.symm.trans he.1
  have er := hf.2.symm.trans he.2
  apply placed (by positivity) h ha hs (pref_bound hq (D := 2*d) (k := 2*j) (by omega) x)
    (pref_bound hq (D := 2*d) (k := 2*j+1) (by omega) x)
  · unfold first
    rw [mul_left_comm, pref_split hq (by omega), el]
  · unfold second
    rw [sub_add_cancel, mul_left_comm, pref_split hq (k := 2*j+1) (by omega), er]

end TruthMines.Results.SixTermProgressions
