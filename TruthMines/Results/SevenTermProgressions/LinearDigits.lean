module

public import TruthMines.Results.SevenTermProgressions.LinearTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first alphabet

Nine of twelve cells remain, trimmed by 1/10000 on each side inside
each cell. All lower digits fit into the unit interval following their
leading digit, so every prefix obeys both margin inequalities.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.SevenTermProgressions.LinearTest

variable {B x : ℤ} {d j : ℕ}

private def symbols (B : ℤ) : Finset ℤ :=
  (Ico B (9999*B) ×ˢ Ico (0 : ℤ) 9).image (fun t => t.1 + (10000*B)*t.2)

private theorem alphabet_size (hB : 0 < B) : (#(symbols B) : ℤ) = 89982*B := by
  have inj : Set.InjOn (fun t : ℤ × ℤ => t.1 + (10000*B)*t.2)
      ↑(Ico B (9999*B) ×ˢ Ico (0 : ℤ) 9) := by
    rintro ⟨s,r⟩ h ⟨s',r'⟩ h' e
    have hs : s ∈ Ico B (9999*B) := (mem_product.mp h).1
    have hs' : s' ∈ Ico B (9999*B) := (mem_product.mp h').1
    rw [mem_Ico] at hs hs'
    change s + 10000*B*r = s' + 10000*B*r' at e
    have ee := congrArg (· % (10000*B)) e
    simp only [Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (show 0 ≤ s by omega) (show s < 10000*B by omega),
      Int.emod_eq_of_lt (show 0 ≤ s' by omega) (show s' < 10000*B by omega)] at ee
    subst s'
    exact Prod.ext rfl (mul_left_cancel₀ (by positivity) (add_left_cancel e))
  rw [symbols, card_image_iff.mpr inj, card_product, Nat.cast_mul,
    Int.card_Ico_of_le _ _ (by omega), Int.card_Ico_of_le _ _ (by omega)]
  ring

private theorem symbols_bound (hB : 0 < B) : symbols B ⊆ Ico 0 (120000*B) := by
  intro x hx
  obtain ⟨⟨s,r⟩,h,rfl⟩ := mem_image.mp hx
  simp only [mem_product, mem_Ico] at h
  have hh := mul_le_mul_of_nonneg_left (show r ≤ 8 by omega) hB.le
  rw [mem_Ico]
  constructor
  · have hs : 0 ≤ s := by omega
    have hr : 0 ≤ r := by omega
    positivity
  · linarith

private theorem valid (hB : 0 < B) (hx : x ∈ words (120000*B) (symbols B) d)
    (hj : j < d) : Valid ((120000*B)^(j+1)) x := by
  let q := 120000*B
  have hq : 0 < q := by unfold q; positivity
  have hs := words_digit hq (symbols_bound hB) hx hj
  obtain ⟨⟨s,r⟩,h,e⟩ := mem_image.mp hs
  simp only [mem_product, mem_Ico] at h
  change s + 10000*B*r = digit q j x at e
  have hp : 0 < q^(j+1) := by positivity
  have hr : 0 ≤ r ∧ r < 9 := h.2
  have h₀ : q^(j+1) ≤ 10000 * (12*(x % q^(j+1)) - r*q^(j+1)) ∧
      q^(j+1) ≤ 10000 * (q^(j+1) - (12*(x % q^(j+1)) - r*q^(j+1))) := by
    have a := Int.emod_nonneg x (show q^j ≠ 0 by positivity)
    have b := Int.emod_lt_of_pos x (show 0 < q^j by positivity)
    have lo := mul_le_mul_of_nonneg_left h.1.1 (show 0 ≤ q^j by positivity)
    have hi := mul_le_mul_of_nonneg_left (show s+1 ≤ 9999*B by omega)
      (show 0 ≤ q^j by positivity)
    rw [split_prefix hq, ← e, pow_succ]
    have eq : q^j * q = q^j * (120000*B) := rfl
    rw [eq]
    constructor <;> linarith
  obtain ⟨he,hf⟩ := period_parts (x := x) (m := 12) (r := r) hp (by omega) (by omega)
  change Valid (q^(j+1)) x
  unfold Valid idx
  rw [he,hf]
  exact ⟨by omega,h₀⟩

theorem linear_pool (hB : 0 < B) (d : ℕ) :
    ∃ C : Finset ℤ, C ⊆ Ico 0 ((120000*B)^d) ∧ Lift Linear (120000*B) 6 d C ∧
      (89982*B)^d ≤ (40000000*(d : ℤ)+1)^7 * #C := by
  have hq : 0 < 120000*B := by positivity
  obtain ⟨C,hC,hl,h⟩ := testLinear.select (S := words (120000*B) (symbols B) d)
    (d := d) hq (fun _ hx _ hj => valid hB hx hj)
  rw [words_card hq (symbols_bound hB), Nat.cast_pow, alphabet_size hB] at h
  exact ⟨C, hC.trans (words_bound hq (symbols_bound hB)), hl, h⟩

end TruthMines.Results.SevenTermProgressions.LinearTest
