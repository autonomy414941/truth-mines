module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Characters
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# The height polynomial has a simple root at every chosen prime

In reciprocal squares its two possible roots have product 5·126².
Precisely one of the two is a square in the residue field.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

variable {p : ℕ} [Fact p.Prime]

theorem height_mod (m t : ℕ) :
    (height t : ZMod m) = 1 - 480*(t : ZMod m)^2 + 79380*(t : ZMod m)^4 := by
  have e := congrArg (Int.castRingHom (ZMod m)) (height_eq t)
  simpa using e

private theorem product_nonsquare (h : Progression p) : ¬IsSquare (79380 : ZMod p) := by
  have hp := h.bound
  have h₁ : (14 : ZMod p) ≠ 0 := by simpa using small_unit (a := 14) (p := p) (by decide) (by omega)
  have h₂ : (9 : ZMod p) ≠ 0 := by simpa using small_unit (a := 9) (p := p) (by decide) (by omega)
  have hh : (126 : ZMod p) ≠ 0 := by
    rw [show (126 : ZMod p) = 14*9 by norm_num]
    exact mul_ne_zero h₁ h₂
  intro hs
  obtain ⟨v,hv⟩ := hs.exists_sq
  apply h.characters.five
  refine ⟨v/126,?_⟩
  field_simp
  linear_combination hv

private theorem reciprocal (h : Progression p) :
    ∃ y : ZMod p, y ≠ 0 ∧ (y^2)^2 - 480*y^2 + 79380 = 0 := by
  obtain ⟨v,hv⟩ := h.characters.neg.exists_sq
  have hp : (240+66*v)*(240-66*v) = 79380 := by linear_combination 4356*hv
  have hn := product_nonsquare h
  have hz : (79380 : ZMod p) ≠ 0 := fun he => hn (he.symm ▸ IsSquare.zero)
  have he : IsSquare (240+66*v) ∨ IsSquare (240-66*v) := by
    by_contra! bad
    exact hn (hp ▸ pair_square bad.1 bad.2)
  rcases he with eq | eq
  · obtain ⟨y,hy⟩ := eq.exists_sq
    refine ⟨y,?_,?_⟩
    · intro h₀
      rw [hy,h₀] at hp
      exact hz (by simpa using hp.symm)
    · rw [← hy]
      linear_combination -4356*hv
  · obtain ⟨y,hy⟩ := eq.exists_sq
    refine ⟨y,?_,?_⟩
    · intro h₀
      rw [hy,h₀] at hp
      exact hz (by simpa using hp.symm)
    · rw [← hy]
      linear_combination -4356*hv

theorem simple_root (h : Progression p) :
    ∃ x : ZMod p, 1-480*x^2+79380*x^4 = 0 ∧ -960*x+317520*x^3 ≠ 0 := by
  obtain ⟨y,hy,he⟩ := reciprocal h
  have ht : 1-480*(y⁻¹)^2+79380*(y⁻¹)^4 = 0 := by
    field_simp
    linear_combination he
  refine ⟨y⁻¹,ht,?_⟩
  intro hd
  have hh : 4*(240*(y⁻¹)^2-1) = 0 := by linear_combination y⁻¹*hd - 4*ht
  have hp := h.bound
  have h₄ : (4 : ZMod p) ≠ 0 := by simpa using small_unit (a := 4) (p := p) (by decide) (by omega)
  have h₅ : (5 : ZMod p) ≠ 0 := by simpa using small_unit (a := 5) (p := p) (by decide) (by omega)
  have h₆ : (66 : ZMod p) ≠ 0 := by simpa using small_unit (a := 66) (p := p) (by decide) (by omega)
  have hx := (mul_eq_zero.mp hh).resolve_left h₄
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h₆) h₅) (pow_ne_zero 4 (inv_ne_zero hy))
  linear_combination ht - (240*(y⁻¹)^2-1)*hx

end Pencil

end Bend

end

end TruthMines.ElevenTwist
