/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.PlaquetteIncidence
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-! # The four-colour affine rainbow partition of even periodic four-lattices

The directions are labelled by the genuine finite field with four elements;
a parity-affine link colouring assigns each colour exactly once to every
plaquette and exactly once among the four outgoing links of each site.
The construction works at period two as well as at larger even periods.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.Rainbow

open scoped BigOperators
open Finset
open TruthMines.Core.MeasureTheory.GaugeTheory

abbrev F4 := GaloisField 2 2

local instance : Fintype F4 := Fintype.ofFinite F4

theorem f4_card : Fintype.card F4 = 4 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card (p := 2) (n := 2) (by decide)]
  norm_num

/-- The four-element field has an element distinct from zero and one. -/
theorem exists_f4_nontrivial : ∃ w : F4, w ≠ 0 ∧ w ≠ 1 := by
  classical
  by_contra! h
  have hi : Function.Injective (fun w : F4 => if w = 0 then (0 : Fin 2) else 1) := by
    intro a b hab
    by_cases ha : a=0 <;> by_cases hb : b=0
    · exact ha.trans hb.symm
    · simp [ha,hb] at hab
    · simp [ha,hb] at hab
    · exact (h a ha).trans (h b hb).symm
  have hc := Fintype.card_le_of_injective _ hi
  rw [f4_card, Fintype.card_fin] at hc
  omega

/-- Either of the two nontrivial primitive elements of the field of four
elements; used consistently to label all four lattice directions. -/
def rainbowOmega : F4 := Classical.choose exists_f4_nontrivial

theorem rainbowOmega_ne_zero : rainbowOmega ≠ 0 :=
  (Classical.choose_spec exists_f4_nontrivial).1

theorem rainbowOmega_ne_one : rainbowOmega ≠ 1 :=
  (Classical.choose_spec exists_f4_nontrivial).2

theorem rainbowOmega_cube : rainbowOmega ^ 3 = 1 := by
  have h := FiniteField.pow_card_sub_one_eq_one rainbowOmega rainbowOmega_ne_zero
  rw [f4_card] at h
  exact h

theorem rainbowOmega_sq : rainbowOmega ^ 2 = rainbowOmega + 1 := by
  have h : (rainbowOmega - 1) * (rainbowOmega ^ 2 + rainbowOmega + 1) = 0 := by
    linear_combination rainbowOmega_cube
  have hp := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr rainbowOmega_ne_one)
  exact CharTwo.add_eq_zero.mp (by simpa only [add_assoc] using hp)

private theorem rainbowOmega_sq_ne_zero : rainbowOmega ^ 2 ≠ 0 :=
  pow_ne_zero _ rainbowOmega_ne_zero

private theorem rainbowOmega_sq_ne_one : rainbowOmega ^ 2 ≠ 1 := by
  rw [rainbowOmega_sq]
  intro h
  exact rainbowOmega_ne_zero (add_right_cancel (show rainbowOmega + 1 = 0 + 1 by simpa using h))

private theorem rainbowOmega_sq_ne_omega : rainbowOmega ^ 2 ≠ rainbowOmega := by
  rw [rainbowOmega_sq]
  intro h
  exact one_ne_zero (add_left_cancel (show rainbowOmega + 1 = rainbowOmega + 0 by simpa using h))

/-- The prescribed ordering 0, 1, ω, ω² of the four labelled directions. -/
def rainbowDirection : Fin 4 → F4 :=
  ![0, 1, rainbowOmega, rainbowOmega ^ 2]

theorem rainbowDirection_injective : Function.Injective rainbowDirection := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [rainbowDirection, rainbowOmega_ne_zero, rainbowOmega_ne_zero.symm,
      rainbowOmega_ne_one, rainbowOmega_ne_one.symm, rainbowOmega_sq_ne_zero,
      rainbowOmega_sq_ne_zero.symm, rainbowOmega_sq_ne_one, rainbowOmega_sq_ne_one.symm,
      rainbowOmega_sq_ne_omega, rainbowOmega_sq_ne_omega.symm, CharTwo.neg_eq]

theorem rainbowDirection_bijective : Function.Bijective rainbowDirection :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rainbowDirection_injective, by rw [Fintype.card_fin, f4_card]⟩

variable {L : Fin 4 → ℕ}

/-- Parity on each periodic coordinate, well-defined because its period is even. -/
def parityBit (hL : ∀ ν, 2 ∣ L ν) (x : Site4D L) (ν : Fin 4) : ZMod 2 :=
  ZMod.castHom (hL ν) (ZMod 2) (x ν)

theorem parityBit_shift (hL : ∀ ν, 2 ∣ L ν) (x : Site4D L) (μ ν : Fin 4) :
    parityBit hL (shiftSite x μ) ν = parityBit hL x ν + if ν = μ then 1 else 0 := by
  by_cases h : ν = μ
  · subst ν
    unfold parityBit shiftSite
    simp only [Function.update_self, if_pos rfl, map_add,map_one]
  · simp [parityBit, shiftSite,h]

/-- The explicit parity-affine rainbow colouring, in the actual field F4. -/
def rainbowColor (hL : ∀ ν, 2 ∣ L ν) (e : Link4D L) : F4 :=
  rainbowOmega ^ 2 * rainbowDirection e.2 +
    ∑ ν : Fin 4, algebraMap (ZMod 2) F4 (parityBit hL e.1 ν) *
      (rainbowDirection e.2 + rainbowDirection ν)

theorem rainbowColor_shift (hL : ∀ ν, 2 ∣ L ν) (x : Site4D L) (i j : Fin 4) :
    rainbowColor hL (shiftSite x j, i) =
      rainbowColor hL (x, i) + (rainbowDirection i + rainbowDirection j) := by
  classical
  unfold rainbowColor
  dsimp only [Prod.fst, Prod.snd]
  simp only [parityBit_shift, map_add, add_mul, Finset.sum_add_distrib]
  have hsum :
      (∑ ν : Fin 4, algebraMap (ZMod 2) F4 (if ν = j then 1 else 0) *
        (rainbowDirection i + rainbowDirection ν)) =
        rainbowDirection i + rainbowDirection j := by
    simp [apply_ite]
  rw [hsum]
  ring

private def rainbowSlope (hL : ∀ ν, 2 ∣ L ν) (x : Site4D L) : F4 :=
  rainbowOmega ^ 2 + algebraMap (ZMod 2) F4 (∑ ν, parityBit hL x ν)

private def rainbowOffset (hL : ∀ ν, 2 ∣ L ν) (x : Site4D L) : F4 :=
  ∑ ν, algebraMap (ZMod 2) F4 (parityBit hL x ν) * rainbowDirection ν

private theorem rainbowColor_affine (hL : ∀ ν, 2 ∣ L ν) (x : Site4D L) (i : Fin 4) :
    rainbowColor hL (x,i) =
      rainbowSlope hL x * rainbowDirection i + rainbowOffset hL x := by
  unfold rainbowColor rainbowSlope rainbowOffset
  simp only [map_sum, mul_add, Finset.sum_add_distrib, Finset.sum_mul, add_mul]
  ring

private theorem bitSum_eq_zero_or_one (hL : ∀ ν, 2 ∣ L ν) (x : Site4D L) :
    (∑ ν, parityBit hL x ν) = 0 ∨ (∑ ν, parityBit hL x ν) = 1 := by
  have h : ∀ s : ZMod 2, s=0 ∨ s=1 := by decide
  exact h _

private theorem rainbowSlope_ne_zero (hL : ∀ ν, 2 ∣ L ν) (x : Site4D L) :
    rainbowSlope hL x ≠ 0 := by
  rcases bitSum_eq_zero_or_one hL x with h | h
  · simpa [rainbowSlope, h] using rainbowOmega_sq_ne_zero
  · have he : rainbowSlope hL x = rainbowOmega := by
      rw [rainbowSlope, h, map_one, rainbowOmega_sq, CharTwo.add_cancel_right]
    rw [he]
    exact rainbowOmega_ne_zero

private theorem rainbowSlope_ne_one (hL : ∀ ν, 2 ∣ L ν) (x : Site4D L) :
    rainbowSlope hL x ≠ 1 := by
  rcases bitSum_eq_zero_or_one hL x with h | h
  · simpa [rainbowSlope, h] using rainbowOmega_sq_ne_one
  · have he : rainbowSlope hL x = rainbowOmega := by
      rw [rainbowSlope, h, map_one, rainbowOmega_sq, CharTwo.add_cancel_right]
    rw [he]
    exact rainbowOmega_ne_one

/-- Every site has exactly one outgoing link of each colour. -/
theorem rainbowColorAt_bijective (hL : ∀ ν, 2 ∣ L ν) (x : Site4D L) :
    Function.Bijective (fun i : Fin 4 => rainbowColor hL (x,i)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by rw [Fintype.card_fin, f4_card]⟩
  intro i j h
  simp only [rainbowColor_affine] at h
  exact rainbowDirection_injective (mul_left_cancel₀ (rainbowSlope_ne_zero hL x)
    (add_right_cancel h))

private theorem fourColours_injective {a b δ : F4}
    (hab : a ≠ b) (hd : δ ≠ 0) (hcross : a + b ≠ δ) :
    Function.Injective (![a, b + δ, a + δ, b] : Fin 4 → F4) := by
  have hac : a ≠ b + δ := fun h => hcross
    ((CharTwo.add_eq_iff_eq_add).mpr (by simpa only [add_comm] using h))
  have hbd : b ≠ a + δ := by
    intro h
    exact hcross (by rw [add_comm]; exact (CharTwo.add_eq_iff_eq_add).mpr
      (by simpa only [add_comm] using h))
  have haa : a ≠ a + δ := by
    intro h
    exact hd (add_left_cancel (show a + δ = a + 0 by simpa using h.symm))
  have hbb : b ≠ b + δ := by
    intro h
    exact hd (add_left_cancel (show b + δ = b + 0 by simpa using h.symm))
  have hcd : a + δ ≠ b + δ := fun h => hab (add_right_cancel h)
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- The four boundary occurrences of every positively oriented plaquette
have all four colours, with no collisions, on every even periodic torus. -/
theorem rainbowPlaquette_bijective (hL : ∀ ν, 2 ∣ L ν) (p : Plaquette4D L) :
    Function.Bijective (fun k : Fin 4 => rainbowColor hL (WilsonGradient.plaquetteEdge p k)) := by
  classical
  rcases p with ⟨⟨x,i,j⟩, hij⟩
  let a := rainbowColor hL (x,i)
  let b := rainbowColor hL (x,j)
  let δ := rainbowDirection i + rainbowDirection j
  have hab : a ≠ b := fun h => (ne_of_lt hij) ((rainbowColorAt_bijective hL x).1 h)
  have hd : δ ≠ 0 := fun h =>
    (ne_of_lt hij) (rainbowDirection_injective (CharTwo.add_eq_zero.mp h))
  have hac : a + b = rainbowSlope hL x * δ := by
    dsimp [a,b,δ]
    rw [rainbowColor_affine, rainbowColor_affine]
    calc
      _ = rainbowSlope hL x * (rainbowDirection i + rainbowDirection j) +
          (rainbowOffset hL x + rainbowOffset hL x) := by ring
      _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
  have hcross : a + b ≠ δ := by
    intro h
    apply rainbowSlope_ne_one hL x
    exact mul_right_cancel₀ hd (by simpa only [one_mul] using hac.symm.trans h)
  have he : (fun k : Fin 4 => rainbowColor hL
      (WilsonGradient.plaquetteEdge (L:=L) ⟨(x,i,j),hij⟩ k)) =
      (![a, b + δ, a + δ, b] : Fin 4 → F4) := by
    funext k
    fin_cases k <;>
      simp [WilsonGradient.plaquetteEdge, rainbowColor_shift, a,b,δ, add_comm]
  rw [he]
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fourColours_injective hab hd hcross, by rw [Fintype.card_fin, f4_card]⟩

theorem rainbowPlaquette_unique (hL : ∀ ν, 2 ∣ L ν) (p : Plaquette4D L) (c : F4) :
    ∃! k : Fin 4, rainbowColor hL (WilsonGradient.plaquetteEdge p k) = c := by
  have h := rainbowPlaquette_bijective hL p
  obtain ⟨k,hk⟩ := h.2 c
  exact ⟨k,hk,fun j hj => h.1 (hj.trans hk.symm)⟩

def rainbowClass [∀ ν, NeZero (L ν)] (hL : ∀ ν, 2 ∣ L ν) (c : F4) :
    Finset (Link4D L) :=
  by
    classical
    exact Finset.univ.filter (fun e => rainbowColor hL e = c)

theorem mem_rainbowClass [∀ ν, NeZero (L ν)] (hL : ∀ ν, 2 ∣ L ν) (c : F4)
    (e : Link4D L) : e ∈ rainbowClass hL c ↔ rainbowColor hL e = c := by
  classical
  simp [rainbowClass]

/-- The class has one link per actual site, rather than just an average share. -/
theorem card_rainbowClass [∀ ν, NeZero (L ν)] (hL : ∀ ν, 2 ∣ L ν) (c : F4) :
    (rainbowClass hL c).card = Fintype.card (Site4D L) := by
  classical
  let f : rainbowClass hL c → Site4D L := fun e => e.1.1
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨⟨x,i⟩,hi⟩ ⟨⟨y,j⟩,hj⟩ he
      change x = y at he
      subst y
      have hij : i=j := (rainbowColorAt_bijective hL x).1
        (((mem_rainbowClass hL c (x,i)).mp hi).trans
          ((mem_rainbowClass hL c (x,j)).mp hj).symm)
      subst j
      rfl
    · intro x
      obtain ⟨i,hi⟩ := (rainbowColorAt_bijective hL x).2 c
      exact ⟨⟨(x,i),(mem_rainbowClass hL c (x,i)).mpr hi⟩,rfl⟩
  rw [← Fintype.card_coe]
  exact Fintype.card_of_bijective hb

end TruthMines.Core.MeasureTheory.GaugeTheory.Rainbow
end
