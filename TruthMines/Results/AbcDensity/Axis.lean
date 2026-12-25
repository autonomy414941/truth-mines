module

public import TruthMines.Results.AbcDensity.Residue

/-!
# Congruences at the three coefficients

Cyclic permutation lets us treat either sign of the congruence with
the same argument. The two other squarefree coefficients can be
cancelled since the original solution is primitive.
-/

@[expose] public section

open Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory.ABC.Effective

namespace TruthMines.Results.AbcDensity

variable {i j k t : RawTriple} {s : ℤ}

def turn (i : RawTriple) : RawTriple := (i.2.1,i.2.2,i.1)

structure Axis (s : ℤ) (i : RawTriple) : Prop where
  ha : 0 < i.1
  hb : 0 < i.2.1
  hc : 0 < i.2.2
  ab : i.1.Coprime i.2.1
  ac : i.1.Coprime i.2.2
  rel : (i.1:ℤ) ∣ (i.2.1:ℤ) - s*i.2.2

lemma axes (hi : Admissible i) : Axis 1 i ∧ Axis 1 (turn i) ∧ Axis (-1) (turn (turn i)) := by
  have hc := sum_pos hi
  have hab := hi.2.2.2
  have hac : i.1.Coprime i.2.2 := by rw [← hi.2.2.1,Nat.coprime_self_add_right]; exact hab
  have hbc : i.2.1.Coprime i.2.2 := by rw [← hi.2.2.1,Nat.coprime_add_self_right]; exact hab.symm
  refine ⟨⟨hi.1,hi.2.1,hc,hab,hac,?_⟩,⟨hi.2.1,hc,hi.1,hbc,hab.symm,?_⟩,
    ⟨hc,hi.1,hi.2.1,hac.symm,hbc.symm,?_⟩⟩ <;> simp [turn,← hi.2.2.1]

def label (t i j : RawTriple) :=
  mark t.1 (root i.2.1) (root i.2.2) (root j.2.1) (root j.2.2)

lemma coeffs_turn (h : coeffs i = t) : coeffs (turn i) = turn t := by rw [← h]; rfl

lemma Axis.coprime (hi : Axis s i) (h : coeffs i = t) :
    t.1.Coprime (t.2.1 * t.2.2) := by
  rw [← h]
  exact (Nat.Coprime.of_dvd (coeff_dvd hi.ha) (coeff_dvd hi.hb) hi.ab).mul_right
    (Nat.Coprime.of_dvd (coeff_dvd hi.ha) (coeff_dvd hi.hc) hi.ac)

lemma Axis.squared (hi : Axis s i) (hj : Axis s j)
    (h : coeffs i = t) (h' : coeffs j = t) :
    (t.1:ℤ) ∣ ((root i.2.1:ℤ)*root j.2.2)^2 - ((root i.2.2:ℤ)*root j.2.1)^2 := by
  have h₁ : t.1 ∣ i.1 := by rw [← h]; exact coeff_dvd hi.ha
  have h₂ : t.1 ∣ j.1 := by rw [← h']; exact coeff_dvd hj.ha
  have he : (t.1:ℤ) ∣ (i.2.1:ℤ)*j.2.2 - (i.2.2:ℤ)*j.2.1 := by
    have hu := (Int.natCast_dvd_natCast.mpr h₁).trans hi.rel
    have hv := (Int.natCast_dvd_natCast.mpr h₂).trans hj.rel
    convert dvd_sub (dvd_mul_of_dvd_left hu (j.2.2:ℤ))
      (dvd_mul_of_dvd_left hv (i.2.2:ℤ)) using 1
    ring
  have hf (k : RawTriple) (hk : Axis s k) (hc : coeffs k = t) :
      (k.2.1:ℤ) = t.2.1*(root k.2.1:ℤ)^2 ∧ (k.2.2:ℤ) = t.2.2*(root k.2.2:ℤ)^2 := by
    rw [← hc]
    simp only [coeffs,← Nat.cast_pow,← Nat.cast_mul,split_root hk.hb,split_root hk.hc,and_self]
  rw [(hf i hi h).1,(hf i hi h).2,(hf j hj h').1,(hf j hj h').2] at he
  apply (hi.coprime h).isCoprime.dvd_of_dvd_mul_left
  rw [Nat.cast_mul]
  convert he using 1
  ring

lemma Axis.compatible (hi : Axis s i) (hj : Axis s j) (hk : Axis s k)
    (h : coeffs i = t) (h' : coeffs j = t) (h'' : coeffs k = t)
    (he : label t i k = label t j k) :
    (t.1:ℤ) ∣ cross (root i.2.1) (root i.2.2) (root j.2.1) (root j.2.2) := by
  have hp : 0 < t.1 := by rw [← h]; exact coeff_pos hi.ha
  have hs : Squarefree t.1 := by rw [← h]; exact coeff_squarefree hi.ha
  have hb : t.1.Coprime (root k.2.2) := by
    rw [← h'']
    exact Nat.Coprime.of_dvd (coeff_dvd hk.ha) (root_dvd_self hk.hc) hk.ac
  exact mark_eq_cross hp hs hb (hi.squared hk h h'') (hj.squared hk h' h'') he

end TruthMines.Results.AbcDensity
