module

public import TruthMines.Results.CyclicTripleBasis.Design
public import TruthMines.Results.CyclicTripleBasis.LiftMatrix

/-! # Three-dimensional matrices for the lift

Give all vertices different integer identifiers in one interval (a,2a].
The rows read the square, the constant one and the identifier, except
that a vertex incident to the mark must be silent in the square row.
A single global row will supply the missing square row at the chosen mark.
-/

@[expose] public section

open scoped Classical
open Matrix

namespace TruthMines.Results.CyclicTripleBasis.Design

variable {V S : Type} {q : ℕ} (D : Design V S q)

def used (r : ZMod q) (v : V) := D.good r ∧ ∃ e i, D.edge r e i = v

lemma distinct {s : ZMod q} (hs : D.good s) (e : S) :
    Function.Injective (D.edge s e) := by
  intro i j h
  have H := D.matching s hs (a₁ := (e,i)) (a₂ := (e,j)) h
  exact congrArg Prod.snd H

lemma free {s r : ZMod q} (hs : D.good s) (e : S) (h : r ≠ s) :
    ∃ i, ¬ D.used r (D.edge s e i) := by
  by_contra! H
  exact h (D.unique s hs e r (H 0).1 (fun i => by
    obtain ⟨f, j, hj⟩ := (H i).2
    exact ⟨f, j, hj.symm⟩)).symm

variable [Fintype V]

noncomputable def ident (v : V) := label v + Fintype.card V

lemma ident_bounds (v : V) : (Fintype.card V : ℤ) < ident v ∧
    ident v ≤ 2 * (Fintype.card V : ℤ) := by
  unfold ident label
  have := (Fintype.equivFin V v).isLt
  omega

lemma ident_inj : Function.Injective (ident (V := V)) :=
  fun _ _ h => label_inj (add_right_cancel h)

private lemma unequal (x y z : ℤ) (hy : 0 < y) (hz : 0 < z)
    (hyx : y < 2 * x) (hzx : z < 2 * x) : x * (y + z) - y * z ≠ 0 := by
  nlinarith [mul_lt_mul_of_pos_right hyx hz, mul_lt_mul_of_pos_right hzx hy]

private lemma nonzero (x y z : ℤ) (n : ℕ)
    (hx : (n : ℤ) < x ∧ x ≤ 2 * n) (hy : (n : ℤ) < y ∧ y ≤ 2 * n)
    (hz : (n : ℤ) < z ∧ z ≤ 2 * n)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a b c : ℤ) (ha : a = x ^ 2 ∨ a = 0) (hb : b = y ^ 2 ∨ b = 0)
    (hc : c = z ^ 2 ∨ c = 0) (h : a = x ^ 2 ∨ b = y ^ 2 ∨ c = z ^ 2) :
    a * (z - y) + b * (x - z) + c * (y - x) ≠ 0 := by
  have hx0 : 0 < x := by omega
  have hy0 : 0 < y := by omega
  have hz0 : 0 < z := by omega
  have A := sub_ne_zero.mpr hxy
  have B := sub_ne_zero.mpr hxz
  have C := sub_ne_zero.mpr hyz
  have X := unequal x y z hy0 hz0 (by omega) (by omega)
  have Y := unequal y z x hz0 hx0 (by omega) (by omega)
  have Z := unequal z x y hx0 hy0 (by omega) (by omega)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · convert mul_ne_zero (mul_ne_zero A (sub_ne_zero.mpr hxz.symm)) C using 1
    ring_nf
  · convert mul_ne_zero A Z using 1
    ring_nf
  · convert mul_ne_zero (sub_ne_zero.mpr hxz.symm) Y using 1
    ring_nf
  · simpa only [zero_mul, add_zero] using
      mul_ne_zero (pow_ne_zero 2 hx0.ne') (sub_ne_zero.mpr hyz.symm)
  · convert mul_ne_zero C X using 1
    ring_nf
  · simpa only [zero_mul, add_zero, zero_add] using mul_ne_zero (pow_ne_zero 2 hy0.ne') B
  · simpa only [zero_mul, zero_add] using
      mul_ne_zero (pow_ne_zero 2 hz0.ne') (sub_ne_zero.mpr hxy.symm)
  · rcases h with h | h | h <;> nlinarith

noncomputable def square (r : ZMod q) (v : V) : ℤ :=
  if D.used r v then 0 else ident v ^ 2

noncomputable def coeff (s r : ZMod q) (v : V) : ℤ :=
  if r = s then ident v ^ 2 else D.square r v

noncomputable def matrix (s : ZMod q) (e : S) (r : ZMod q) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun j i => ![D.coeff s r (D.edge s e i), 1, ident (D.edge s e i)] j

lemma nonsingular {s : ZMod q} (hs : D.good s) (e : S) (r : ZMod q) :
    (D.matrix s e r).det ≠ 0 := by
  have h (i : Fin 3) : D.coeff s r (D.edge s e i) = ident (D.edge s e i) ^ 2 ∨
      D.coeff s r (D.edge s e i) = 0 := by
    unfold coeff square
    split_ifs <;> simp
  have H : ∃ i, D.coeff s r (D.edge s e i) = ident (D.edge s e i) ^ 2 := by
    by_cases hr : r = s
    · exact ⟨0, by simp [coeff, hr]⟩
    obtain ⟨i, hi⟩ := D.free hs e hr
    exact ⟨i, by simp [coeff, hr, square, hi]⟩
  have hn := ident_inj.comp (D.distinct hs e)
  have aux := nonzero _ _ _ _ (ident_bounds (D.edge s e 0)) (ident_bounds (D.edge s e 1))
    (ident_bounds (D.edge s e 2)) (hn.ne (by decide)) (hn.ne (by decide)) (hn.ne (by decide))
    _ _ _ (h 0) (h 1) (h 2) (by
      obtain ⟨i, hi⟩ := H
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi))
  rw [det_fin_three]
  simp [matrix]
  convert aux using 1
  ring_nf

end TruthMines.Results.CyclicTripleBasis.Design
