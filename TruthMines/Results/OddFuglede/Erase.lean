module

public import TruthMines.Results.OddFuglede.Thin
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Removing a matched digit with independently chosen column children
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p b R n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ} {z : K}

lemma Pair.selected [NeZero p] [NeZero m] [NeZero R] (h : Pair ℂ (p*m*b) A B)
    (hp : p.Prime) (ho : 2 < p) (hm : m = p^n) (hc : p.Coprime b)
    (hR : p.Coprime R) (hs : Sep (p*m*R) B) (hlt : R < p)
    {u : ZMod p} (hu : p * Fintype.card (Class p A u) ≤ Fintype.card I)
    (f : ZMod m → ZMod p) :
    Ortho ℂ (m*b) (child p A u) (takeLabel B f) := by
  intro z hz i j ne
  have hn := h.modulus
  rw [mul_assoc] at hn
  obtain ⟨w, hw, rfl⟩ := lift_root hn hz
  rw [← mul_assoc] at hw
  have he := h.rows w hw i.val j.val (fun e => ne (Subtype.ext e))
  rw [sum_blocks (p := p) (m := m)] at he
  apply mul_left_cancel₀ (show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne_zero)
  rw [mul_zero, ← he, Fintype.sum_sigma, mul_sum]
  apply sum_congr rfl
  intro x _
  calc
    _ = (p : ℂ) * block w (p*m) B (assemble x (f x)) (A i.val - A j.val) := by
      rw [block_sum]
      congr 1
      refine sum_congr rfl fun t _ => ?_
      rw [delta_child i j, mul_assoc, zpow_mul w (p : ℤ), zpow_natCast]
      rfl
    _ = _ := by
      have hh := sum_congr (s₁ := univ) (s₂ := univ) rfl
        (fun t _ => h.thin hp ho hm hc hR hs hlt hu hw x t (f x) i j)
      rw [hh, sum_const, card_univ, ZMod.card, nsmul_eq_mul]

lemma Pair.erase [IsAlgClosed K] [NeZero p] [NeZero m] (h : Pair ℂ (p*m*b) A B)
    (hp : p.Prime) (ho : 2 < p) (hm : m = p^n) (hc : p.Coprime b)
    (hR : p.Coprime R) (hK : Pair K (p*m*R) A B) (hlt : R < p) (ha : AllLow p A)
    {u : ZMod p} (hu : p * Fintype.card (Class p A u) ≤ Fintype.card I)
    (f : ZMod m → ZMod p) :
    Fintype.card J = p * Fintype.card (Pick B f) ∧
      Pair ℂ (m*b) (child p A u) (takeLabel B f) := by
  have : NeZero R := ⟨right_ne_zero_of_mul hK.pos.ne'⟩
  have he := h.even_high hp ho hm hc hR hK.flip.sep hlt ha
  have hn := h.modulus
  rw [mul_assoc, Nat.cast_mul] at hn
  have hk := h.size
  rw [he.count f, Nat.cast_mul] at hk
  refine ⟨he.count f, right_ne_zero_of_mul hn, right_ne_zero_of_mul hk, ?_,
    h.selected hp ho hm hc hR hK.flip.sep hlt hu f⟩
  have hh := Nat.le_antisymm hu (hK.low_bound hp hm hR hlt he u)
  rw [h.card, he.count f] at hh
  exact Nat.eq_of_mul_eq_mul_left hp.pos hh

end TruthMines.Results.OddFuglede
