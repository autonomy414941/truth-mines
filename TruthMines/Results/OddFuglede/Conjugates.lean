module

public import TruthMines.Results.OddFuglede.Section

/-!
# Passing between the canonical Fourier matrix and its conjugates
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p b R n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ} {z : K}

open Polynomial

lemma conjugate_sum {w z : ℂ} (hn : 0 < N) (hw : IsPrimitiveRoot w N)
    (hz : IsPrimitiveRoot z N) (f : J → ℤ) (h : ∑ j, w ^ (f j) = 0) :
    ∑ j, z ^ (f j) = 0 := by
  have he : minpoly ℤ z = minpoly ℤ w :=
    (cyclotomic_eq_minpoly hz hn).symm.trans (cyclotomic_eq_minpoly hw hn)
  rw [← eval_mask hn.ne' hn.ne' (dvd_refl N) hz f]
  apply aeval_eq_zero_of_dvd_aeval_eq_zero _ (minpoly.aeval ℤ z)
  rw [he]
  exact minpoly.isIntegrallyClosed_dvd (hw.isIntegral hn)
    ((eval_mask hn.ne' hn.ne' (dvd_refl N) hw f).trans h)

lemma Spectral.pair (h : Spectral N A B) (hn : N ≠ 0) (hk : Fintype.card J ≠ 0) :
    Pair ℂ N A B := by
  refine ⟨by exact_mod_cast hn, by exact_mod_cast hk, h.1, ?_⟩
  intro z hz i j ne
  refine conjugate_sum (Nat.pos_of_ne_zero hn) (Complex.isPrimitiveRoot_exp N hn) hz _ ?_
  rw [← h.2 i j ne]
  refine sum_congr rfl fun t _ => ?_
  rw [← Complex.exp_int_mul, Int.cast_mul]
  congr 1
  push_cast
  ring

lemma Pair.spectral (h : Pair ℂ N A B) : Spectral N A B := by
  refine ⟨h.card, ?_⟩
  intro i j ne
  rw [← h.rows _ (Complex.isPrimitiveRoot_exp N h.pos.ne') i j ne]
  refine sum_congr rfl fun t _ => ?_
  rw [← Complex.exp_int_mul, Int.cast_mul]
  congr 1
  push_cast
  ring

lemma Pair.reduced {ℓ a : ℕ} [Fact ℓ.Prime] (h : Pair ℂ (p*m*b) A B) (hb : b = ℓ^a * R)
    (hc : ℓ.Coprime R) (hu : ℓ.Coprime p) (hm : m = p^n)
    (hk : ¬ ℓ ∣ Fintype.card J) : Pair (AlgebraicClosure (ZMod ℓ)) (p*m*R) A B := by
  have he : p*m*b = ℓ^a * (p*m*R) := by rw [hb]; ring
  rw [he] at h
  apply h.spectral.modulo _ (by rw [h.card]; exact hk)
  apply (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mp
  rw [hm, ← pow_succ']
  exact (hu.pow_right _).mul_right hc

end TruthMines.Results.OddFuglede
