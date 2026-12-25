module

public import TruthMines.Results.OddFuglede.Induction
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Specializing an entire complex character matrix modulo a prime

The same cyclotomic polynomial vanishes at every primitive root of the
remaining order in the residue field. Specialization works even for
negative exponents by reducing the exponents before evaluating.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p r n : ℕ}
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {A : I → ℤ} {B : J → ℤ} {D : L → ℤ}

open Polynomial

def mask (N : ℕ) {J : Type} [Fintype J] (f : J → ℤ) : ℤ[X] :=
  ∑ j, X ^ (f j % (N : ℤ)).toNat

lemma eval_mask (hn : N ≠ 0) {z : K} (hm : m ≠ 0) (hd : m ∣ N)
    (hz : IsPrimitiveRoot z m) (f : J → ℤ) :
    aeval z (mask N f) = ∑ j, z ^ (f j) := by
  unfold mask
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_pow, aeval_X, ← zpow_natCast,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn))]
  apply phase_eq hz hm
  apply (Int.natCast_dvd_natCast.mpr hd).trans
  exact ⟨-(f j / (N : ℤ)), by linear_combination Int.emod_add_mul_ediv (f j) (N : ℤ)⟩

lemma specialize {ℓ a : ℕ} [Fact ℓ.Prime] [CharP K ℓ] (hn : 0 < ℓ^a*m)
    (hm : (m : K) ≠ 0) {w : ℂ} (hw : IsPrimitiveRoot w (ℓ^a*m)) {f : J → ℤ}
    (h : ∑ j, w ^ (f j) = 0) {z : K} (hz : IsPrimitiveRoot z m) :
    ∑ j, z ^ (f j) = 0 := by
  have H : cyclotomic (ℓ^a*m) ℤ ∣ mask (ℓ^a*m) f := by
    rw [cyclotomic_eq_minpoly hw hn]
    exact minpoly.isIntegrallyClosed_dvd (hw.isIntegral hn)
      ((eval_mask hn.ne' hn.ne' (dvd_refl _) hw f).trans h)
  have he := Polynomial.map_dvd (algebraMap ℤ K) H
  rw [map_cyclotomic] at he
  have : NeZero (m : K) := ⟨hm⟩
  have ht := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP
    (p := ℓ) (k := a) (m := m) (R := K)).mpr hz
  rw [← eval_mask hn.ne' (cast_ne hm) (dvd_mul_left m (ℓ^a)) hz f, aeval_def, ← eval_map]
  exact ht.dvd he

def Spectral (N : ℕ) {I J : Type} [Fintype I] [Fintype J] (A : I → ℤ) (B : J → ℤ) : Prop :=
  Fintype.card I = Fintype.card J ∧ ∀ i j, i ≠ j →
    ∑ t, Complex.exp (2 * Real.pi * Complex.I * ((A i - A j : ℤ) : ℂ) * B t / N) = 0

lemma Spectral.modulo {ℓ a : ℕ} [Fact ℓ.Prime] [CharP K ℓ] (h : Spectral (ℓ^a*m) A B)
    (hm : ¬ℓ ∣ m) (hk : ¬ℓ ∣ Fintype.card I) : Pair K m A B := by
  have hp := (Fact.out : ℓ.Prime)
  have H : (m : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K ℓ m).mp hm
  have hn := Nat.mul_pos (pow_pos hp.pos a) (Nat.pos_of_ne_zero (cast_ne H))
  refine ⟨H, by rw [← h.1]; exact mt (CharP.cast_eq_zero_iff K ℓ _).mp hk, h.1, ?_⟩
  intro z hz i j ne
  refine specialize hn H (Complex.isPrimitiveRoot_exp _ hn.ne') ?_ hz
  rw [← h.2 i j ne]
  refine sum_congr rfl fun t _ => ?_
  rw [← Complex.exp_int_mul, Int.cast_mul]
  congr 1
  push_cast
  ring

end TruthMines.Results.OddFuglede
