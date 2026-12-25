module

public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Data.ZMod.Units
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Primitive roots and the reduction of character labels
-/

@[expose] public noncomputable section

namespace TruthMines.Results.OddFuglede

open scoped Classical
open Finset Function

variable {K : Type} [Field K] {N m p : ℕ} {z : K}

lemma cast_ne {R : Type} [Semiring R] {n : ℕ} (h : (n : R) ≠ 0) : n ≠ 0 :=
  fun e => h (by rw [e, Nat.cast_zero])

lemma root_eq (hz : IsPrimitiveRoot z N) (a : ℤ) :
    z ^ a = 1 ↔ (N : ℤ) ∣ a := by
  cases a with
  | ofNat a =>
    change z ^ (a : ℤ) = 1 ↔ (N : ℤ) ∣ (a : ℤ)
    rw [zpow_natCast, hz.pow_eq_one_iff_dvd]
    norm_cast
  | negSucc a =>
    change z ^ (-((a + 1 : ℕ) : ℤ)) = 1 ↔ (N : ℤ) ∣ -((a + 1 : ℕ) : ℤ)
    rw [zpow_neg, inv_eq_one, dvd_neg, zpow_natCast]
    exact (hz.pow_eq_one_iff_dvd _).trans (by norm_cast)

lemma phase_eq (hz : IsPrimitiveRoot z N) (hn : N ≠ 0) {a b : ℤ}
    (h : (N : ℤ) ∣ a - b) : z ^ a = z ^ b := by
  have hh := (root_eq hz _).mpr h
  rwa [zpow_sub₀ (hz.ne_zero hn), div_eq_one_iff_eq (zpow_ne_zero b (hz.ne_zero hn))] at hh

lemma lift_root [IsAlgClosed K] (hn : ((p * m : ℕ) : K) ≠ 0) (hz : IsPrimitiveRoot z m) :
    ∃ w : K, IsPrimitiveRoot w (p * m) ∧ w ^ p = z := by
  have : NeZero ((p * m : ℕ) : K) := ⟨hn⟩
  have hp := cast_ne hn
  have : NeZero (p * m) := ⟨hp⟩
  have : NeZero m := ⟨right_ne_zero_of_mul hp⟩
  obtain ⟨g, hg⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (p * m)
  have hg' : IsPrimitiveRoot (g ^ p) m := hg.pow (Nat.pos_of_ne_zero hp) rfl
  obtain ⟨i, _, hi, eh⟩ := hg'.isPrimitiveRoot_iff.mp hz
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (dvd_mul_left m p) (ZMod.unitOfCoprime i hi)
  refine ⟨g ^ (u : ZMod (p*m)).val, hg.pow_of_coprime _ (ZMod.val_coe_unit_coprime u), ?_⟩
  rw [← pow_mul, mul_comm, pow_mul, ← eh]
  have e : (((u : ZMod (p*m)).val : ℕ) : ZMod m) = (i : ZMod m) := by
    have eq := congrArg Units.val hu
    simpa only [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.natCast_val] using eq
  have ee := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
  exact pow_eq_pow_of_modEq ee hg'.pow_eq_one

end TruthMines.Results.OddFuglede
