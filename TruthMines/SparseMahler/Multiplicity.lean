module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-!
# Transferring root multiplicities using the original support

The Euler operator X d/dX minus a scalar kills one chosen term. At a
nonzero root it lowers the order by exactly one. This proves the classical
Hajós bound and allows the same tests on exponent differences to be used
at every order.
-/

@[expose] public noncomputable section

namespace TruthMines.SparseMahler

open Polynomial Finset

abbrev overC (P : ℤ[X]) := P.map (Int.castRingHom ℂ)

lemma overC_ne_zero {P : ℤ[X]} (hp : P ≠ 0) : overC P ≠ 0 :=
  Polynomial.map_ne_zero_iff (f := Int.castRingHom ℂ) Int.cast_injective |>.mpr hp

lemma eval_overC (P : ℤ[X]) (z : ℂ) :
    eval z (overC P) = ∑ i ∈ P.support, (P.coeff i : ℂ) * z ^ i := by
  rw [overC, eval_map, eval₂_eq_sum]
  rfl

private def lower (i : ℕ) (P : ℤ[X]) := X * derivative P - C (i : ℤ) * P

private lemma lower_support {P : ℤ[X]} {i : ℕ} (hi : i ∈ P.support) :
    (lower i P).support ⊂ P.support := by
  have he (n : ℕ) : (lower i P).coeff n = P.coeff n * ((n : ℤ) - i) := by
    unfold lower
    cases n with
    | zero => simp [mul_comm]
    | succ n => rw [coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative, Nat.cast_succ]; ring
  refine ⟨fun n hn ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_support_iff, he] at hn
    exact mem_support_iff.mpr (left_ne_zero_of_mul hn)
  · have := mem_support_iff.mp (h hi)
    rw [he, sub_self, mul_zero] at this
    exact this rfl

private lemma lower_order {P : ℤ[X]} (hp : P ≠ 0) {z : ℂ} (hz : z ≠ 0)
    (hr : (overC P).IsRoot z) (i : ℕ) :
    lower i P ≠ 0 ∧
    rootMultiplicity z (overC P) = rootMultiplicity z (overC (lower i P)) + 1 := by
  obtain ⟨q,hq,hn⟩ := (overC P).exists_eq_pow_rootMultiplicity_mul_and_not_dvd (overC_ne_zero hp) z
  let m := rootMultiplicity z (overC P)
  have hm : 0 < m := (rootMultiplicity_pos (overC_ne_zero hp)).mpr hr
  let R := X * (C (m : ℂ) * q + (X - C z) * derivative q) -
    C (i : ℂ) * ((X - C z) * q)
  have hR : ¬R.IsRoot z := by
    rw [dvd_iff_isRoot, IsRoot] at hn
    simp [IsRoot, R, hn, hz, hm.ne']
  have hne : R ≠ 0 := fun h ↦ hR (by rw [h, IsRoot, eval_zero])
  have he : overC (lower i P) = (X - C z) ^ (m-1) * R := by
    have hpow : (X - C z) ^ m = (X - C z) ^ (m-1) * (X - C z) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    change overC P = (X - C z) ^ m * q at hq
    unfold lower overC
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_C, map_X,
      ← derivative_map, map_natCast]
    change X * derivative (overC P) - C (i : ℂ) * overC P = _
    rw [hq, derivative_mul, derivative_X_sub_C_pow, hpow]
    dsimp only [R]
    ring
  have hnz := mul_ne_zero (pow_ne_zero (m-1) (X_sub_C_ne_zero z)) hne
  refine ⟨fun h ↦ hnz (he.symm.trans (by simp [overC,h])), ?_⟩
  rw [he, rootMultiplicity_mul hnz, rootMultiplicity_X_sub_C_pow,
    rootMultiplicity_eq_zero hR, add_zero, Nat.sub_add_cancel hm]

/-- Every vanishing relation on a subset of the support at z also vanishes
at w. Hence multiplicities can only increase. -/
theorem multiplicity_transfer {S : Finset ℕ} {P : ℤ[X]} (hp : P ≠ 0) (hs : P.support ⊆ S)
    {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0)
    (h : ∀ t ⊆ S, ∀ a : ℕ → ℤ, ∑ i ∈ t, (a i : ℂ) * z ^ i = 0 →
      ∑ i ∈ t, (a i : ℂ) * w ^ i = 0) :
    rootMultiplicity z (overC P) < #P.support ∧
    rootMultiplicity z (overC P) ≤ rootMultiplicity w (overC P) := by
  induction hd : #P.support using Nat.strong_induction_on generalizing P with
  | h n ih =>
    obtain ⟨i,hi⟩ := support_nonempty.mpr hp
    by_cases hr : (overC P).IsRoot z
    · have hwr : (overC P).IsRoot w := by
        rw [IsRoot, eval_overC] at hr ⊢
        exact h _ hs _ hr
      obtain ⟨hne,he⟩ := lower_order hp hz hr i
      have hsub := lower_support hi
      have hn := card_lt_card hsub
      rw [hd] at hn
      obtain ⟨h1,h2⟩ := ih _ hn hne (hsub.1.trans hs) rfl
      rw [he, (lower_order hp hw hwr i).2]
      omega
    · rw [rootMultiplicity_eq_zero hr, ← hd]
      exact ⟨card_pos.mpr ⟨i,hi⟩, Nat.zero_le _⟩

end TruthMines.SparseMahler
