module

public import TruthMines.Results.FixedOrderBases.Codec

/-! # The two opposite exponential graphs and starter codes -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis

namespace TruthMines.Results.FixedOrderBases.Codec

variable {T J : Type} [Fintype J] [DecidableEq J] {L K C R : ℕ} {w : J ↪ T}
    (E : Codec w L K C R)

def expDigit (b : Bool) (t : Stage L K) (u : Fin E.s.N) : ℤ :=
  match t, b with
  | .inl _, false => -dig u
  | _, _ => dig u

def instant (b : Bool) (t : Stage L K) (u : Fin E.s.N) : ZMod (E.high t) :=
  match t, b with
  | .inl l, true => (E.graph (.inl l)).val u
  | .inl l, false => -(E.graph (.inl l)).val u
  | .inr _, true => (dig u : ℤ)
  | .inr _, false => (2 * dig u : ℤ)

def special (b : Bool) (u : E.U) : E.Data :=
  (fun t => E.expDigit b t (u t), 0, fun t => E.instant b t (u t))

lemma prime_gt (j : PrimeIndex J L K) : C < E.p j :=
  (Nat.self_le_factorial C).trans_lt (E.prime j).2.1

theorem instant_inj (t : Stage L K) (b : Bool) : Function.Injective (E.instant b t) := by
  intro u v he
  cases t with
  | inl l =>
    cases b
    · exact (E.graph (.inl l)).inj (neg_injective he)
    · exact (E.graph (.inl l)).inj he
  | inr j =>
    have hp := E.prime (.inl (.inr j))
    cases b
    · exact single_decode (a := 2) (by decide)
        (lt_of_le_of_lt E.bound.base (E.prime_gt _)) hp.1 hp.above.le (sub_eq_zero.mpr he)
    · exact single_decode (a := 1) (by decide)
        (lt_of_le_of_lt (by simpa using Nat.le_of_succ_le E.bound.base) (E.prime_gt _))
        hp.1 hp.above.le (by rw [one_mul, one_mul]; exact sub_eq_zero.mpr he)

theorem decode_special (t : Stage L K) (u v x y : Fin E.s.N) (hu : u ≠ v)
    (h₁ : (E.low t : ℤ) ∣ E.expDigit true t u - E.expDigit true t x +
      (E.expDigit false t v - E.expDigit false t y))
    (h₂ : E.instant true t u - E.instant true t x +
      (E.instant false t v - E.instant false t y) = 0) : u = x ∧ v = y := by
  cases t with
  | inl l =>
    apply (E.graph (.inl l)).recover _ _ _ _ hu
    · simp only [expDigit, neg_sub_neg] at h₁
      rw [sub_eq_add_neg (delta _ _) (delta _ _)]
      unfold delta
      rw [neg_sub]
      exact h₁
    · simp only [instant, neg_sub_neg] at h₂
      rw [sub_eq_add_neg (_ - _) (_ - _), neg_sub]
      exact h₂
  | inr j =>
    have h : Fit E.s (pairMat startX startY) (E.starter j) :=
      ⟨by norm_num [pair_det, startX, startY], E.bound.start, Or.inl (E.prime _).row⟩
    have hh := pair_decode E.s _ _ h (E.prime (.inl (.inr j))).row
      _ _ (delta_small u x) (delta_small v y)
      (by simpa only [startX, startY, one_mul, delta, expDigit, low, Sum.elim_inr] using h₁)
      (by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        simpa only [instant, startX, startY, one_mul, delta, mul_sub, Int.cast_add,
          Int.cast_sub] using h₂)
    simpa using hh

end TruthMines.Results.FixedOrderBases.Codec
