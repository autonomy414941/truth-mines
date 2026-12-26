module

public import TruthMines.Results.CyclicTripleBasis.Digit
import Mathlib.FieldTheory.Finite.Basic

/-! # The two opposed special labels

In the main run the two labels use a primitive exponential graph and its
negative. Knowing a nonzero difference on the graph recovers both inputs,
whereas reversing one sign gives an unordered pair of inputs.
-/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis

variable {N p : ℕ}

structure Graph (N p : ℕ) where
  val : Fin N → ZMod p
  inj : Function.Injective val
  recover : ∀ u v x y, u ≠ v → ((p - 1 : ℕ) : ℤ) ∣ delta u x - delta v y →
    val u - val x - (val v - val y) = 0 → u = x ∧ v = y

theorem graph_exists (hp : Nat.Prime p) (hN : N < p) : Nonempty (Graph N p) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have ho : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card,
      ZMod.card]
  let f (x : Fin N) := (↑(g ^ x.val) : ZMod p)
  have hf : Function.Injective f := by
    intro x y he
    have H := pow_eq_pow_iff_modEq.mp (show g ^ x.val = g ^ y.val from Units.ext he)
    rw [ho] at H
    exact Fin.ext (H.eq_of_lt_of_lt (by omega) (by omega))
  refine ⟨f, hf, ?_⟩
  intro u v x y huv hd he
  have hm : x.val + v.val ≡ u.val + y.val [MOD orderOf g] := by
    rw [ho, Nat.modEq_iff_dvd]
    convert hd using 1
    unfold delta dig
    push_cast
    ring
  have hmul : f x * f v = f u * f y := by
    have H := (pow_eq_pow_iff_modEq (x := g)).mpr hm
    rw [pow_add, pow_add] at H
    exact congrArg Units.val H
  have hzero : (f u - f v) * (f y - f v) = 0 := by
    linear_combination -hmul - f v * he
  have hy : y = v :=
    hf (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (hf.ne huv))))
  subst y
  simp at he
  exact ⟨hf (sub_eq_zero.mp he), rfl⟩

lemma single_decode {a : ℤ} (ha : a ≠ 0) (hpa : a.natAbs < p)
    (hp : Nat.Prime p) (hN : N ≤ p) {u v : Fin N}
    (h : ((a * dig u : ℤ) : ZMod p) - ((a * dig v : ℤ) : ZMod p) = 0) :
    u = v := by
  have hc : IsCoprime (p : ℤ) a := by
    have hc' : p.Coprime a.natAbs :=
      hp.coprime_iff_not_dvd.mpr fun hd => hpa.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd)
    exact hc'.isCoprime.of_isCoprime_of_dvd_right (Int.dvd_natAbs.mpr (dvd_refl _))
  have hd := cast_diff_dvd (sub_eq_zero.mp h)
  rw [← mul_sub] at hd
  exact delta_zero.mp (Int.eq_zero_of_abs_lt_dvd (hc.dvd_of_dvd_mul_left hd)
    ((delta_small _ _).trans_le (by exact_mod_cast hN)))

end TruthMines.Results.CyclicTripleBasis
