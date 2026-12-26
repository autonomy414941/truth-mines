module

public import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.Ring

/-!
# Multiplicities in a sparse reduction

A nonzero root of a polynomial in characteristic `p` whose positive multiplicity
is divisible by `p - 1` costs at least `p` terms. This is the special case of the
classical digit weight bound that we need (see Mattarei, arXiv:math/0512239,
Theorem 2, and Dimitrov on MathOverflow 219517). We keep
only a positive representative of the multiplicity modulo `p - 1`. The two
operations are killing one coefficient by an Euler operator and contracting one
residue class of exponents through Frobenius.
-/

@[expose] public section

namespace TruthMines.Results.SparseLehmer
open Polynomial Finset

variable {p : ℕ}

lemma support_contract_le {F : Type*} [CommSemiring F] (hp : p ≠ 0) (f : F[X]) :
    #(contract p f).support ≤ #f.support := by
  refine card_le_card_of_injOn (· * p) (fun n hn ↦ ?_) (fun _ _ _ _ h ↦
    Nat.eq_of_mul_eq_mul_right hp.bot_lt h)
  simpa only [SetLike.mem_coe, mem_support_iff, coeff_contract hp] using hn

variable {F : Type*} [Field F]

private lemma support_shift_le (t : ℕ) (f : F[X]) :
    #(f * X ^ t).support ≤ #f.support := by
  refine le_trans (card_le_card ?_) (card_image_le (s := f.support) (f := fun i ↦ i + t))
  intro i hi
  rw [mem_support_iff, coeff_mul_X_pow'] at hi
  split_ifs at hi with h
  · exact mem_image.mpr ⟨i - t, mem_support_iff.mpr hi, Nat.sub_add_cancel h⟩
  · exact (hi rfl).elim

private lemma shift_reconstruction (hp : 0 < p) (g : F[X]) :
    ∑ i ∈ range p, expand F p (contract p (g * X ^ (p - i))) * X ^ i = g * X ^ p := by
  ext n
  rw [finsetSum_coeff, sum_eq_single_of_mem (n % p) (mem_range.mpr (Nat.mod_lt n hp))]
  · have hn := Nat.mod_le n p
    have hl := Nat.mod_lt n hp
    have hd : p ∣ n - n % p := (Nat.modEq_iff_dvd' hn).mp (Nat.mod_mod n p)
    rw [coeff_mul_X_pow', ite_eq_left hn, coeff_expand hp, ite_eq_left hd, coeff_contract hp.ne',
      Nat.div_mul_cancel hd, coeff_mul_X_pow', coeff_mul_X_pow']
    split_ifs <;> first | rfl | omega | congr 1; omega
  · intro j hj hne
    rw [coeff_mul_X_pow']
    split_ifs with h
    · have hnd : ¬ p ∣ n - j := by
        intro hd
        have hmod : j % p = n % p := (Nat.modEq_iff_dvd' h).mpr hd
        exact hne ((Nat.mod_eq_of_lt (mem_range.mp hj)).symm.trans hmod)
      rw [coeff_expand hp, ite_eq_right hnd]
    · rfl

private lemma contract_nonzero (hp : 0 < p) {a : F} (ha : a ≠ 0) {g : F[X]}
    (hg : g.eval a ≠ 0) :
    ∃ t : ℕ, (contract p (g * X ^ t)).eval (a ^ p) ≠ 0 := by
  by_contra! h
  have he := congrArg (eval a) (shift_reconstruction hp g)
  simp only [eval_finsetSum, eval_mul, expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X, h,
    zero_mul, sum_const_zero] at he
  exact (mul_ne_zero hg (pow_ne_zero _ ha)) he.symm

private lemma euler_lt {f : F[X]} {i : ℕ} (hi : i ∈ f.support) :
    #(X * derivative f - C (i : F) * f).support < #f.support := by
  have hcoeff : ∀ n : ℕ, (X * derivative f - C (i : F) * f).coeff n =
      f.coeff n * ((n : F) - i) := by
    intro n
    cases n with
    | zero => simp [mul_comm]
    | succ n => rw [coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative, Nat.cast_succ]; ring
  refine card_lt_card ⟨fun n hn ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_support_iff, hcoeff] at hn
    exact mem_support_iff.mpr (left_ne_zero_of_mul hn)
  · have := mem_support_iff.mp (h hi)
    rw [hcoeff, sub_self, mul_zero] at this
    exact this rfl

variable [hp : Fact p.Prime] [CharP F p]

private lemma sparse_weight (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (m : ℕ) (a : F) (ha : a ≠ 0) (g : F[X]) (hg : g.eval a ≠ 0) :
    ∃ w : ℕ, (0 < m → 0 < w) ∧ m ≡ w [MOD p - 1] ∧
      w < #(g * (X - C a) ^ m).support := by
  induction m using Nat.strong_induction_on generalizing g a with
  | h m ih =>
    have hg0 : g ≠ 0 := fun h ↦ hg (h ▸ eval_zero)
    have hne := mul_ne_zero hg0 (pow_ne_zero m (X_sub_C_ne_zero a))
    obtain rfl | hm := Nat.eq_zero_or_pos m
    · exact ⟨0, id, Nat.ModEq.refl _, card_pos.mpr (support_nonempty.mpr hne)⟩
    by_cases hdiv : p ∣ m
    · obtain ⟨q, rfl⟩ := hdiv
      have hq : 0 < q := Nat.pos_of_mul_pos_left hm
      obtain ⟨t, ht⟩ := contract_nonzero hp.out.pos ha hg
      obtain ⟨w, hw, hwq, hwt⟩ := ih q (by nlinarith [hp.out.two_le])
        _ (pow_ne_zero p ha) _ ht
      refine ⟨w, fun _ ↦ hw hq, ?_, ?_⟩
      · apply Nat.ModEq.trans _ hwq
        simpa using (Nat.modEq_sub hp.out.one_le).mul_right q
      · have he : contract p (g * (X - C a) ^ (p * q) * X ^ t) =
            contract p (g * X ^ t) * (X - C (a ^ p)) ^ q := by
          rw [← contract_mul_expand hp.out.ne_zero, map_pow, map_sub, expand_X, expand_C,
            map_pow C, ← sub_pow_char, ← pow_mul, mul_right_comm]
        rw [← he] at hwt
        exact hwt.trans_le ((support_contract_le hp.out.ne_zero _).trans (support_shift_le _ _))
    · obtain ⟨i, hi⟩ := support_nonempty.mpr hne
      let g' := X * (derivative g * (X - C a) + g * C (m : F)) - C (i : F) * g * (X - C a)
      have hg' : g'.eval a ≠ 0 := by
        have hcast : (m : F) ≠ 0 := mt (CharP.cast_eq_zero_iff F p m).mp hdiv
        simp [g', ha, hg, hcast]
      obtain ⟨w, _, hw, hw'⟩ := ih (m - 1) (by omega) _ ha _ hg'
      refine ⟨w + 1, fun _ ↦ Nat.succ_pos _, ?_, ?_⟩
      · simpa only [Nat.sub_add_cancel hm] using hw.add_right 1
      · have he := euler_lt hi
        have hid : X * derivative (g * (X - C a) ^ m) - C (i : F) * (g * (X - C a) ^ m) =
            g' * (X - C a) ^ (m - 1) := by
          rw [derivative_mul, derivative_X_sub_C_pow]
          have hpow : (X - C a) ^ m = (X - C a) ^ (m - 1) * (X - C a) := by
            rw [← pow_succ, Nat.sub_add_cancel hm]
          rw [hpow]
          dsimp [g']
          ring
        rw [hid] at he
        exact lt_of_le_of_lt hw' he

/-- A nonzero root of positive multiplicity divisible by `p - 1` costs at least `p` terms. -/
theorem prime_le_support_of_power {a : F} (ha : a ≠ 0) {g : F[X]} (hg : g ≠ 0)
    (hroot : g.IsRoot a) : p ≤ #(g ^ (p - 1)).support := by
  obtain ⟨q, hq, hq'⟩ := g.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hg a
  rw [dvd_iff_isRoot, IsRoot] at hq'
  have hm := (rootMultiplicity_pos hg).mpr hroot
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  obtain ⟨w, hw, he, ht⟩ := sparse_weight p (g.rootMultiplicity a * (p - 1)) a ha
    (q ^ (p - 1)) (by rw [eval_pow]; exact pow_ne_zero _ hq')
  have hd : p - 1 ∣ w := Nat.modEq_zero_iff_dvd.mp (he.symm.trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)))
  have hb := Nat.le_of_dvd (hw (Nat.mul_pos hm hp1)) hd
  rw [hq, mul_pow, ← pow_mul, mul_comm]
  omega

end TruthMines.Results.SparseLehmer
