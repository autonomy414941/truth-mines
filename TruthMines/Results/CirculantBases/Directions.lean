module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination


/-!
# Simultaneously efficient directions in a cyclic group

Given any fixed number of directions, every k of them can carry independent
digits of length q + O(1) onto the subgroup of order q^k in ℤ/(w q^k).
The radix q need only be coprime to a fixed integer. Multiplication by q is
a scaled nilpotent shift on the digit positions. The scale clears the
denominators of *all* changes of basis at once.
-/

@[expose] public section

open Finset Matrix

namespace TruthMines.Results.CirculantBases

variable {k n : ℕ}

private def cost (t : Fin k → ℤ) := ∑ i, |t i|

/-- Among representations of the same element, minimize the sum of absolute
coefficients. A single carry then bounds each digit separately. -/
private lemma short_rep (v : Fin k → ZMod n) (x : ZMod n)
    (q C : ℕ) (hq : C < q)
    (carry : ∀ i, ∃ c : Fin k → ℤ, cost c ≤ C ∧
      ∑ j, (c j : ZMod n) * v j = q * v i)
    (rep : ∃ t : Fin k → ℤ, ∑ i, (t i : ZMod n) * v i = x) :
    ∃ t : Fin k → ℤ, (∀ i, 2 * |t i| ≤ (q : ℤ) + C) ∧
      ∑ i, (t i : ZMod n) * v i = x := by
  classical
  let P (b : ℕ) := ∃ t : Fin k → ℤ, (∑ i, (t i : ZMod n) * v i) = x ∧ cost t ≤ b
  have hp : ∃ b, P b := by
    obtain ⟨t, ht⟩ := rep
    exact ⟨(cost t).toNat, t, ht, Int.self_le_toNat _⟩
  obtain ⟨t, ht, hcost⟩ := Nat.find_spec hp
  refine ⟨t, ?_, ht⟩
  intro i
  obtain ⟨c, hc, he⟩ := carry i
  let s : ℤ := if t i < 0 then -1 else 1
  let r (j : Fin k) := if i = j then t j - s * q else t j
  let u (j : Fin k) := r j + s * c j
  have hu : ∑ j, (u j : ZMod n) * v j = x := by
    have hr : ∑ j, (r j : ZMod n) * v j =
        (∑ j, (t j : ZMod n) * v j) - s * ((q : ZMod n) * v i) := by
      conv_rhs => rhs; rw [← sum_ite_eq_of_mem univ i (fun j => (s : ZMod n) * (q * v j))
        (mem_univ i)]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      dsimp [r]
      split <;> simp; ring
    simp only [u, Int.cast_add, Int.cast_mul, add_mul, sum_add_distrib, mul_assoc,
      ← mul_sum, hr, ht, he, sub_add_cancel]
  have hmin : cost t ≤ cost u := by
    have h := Nat.find_min' hp (m := (cost u).toNat) ⟨u, hu, Int.self_le_toNat _⟩
    have hpos : 0 ≤ cost u := sum_nonneg fun j _ => abs_nonneg _
    omega
  have hbound : cost u ≤ cost r + cost c := by
    unfold cost
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => (abs_add_le _ _).trans ?_
    have hs : |s| = 1 := by unfold s; split <;> simp
    rw [abs_mul, hs, one_mul]
  have hdiff : cost t - cost r = |t i| - |t i - s * q| := by
    unfold cost
    rw [← sum_sub_distrib, sum_eq_single i]
    · simp [r]
    · intro j _ hj
      simp [r, Ne.symm hj]
    · simp
  by_cases h : t i < 0
  · rw [show s = -1 from ite_eq_left h, neg_one_mul, abs_of_neg h] at hdiff
    rw [abs_of_neg h]
    rcases le_total 0 (t i - -(q : ℤ)) with h' | h'
    · rw [abs_of_nonneg h'] at hdiff
      omega
    · rw [abs_of_nonpos h'] at hdiff
      omega
  · rw [show s = 1 from ite_eq_right h, one_mul, abs_of_nonneg (le_of_not_gt h)] at hdiff
    rw [abs_of_nonneg (le_of_not_gt h)]
    rcases le_total 0 (t i - (q : ℤ)) with h' | h'
    · rw [abs_of_nonneg h'] at hdiff
      omega
    · rw [abs_of_nonpos h'] at hdiff
      omega

private def combine (a : Fin k → ℤ) (x : Fin k → ZMod n) :=
  ∑ j, (a j : ZMod n) * x j

private lemma recover (M : Matrix (Fin k) (Fin k) ℤ) (D : ℕ)
    (hd : M.det ∣ (D : ℤ)) :
    ∃ r : Fin k → Fin k → ℤ, ∀ {n : ℕ} (x : Fin k → ZMod n) (i : Fin k),
      combine (r i) (fun j => combine (M j) x) = D * x i := by
  obtain ⟨d, hd⟩ := hd
  refine ⟨fun i j => d * M.adjugate i j, ?_⟩
  intro n x i
  have he (l : Fin k) : ∑ j, d * M.adjugate i j * M j l = if i = l then (D : ℤ) else 0 := by
    simp_rw [mul_assoc, ← mul_sum, ← Matrix.mul_apply, adjugate_mul, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, hd]
    split <;> simp [mul_comm]
  unfold combine
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, ← Int.cast_mul, ← Int.cast_sum, he]
  simp [ite_mul]

private def digit (w D q : ℕ) (j : Fin k) : ZMod (w * q ^ k) :=
  w * (q : ZMod (w * q ^ k)) ^ j.val * (D : ZMod (w * q ^ k)) ^ (k - 1 - j.val)

private lemma shift (w D q : ℕ) (j : Fin k) :
    (q : ZMod (w * q ^ k)) * digit w D q j =
      if h : j.val + 1 < k then D * digit w D q (⟨j.val + 1, h⟩ : Fin k) else 0 := by
  unfold digit
  split
  · rw [show k - 1 - j.val = k - 1 - (j.val + 1) + 1 by omega, pow_succ]
    simp only [pow_succ]
    ring
  · rw [show k - 1 - j.val = 0 by omega, pow_zero, mul_one, ← mul_assoc, mul_comm _ (w : ZMod _),
        mul_assoc, ← pow_succ', show j.val + 1 = k by omega, ← Nat.cast_pow, ← Nat.cast_mul,
        ZMod.natCast_self]

private lemma carry_rows (M : Matrix (Fin k) (Fin k) ℤ) (D : ℕ)
    (hd : M.det ∣ (D : ℤ)) :
    ∃ c : Fin k → Fin k → ℤ, ∀ (w q : ℕ) (i : Fin k),
      combine (c i) (fun j => combine (M j) (digit w D q)) =
        (q : ZMod (w * q ^ k)) * combine (M i) (digit w D q) := by
  obtain ⟨r, hr⟩ := recover M D hd
  let a (l : Fin k) := if h : l.val + 1 < k then r ⟨l.val + 1, h⟩ else 0
  refine ⟨fun i j => ∑ l, M i l * a l j, ?_⟩
  intro w q i
  let v (j : Fin k) := combine (M j) (digit w D q)
  have he (l : Fin k) : combine (a l) v = q * digit w D q l := by
    rw [shift]
    unfold a
    split
    · apply hr
    · simp [combine]
  change combine _ v = _
  unfold combine
  simp_rw [Int.cast_sum, sum_mul, Int.cast_mul, mul_assoc]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [← mul_sum, show ∑ j, (a l j : ZMod (w * q ^ k)) * v j = _ from he l]
  ring

private lemma span_rows (hk : 0 < k) (M : Matrix (Fin k) (Fin k) ℤ) (w D q : ℕ)
    (hd : M.det ∣ (D : ℤ)) (hq : D.Coprime q) (z : ℤ) :
    ∃ t : Fin k → ℤ, combine t (fun j => combine (M j) (digit w D q)) =
      (w : ZMod (w * q ^ k)) * z := by
  obtain ⟨r, hr⟩ := recover M D hd
  obtain ⟨a, b, hab⟩ := hq.isCoprime.pow (m := k) (n := k)
  let i : Fin k := ⟨0, hk⟩
  refine ⟨fun j => z * a * r i j, ?_⟩
  have he := hr (digit w D q) i
  have hz : (w : ZMod (w * q ^ k)) * q ^ k = 0 := by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_self]
  have ha := congrArg (Int.cast : ℤ → ZMod (w * q ^ k)) hab
  push_cast at ha
  have hu : (w : ZMod (w * q ^ k)) * ((a : ZMod (w * q ^ k)) * (D : ZMod (w * q ^ k)) ^ k) = w := by
    linear_combination (w : ZMod (w * q ^ k)) * ha - (b : ZMod _) * hz
  have h0 : (D : ZMod (w * q ^ k)) * digit w D q i = w * D ^ k := by
    unfold digit
    simp only [i, pow_zero, mul_one, Nat.sub_zero]
    rw [show (D : ZMod (w * q ^ k)) ^ k = (D : ZMod (w * q ^ k)) ^ (k - 1) * (D : ZMod (w * q ^ k)) from
      (congrArg (fun t : ℕ => (D : ZMod (w * q ^ k)) ^ t) (Nat.sub_add_cancel hk).symm).trans
        (pow_succ _ _)]
    ring
  rw [h0] at he
  unfold combine at he ⊢
  simp_rw [Int.cast_mul, mul_assoc, ← mul_sum]
  rw [he]
  linear_combination (z : ZMod _) * hu

/-- Each ordered choice of k distinct indices can synthesize every multiple
of w using one short signed digit from each chosen direction. -/
theorem simultaneous_directions {ι : Type} [Fintype ι] (hk : 0 < k) :
    ∃ D C : ℕ, 0 < D ∧ ∀ w q : ℕ, C < q → D.Coprime q →
      ∃ v : ι → ZMod (w * q ^ k), ∀ (e : Fin k ↪ ι) (z : ℤ),
        ∃ t : Fin k → ℤ, (∀ i, 2 * |t i| ≤ (q : ℤ) + C) ∧
          ∑ i, (t i : ZMod (w * q ^ k)) * v (e i) = w * z := by
  classical
  let f (i : ι) := ((Fintype.equivFin ι i).val : ℤ)
  have hf : Function.Injective f :=
    Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin ι).injective)
  let M (e : Fin k ↪ ι) := vandermonde (f ∘ e)
  let D := ∏ e : Fin k ↪ ι, (M e).det.natAbs
  have hd (e : Fin k ↪ ι) : (M e).det ∣ (D : ℤ) := by
    apply dvd_trans (Int.dvd_natAbs.mpr (dvd_refl _))
    exact Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem _ (mem_univ e))
  have hD : 0 < D := prod_pos fun e _ =>
    Int.natAbs_pos.mpr (det_vandermonde_ne_zero_iff.mpr (hf.comp e.injective))
  choose c hc using fun e => carry_rows (M e) D (hd e)
  obtain ⟨B, hB⟩ := (Set.finite_range (fun p : (Fin k ↪ ι) × Fin k =>
    cost (c p.1 p.2))).bddAbove
  refine ⟨D, B.toNat, hD, ?_⟩
  intro w q hq hcop
  let v (i : ι) := combine (fun j : Fin k => f i ^ j.val) (digit w D q)
  refine ⟨v, fun e z => short_rep (v ∘ e) _ _ _ hq ?_ (span_rows hk (M e) w D q (hd e) hcop z)⟩
  intro i
  exact ⟨c e i, le_trans (hB ⟨(e, i), rfl⟩) (Int.self_le_toNat _), hc e w q i⟩

end TruthMines.Results.CirculantBases
