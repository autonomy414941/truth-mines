module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Group-Algebra Frobenius Powers, Difference-Set Correlations, and Integral Witt Linearization

Reusable group-ring lemmas built directly on Mathlib's `AddMonoidAlgebra R G`:
* `addMonoidAlgebra_coeff_mul_fintype` — finite-group convolution formula for `(a * b).coeff t`
  on `AddMonoidAlgebra R G`,
* `addMonoidAlgebra_sum_single_mul_neg_coeff`, `addMonoidAlgebra_sum_single_one_mul_coeff`, and
  `addMonoidAlgebra_sum_single_pow_charP` — difference-set correlation coefficients and
  characteristic-`p` Frobenius `p`-th powers `(∑_{x ∈ D} [x])^p = ∑_{x ∈ D} [p • x]`,
* `addMonoidAlgebra_frobenius_pow_step` and `addMonoidAlgebra_frobenius_pow_iter` — integral
  `p`-adic Frobenius / Witt linearization `(1 + p * d)^{p^r} = 1 + p^{r + 1} * d_r` with
  `d_r.coeff g ≡ d.coeff g (mod p)` in `AddMonoidAlgebra ℤ G` for any `AddCommMonoid G` and odd
  prime `p ≥ 3`.
-/

@[expose] public section

namespace TruthMines.Core.GroupTheory

open scoped BigOperators
open Finset AddMonoidAlgebra

/-! ## Finite-Group Convolution Bridge on `AddMonoidAlgebra R G` -/

section FiniteConvolution

private theorem addMonoidAlgebra_eq_sum_univ {G R : Type*} [Fintype G] [Semiring R]
    (a : AddMonoidAlgebra R G) :
    a = ∑ x : G, single x (a.coeff x) := by
  classical
  ext t
  simp [coeff_sum, coeff_single]

/-- Finite-group convolution formula for multiplication in Mathlib's `AddMonoidAlgebra R G`. -/
theorem addMonoidAlgebra_coeff_mul_fintype {G R : Type*}
    [AddCommGroup G] [Fintype G] [CommSemiring R]
    (a b : AddMonoidAlgebra R G) (t : G) :
    (a * b).coeff t = ∑ x : G, a.coeff x * b.coeff (t - x) := by
  classical
  conv_lhs => rw [addMonoidAlgebra_eq_sum_univ a, addMonoidAlgebra_eq_sum_univ b]
  have hprod :
      (∑ x : G, single x (a.coeff x)) * (∑ y : G, single y (b.coeff y)) =
        ∑ x : G, ∑ y : G, single (x + y) (a.coeff x * b.coeff y) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [single_mul_single]
  have swap (x y : G) : (x + y = t) ↔ t - x = y := by
    rw [eq_comm, sub_eq_iff_eq_add, add_comm]
  rw [hprod]
  simp only [coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply, swap,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end FiniteConvolution

/-! ## Characteristic-`p` Frobenius and Difference-Set Correlation on `AddMonoidAlgebra R G` -/

section CharPFrobenius

/-- Correlation coefficient `((∑_{x ∈ D} [f x]) * (∑_{y ∈ D} [-y])).coeff t = #{x ∈ D | f x - t ∈ D}`
in `AddMonoidAlgebra R G`. -/
theorem addMonoidAlgebra_sum_single_mul_neg_coeff {G R : Type*}
    [AddCommGroup G] [DecidableEq G] [CommSemiring R]
    (D : Finset G) (f : G → G) (t : G) :
    ((∑ x ∈ D, single (f x) (1 : R)) * (∑ y ∈ D, single (-y) (1 : R))).coeff t =
      ((D.filter fun x => f x - t ∈ D).card : R) := by
  have swap (x y : G) : (f x + -y = t) ↔ f x - t = y := by
    rw [← sub_eq_add_neg, sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm t]
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    sum_mul, mul_sum, single_mul_single, one_mul, coeff_sum, Finsupp.finsetSum_apply,
    coeff_single, Finsupp.single_apply, swap]
  rw [sum_comm]
  simp only [sum_ite_eq]

/-- Left-multiplication by the indicator sum `∑_{x ∈ D} [x]` shifts coefficients by `-x`. -/
theorem addMonoidAlgebra_sum_single_one_mul_coeff {G R : Type*}
    [AddCommGroup G] [DecidableEq G] [CommSemiring R]
    (D : Finset G) (X : AddMonoidAlgebra R G) (u : G) :
    ((∑ x ∈ D, single x (1 : R)) * X).coeff u = ∑ x ∈ D, X.coeff (u - x) := by
  simp [sum_mul, coeff_sum, Finsupp.finsetSum_apply, sub_eq_neg_add]

/-- Characteristic-`p` Frobenius power on Mathlib's `AddMonoidAlgebra R G`:
`(∑_{x ∈ D} [x])^p = ∑_{x ∈ D} [p • x]`. -/
theorem addMonoidAlgebra_sum_single_pow_charP {G R : Type*}
    [AddCommMonoid G] [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (D : Finset G) :
    (∑ x ∈ D, single x (1 : R)) ^ p = ∑ x ∈ D, single (p • x) (1 : R) := by
  let : CharP (AddMonoidAlgebra R G) p :=
    ⟨fun m => by simp [AddMonoidAlgebra.natCast_def, CharP.cast_eq_zero_iff R p]⟩
  rw [sum_pow_char p]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [single_pow, one_pow]

end CharPFrobenius

/-! ## Integral `p`-Adic Frobenius / Witt Linearization on `AddMonoidAlgebra ℤ G` -/

section IntegralWittLinearization

variable {G : Type*} [AddCommMonoid G]

/-- **One-Step `p`-Adic Frobenius Linearization** in `AddMonoidAlgebra ℤ G` for any additive
commutative monoid `G` and any odd prime `p ≥ 3`: for `m ≥ 1` and `d : AddMonoidAlgebra ℤ G`,
`(1 + p^m * d)^p = 1 + p^{m+1} * d'` with `d'.coeff g ≡ d.coeff g (mod p)` for all `g : G`. -/
theorem addMonoidAlgebra_frobenius_pow_step {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {m : ℕ} (hm : 1 ≤ m) (d : AddMonoidAlgebra ℤ G) :
    ∃ d' : AddMonoidAlgebra ℤ G,
      (1 + (p : AddMonoidAlgebra ℤ G) ^ m * d) ^ p =
        1 + (p : AddMonoidAlgebra ℤ G) ^ (m + 1) * d' ∧
      ∀ g : G, ((d'.coeff g : ℤ) : ZMod p) = ((d.coeff g : ℤ) : ZMod p) := by
  classical
  let A := AddMonoidAlgebra ℤ G
  let rem : A := ∑ k ∈ Finset.Ico 2 p,
    ((Nat.choose p k / p : ℕ) : A) * (p : A) ^ (k * m - (m + 1)) * d ^ k
  let d' : A := d + (p : A) * rem + (p : A) ^ (p * m - (m + 1)) * d ^ p
  refine ⟨d', ?_, ?_⟩
  · have hbinom : (1 + (p : A) ^ m * d) ^ p =
        ∑ k ∈ Finset.range (p + 1), (p.choose k : A) * ((p : A) ^ m * d) ^ k := by
      rw [add_comm (1 : A), add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one, mul_comm]
    have hsplit : (∑ k ∈ Finset.range (p + 1), (p.choose k : A) * ((p : A) ^ m * d) ^ k) =
        1 + (p : A) ^ (m + 1) * d +
          (∑ k ∈ Finset.Ico 2 p, (p.choose k : A) * ((p : A) ^ m * d) ^ k) +
          ((p : A) ^ m * d) ^ p := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
      have h1_split : (∑ k ∈ Finset.range p,
          (p.choose k : A) * ((p : A) ^ m * d) ^ k) =
          1 + (p : A) ^ (m + 1) * d +
            ∑ k ∈ Finset.Ico 2 p, (p.choose k : A) * ((p : A) ^ m * d) ^ k := by
        have hpm1 : p = (p - 1) + 1 := by omega
        have hpm2 : p - 1 = (p - 2) + 1 := by omega
        conv_lhs => rw [hpm1, Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero]
        conv_lhs =>
          lhs
          rw [hpm2, Finset.sum_range_succ']
        simp only [zero_add, Nat.choose_one_right, pow_one]
        have hcastp : (p - 2 + 1 + 1 : ℕ) = p := by omega
        have hico : (∑ x ∈ Finset.range (p - 2),
            (p.choose (x + 1 + 1) : A) * ((p : A) ^ m * d) ^ (x + 1 + 1)) =
            ∑ k ∈ Finset.Ico 2 p, (p.choose k : A) * ((p : A) ^ m * d) ^ k := by
          refine Finset.sum_bij (fun k _ => k + 2) ?_ ?_ ?_ ?_
          · intro k hk
            rw [Finset.mem_range] at hk
            rw [Finset.mem_Ico]
            omega
          · intro a _ b _ h; omega
          · intro k hk
            rw [Finset.mem_Ico] at hk
            exact ⟨k - 2, Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        simp_rw [hcastp]
        rw [hico]
        have hring2 : (p : A) * ((p : A) ^ m * d) = (p : A) ^ (m + 1) * d := by
          rw [pow_succ']; ring
        rw [hring2]
        ring
      rw [h1_split]
    have hrem : (∑ k ∈ Finset.Ico 2 p, (p.choose k : A) * ((p : A) ^ m * d) ^ k) =
        (p : A) ^ (m + 2) * rem := by
      dsimp only [rem]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have hdvd : p ∣ p.choose k := hp.dvd_choose_self (by omega) (by omega)
      have hchoose : (p.choose k : A) = (p : A) * ((p.choose k / p : ℕ) : A) := by
        have hnat : p.choose k = p * (p.choose k / p) := (Nat.mul_div_cancel' hdvd).symm
        conv_lhs => rw [hnat]
        rw [Nat.cast_mul]
      have hkm : m + 1 ≤ k * m := by nlinarith [hk.1]
      have hexp : (m + 2) + (k * m - (m + 1)) = 1 + k * m := by omega
      rw [hchoose, mul_pow, ← pow_mul, mul_comm m k]
      calc
        (p : A) * ((p.choose k / p : ℕ) : A) * ((p : A) ^ (k * m) * d ^ k)
            = ((p.choose k / p : ℕ) : A) * ((p : A) ^ (1 + k * m)) * d ^ k := by
              rw [pow_add, pow_one]; ring
        _ = ((p.choose k / p : ℕ) : A) * ((p : A) ^ (m + 2) * (p : A) ^ (k * m - (m + 1))) * d ^ k := by
              rw [← pow_add, hexp]
        _ = (p : A) ^ (m + 2) * (((p.choose k / p : ℕ) : A) * (p : A) ^ (k * m - (m + 1)) * d ^ k) := by
              ring
    have htop : ((p : A) ^ m * d) ^ p =
        (p : A) ^ (m + 1) * ((p : A) ^ (p * m - (m + 1)) * d ^ p) := by
      have hpm : m + 2 ≤ p * m := by nlinarith [hp3, hm]
      have hexp : (m + 1) + (p * m - (m + 1)) = p * m := by omega
      rw [mul_pow, ← pow_mul, mul_comm m p]
      calc
        (p : A) ^ (p * m) * d ^ p
            = ((p : A) ^ (m + 1) * (p : A) ^ (p * m - (m + 1))) * d ^ p := by
              rw [← pow_add, hexp]
        _ = (p : A) ^ (m + 1) * ((p : A) ^ (p * m - (m + 1)) * d ^ p) := by ring
    rw [hbinom, hsplit, hrem, htop]
    dsimp only [d']
    rw [pow_succ (p : A) (m + 1)]
    ring
  · intro g
    have hpm : m + 2 ≤ p * m := by nlinarith [hp3, hm]
    have hadd_coeff (x y : A) : (x + y).coeff g = x.coeff g + y.coeff g := rfl
    have hmul_p (a : A) : ((p : A) * a).coeff g = (p : ℤ) * a.coeff g := by
      have hmul_nat (k : ℕ) : ((k : A) * a).coeff g = (k : ℤ) * a.coeff g := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.cast_succ, add_mul, one_mul, hadd_coeff, ih]
          push_cast
          ring
      exact hmul_nat p
    have htop_z : ((p : A) ^ (p * m - (m + 1)) * d ^ p).coeff g =
        (p : ℤ) * (((p : A) ^ (p * m - (m + 1) - 1) * d ^ p).coeff g) := by
      have hexp1 : p * m - (m + 1) = 1 + (p * m - (m + 1) - 1) := by omega
      conv_lhs => rw [hexp1, pow_add, pow_one, mul_assoc]
      exact hmul_p _
    have hrem_z : ((p : A) * rem).coeff g = (p : ℤ) * rem.coeff g := hmul_p rem
    dsimp only [d']
    rw [hadd_coeff, hadd_coeff, hrem_z, htop_z]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]

/-- **Iterated `p`-Adic Frobenius Linearization** in `AddMonoidAlgebra ℤ G` for any additive
commutative monoid `G` and any odd prime `p ≥ 3`: for every `r : ℕ`,
`(1 + p * d)^{p^r} = 1 + p^{r + 1} * d_r` with `d_r.coeff g ≡ d.coeff g (mod p)`. -/
theorem addMonoidAlgebra_frobenius_pow_iter {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (r : ℕ) (d : AddMonoidAlgebra ℤ G) :
    ∃ d_r : AddMonoidAlgebra ℤ G,
      (1 + (p : AddMonoidAlgebra ℤ G) * d) ^ (p ^ r) =
        1 + (p : AddMonoidAlgebra ℤ G) ^ (r + 1) * d_r ∧
      ∀ g : G, ((d_r.coeff g : ℤ) : ZMod p) = ((d.coeff g : ℤ) : ZMod p) := by
  induction r with
  | zero =>
    refine ⟨d, ?_, fun _ => rfl⟩
    simp
  | succ r ih =>
    obtain ⟨d_r, hr_pow, hr_mod⟩ := ih
    obtain ⟨d_next, hnext_pow, hnext_mod⟩ :=
      addMonoidAlgebra_frobenius_pow_step hp hp3 (m := r + 1) (Nat.succ_pos r) d_r
    refine ⟨d_next, ?_, fun g => (hnext_mod g).trans (hr_mod g)⟩
    rw [pow_succ, pow_mul, hr_pow]
    exact hnext_pow

end IntegralWittLinearization

end TruthMines.Core.GroupTheory
