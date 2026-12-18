module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.LinearCombination
public import TruthMines.Core.InformationTheory.FiniteEntropy

/-!
# Multi-User Binary Adder Channel and Binomial Power Sums

Shared probability and Rényi-entropy foundations for coordinatewise integer sums of independent
binary vectors:

* `Count`, `term`, `ways`, `bin`, `fair_bin`, `binPowers`, `binPowers_flip`, `binPowers_pos`:
  homogeneous degree-`h` monomials, binomial probabilities `Bin(h, p)`, and order-`a` binomial
  power sums.
* `Word`, `Output`, `Inputs`, `Weights`, `count`, `output`, `output_val`, `term_count`, `mass`,
  `Valid`, `sum_cons`, `join`, `output_join`, `mass_cons`: binary words, coordinatewise integer
  sums, fiber masses, and first-coordinate tensor splitting.
* `Laws`, `weights`, `weights_valid`, `copies`, `fair`, `count_ways`, `fair_cons`,
  `fair_mass_pos`, `fair_power_sum`, `sumEntropy`, `sumEntropy_le_fair_of_power_sum_lower`:
  independent word laws, the uniform benchmark `fair h n`, and Rényi entropy of integer sums of
  binary vectors (including the shared `a > 1` comparison).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.InformationTheory.BinaryAdder

open Finset Function Real TruthMines.Core.InformationTheory
open scoped Classical

section Binomial

/-- Integer sum alphabet `{0, ..., h}` of `h` binary inputs. -/
abbrev Count (h : ℕ) := Fin (h + 1)

variable {h : ℕ}

/-- Homogeneous degree-`h` monomial `x^k y^(h - k)`. -/
def term (k : Count h) (x y : ℝ) := x ^ k.val * y ^ (h - k.val)

/-- Binomial multiplicity `h.choose k` as a real number. -/
def ways (k : Count h) : ℝ := h.choose k.val

/-- Binomial point mass `Bin(h, p)` at `k`. -/
def bin (p : ℝ) (k : Count h) : ℝ := ways k * term k p (1 - p)

theorem ways_pos (k : Count h) : 0 < ways k := by
  unfold ways
  exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)

theorem term_pos (k : Count h) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < term k x y :=
  mul_pos (pow_pos hx _) (pow_pos hy _)

theorem bin_pos (k : Count h) {p : ℝ} (hp : 0 < p) (hu : p < 1) : 0 < bin p k :=
  mul_pos (ways_pos k) (term_pos k hp (sub_pos.mpr hu))

theorem bin_nonneg (k : Count h) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) : 0 ≤ bin p k :=
  mul_nonneg (ways_pos k).le (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hu) _))

theorem term_mul (k : Count h) (u v x y : ℝ) :
    term k u v * term k x y = term k (u * x) (v * y) := by
  simp only [term, mul_pow]
  ring

theorem rev_val (k : Count h) : k.rev.val = h - k.val := by
  rw [Fin.val_rev]
  omega

theorem rev_ways (k : Count h) : ways k.rev = ways k := by
  rw [ways, rev_val, Nat.choose_symm (Nat.le_of_lt_succ k.isLt), ways]

theorem rev_bin (k : Count h) (p : ℝ) : bin p k.rev = bin (1 - p) k := by
  have he : h - (h - k.val) = k.val := by omega
  rw [bin, bin, rev_ways, term, term, rev_val, he, sub_sub_cancel, mul_comm (p ^ _)]

theorem eval_bin (h : ℕ) (p x y : ℝ) :
    ∑ k : Count h, bin p k * term k x y = (p * x + (1 - p) * y) ^ h := by
  simp only [bin, mul_assoc (ways _), term_mul]
  rw [add_pow, sum_range]
  apply sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem sum_bin (h : ℕ) (p : ℝ) : ∑ k : Count h, bin p k = 1 := by
  simpa [term] using eval_bin h p 1 1

/-- Fair binomial probability `Bin(h, 1/2)(k) = h.choose k · 2^(-h)`. -/
theorem fair_bin (k : Count h) : bin (1 / 2) k = ways k * (2 ^ h : ℝ)⁻¹ := by
  rw [bin, term, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt), one_div, inv_pow]

/-- Order-`a` power sum `∑ k, Bin(h, p)(k)^a`. -/
def binPowers (h : ℕ) (a p : ℝ) := ∑ k : Count h, bin p k ^ a

theorem binPowers_flip (h : ℕ) (a p : ℝ) : binPowers h a (1 - p) = binPowers h a p := by
  simp only [binPowers, ← rev_bin]
  exact Equiv.sum_comp (Fin.revPerm (n := h + 1)) (fun k ↦ bin p k ^ a)

theorem binPowers_pos (h : ℕ) (a : ℝ) {p : ℝ} (hp : 0 < p) (hu : p < 1) :
    0 < binPowers h a p :=
  sum_pos (fun _ _ ↦ rpow_pos_of_pos (bin_pos _ hp hu) a) univ_nonempty

end Binomial

section AdderWords

/-- Binary word of length `n`. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- Coordinatewise integer-sum word in `{0, ..., h}^n`. -/
abbrev Output (h n : ℕ) := Fin n → Count h

/-- `h`-tuple of binary words of length `n`. -/
abbrev Inputs (h n : ℕ) := Fin h → Word n

/-- Per-user real weight assignment on binary words of length `n`. -/
abbrev Weights (h n : ℕ) := Fin h → Word n → ℝ

variable {h n : ℕ}

/-- Hamming weight of a length-`h` binary column in `Count h`. -/
def count (b : Word h) : Count h :=
  ⟨(univ.filter (fun i ↦ b i)).card, Nat.lt_succ_of_le
    ((card_le_univ _).trans_eq (Fintype.card_fin _))⟩

/-- Coordinatewise integer sum of `h` binary words. -/
def output (u : Inputs h n) : Output h n :=
  fun j ↦ count (fun i ↦ u i j)

theorem output_val (u : Inputs h n) (j : Fin n) :
    (output u j).val = ∑ i, (u i j).toNat := by
  have he (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  simp only [he, sum_boole, Nat.cast_id, output, count]

theorem term_count (b : Word h) (x y : ℝ) :
    term (count b) x y = ∏ i, if b i then x else y := by
  have he := card_filter_add_card_filter_not (s := univ) (fun i ↦ b i = true)
  rw [card_univ, Fintype.card_fin] at he
  rw [prod_ite, prod_const, prod_const, term, count]
  dsimp
  congr 2
  omega

/-- Output fiber mass induced by independent user weights `p : Weights h n`. -/
def mass (p : Weights h n) (s : Output h n) : ℝ :=
  ∑ u : Inputs h n, if output u = s then ∏ i, p i (u i) else 0

/-- Nonnegativity and unit total mass for each user's weight table. -/
def Valid (p : Weights h n) : Prop :=
  (∀ i x, 0 ≤ p i x) ∧ (∀ i, ∑ x, p i x = 1)

theorem mass_nonneg {p : Weights h n} (hp : Valid p) (s : Output h n) :
    0 ≤ mass p s :=
  sum_nonneg fun _ _ ↦ by
    split
    · exact prod_nonneg fun _ _ ↦ hp.1 _ _
    · exact le_rfl

theorem mass_total {p : Weights h n} (hp : Valid p) : ∑ s, mass p s = 1 := by
  unfold mass
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, ← Fintype.prod_sum p, hp.2, prod_const_one]

theorem mass_scale (p : Weights h n) (r : Fin h → ℝ) (s : Output h n) :
    mass (fun i x ↦ r i * p i x) s = (∏ i, r i) * mass p s := by
  simp only [mass, prod_mul_distrib, mul_sum, mul_ite, mul_zero]

/-- Split off the first coordinate in a sum over `(n + 1)`-letter words. -/
theorem sum_cons {α : Type} [Fintype α] (f : (Fin (n + 1) → α) → ℝ) :
    ∑ w, f w = ∑ b : α, ∑ u : Fin n → α, f (Fin.cons b u) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)) f, Fintype.sum_prod_type]
  rfl

/-- Prepend a column `b : Word h` to `u : Inputs h n`. -/
def join (b : Word h) (u : Inputs h n) : Inputs h (n + 1) :=
  fun i ↦ Fin.cons (b i) (u i)

private def splitInputs (h n : ℕ) : Word h × Inputs h n ≃ Inputs h (n + 1) where
  toFun z := join z.1 z.2
  invFun x := (fun i ↦ x i 0, fun i ↦ Fin.tail (x i))
  left_inv z := by simp [join]
  right_inv x := by funext i; exact Fin.cons_self_tail (x i)

theorem output_join (b : Word h) (u : Inputs h n) :
    output (join b u) = Fin.cons (count b) (output u) := by
  funext j
  cases j using Fin.cases <;> simp [output, join]

theorem mass_cons (p : Weights h (n + 1)) (k : Count h) (s : Output h n) :
    mass p (Fin.cons k s) =
      ∑ b : Word h, ∑ u : Inputs h n,
        if count b = k ∧ output u = s then ∏ i, p i (Fin.cons (b i) (u i)) else 0 := by
  rw [mass, ← Equiv.sum_comp (splitInputs h n), Fintype.sum_prod_type]
  simp only [splitInputs, Equiv.coe_fn_mk, output_join, Fin.cons_inj]
  rfl

/-- `h`-tuple of probability laws on `Word n`. -/
abbrev Laws (h n : ℕ) := Fin h → Law (Word n)

/-- Extract the underlying weight table from `p : Laws h n`. -/
def weights (p : Laws h n) : Weights h n := fun i ↦ (p i).w

theorem weights_valid (p : Laws h n) : Valid (weights p) :=
  ⟨fun i ↦ (p i).nonneg, fun i ↦ (p i).total⟩

/-- Replicate a single word law `p : Law (Word n)` across `h` independent summands. -/
def copies (h : ℕ) (p : Law (Word n)) : Laws h n := fun _ ↦ p

/-- Benchmark tuple of `h` independent uniform laws on `Word n`. -/
def fair (h n : ℕ) : Laws h n := fun _ ↦ Law.uniform _

private def countEquiv (k : Count h) :
    {b : Word h // count b = k} ≃ {s : Finset (Fin h) // s.card = k.val} where
  toFun b := ⟨univ.filter (fun i ↦ b.val i), congrArg Fin.val b.property⟩
  invFun s := ⟨fun i ↦ decide (i ∈ s.val), by
    apply Fin.ext
    have he : univ.filter (fun i ↦ decide (i ∈ s.val) = true) = s.val := by ext; simp
    simpa only [count, he] using s.property⟩
  left_inv b := by
    apply Subtype.ext
    funext i
    simp
  right_inv s := by
    apply Subtype.ext
    ext
    simp

theorem count_ways (k : Count h) (r : ℝ) :
    ∑ b : Word h, (if count b = k then r else 0) = ways k * r := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    Fintype.card_congr (countEquiv k), Fintype.card_finset_len, Fintype.card_fin]
  rfl

theorem fair_cons (k : Count h) (s : Output h n) :
    mass (weights (fair h (n + 1))) (Fin.cons k s) =
      bin (1 / 2) k * mass (weights (fair h n)) s := by
  have hw (i : Fin h) (b : Bool) (x : Word n) :
      weights (fair h (n + 1)) i (Fin.cons b x) = 1 / 2 * weights (fair h n) i x := by
    simp [weights, fair, Law.uniform, Word, pow_succ]
  have hb : bin (1 / 2) k = ways k * (1 / 2) ^ h := by
    rw [fair_bin, one_div, inv_pow]
  rw [mass_cons, hb, mul_assoc, ← count_ways]
  apply sum_congr rfl
  intro b _
  by_cases hk : count b = k
  · simp only [hk, true_and, ite_true, hw, prod_mul_distrib, prod_const,
      card_univ, Fintype.card_fin, mass, mul_sum, mul_ite, mul_zero]
  · simp [hk]

theorem fair_mass_pos (s : Output h n) : 0 < mass (weights (fair h n)) s := by
  induction n with
  | zero =>
    have ht := mass_total (weights_valid (fair h 0))
    rw [Fintype.sum_unique] at ht
    have he : mass (weights (fair h 0)) s = 1 :=
      (congrArg (mass (weights (fair h 0))) (Subsingleton.elim s _)).trans ht
    exact zero_lt_one.trans_eq he.symm
  | succ n ih =>
    rw [← Fin.cons_self_tail s, fair_cons]
    exact mul_pos (bin_pos _ (by norm_num) (by norm_num)) (ih _)

theorem fair_power_sum (h n : ℕ) (a : ℝ) :
    ∑ s, mass (weights (fair h n)) s ^ a = binPowers h a (1 / 2) ^ n := by
  induction n with
  | zero =>
    have ht := mass_total (weights_valid (fair h 0))
    rw [Fintype.sum_unique] at ht
    rw [Fintype.sum_unique, ht, one_rpow, pow_zero]
  | succ n ih =>
    rw [sum_cons, pow_succ']
    have hb (k : Count h) : 0 ≤ bin (1 / 2) k := bin_nonneg k (by norm_num) (by norm_num)
    simp only [fair_cons, mul_rpow (hb _) (fair_mass_pos _).le, ← mul_sum, ih, ← sum_mul]
    rfl

/-- Rényi entropy in nats of the coordinatewise integer sum of `h` independent word laws
(using log support size at order `a = 0`). -/
def sumEntropy (a : ℝ) (p : Laws h n) : ℝ :=
  if a = 0 then log ((univ.filter fun s ↦ 0 < mass (weights p) s).card : ℝ)
  else log (∑ s, mass (weights p) s ^ a) / (1 - a)

/-- For order `a > 1`, a lower bound `binPowers h a (1/2)^n ≤ ∑ s, mass (weights p) s^a` implies
that `fair h n` maximizes `sumEntropy a`. -/
theorem sumEntropy_le_fair_of_power_sum_lower {p : Laws h n} {a : ℝ} (ha : 1 < a)
    (hpow : binPowers h a (1 / 2) ^ n ≤ ∑ s, mass (weights p) s ^ a) :
    sumEntropy a p ≤ sumEntropy a (fair h n) := by
  have h0 : a ≠ 0 := by linarith
  have hp := binPowers_pos h a (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [sumEntropy, h0, ite_false, fair_power_sum]
  exact div_le_div_of_nonpos_of_le (sub_nonpos.mpr ha.le)
    (log_le_log (pow_pos hp _) hpow)

end AdderWords

end TruthMines.Core.InformationTheory.BinaryAdder
