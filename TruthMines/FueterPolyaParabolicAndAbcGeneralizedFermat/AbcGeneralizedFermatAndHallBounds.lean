import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Effective `abc` over `ℚ` to Generalized Fermat, Beal, and Sharp `6 + ε` Hall Bounds

This module studies Alpöge's open effective `abc` statement over `ℚ` / `ℕ`
(`AbcInequalityRationals.lean`) and establishes both unconditional radical divisibility/product
laws and quantitative Diophantine consequences of `NaturalInequalityAt` and `AbcInequality`:

1. **Verbatim Alpöge definitions**: `naturalRadical`, `NaturalInequalityAt`, `tower`, and
   `AbcInequality` matching `AbcInequalityRationals.lean`.
2. **Unconditional radical arithmetic**: `naturalRadical_dvd`, `naturalRadical_le_self`,
   `naturalRadical_mul_dvd`, `naturalRadical_mul_le`, `naturalRadical_pow_dvd`,
   `naturalRadical_pow_le`, and `naturalRadical_triple_pow_le`.
3. **General hyperbolic Generalized Fermat height bound**: from `NaturalInequalityAt ε K` (`0 ≤ ε`)
   for any coprime Generalized Fermat triple `x ^ p + y ^ q = z ^ r`,
   `((z ^ r : ℕ) : ℝ) ^ (1 - (1 + ε) * (1 / p + 1 / q + 1 / r)) ≤ K`.
4. **Uniform hyperbolic Beal & Fermat bounds and finiteness**: under `AbcInequality`, every coprime
   solution to `x ^ p + y ^ q = z ^ r` across all exponents `p, q, r ≥ 3` with `p + q + r ≥ 10`
   (i.e. `(p, q, r) ≠ (3, 3, 3)`) satisfies the uniform bound `z ^ r ≤ (tower 3 366) ^ 23`
   (independent of `p, q, r`), forcing finiteness of all coprime hyperbolic Beal power triples and
   of all 6-tuples `(x, y, z, p, q, r)` with `x, y, z ≥ 2`, as well as the explicit Fermat bound
   `z ^ n ≤ (tower 3 126) ^ 16 ∧ n ≤ 16 * tower 2 126` for `n ≥ 4`.
5. **Effective `6 + ε` Hall's conjecture family**: under `AbcInequality`, for every precision parameter
   `m : ℕ` and every positive coprime Hall relation `x ^ 3 + k = y ^ 2` or `y ^ 2 + k = x ^ 3`
   (`k > 0`), both `(x ^ 3) ^ (m + 1)` and `(y ^ 2) ^ (m + 1)` are bounded by
   `(tower 3 (12 * m + 150)) ^ (6 * m + 36) * k ^ (6 * (m + 1) + 36)`, yielding the sharp asymptotic
   exponent `6 + 36 / (m + 1) → 6⁺` with explicit closed-form constants.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TruthMines.FueterPolyaParabolicAndAbcGeneralizedFermat

/-! ## Section 1: Verbatim Definitions from `AbcInequalityRationals.lean` -/

/-- The radical `∏_{p ∣ m} p` of a natural number `m`
(verbatim from Alpöge's `AbcInequalityRationals.lean`). -/
def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- Quantitative `abc` inequality over `ℕ` at exponent `1 + ε` and constant `K`
(verbatim from Alpöge's `AbcInequalityRationals.lean`). -/
def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

/-- Base-2 exponential tower of height `h` with seed `x`
(verbatim from Alpöge's `AbcInequalityRationals.lean`). -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

/-- Alpöge's explicit effective `abc` conjecture over `ℚ` / `ℕ`
(verbatim from `AbcInequalityRationals.lean`). -/
def AbcInequality : Prop :=
  ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

/-! ## Section 2: Unconditional Radical Divisibility and Submultiplicativity -/

/-- Symbolic step equation for `tower`, avoiding kernel evaluation of huge closed powers. -/
theorem tower_succ (h x : ℕ) : tower (h + 1) x = 2 ^ tower h x := rfl

/-- Every height-`(h + 1)` base-2 tower value is strictly positive. -/
theorem tower_succ_pos (h x : ℕ) : 0 < tower (h + 1) x :=
  pow_pos (by decide : 0 < 2) (tower h x)

/-- Every height-`(h + 1)` base-2 tower value is at least `2` when `0 < tower h x`. -/
theorem one_le_tower_succ (h x : ℕ) : 1 ≤ tower (h + 1) x :=
  Nat.succ_le_of_lt (tower_succ_pos h x)

/-- `naturalRadical m` is strictly positive for every `m : ℕ` (including `m = 0`, where it is `1`). -/
theorem naturalRadical_pos (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos (fun _ hp => Nat.pos_of_mem_primeFactors hp)

private lemma prod_dvd_prod_of_subset :
    ∀ (S T : Finset ℕ), S ⊆ T → (∏ x ∈ S, x) ∣ (∏ x ∈ T, x) := by
  classical
  intro S
  refine Finset.induction_on S ?_ ?_
  · intro T _
    simp
  · intro a s has ih T hsub
    have haT : a ∈ T := hsub (Finset.mem_insert_self a s)
    have hsT : s ⊆ T.erase a := by
      intro x hxs
      exact Finset.mem_erase.mpr
        ⟨fun hxa => has (hxa ▸ hxs), hsub (Finset.mem_insert_of_mem hxs)⟩
    have hnot : a ∉ T.erase a := by simp
    rw [Finset.prod_insert has, ← Finset.insert_erase haT, Finset.prod_insert hnot]
    exact mul_dvd_mul_left a (ih (T.erase a) hsT)

private lemma prod_union_dvd_mul_prod (S T : Finset ℕ) :
    (∏ x ∈ S ∪ T, x) ∣ (∏ x ∈ S, x) * (∏ x ∈ T, x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.insert_union, Finset.prod_insert has, mul_assoc]
    by_cases ha : a ∈ s ∪ T
    · rw [Finset.insert_eq_of_mem ha]
      exact dvd_mul_of_dvd_right ih a
    · rw [Finset.prod_insert ha]
      exact mul_dvd_mul_left a ih

private lemma coprime_prod_right {q : ℕ} {s : Finset ℕ}
    (h : ∀ p ∈ s, q.Coprime p) : q.Coprime (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Nat.coprime_one_right q
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact (h a (Finset.mem_insert_self a t)).mul_right
      (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))

/-- `naturalRadical m` divides `m` for every `m : ℕ`. -/
theorem naturalRadical_dvd (m : ℕ) : naturalRadical m ∣ m := by
  suffices h : ∀ s : Finset ℕ, s ⊆ m.primeFactors → (∏ p ∈ s, p) ∣ m from
    h m.primeFactors (fun _ hx => hx)
  intro s
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    exact one_dvd m
  | @insert q s hqs ih =>
    intro hsub
    have hq_mem : q ∈ m.primeFactors := hsub (Finset.mem_insert_self q s)
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ m := Nat.dvd_of_mem_primeFactors hq_mem
    have hs_dvd : (∏ p ∈ s, p) ∣ m :=
      ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
    have hcop : q.Coprime (∏ p ∈ s, p) := by
      refine coprime_prod_right (fun p hps => ?_)
      have hp_mem : p ∈ m.primeFactors := hsub (Finset.mem_insert_of_mem hps)
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hq_ne_p : q ≠ p := fun h => hqs (h ▸ hps)
      exact hq_prime.coprime_iff_not_dvd.mpr (fun hdvd =>
        hq_ne_p (((Nat.dvd_prime hp_prime).mp hdvd).resolve_left hq_prime.ne_one))
    rw [Finset.prod_insert hqs]
    exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd hs_dvd

/-- For every positive integer `m`, `naturalRadical m ≤ m`. -/
theorem naturalRadical_le_self {m : ℕ} (hm : 0 < m) : naturalRadical m ≤ m :=
  Nat.le_of_dvd hm (naturalRadical_dvd m)

/-- Divisibility submultiplicativity of `naturalRadical` on positive factors. -/
theorem naturalRadical_mul_dvd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    naturalRadical (a * b) ∣ naturalRadical a * naturalRadical b := by
  classical
  have hsub : (a * b).primeFactors ⊆ a.primeFactors ∪ b.primeFactors := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ a * b := Nat.dvd_of_mem_primeFactors hp
    rcases hp_prime.dvd_mul.mp hdvd with hda | hdb
    · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp_prime, hda, ha.ne'⟩)
    · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp_prime, hdb, hb.ne'⟩)
  exact dvd_trans (prod_dvd_prod_of_subset _ _ hsub) (prod_union_dvd_mul_prod _ _)

/-- Numerical submultiplicativity: `naturalRadical (a * b) ≤ naturalRadical a * naturalRadical b`
for `0 < a` and `0 < b`. -/
theorem naturalRadical_mul_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    naturalRadical (a * b) ≤ naturalRadical a * naturalRadical b :=
  Nat.le_of_dvd (Nat.mul_pos (naturalRadical_pos a) (naturalRadical_pos b))
    (naturalRadical_mul_dvd ha hb)

/-- Radical invariance/divisibility under exponentiation: `naturalRadical (x ^ p) ∣ naturalRadical x`. -/
theorem naturalRadical_pow_dvd (x p : ℕ) :
    naturalRadical (x ^ p) ∣ naturalRadical x := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [naturalRadical]
  · rcases Nat.eq_zero_or_pos x with rfl | hx
    · rw [zero_pow hp.ne']
    · have hsub : (x ^ p).primeFactors ⊆ x.primeFactors := by
        intro q hq
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hdvd : q ∣ x ^ p := Nat.dvd_of_mem_primeFactors hq
        exact Nat.mem_primeFactors.mpr ⟨hq_prime, hq_prime.dvd_of_dvd_pow hdvd, hx.ne'⟩
      exact prod_dvd_prod_of_subset _ _ hsub

/-- For every `0 < x` and every exponent `p : ℕ`, `naturalRadical (x ^ p) ≤ x`. -/
theorem naturalRadical_pow_le {x : ℕ} (p : ℕ) (hx : 0 < x) :
    naturalRadical (x ^ p) ≤ x :=
  (Nat.le_of_dvd (naturalRadical_pos x) (naturalRadical_pow_dvd x p)).trans
    (naturalRadical_le_self hx)

/-- Triple-power radical bound: `naturalRadical (x ^ p * y ^ q * z ^ r) ≤ x * y * z`
for all positive `x, y, z` and all exponents `p, q, r : ℕ`. -/
theorem naturalRadical_triple_pow_le {x y z : ℕ} (p q r : ℕ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    naturalRadical (x ^ p * y ^ q * z ^ r) ≤ x * y * z := by
  have hxp : 0 < x ^ p := pow_pos hx p
  have hyq : 0 < y ^ q := pow_pos hy q
  have hzr : 0 < z ^ r := pow_pos hz r
  calc naturalRadical (x ^ p * y ^ q * z ^ r)
      ≤ naturalRadical (x ^ p * y ^ q) * naturalRadical (z ^ r) :=
        naturalRadical_mul_le (Nat.mul_pos hxp hyq) hzr
    _ ≤ (naturalRadical (x ^ p) * naturalRadical (y ^ q)) * naturalRadical (z ^ r) :=
        Nat.mul_le_mul_right _ (naturalRadical_mul_le hxp hyq)
    _ ≤ (x * y) * z :=
        Nat.mul_le_mul (Nat.mul_le_mul (naturalRadical_pow_le p hx) (naturalRadical_pow_le q hy))
          (naturalRadical_pow_le r hz)
    _ = x * y * z := rfl

/-! ## Section 3: General Generalized Fermat Bound from `NaturalInequalityAt` -/

/-- **General Generalized Fermat height inequality from `NaturalInequalityAt ε K`**:
for any `0 ≤ ε`, any `K : ℝ` satisfying `NaturalInequalityAt ε K`, and any positive coprime
solution `x ^ p + y ^ q = z ^ r` with `0 < p, 0 < q, 0 < r`,
`((z ^ r : ℕ) : ℝ) ^ (1 - (1 + ε) * (1 / p + 1 / q + 1 / r)) ≤ K`. -/
theorem naturalInequalityAt_implies_generalized_fermat_rpow_bound
    {ε K : ℝ} (hε : 0 ≤ ε) (habc : NaturalInequalityAt ε K)
    {x y z p q r : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hcop : (x ^ p).Coprime (y ^ q)) (hfermat : x ^ p + y ^ q = z ^ r) :
    ((z ^ r : ℕ) : ℝ) ^
      (1 - (1 + ε) * (1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ))) ≤ K := by
  let C : ℝ := ((z ^ r : ℕ) : ℝ)
  have hzr_pos : 0 < z ^ r := pow_pos hz r
  have hC_pos : 0 < C := Nat.cast_pos.mpr hzr_pos
  have habc_inst := habc (x ^ p) (y ^ q) (z ^ r) (pow_pos hx p) (pow_pos hy q) hcop hfermat
  have hrad_pos : 0 < (naturalRadical (x ^ p * y ^ q * z ^ r) : ℝ) ^ (1 + ε) :=
    Real.rpow_pos_of_pos (by exact_mod_cast naturalRadical_pos _) (1 + ε)
  have hK_pos : 0 < K := pos_of_mul_pos_left (hC_pos.trans_le habc_inst) hrad_pos.le
  have hx_le : (x : ℝ) ≤ C ^ (1 / (p : ℝ)) := by
    have hxp_le : ((x ^ p : ℕ) : ℝ) ≤ C := by
      dsimp [C]
      exact_mod_cast (by omega : x ^ p ≤ z ^ r)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hx_id : (x : ℝ) = ((x ^ p : ℕ) : ℝ) ^ (1 / (p : ℝ)) := by
      push_cast
      rw [← Real.rpow_natCast (x : ℝ) p, ← Real.rpow_mul (Nat.cast_nonneg x),
        mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    rw [hx_id]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hxp_le (by positivity)
  have hy_le : (y : ℝ) ≤ C ^ (1 / (q : ℝ)) := by
    have hyq_le : ((y ^ q : ℕ) : ℝ) ≤ C := by
      dsimp [C]
      exact_mod_cast (by omega : y ^ q ≤ z ^ r)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hy_id : (y : ℝ) = ((y ^ q : ℕ) : ℝ) ^ (1 / (q : ℝ)) := by
      push_cast
      rw [← Real.rpow_natCast (y : ℝ) q, ← Real.rpow_mul (Nat.cast_nonneg y),
        mul_one_div_cancel hq_pos.ne', Real.rpow_one]
    rw [hy_id]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hyq_le (by positivity)
  have hz_eq : (z : ℝ) = C ^ (1 / (r : ℝ)) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    dsimp [C]
    push_cast
    rw [← Real.rpow_natCast (z : ℝ) r, ← Real.rpow_mul (Nat.cast_nonneg z),
      mul_one_div_cancel hr_pos.ne', Real.rpow_one]
  have hxyz_le : ((x * y * z : ℕ) : ℝ) ≤
      C ^ (1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ)) := by
    calc ((x * y * z : ℕ) : ℝ)
        = ((x : ℝ) * (y : ℝ)) * (z : ℝ) := by push_cast; ring
      _ ≤ (C ^ (1 / (p : ℝ)) * C ^ (1 / (q : ℝ))) * C ^ (1 / (r : ℝ)) := by
          rw [hz_eq]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hC_pos.le _)
          exact mul_le_mul hx_le hy_le (Nat.cast_nonneg y) (Real.rpow_nonneg hC_pos.le _)
      _ = C ^ (1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ)) := by
          rw [← Real.rpow_add hC_pos, ← Real.rpow_add hC_pos]
  have hrad_le_xyz :
      (naturalRadical (x ^ p * y ^ q * z ^ r) : ℝ) ≤ ((x * y * z : ℕ) : ℝ) := by
    exact_mod_cast naturalRadical_triple_pow_le p q r hx hy hz
  let θ : ℝ := (1 + ε) * (1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ))
  have hrad_rpow :
      (naturalRadical (x ^ p * y ^ q * z ^ r) : ℝ) ^ (1 + ε) ≤ C ^ θ := by
    calc (naturalRadical (x ^ p * y ^ q * z ^ r) : ℝ) ^ (1 + ε)
        ≤ ((x * y * z : ℕ) : ℝ) ^ (1 + ε) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le_xyz (by linarith)
      _ ≤ (C ^ (1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ))) ^ (1 + ε) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hxyz_le (by linarith)
      _ = C ^ θ := by
          rw [← Real.rpow_mul hC_pos.le]
          dsimp [θ]
          rw [mul_comm]
  have hC_le : C ≤ K * C ^ θ :=
    habc_inst.trans (mul_le_mul_of_nonneg_left hrad_rpow hK_pos.le)
  have hC_split : C ^ (1 - θ) * C ^ θ = C := by
    rw [← Real.rpow_add hC_pos, sub_add_cancel, Real.rpow_one]
  have hmul_le : C ^ (1 - θ) * C ^ θ ≤ K * C ^ θ := by
    rw [hC_split]
    exact hC_le
  exact le_of_mul_le_mul_right hmul_le (Real.rpow_pos_of_pos hC_pos θ)

/-! ## Section 4: Polynomial `ℕ`-Power Bridge and Explicit Uniform Beal / Fermat Bounds -/

/-- Clearing the fractional exponent `1 + 1 / (n + 1)` in `NaturalInequalityAt`:
raising both sides to the `(n + 1)`-th power eliminates `Real.rpow` completely. -/
theorem naturalInequalityAt_one_div_pow
    {n : ℕ} {K : ℝ}
    (habc : NaturalInequalityAt (1 / ((n : ℝ) + 1)) K)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) (hsum : a + b = c) :
    (c : ℝ) ^ (n + 1) ≤ K ^ (n + 1) * (naturalRadical (a * b * c) : ℝ) ^ (n + 2) := by
  have h1 := habc a b c ha hb hcop hsum
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg c) h1 (n + 1)
  rw [mul_pow] at hpow
  have hrad_nn : (0 : ℝ) ≤ (naturalRadical (a * b * c) : ℝ) := Nat.cast_nonneg _
  have hrpow :
      (((naturalRadical (a * b * c) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))) ^ (n + 1)) =
        (naturalRadical (a * b * c) : ℝ) ^ (n + 2) := by
    rw [← Real.rpow_natCast ((naturalRadical (a * b * c) : ℝ) ^ _) (n + 1),
      ← Real.rpow_mul hrad_nn]
    have hexp : (1 + 1 / ((n : ℝ) + 1)) * ((n + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hn1]
      ring
    rw [hexp, Real.rpow_natCast]
  rw [hrpow] at hpow
  exact hpow

/-- Pure natural-number power consequence of Alpöge's `AbcInequality` at level `n`. -/
theorem abcInequality_nat_pow
    (habc : AbcInequality) (n : ℕ)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) (hsum : a + b = c) :
    c ^ (n + 1) ≤ (tower 3 (12 * n + 90)) ^ (n + 1) *
      (naturalRadical (a * b * c)) ^ (n + 2) := by
  have hreal := naturalInequalityAt_one_div_pow (habc n) ha hb hcop hsum
  exact_mod_cast hreal

private lemma hyperbolic_exponent_gap {p q r : ℕ}
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r) (hsum : 10 ≤ p + q + r) :
    300 * (q * r + p * r + p * q) + 13 * (p * q * r) ≤ 288 * (p * q * r) := by
  have h275 : 300 * (q * r + p * r + p * q) ≤ 275 * (p * q * r) := by
    rcases (by omega : 4 ≤ p ∨ 4 ≤ q ∨ 4 ≤ r) with hp4 | hq4 | hr4
    · have h1 : 4 * (q * r) ≤ p * (q * r) := Nat.mul_le_mul_right _ hp4
      have h2 : 3 * (p * r) ≤ q * (p * r) := Nat.mul_le_mul_right _ hq
      have h3 : 3 * (p * q) ≤ r * (p * q) := Nat.mul_le_mul_right _ hr
      have h1' : 300 * (q * r) ≤ 75 * (p * q * r) := by
        calc 300 * (q * r) = 75 * (4 * (q * r)) := by ring
          _ ≤ 75 * (p * (q * r)) := Nat.mul_le_mul_left 75 h1
          _ = 75 * (p * q * r) := by ring
      have h2' : 300 * (p * r) ≤ 100 * (p * q * r) := by
        calc 300 * (p * r) = 100 * (3 * (p * r)) := by ring
          _ ≤ 100 * (q * (p * r)) := Nat.mul_le_mul_left 100 h2
          _ = 100 * (p * q * r) := by ring
      have h3' : 300 * (p * q) ≤ 100 * (p * q * r) := by
        calc 300 * (p * q) = 100 * (3 * (p * q)) := by ring
          _ ≤ 100 * (r * (p * q)) := Nat.mul_le_mul_left 100 h3
          _ = 100 * (p * q * r) := by ring
      linarith
    · have h1 : 3 * (q * r) ≤ p * (q * r) := Nat.mul_le_mul_right _ hp
      have h2 : 4 * (p * r) ≤ q * (p * r) := Nat.mul_le_mul_right _ hq4
      have h3 : 3 * (p * q) ≤ r * (p * q) := Nat.mul_le_mul_right _ hr
      have h1' : 300 * (q * r) ≤ 100 * (p * q * r) := by
        calc 300 * (q * r) = 100 * (3 * (q * r)) := by ring
          _ ≤ 100 * (p * (q * r)) := Nat.mul_le_mul_left 100 h1
          _ = 100 * (p * q * r) := by ring
      have h2' : 300 * (p * r) ≤ 75 * (p * q * r) := by
        calc 300 * (p * r) = 75 * (4 * (p * r)) := by ring
          _ ≤ 75 * (q * (p * r)) := Nat.mul_le_mul_left 75 h2
          _ = 75 * (p * q * r) := by ring
      have h3' : 300 * (p * q) ≤ 100 * (p * q * r) := by
        calc 300 * (p * q) = 100 * (3 * (p * q)) := by ring
          _ ≤ 100 * (r * (p * q)) := Nat.mul_le_mul_left 100 h3
          _ = 100 * (p * q * r) := by ring
      linarith
    · have h1 : 3 * (q * r) ≤ p * (q * r) := Nat.mul_le_mul_right _ hp
      have h2 : 3 * (p * r) ≤ q * (p * r) := Nat.mul_le_mul_right _ hq
      have h3 : 4 * (p * q) ≤ r * (p * q) := Nat.mul_le_mul_right _ hr4
      have h1' : 300 * (q * r) ≤ 100 * (p * q * r) := by
        calc 300 * (q * r) = 100 * (3 * (q * r)) := by ring
          _ ≤ 100 * (p * (q * r)) := Nat.mul_le_mul_left 100 h1
          _ = 100 * (p * q * r) := by ring
      have h2' : 300 * (p * r) ≤ 100 * (p * q * r) := by
        calc 300 * (p * r) = 100 * (3 * (p * r)) := by ring
          _ ≤ 100 * (q * (p * r)) := Nat.mul_le_mul_left 100 h2
          _ = 100 * (p * q * r) := by ring
      have h3' : 300 * (p * q) ≤ 75 * (p * q * r) := by
        calc 300 * (p * q) = 75 * (4 * (p * q)) := by ring
          _ ≤ 75 * (r * (p * q)) := Nat.mul_le_mul_left 75 h3
          _ = 75 * (p * q * r) := by ring
      linarith
  linarith

private lemma le_of_pow_le_pow_pos {a b k : ℕ} (hk : 0 < k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_contra hgt
  have hba : b < a := Nat.lt_of_not_ge hgt
  exact absurd h (Nat.not_le_of_gt (Nat.pow_lt_pow_left hba hk.ne'))

/-- **Uniform Hyperbolic Beal / Generalized Fermat Bound from `AbcInequality`**:
assuming `AbcInequality`, EVERY coprime solution `x ^ p + y ^ q = z ^ r` in positive integers
across ALL hyperbolic Beal exponent triples (`3 ≤ p, 3 ≤ q, 3 ≤ r, 10 ≤ p + q + r`) satisfies
the exponent-independent bound `z ^ r ≤ (tower 3 366) ^ 23` (hence also `x ^ p < (tower 3 366) ^ 23`
and `y ^ q < (tower 3 366) ^ 23`). -/
theorem abcInequality_implies_hyperbolic_beal_uniform_bound
    (habc : AbcInequality)
    {x y z p q r : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r) (hsum : 10 ≤ p + q + r)
    (hcop : (x ^ p).Coprime (y ^ q)) (hfermat : x ^ p + y ^ q = z ^ r) :
    z ^ r ≤ (tower 3 366) ^ 23 := by
  have h23 := abcInequality_nat_pow habc 23 (pow_pos hx p) (pow_pos hy q) hcop hfermat
  have hnum : 12 * 23 + 90 = 366 := by decide
  rw [hnum] at h23
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, M = tower 3 366 := ⟨tower 3 366, rfl⟩
  rw [← hM_eq] at h23 ⊢
  have hM_pos : 1 ≤ M := by rw [hM_eq]; exact one_le_tower_succ 2 366
  have hrad_le : naturalRadical (x ^ p * y ^ q * z ^ r) ≤ x * y * z :=
    naturalRadical_triple_pow_le p q r hx hy hz
  have hstep1 : (z ^ r) ^ 24 ≤ M ^ 24 * (x * y * z) ^ 25 :=
    h23.trans (Nat.mul_le_mul_left (M ^ 24) (Nat.pow_le_pow_left hrad_le 25))
  have hstep2 : ((z ^ r) ^ 24) ^ (12 * p * q) ≤ (M ^ 24 * (x * y * z) ^ 25) ^ (12 * p * q) :=
    Nat.pow_le_pow_left hstep1 (12 * p * q)
  have hx_pow : x ^ (300 * p * q) ≤ z ^ (300 * (q * r)) := by
    have hxp : x ^ p ≤ z ^ r := by omega
    calc x ^ (300 * p * q) = (x ^ p) ^ (300 * q) := by ring
      _ ≤ (z ^ r) ^ (300 * q) := Nat.pow_le_pow_left hxp (300 * q)
      _ = z ^ (300 * (q * r)) := by ring
  have hy_pow : y ^ (300 * p * q) ≤ z ^ (300 * (p * r)) := by
    have hyq : y ^ q ≤ z ^ r := by omega
    calc y ^ (300 * p * q) = (y ^ q) ^ (300 * p) := by ring
      _ ≤ (z ^ r) ^ (300 * p) := Nat.pow_le_pow_left hyq (300 * p)
      _ = z ^ (300 * (p * r)) := by ring
  have hz_pow : z ^ (300 * p * q) = z ^ (300 * (p * q)) := by ring
  have hxyz_pow :
      ((x * y * z) ^ 25) ^ (12 * p * q) ≤ z ^ (300 * (q * r + p * r + p * q)) := by
    calc ((x * y * z) ^ 25) ^ (12 * p * q)
        = (x ^ (300 * p * q) * y ^ (300 * p * q)) * z ^ (300 * p * q) := by ring
      _ ≤ (z ^ (300 * (q * r)) * z ^ (300 * (p * r))) * z ^ (300 * (p * q)) := by
          rw [hz_pow]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hx_pow hy_pow)
      _ = z ^ (300 * (q * r + p * r + p * q)) := by
          rw [← pow_add, ← pow_add]
          ring_nf
  have hgap := hyperbolic_exponent_gap hp hq hr hsum
  have hz1 : 1 ≤ z := hz
  have hxyz_z :
      z ^ (300 * (q * r + p * r + p * q)) * z ^ (13 * (p * q * r)) ≤
        z ^ (288 * (p * q * r)) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right hz1 hgap
  have hlhs : ((z ^ r) ^ 24) ^ (12 * p * q) = z ^ (288 * (p * q * r)) := by ring
  have hrhs_split :
      (M ^ 24 * (x * y * z) ^ 25) ^ (12 * p * q) =
        M ^ (288 * (p * q)) * (((x * y * z) ^ 25) ^ (12 * p * q)) := by
    rw [mul_pow]
    ring_nf
  have hchain :
      z ^ (13 * (p * q * r)) * z ^ (300 * (q * r + p * r + p * q)) ≤
        M ^ (288 * (p * q)) * z ^ (300 * (q * r + p * r + p * q)) := by
    have hz_pos : 0 < z ^ (288 * (p * q * r)) := pow_pos hz _
    -- Multiply hstep2 on the right or compare directly via hxyz_z:
    -- Wait: z^(300 S) * z^(13 pqr) ≤ z^(288 pqr) ≤ M^(288 pq) * z^(300 S)!
    calc z ^ (13 * (p * q * r)) * z ^ (300 * (q * r + p * r + p * q))
        = z ^ (300 * (q * r + p * r + p * q)) * z ^ (13 * (p * q * r)) := mul_comm _ _
      _ ≤ z ^ (288 * (p * q * r)) := hxyz_z
      _ = ((z ^ r) ^ 24) ^ (12 * p * q) := hlhs.symm
      _ ≤ (M ^ 24 * (x * y * z) ^ 25) ^ (12 * p * q) := hstep2
      _ = M ^ (288 * (p * q)) * (((x * y * z) ^ 25) ^ (12 * p * q)) := hrhs_split
      _ ≤ M ^ (288 * (p * q)) * z ^ (300 * (q * r + p * r + p * q)) :=
          Nat.mul_le_mul_left _ hxyz_pow
  have hcanc : z ^ (13 * (p * q * r)) ≤ M ^ (288 * (p * q)) :=
    Nat.le_of_mul_le_mul_right hchain (pow_pos hz _)
  have hM_exp : M ^ (288 * (p * q)) ≤ (M ^ 23) ^ (13 * (p * q)) := by
    calc M ^ (288 * (p * q))
        ≤ M ^ (299 * (p * q)) := Nat.pow_le_pow_right hM_pos (by
          exact Nat.mul_le_mul_right (p * q) (by decide : 288 ≤ 299))
      _ = (M ^ 23) ^ (13 * (p * q)) := by ring
  have hzr_pow : (z ^ r) ^ (13 * (p * q)) ≤ (M ^ 23) ^ (13 * (p * q)) := by
    calc (z ^ r) ^ (13 * (p * q)) = z ^ (13 * (p * q * r)) := by ring
      _ ≤ M ^ (288 * (p * q)) := hcanc
      _ ≤ (M ^ 23) ^ (13 * (p * q)) := hM_exp
  have hpq_pos : 0 < 13 * (p * q) :=
    Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
  exact le_of_pow_le_pow_pos hpq_pos hzr_pow

/-- **Finiteness of All Coprime Hyperbolic Beal Power Triples under `AbcInequality`**:
the set of all power triples `(x ^ p, y ^ q, z ^ r)` arising from positive coprime solutions to
`x ^ p + y ^ q = z ^ r` across all exponents `p, q, r ≥ 3` with `p + q + r ≥ 10` is finite. -/
theorem abcInequality_implies_hyperbolic_beal_power_triples_finite
    (habc : AbcInequality) :
    Set.Finite {t : ℕ × ℕ × ℕ |
      ∃ x y z p q r : ℕ,
        0 < x ∧ 0 < y ∧ 0 < z ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 10 ≤ p + q + r ∧
        (x ^ p).Coprime (y ^ q) ∧ x ^ p + y ^ q = z ^ r ∧
        t = (x ^ p, y ^ q, z ^ r)} := by
  let B : ℕ := (tower 3 366) ^ 23
  have hfin_box : ((Set.Iic B) ×ˢ ((Set.Iic B) ×ˢ (Set.Iic B))).Finite :=
    (Set.finite_Iic B).prod ((Set.finite_Iic B).prod (Set.finite_Iic B))
  refine hfin_box.subset ?_
  rintro _ ⟨x, y, z, p, q, r, hx, hy, hz, hp, hq, hr, hsum, hcop, hfermat, rfl⟩
  have hzr : z ^ r ≤ B :=
    abcInequality_implies_hyperbolic_beal_uniform_bound habc hx hy hz hp hq hr hsum hcop hfermat
  exact ⟨(by omega : x ^ p ≤ z ^ r).trans hzr,
    (by omega : y ^ q ≤ z ^ r).trans hzr, hzr⟩

private lemma lt_two_pow_self : ∀ n : ℕ, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := lt_two_pow_self n
    have hpos : 1 ≤ 2 ^ n := Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) n)
    rw [pow_succ]
    omega

/-- **Simultaneous Base-and-Exponent Finiteness for Nontrivial Hyperbolic Beal Solutions**:
under `AbcInequality`, the set of all 6-tuples `(x, y, z, p, q, r)` of bases `x, y, z ≥ 2` and
exponents `p, q, r ≥ 3` (`p + q + r ≥ 10`) with `(x ^ p).Coprime (y ^ q)` and
`x ^ p + y ^ q = z ^ r` is finite. -/
theorem abcInequality_implies_nontrivial_hyperbolic_beal_solutions_finite
    (habc : AbcInequality) :
    Set.Finite {s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
      ∃ x y z p q r : ℕ,
        s = (x, y, z, p, q, r) ∧
        2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧ 10 ≤ p + q + r ∧
        (x ^ p).Coprime (y ^ q) ∧ x ^ p + y ^ q = z ^ r} := by
  let B : ℕ := (tower 3 366) ^ 23
  let I : Set ℕ := Set.Iic B
  have hI : I.Finite := Set.finite_Iic B
  have hbox : (I ×ˢ (I ×ˢ (I ×ˢ (I ×ˢ (I ×ˢ I))))).Finite :=
    hI.prod (hI.prod (hI.prod (hI.prod (hI.prod hI))))
  refine hbox.subset ?_
  rintro _ ⟨x, y, z, p, q, r, rfl, hx2, hy2, hz2, hp, hq, hr, hsum, hcop, hfermat⟩
  have hzr : z ^ r ≤ B :=
    abcInequality_implies_hyperbolic_beal_uniform_bound habc
      (by omega) (by omega) (by omega) hp hq hr hsum hcop hfermat
  have hxp : x ^ p ≤ B := (by omega : x ^ p ≤ z ^ r).trans hzr
  have hyq : y ^ q ≤ B := (by omega : y ^ q ≤ z ^ r).trans hzr
  have hx_le : x ≤ B :=
    (Nat.le_self_pow (by omega : p ≠ 0) x).trans hxp
  have hy_le : y ≤ B :=
    (Nat.le_self_pow (by omega : q ≠ 0) y).trans hyq
  have hz_le : z ≤ B :=
    (Nat.le_self_pow (by omega : r ≠ 0) z).trans hzr
  have hp_le : p ≤ B :=
    (lt_two_pow_self p).le.trans ((Nat.pow_le_pow_left hx2 p).trans hxp)
  have hq_le : q ≤ B :=
    (lt_two_pow_self q).le.trans ((Nat.pow_le_pow_left hy2 q).trans hyq)
  have hr_le : r ≤ B :=
    (lt_two_pow_self r).le.trans ((Nat.pow_le_pow_left hz2 r).trans hzr)
  exact ⟨hx_le, hy_le, hz_le, hp_le, hq_le, hr_le⟩

private lemma exp_le_sixteen_mul_tower_two {z n s : ℕ}
    (hz2 : 2 ≤ z) (hzn : z ^ n ≤ (tower 3 s) ^ 16) :
    n ≤ 16 * tower 2 s := by
  have h2n : 2 ^ n ≤ 2 ^ (16 * tower 2 s) := by
    calc 2 ^ n ≤ z ^ n := Nat.pow_le_pow_left hz2 n
      _ ≤ (tower 3 s) ^ 16 := hzn
      _ = (2 ^ tower 2 s) ^ 16 := rfl
      _ = 2 ^ (16 * tower 2 s) := by rw [← pow_mul, mul_comm]
  by_contra hgt
  have hlt : 16 * tower 2 s < n := Nat.lt_of_not_ge hgt
  exact absurd h2n (Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt))

/-- **Explicit Effective Asymptotic Fermat Bound from `AbcInequality`**:
for every exponent `n ≥ 4` and positive coprime `x, y, z` with `x ^ n + y ^ n = z ^ n`,
`AbcInequality` forces `z ^ n ≤ (tower 3 126) ^ 16` and `n ≤ 16 * tower 2 126`. -/
theorem abcInequality_implies_explicit_flt_bound
    (habc : AbcInequality)
    {x y z n : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hcop : x.Coprime y) (hn : 4 ≤ n) (hflt : x ^ n + y ^ n = z ^ n) :
    z ^ n ≤ (tower 3 126) ^ 16 ∧ n ≤ 16 * tower 2 126 := by
  have h3 := abcInequality_nat_pow habc 3 (pow_pos hx n) (pow_pos hy n)
    (hcop.pow n n) hflt
  have hnum : 12 * 3 + 90 = 126 := by decide
  rw [hnum] at h3
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, M = tower 3 126 := ⟨tower 3 126, rfl⟩
  rw [← hM_eq] at h3
  have hrad_le : naturalRadical (x ^ n * y ^ n * z ^ n) ≤ x * y * z :=
    naturalRadical_triple_pow_le n n n hx hy hz
  have hstep1 : (z ^ n) ^ 4 ≤ M ^ 4 * (x * y * z) ^ 5 :=
    h3.trans (Nat.mul_le_mul_left (M ^ 4) (Nat.pow_le_pow_left hrad_le 5))
  have hstep2 : ((z ^ n) ^ 4) ^ (4 * n) ≤ (M ^ 4 * (x * y * z) ^ 5) ^ (4 * n) :=
    Nat.pow_le_pow_left hstep1 (4 * n)
  have hx_pow : x ^ (20 * n) ≤ z ^ (20 * n) := by
    have hxn : x ^ n ≤ z ^ n := by omega
    calc x ^ (20 * n) = (x ^ n) ^ 20 := by ring
      _ ≤ (z ^ n) ^ 20 := Nat.pow_le_pow_left hxn 20
      _ = z ^ (20 * n) := by ring
  have hy_pow : y ^ (20 * n) ≤ z ^ (20 * n) := by
    have hyn : y ^ n ≤ z ^ n := by omega
    calc y ^ (20 * n) = (y ^ n) ^ 20 := by ring
      _ ≤ (z ^ n) ^ 20 := Nat.pow_le_pow_left hyn 20
      _ = z ^ (20 * n) := by ring
  have hxyz_pow : ((x * y * z) ^ 5) ^ (4 * n) ≤ z ^ (60 * n) := by
    calc ((x * y * z) ^ 5) ^ (4 * n)
        = (x ^ (20 * n) * y ^ (20 * n)) * z ^ (20 * n) := by ring
      _ ≤ (z ^ (20 * n) * z ^ (20 * n)) * z ^ (20 * n) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hx_pow hy_pow)
      _ = z ^ (60 * n) := by
          rw [← pow_add, ← pow_add]
          ring_nf
  have hexp_le : 60 * n + n * n ≤ 16 * (n * n) := by
    have h4 : 4 * n ≤ n * n := Nat.mul_le_mul_right n hn
    calc 60 * n + n * n = 15 * (4 * n) + n * n := by ring
      _ ≤ 15 * (n * n) + n * n := Nat.add_le_add_right (Nat.mul_le_mul_left 15 h4) _
      _ = 16 * (n * n) := by ring
  have hchain : z ^ (n * n) * z ^ (60 * n) ≤ M ^ (16 * n) * z ^ (60 * n) := by
    calc z ^ (n * n) * z ^ (60 * n)
        = z ^ (60 * n + n * n) := by rw [← pow_add, add_comm]
      _ ≤ z ^ (16 * (n * n)) := Nat.pow_le_pow_right hz hexp_le
      _ = ((z ^ n) ^ 4) ^ (4 * n) := by ring
      _ ≤ (M ^ 4 * (x * y * z) ^ 5) ^ (4 * n) := hstep2
      _ = M ^ (16 * n) * (((x * y * z) ^ 5) ^ (4 * n)) := by rw [mul_pow]; ring_nf
      _ ≤ M ^ (16 * n) * z ^ (60 * n) := Nat.mul_le_mul_left _ hxyz_pow
  have hcanc : z ^ (n * n) ≤ M ^ (16 * n) :=
    Nat.le_of_mul_le_mul_right hchain (pow_pos hz (60 * n))
  have hzn_pow : (z ^ n) ^ n ≤ (M ^ 16) ^ n := by
    calc (z ^ n) ^ n = z ^ (n * n) := by ring
      _ ≤ M ^ (16 * n) := hcanc
      _ = (M ^ 16) ^ n := by ring
  have hzn_le : z ^ n ≤ M ^ 16 := le_of_pow_le_pow_pos (by omega) hzn_pow
  have hz2 : 2 ≤ z := by
    by_contra hlt2
    have hz1 : z = 1 := by omega
    subst hz1
    have hx1 : 1 ≤ x ^ n := Nat.succ_le_of_lt (pow_pos hx n)
    have hy1 : 1 ≤ y ^ n := Nat.succ_le_of_lt (pow_pos hy n)
    rw [one_pow] at hflt
    omega
  rw [hM_eq] at hzn_le
  exact ⟨hzn_le, exp_le_sixteen_mul_tower_two hz2 hzn_le⟩

/-! ## Section 5: Sharp `6 + ε` Effective Hall's Conjecture Family -/

/-- **Effective `6 + ε` Hall's Conjecture Family (`x ^ 3 + k = y ^ 2` branch)**:
under `AbcInequality`, for every precision index `m : ℕ` and every positive coprime Hall triple
`x ^ 3 + k = y ^ 2` (`0 < x, 0 < y, 0 < k, (x ^ 3).Coprime k`),
`(y ^ 2) ^ (m + 1) ≤ (tower 3 (12 * m + 150)) ^ (6 * m + 36) * k ^ (6 * (m + 1) + 36)`,
attaining the sharp Hall exponent `6 + 36 / (m + 1) → 6⁺`. -/
theorem abcInequality_implies_hall_family_add_left
    (habc : AbcInequality) (m : ℕ)
    {x y k : ℕ} (hx : 0 < x) (hy : 0 < y) (hk : 0 < k)
    (hcop : (x ^ 3).Coprime k) (hhall : x ^ 3 + k = y ^ 2) :
    (y ^ 2) ^ (m + 1) ≤
      (tower 3 (12 * m + 150)) ^ (6 * m + 36) * k ^ (6 * (m + 1) + 36) := by
  have hm5 := abcInequality_nat_pow habc (m + 5) (pow_pos hx 3) hk hcop hhall
  have hseed : 12 * (m + 5) + 90 = 12 * m + 150 := by omega
  rw [hseed] at hm5
  let M : ℕ := tower 3 (12 * m + 150)
  have hrad : naturalRadical (x ^ 3 * k * y ^ 2) ≤ x * k * y := by
    simpa [pow_one] using naturalRadical_triple_pow_le 3 1 2 hx hk hy
  have h1 : (y ^ 2) ^ (m + 6) ≤ M ^ (m + 6) * (x * k * y) ^ (m + 7) := by
    have h6 : m + 5 + 1 = m + 6 := by omega
    have h7 : m + 5 + 2 = m + 7 := by omega
    rw [h6, h7] at hm5
    exact hm5.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad (m + 7)))
  have h2 : ((y ^ 2) ^ (m + 6)) ^ 3 ≤ (M ^ (m + 6) * (x * k * y) ^ (m + 7)) ^ 3 :=
    Nat.pow_le_pow_left h1 3
  have hx3_le : x ^ 3 ≤ y ^ 2 := by omega
  have hx_pow : x ^ (3 * (m + 7)) ≤ y ^ (2 * (m + 7)) := by
    calc x ^ (3 * (m + 7)) = (x ^ 3) ^ (m + 7) := by ring
      _ ≤ (y ^ 2) ^ (m + 7) := Nat.pow_le_pow_left hx3_le (m + 7)
      _ = y ^ (2 * (m + 7)) := by ring
  have hchain :
      y ^ (m + 1) * y ^ (5 * m + 35) ≤
        (M ^ (3 * m + 18) * k ^ (3 * m + 21)) * y ^ (5 * m + 35) := by
    have hexp_l : m + 1 + (5 * m + 35) = 2 * (m + 6) * 3 := by omega
    have hexp_r : 2 * (m + 7) + 3 * (m + 7) = 5 * m + 35 := by omega
    calc y ^ (m + 1) * y ^ (5 * m + 35)
        = y ^ (2 * (m + 6) * 3) := by rw [← pow_add, hexp_l]
      _ = ((y ^ 2) ^ (m + 6)) ^ 3 := by ring
      _ ≤ (M ^ (m + 6) * (x * k * y) ^ (m + 7)) ^ 3 := h2
      _ = M ^ (3 * m + 18) * k ^ (3 * m + 21) * (x ^ (3 * (m + 7)) * y ^ (3 * (m + 7))) := by
          rw [mul_pow, mul_pow, mul_pow]
          ring_nf
      _ ≤ M ^ (3 * m + 18) * k ^ (3 * m + 21) * (y ^ (2 * (m + 7)) * y ^ (3 * (m + 7))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx_pow)
      _ = (M ^ (3 * m + 18) * k ^ (3 * m + 21)) * y ^ (5 * m + 35) := by
          rw [← pow_add, hexp_r]
  have hy_bound : y ^ (m + 1) ≤ M ^ (3 * m + 18) * k ^ (3 * m + 21) :=
    Nat.le_of_mul_le_mul_right hchain (pow_pos hy _)
  have hsq := Nat.pow_le_pow_left hy_bound 2
  calc (y ^ 2) ^ (m + 1) = (y ^ (m + 1)) ^ 2 := by ring
    _ ≤ (M ^ (3 * m + 18) * k ^ (3 * m + 21)) ^ 2 := hsq
    _ = M ^ (6 * m + 36) * k ^ (6 * (m + 1) + 36) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        have hM_e : (3 * m + 18) * 2 = 6 * m + 36 := by omega
        have hk_e : (3 * m + 21) * 2 = 6 * (m + 1) + 36 := by omega
        rw [hM_e, hk_e]

/-- **Effective `6 + ε` Hall's Conjecture Family (`y ^ 2 + k = x ^ 3` branch)**:
under `AbcInequality`, for every precision index `m : ℕ` and every positive coprime Hall triple
`y ^ 2 + k = x ^ 3` (`0 < x, 0 < y, 0 < k, (y ^ 2).Coprime k`),
`(x ^ 3) ^ (m + 1) ≤ (tower 3 (12 * m + 150)) ^ (6 * m + 36) * k ^ (6 * (m + 1) + 36)`. -/
theorem abcInequality_implies_hall_family_add_right
    (habc : AbcInequality) (m : ℕ)
    {x y k : ℕ} (hx : 0 < x) (hy : 0 < y) (hk : 0 < k)
    (hcop : (y ^ 2).Coprime k) (hhall : y ^ 2 + k = x ^ 3) :
    (x ^ 3) ^ (m + 1) ≤
      (tower 3 (12 * m + 150)) ^ (6 * m + 36) * k ^ (6 * (m + 1) + 36) := by
  have hm5 := abcInequality_nat_pow habc (m + 5) (pow_pos hy 2) hk hcop hhall
  have hseed : 12 * (m + 5) + 90 = 12 * m + 150 := by omega
  rw [hseed] at hm5
  let M : ℕ := tower 3 (12 * m + 150)
  have hrad : naturalRadical (y ^ 2 * k * x ^ 3) ≤ y * k * x := by
    simpa [pow_one] using naturalRadical_triple_pow_le 2 1 3 hy hk hx
  have h1 : (x ^ 3) ^ (m + 6) ≤ M ^ (m + 6) * (y * k * x) ^ (m + 7) := by
    have h6 : m + 5 + 1 = m + 6 := by omega
    have h7 : m + 5 + 2 = m + 7 := by omega
    rw [h6, h7] at hm5
    exact hm5.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad (m + 7)))
  have h2 : ((x ^ 3) ^ (m + 6)) ^ 2 ≤ (M ^ (m + 6) * (y * k * x) ^ (m + 7)) ^ 2 :=
    Nat.pow_le_pow_left h1 2
  have hy2_le : y ^ 2 ≤ x ^ 3 := by omega
  have hy_pow : y ^ (2 * (m + 7)) ≤ x ^ (3 * (m + 7)) := by
    calc y ^ (2 * (m + 7)) = (y ^ 2) ^ (m + 7) := by ring
      _ ≤ (x ^ 3) ^ (m + 7) := Nat.pow_le_pow_left hy2_le (m + 7)
      _ = x ^ (3 * (m + 7)) := by ring
  have hchain :
      x ^ (m + 1) * x ^ (5 * m + 35) ≤
        (M ^ (2 * m + 12) * k ^ (2 * m + 14)) * x ^ (5 * m + 35) := by
    have hexp_l : m + 1 + (5 * m + 35) = 3 * (m + 6) * 2 := by omega
    have hexp_r : 3 * (m + 7) + 2 * (m + 7) = 5 * m + 35 := by omega
    calc x ^ (m + 1) * x ^ (5 * m + 35)
        = x ^ (3 * (m + 6) * 2) := by rw [← pow_add, hexp_l]
      _ = ((x ^ 3) ^ (m + 6)) ^ 2 := by ring
      _ ≤ (M ^ (m + 6) * (y * k * x) ^ (m + 7)) ^ 2 := h2
      _ = M ^ (2 * m + 12) * k ^ (2 * m + 14) * (y ^ (2 * (m + 7)) * x ^ (2 * (m + 7))) := by
          rw [mul_pow, mul_pow, mul_pow]
          ring_nf
      _ ≤ M ^ (2 * m + 12) * k ^ (2 * m + 14) * (x ^ (3 * (m + 7)) * x ^ (2 * (m + 7))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hy_pow)
      _ = (M ^ (2 * m + 12) * k ^ (2 * m + 14)) * x ^ (5 * m + 35) := by
          rw [← pow_add, hexp_r]
  have hx_bound : x ^ (m + 1) ≤ M ^ (2 * m + 12) * k ^ (2 * m + 14) :=
    Nat.le_of_mul_le_mul_right hchain (pow_pos hx _)
  have hcb := Nat.pow_le_pow_left hx_bound 3
  calc (x ^ 3) ^ (m + 1) = (x ^ (m + 1)) ^ 3 := by ring
    _ ≤ (M ^ (2 * m + 12) * k ^ (2 * m + 14)) ^ 3 := hcb
    _ = M ^ (6 * m + 36) * k ^ (6 * (m + 1) + 36) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        have hM_e : (2 * m + 12) * 3 = 6 * m + 36 := by omega
        have hk_e : (2 * m + 14) * 3 = 6 * (m + 1) + 36 := by omega
        rw [hM_e, hk_e]

/-- **Two-Sided Explicit Hall's Conjecture Bound (`m = 0` specialization)**:
under `AbcInequality`, any positive coprime Hall triple (`x ^ 3 + k = y ^ 2` with
`(x ^ 3).Coprime k`, or `y ^ 2 + k = x ^ 3` with `(y ^ 2).Coprime k`) satisfies
`max (x ^ 3) (y ^ 2) ≤ (tower 3 150) ^ 36 * k ^ 42`. -/
theorem abcInequality_implies_explicit_hall_bound
    (habc : AbcInequality)
    {x y k : ℕ} (hx : 0 < x) (hy : 0 < y) (hk : 0 < k)
    (hhall : ((x ^ 3).Coprime k ∧ x ^ 3 + k = y ^ 2) ∨
      ((y ^ 2).Coprime k ∧ y ^ 2 + k = x ^ 3)) :
    max (x ^ 3) (y ^ 2) ≤ (tower 3 150) ^ 36 * k ^ 42 := by
  have h150 : 12 * 0 + 150 = 150 := by decide
  have h36 : 6 * 0 + 36 = 36 := by decide
  have h42 : 6 * (0 + 1) + 36 = 42 := by decide
  have h01 : 0 + 1 = 1 := by decide
  rcases hhall with ⟨hcop, h1⟩ | ⟨hcop, h2⟩
  · have hb := abcInequality_implies_hall_family_add_left habc 0 hx hy hk hcop h1
    rw [h150, h36, h42, h01, pow_one] at hb
    exact max_le ((by omega : x ^ 3 ≤ y ^ 2).trans hb) hb
  · have hb := abcInequality_implies_hall_family_add_right habc 0 hx hy hk hcop h2
    rw [h150, h36, h42, h01, pow_one] at hb
    exact max_le hb ((by omega : y ^ 2 ≤ x ^ 3).trans hb)

end TruthMines.FueterPolyaParabolicAndAbcGeneralizedFermat
