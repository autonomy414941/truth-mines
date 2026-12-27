module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.EulerProduct.Basic
public import TruthMines.Results.QuinticDelPezzoOneThreeManin.EulerProduct

/-!
# Torsor Sieve Weight, Shifted-Contour Perron Summatory Asymptotic, and Local Sieve Completion

For every non-split `(1, 3)` smooth quintic del Pezzo surface `S_c` (`NoRatRoot c`), this module
constructs the nonnegative torsor sieve weight `sieveWeight c m = sieveBaseConst c * normSieveMult c m`
(the product of the global base constant `sieveBaseConst c = ∏_p localSieveBase c p ∈ (0, 1)` and
the normalized multiplicative factor `normSieveMult c m`, with `normSieveMult c 1 = 1` and
`normSieveMult_mul_of_coprime`) governing both halves (`m = w₁` in Half A and `m = w₂` in Half B)
of the `(z, z')` biprojective torsor lattice sieve and proves:

1. **Exact local Euler identity at every prime `p` (`local_euler_sieveWeight_eq_tauAdic`)**:
   `(1 - p⁻¹) · (localSieveBase c p · ∑'_{a ≥ 0} normSievePrimePow c p a / p^a) = tauAdic c p`
   at every prime `p` (good or bad, including `p = 2, 3` and primes dividing `discCubic c`).
2. **Simple-pole two-fold Riesz Perron contour shift and Abelian constant identification
   (`abs_sum_sieveWeight_sub_le`, `abs_sum_sieveWeight_div_interval_approx`)**:
   Factoring `∑_{m ≥ 1} sieveWeight c m · m^{-s} = ζ_{K_c}(s) · G_w(s)` with `G_w(s)` holomorphic
   and uniformly bounded on `Re(s) > 4 / 5`, shifting the two-fold Riesz Perron contour from
   `σ₁ = 21 / 20` to `σ₀ = 19 / 20` via `SphericalGrossenchar.poleRemovedL1_vertical_strip_convexity`,
   unsmoothing via second differences, and identifying the leading constant `κ_c = eulerProductAdic c`
   as `x → 1⁺` via Abel's theorem for `∑_p (nuCubic c p - 1) / p` yields
   `|(∑_{m ∈ Icc (max 1 ⌈R_lo⌉₊) ⌊R_hi⌋₊} sieveWeight c m / m) -
      eulerProductAdic c · max (log R_hi - log (max 1 R_lo)) 0| ≤ C_int`.
3. **Inner-outer Möbius completion (`innerSieveComplete_eq_divisor_sum`, `innerK2Complete_eq`,
   `outer_sieveWeight_completion`)**:
   Connects the completed inner-and-outer congruence sublattice densities symmetrically in `(w₁, w₂)`
   to `sieveWeight c m / m`.
-/

open Finset Filter MeasureTheory Set
open scoped Classical Topology Interval ArithmeticFunction.Moebius

@[expose] public section

noncomputable section

namespace QuinticDelPezzoOneThreeManin

open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Results.NormFormCampanaManin

/-! ### Section 1: Torsor Sieve Weight, Multiplicative Factor `normSieveMult`, and Exact Local `p`-adic Identity -/

/-- Local coprime base Euler factor at a prime `p`:
`localSieveBase c p = (1 - p⁻²)² - p⁻² (1 - p⁻¹)² nuCubic c p`. -/
def localSieveBase (c : CubicCoeffs) (p : ℕ) : ℝ :=
  (1 - ((p : ℝ)⁻¹) ^ 2) ^ 2 - ((p : ℝ)⁻¹) ^ 2 * (1 - (p : ℝ)⁻¹) ^ 2 * (nuCubic c p : ℝ)

/-- Convergent global base constant `∏_p localSieveBase c p > 0`. -/
def sieveBaseConst (c : CubicCoeffs) : ℝ :=
  Real.exp (∑' p : ℕ, if p.Prime then Real.log (localSieveBase c p) else 0)

/-- Normalized prime-power factor of the multiplicative sieve weight at `(p, a)`:
`1` for `a = 0`, and `(1 - p⁻¹)² (nuCubic c (p^a) - p⁻² nuCubic c (p^{a+1})) / localSieveBase c p`
for `a ≥ 1`. -/
def normSievePrimePow (c : CubicCoeffs) (p a : ℕ) : ℝ :=
  if a = 0 then 1
  else
    (1 - (p : ℝ)⁻¹) ^ 2 *
      ((nuCubic c (p ^ a) : ℝ) - ((p : ℝ)⁻¹) ^ 2 * (nuCubic c (p ^ (a + 1)) : ℝ)) /
      localSieveBase c p

/-- Normalized multiplicative sieve weight `∏_{p ∣ m} normSievePrimePow c p (v_p(m))` (`0` at `0`). -/
def normSieveMult (c : CubicCoeffs) (m : ℕ) : ℝ :=
  if m = 0 then 0
  else ∏ p ∈ m.primeFactors, normSievePrimePow c p (m.factorization p)

/-- Full nonnegative torsor sieve weight `sieveBaseConst c * normSieveMult c m`. -/
def sieveWeight (c : CubicCoeffs) (m : ℕ) : ℝ :=
  sieveBaseConst c * normSieveMult c m

lemma localSieveBase_bounds (c : CubicCoeffs) {p : ℕ} (hp : p.Prime) :
    (1 / 4 : ℝ) ≤ localSieveBase c p ∧
      localSieveBase c p ≤ 1 ∧
      1 - localSieveBase c p ≤ 5 / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set x : ℝ := (p : ℝ)⁻¹
  have hx_pos : 0 < x := inv_pos.mpr hp_pos
  have hx_le : x ≤ 1 / 2 := by
    dsimp only [x]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le zero_lt_two hp2
  have hnu_le : (nuCubic c p : ℝ) ≤ 3 := by exact_mod_cast nuCubic_prime_le_three c hp
  have hnu_nn : (0 : ℝ) ≤ (nuCubic c p : ℝ) := Nat.cast_nonneg _
  have hlo : (1 / 4 : ℝ) ≤ localSieveBase c p := by
    unfold localSieveBase
    change (1 / 4 : ℝ) ≤ (1 - x ^ 2) ^ 2 - x ^ 2 * (1 - x) ^ 2 * (nuCubic c p : ℝ)
    have h1 : x ^ 2 * (1 - x) ^ 2 * (nuCubic c p : ℝ) ≤ x ^ 2 * (1 - x) ^ 2 * 3 :=
      mul_le_mul_of_nonneg_left hnu_le (by positivity)
    have h2 : (1 - x) ^ 2 ≤ (1 - x ^ 2) ^ 2 - x ^ 2 * (1 - x) ^ 2 * 3 := by
      have hid : ((1 - x ^ 2) ^ 2 - x ^ 2 * (1 - x) ^ 2 * 3) - (1 - x) ^ 2 =
          2 * x * (1 - x) ^ 3 := by ring
      have h1mx : 0 ≤ 1 - x := by linarith
      have : 0 ≤ 2 * x * (1 - x) ^ 3 := by positivity
      linarith
    have h3 : (1 / 4 : ℝ) ≤ (1 - x) ^ 2 := by nlinarith
    linarith
  have hdiff_eq : 1 - localSieveBase c p =
      x ^ 2 * (2 - x ^ 2) + x ^ 2 * (1 - x) ^ 2 * (nuCubic c p : ℝ) := by
    unfold localSieveBase
    change 1 - ((1 - x ^ 2) ^ 2 - x ^ 2 * (1 - x) ^ 2 * (nuCubic c p : ℝ)) = _
    ring
  have hhi : localSieveBase c p ≤ 1 := by
    have h2mx : 0 ≤ 2 - x ^ 2 := by nlinarith
    have : 0 ≤ 1 - localSieveBase c p := by
      rw [hdiff_eq]
      exact add_nonneg (mul_nonneg (sq_nonneg x) h2mx) (by positivity)
    linarith
  have hdiff_le : 1 - localSieveBase c p ≤ 5 / (p : ℝ) ^ 2 := by
    rw [hdiff_eq]
    have h1mx_le1 : (1 - x) ^ 2 ≤ 1 := by nlinarith
    have hpart1 : x ^ 2 * (2 - x ^ 2) ≤ 2 * x ^ 2 := by nlinarith [sq_nonneg x]
    have hpart2 : x ^ 2 * (1 - x) ^ 2 * (nuCubic c p : ℝ) ≤ 3 * x ^ 2 := by
      calc x ^ 2 * (1 - x) ^ 2 * (nuCubic c p : ℝ)
          ≤ (x ^ 2 * 1) * 3 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left h1mx_le1 (sq_nonneg x)) hnu_le hnu_nn
              (by positivity)
        _ = 3 * x ^ 2 := by ring
    have hx2 : 5 * x ^ 2 = 5 / (p : ℝ) ^ 2 := by
      dsimp only [x]; rw [inv_pow, div_eq_mul_inv]
    linarith
  exact ⟨hlo, hhi, hdiff_le⟩

lemma summable_log_localSieveBase (c : CubicCoeffs) :
    Summable (fun p : ℕ => if p.Prime then Real.log (localSieveBase c p) else 0) := by
  have hdom : Summable (fun p : ℕ => (20 : ℝ) * ((p : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left (20 : ℝ)
  refine Summable.of_norm <| hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
  rw [Real.norm_eq_abs]
  split_ifs with hp
  · obtain ⟨hlo, hhi, hdiff⟩ := localSieveBase_bounds c hp
    have hpos : 0 < localSieveBase c p := lt_of_lt_of_le (by norm_num) hlo
    have hlog_np : Real.log (localSieveBase c p) ≤ 0 := Real.log_nonpos hpos.le hhi
    rw [abs_of_nonpos hlog_np]
    have hlog_inv : -Real.log (localSieveBase c p) ≤
        (1 - localSieveBase c p) / localSieveBase c p := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at h1
      have h2 : (localSieveBase c p)⁻¹ - 1 =
          (1 - localSieveBase c p) / localSieveBase c p := by
        field_simp [hpos.ne']
      linarith
    calc -Real.log (localSieveBase c p)
        ≤ (1 - localSieveBase c p) / localSieveBase c p := hlog_inv
      _ ≤ (5 / (p : ℝ) ^ 2) / (1 / 4 : ℝ) :=
          div_le_div₀ (by positivity) hdiff (by norm_num) hlo
      _ = (20 : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by ring
  · rw [abs_zero]; positivity

lemma sieveBaseConst_pos (c : CubicCoeffs) : 0 < sieveBaseConst c :=
  Real.exp_pos _

lemma normSievePrimePow_zero (c : CubicCoeffs) (p : ℕ) :
    normSievePrimePow c p 0 = 1 := rfl

lemma normSievePrimePow_nonneg (c : CubicCoeffs) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    0 ≤ normSievePrimePow c p a := by
  by_cases ha : a = 0
  · subst ha; norm_num [normSievePrimePow]
  · unfold normSievePrimePow
    rw [ite_eq_right ha]
    have hbase_pos : 0 < localSieveBase c p :=
      lt_of_lt_of_le (by norm_num) (localSieveBase_bounds c hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hsucc_le : (nuCubic c (p ^ (a + 1)) : ℝ) ≤ (p : ℝ) * (nuCubic c (p ^ a) : ℝ) := by
      exact_mod_cast nuCubic_prime_pow_succ_le c hp a
    have hdiff_nn : 0 ≤ (nuCubic c (p ^ a) : ℝ) - ((p : ℝ)⁻¹) ^ 2 * (nuCubic c (p ^ (a + 1)) : ℝ) := by
      have h1 : ((p : ℝ)⁻¹) ^ 2 * (nuCubic c (p ^ (a + 1)) : ℝ) ≤
          ((p : ℝ)⁻¹) ^ 2 * ((p : ℝ) * (nuCubic c (p ^ a) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsucc_le (sq_nonneg _)
      have h2 : ((p : ℝ)⁻¹) ^ 2 * ((p : ℝ) * (nuCubic c (p ^ a) : ℝ)) =
          (p : ℝ)⁻¹ * (nuCubic c (p ^ a) : ℝ) := by
        field_simp [hp_pos.ne']
      have h3 : (p : ℝ)⁻¹ * (nuCubic c (p ^ a) : ℝ) ≤ 1 * (nuCubic c (p ^ a) : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact inv_le_one_of_one_le₀ (by linarith)
      linarith
    exact div_nonneg (mul_nonneg (sq_nonneg _) hdiff_nn) hbase_pos.le

lemma normSieveMult_one (c : CubicCoeffs) : normSieveMult c 1 = 1 := by
  simp [normSieveMult]

lemma normSieveMult_nonneg (c : CubicCoeffs) (m : ℕ) : 0 ≤ normSieveMult c m := by
  unfold normSieveMult
  split_ifs with hm
  · exact le_rfl
  · exact Finset.prod_nonneg fun p hp =>
      normSievePrimePow_nonneg c (Nat.prime_of_mem_primeFactors hp) _

lemma sieveWeight_nonneg (c : CubicCoeffs) (m : ℕ) : 0 ≤ sieveWeight c m :=
  mul_nonneg (sieveBaseConst_pos c).le (normSieveMult_nonneg c m)

lemma normSieveMult_mul_of_coprime (c : CubicCoeffs) {m n : ℕ} (hcop : Nat.Coprime m n) :
    normSieveMult c (m * n) = normSieveMult c m * normSieveMult c n := by
  by_cases hm : m = 0
  · subst hm; simp [normSieveMult]
  by_cases hn : n = 0
  · subst hn; simp [normSieveMult]
  unfold normSieveMult
  rw [ite_eq_right (mul_ne_zero hm hn), ite_eq_right hm, ite_eq_right hn]
  rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]
  have hfac_mul : (m * n).factorization = m.factorization + n.factorization :=
    Nat.factorization_mul hm hn
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp_not : p ∉ n.primeFactors :=
      Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    have hfn0 : n.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hp_not (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hn⟩)
    rw [hfac_mul, Finsupp.add_apply, hfn0, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp_not : p ∉ m.primeFactors :=
      Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    have hfm0 : m.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hp_not (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, hm⟩)
    rw [hfac_mul, Finsupp.add_apply, hfm0, zero_add]

lemma normSieveMult_prime_pow (c : CubicCoeffs) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    normSieveMult c (p ^ a) = normSievePrimePow c p a := by
  cases a with
  | zero => simp [normSieveMult_one, normSievePrimePow_zero]
  | succ a =>
    unfold normSieveMult
    rw [ite_eq_right (pow_ne_zero (a + 1) hp.ne_zero),
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero a) hp,
      Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

/-- Uniform prime-power upper bound at any prime `p` (good or bad) for `NoRatRoot c`:
`normSievePrimePow c p a ≤ 4 * p ^ (2 * padicValNat p (discCubic c).natAbs + 1)`. -/
lemma normSievePrimePow_le_uniform {c : CubicCoeffs} (hc : NoRatRoot c) {p : ℕ} (hp : p.Prime)
    (a : ℕ) :
    normSievePrimePow c p a ≤
      4 * ((p ^ (2 * padicValNat p (discCubic c).natAbs + 1) : ℕ) : ℝ) := by
  by_cases ha : a = 0
  · subst ha
    rw [normSievePrimePow_zero]
    have h1 : (1 : ℝ) ≤ ((p ^ (2 * padicValNat p (discCubic c).natAbs + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow _ p hp.pos
    linarith
  · unfold normSievePrimePow
    rw [ite_eq_right ha]
    obtain ⟨hlo, _, _⟩ := localSieveBase_bounds c hp
    have hbase_pos : 0 < localSieveBase c p := lt_of_lt_of_le (by norm_num) hlo
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have h1mp_le1 : (1 - (p : ℝ)⁻¹) ^ 2 ≤ 1 := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
      have h0 : 0 < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
      have h1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
      nlinarith
    have hnu_le : (nuCubic c (p ^ a) : ℝ) ≤
        ((p ^ (2 * padicValNat p (discCubic c).natAbs + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (nuCubic_prime_pow_le hc hp a)
    have hnum_le :
        (1 - (p : ℝ)⁻¹) ^ 2 *
            ((nuCubic c (p ^ a) : ℝ) - ((p : ℝ)⁻¹) ^ 2 * (nuCubic c (p ^ (a + 1)) : ℝ)) ≤
          ((p ^ (2 * padicValNat p (discCubic c).natAbs + 1) : ℕ) : ℝ) := by
      have hsub_le : (nuCubic c (p ^ a) : ℝ) - ((p : ℝ)⁻¹) ^ 2 * (nuCubic c (p ^ (a + 1)) : ℝ) ≤
          (nuCubic c (p ^ a) : ℝ) := by
        have : 0 ≤ ((p : ℝ)⁻¹) ^ 2 * (nuCubic c (p ^ (a + 1)) : ℝ) := by positivity
        linarith
      calc (1 - (p : ℝ)⁻¹) ^ 2 *
              ((nuCubic c (p ^ a) : ℝ) - ((p : ℝ)⁻¹) ^ 2 * (nuCubic c (p ^ (a + 1)) : ℝ))
          ≤ 1 * (nuCubic c (p ^ a) : ℝ) := by
            by_cases hnn : 0 ≤ (nuCubic c (p ^ a) : ℝ) -
                ((p : ℝ)⁻¹) ^ 2 * (nuCubic c (p ^ (a + 1)) : ℝ)
            · exact mul_le_mul h1mp_le1 hsub_le hnn zero_le_one
            · have hmul_np : (1 - (p : ℝ)⁻¹) ^ 2 *
                  ((nuCubic c (p ^ a) : ℝ) -
                    ((p : ℝ)⁻¹) ^ 2 * (nuCubic c (p ^ (a + 1)) : ℝ)) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge hnn)
              linarith [Nat.cast_nonneg (α := ℝ) (nuCubic c (p ^ a))]
        _ ≤ ((p ^ (2 * padicValNat p (discCubic c).natAbs + 1) : ℕ) : ℝ) := by
            rw [one_mul]; exact hnu_le
    calc (1 - (p : ℝ)⁻¹) ^ 2 *
            ((nuCubic c (p ^ a) : ℝ) - ((p : ℝ)⁻¹) ^ 2 * (nuCubic c (p ^ (a + 1)) : ℝ)) /
            localSieveBase c p
        ≤ ((p ^ (2 * padicValNat p (discCubic c).natAbs + 1) : ℕ) : ℝ) / (1 / 4 : ℝ) :=
          div_le_div₀ (by positivity) hnum_le (by norm_num) hlo
      _ = 4 * ((p ^ (2 * padicValNat p (discCubic c).natAbs + 1) : ℕ) : ℝ) := by ring

/-- At every good prime `p ∤ discCubic c` and every `a ≥ 1`, `normSievePrimePow c p a` is
constant in `a` and bounded by `12`, with `|normSievePrimePow c p 1 - nuCubic c p| ≤ 60 / p`. -/
lemma normSievePrimePow_of_coprime_disc (c : CubicCoeffs) {p : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (discCubic c).natAbs) :
    (∀ {a : ℕ}, 1 ≤ a →
      normSievePrimePow c p a =
        (1 - (p : ℝ)⁻¹) ^ 2 * (1 - ((p : ℝ)⁻¹) ^ 2) * (nuCubic c p : ℝ) / localSieveBase c p) ∧
    (∀ {a : ℕ}, 1 ≤ a → normSievePrimePow c p a ≤ 12) ∧
    |normSievePrimePow c p 1 - (nuCubic c p : ℝ)| ≤ 60 / (p : ℝ) := by
  have hconst : ∀ {a : ℕ}, 1 ≤ a →
      normSievePrimePow c p a =
        (1 - (p : ℝ)⁻¹) ^ 2 * (1 - ((p : ℝ)⁻¹) ^ 2) * (nuCubic c p : ℝ) / localSieveBase c p := by
    intro a ha
    have ha0 : a ≠ 0 := by omega
    unfold normSievePrimePow
    rw [ite_eq_right ha0, nuCubic_prime_pow_of_coprime_disc c hp hcop ha,
      nuCubic_prime_pow_of_coprime_disc c hp hcop (by omega : 1 ≤ a + 1)]
    ring
  obtain ⟨hlo, _, _⟩ := localSieveBase_bounds c hp
  have hbase_pos : 0 < localSieveBase c p := lt_of_lt_of_le (by norm_num) hlo
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set x : ℝ := (p : ℝ)⁻¹
  have hx_pos : 0 < x := inv_pos.mpr hp_pos
  have hx_le : x ≤ 1 / 2 := by
    dsimp only [x]; rw [inv_eq_one_div]; exact one_div_le_one_div_of_le zero_lt_two hp2
  have hnu3 : (nuCubic c p : ℝ) ≤ 3 := by exact_mod_cast nuCubic_prime_le_three c hp
  have hnu0 : (0 : ℝ) ≤ (nuCubic c p : ℝ) := Nat.cast_nonneg _
  have hle12 : ∀ {a : ℕ}, 1 ≤ a → normSievePrimePow c p a ≤ 12 := by
    intro a ha
    rw [hconst ha]
    have hfac1 : (1 - x) ^ 2 * (1 - x ^ 2) ≤ 1 := by
      have h1 : (1 - x) ^ 2 ≤ 1 := by nlinarith
      have h2 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
      have h3 : 0 ≤ 1 - x ^ 2 := by nlinarith
      nlinarith
    have hnum3 : (1 - x) ^ 2 * (1 - x ^ 2) * (nuCubic c p : ℝ) ≤ 3 := by
      calc (1 - x) ^ 2 * (1 - x ^ 2) * (nuCubic c p : ℝ)
          ≤ 1 * 3 := mul_le_mul hfac1 hnu3 hnu0 zero_le_one
        _ = 3 := one_mul 3
    calc (1 - x) ^ 2 * (1 - x ^ 2) * (nuCubic c p : ℝ) / localSieveBase c p
        ≤ 3 / (1 / 4 : ℝ) := div_le_div₀ (by norm_num) hnum3 (by norm_num) hlo
      _ = 12 := by norm_num
  have hdiff60 : |normSievePrimePow c p 1 - (nuCubic c p : ℝ)| ≤ 60 / (p : ℝ) := by
    rw [hconst le_rfl]
    have hdiv_eq :
        (1 - x) ^ 2 * (1 - x ^ 2) * (nuCubic c p : ℝ) / localSieveBase c p - (nuCubic c p : ℝ) =
          ((nuCubic c p : ℝ) * (-2 * x * (1 - x) * (1 - x ^ 2) +
            x ^ 2 * (1 - x) ^ 2 * (nuCubic c p : ℝ))) / localSieveBase c p := by
      unfold localSieveBase
      have hb_ne : (1 - x ^ 2) ^ 2 - x ^ 2 * (1 - x) ^ 2 * (nuCubic c p : ℝ) ≠ 0 :=
        hbase_pos.ne'
      change (1 - x) ^ 2 * (1 - x ^ 2) * (nuCubic c p : ℝ) /
          ((1 - x ^ 2) ^ 2 - x ^ 2 * (1 - x) ^ 2 * (nuCubic c p : ℝ)) - (nuCubic c p : ℝ) =
        ((nuCubic c p : ℝ) * (-2 * x * (1 - x) * (1 - x ^ 2) +
          x ^ 2 * (1 - x) ^ 2 * (nuCubic c p : ℝ))) /
          ((1 - x ^ 2) ^ 2 - x ^ 2 * (1 - x) ^ 2 * (nuCubic c p : ℝ))
      field_simp [hb_ne]
      ring
    rw [hdiv_eq, abs_div, abs_of_pos hbase_pos]
    have h1mx : 0 ≤ 1 - x := by linarith
    have h1mx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
    have h1mx_le1 : 1 - x ≤ 1 := by linarith
    have h1mx2_le1 : 1 - x ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
    have hA : |-2 * x * (1 - x) * (1 - x ^ 2)| ≤ 2 * x := by
      have hneg : -2 * x * (1 - x) * (1 - x ^ 2) = -(2 * x * (1 - x) * (1 - x ^ 2)) := by ring
      rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
      nlinarith
    have hB : |x ^ 2 * (1 - x) ^ 2 * (nuCubic c p : ℝ)| ≤ 3 * x := by
      rw [abs_of_nonneg (by positivity)]
      have hx2_le : x ^ 2 ≤ x := by nlinarith
      have h1mx_sq : (1 - x) ^ 2 ≤ 1 := by nlinarith
      calc x ^ 2 * (1 - x) ^ 2 * (nuCubic c p : ℝ)
          ≤ (x * 1) * 3 := by
            refine mul_le_mul (mul_le_mul hx2_le h1mx_sq (sq_nonneg _) hx_pos.le) hnu3 hnu0
              (by positivity)
        _ = 3 * x := by ring
    have hnum_abs :
        |(nuCubic c p : ℝ) * (-2 * x * (1 - x) * (1 - x ^ 2) +
            x ^ 2 * (1 - x) ^ 2 * (nuCubic c p : ℝ))| ≤ 15 * x := by
      rw [abs_mul, abs_of_nonneg hnu0]
      calc (nuCubic c p : ℝ) * |-2 * x * (1 - x) * (1 - x ^ 2) +
              x ^ 2 * (1 - x) ^ 2 * (nuCubic c p : ℝ)|
          ≤ 3 * (2 * x + 3 * x) :=
            mul_le_mul hnu3 ((abs_add_le _ _).trans (add_le_add hA hB)) (abs_nonneg _)
              (by norm_num)
        _ = 15 * x := by ring
    calc |(nuCubic c p : ℝ) * (-2 * x * (1 - x) * (1 - x ^ 2) +
            x ^ 2 * (1 - x) ^ 2 * (nuCubic c p : ℝ))| / localSieveBase c p
        ≤ (15 * x) / (1 / 4 : ℝ) := div_le_div₀ (by positivity) hnum_abs (by norm_num) hlo
      _ = 60 / (p : ℝ) := by dsimp only [x]; ring
  exact ⟨hconst, hle12, hdiff60⟩

lemma summable_normSievePrimePow_rpow {c : CubicCoeffs} (hc : NoRatRoot c)
    {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : 0 < x) :
    Summable (fun a : ℕ => normSievePrimePow c p a * (p : ℝ) ^ (-(a : ℝ) * x)) := by
  set M_p : ℝ := 4 * ((p ^ (2 * padicValNat p (discCubic c).natAbs + 1) : ℕ) : ℝ)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  set r : ℝ := (p : ℝ) ^ (-x)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg hp_pos.le _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hx)
  have hgeom : Summable (fun a : ℕ => M_p * r ^ a) :=
    (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left M_p
  refine hgeom.of_nonneg_of_le (fun a => mul_nonneg (normSievePrimePow_nonneg c hp a)
    (Real.rpow_nonneg hp_pos.le _)) fun a => ?_
  have hrpow_eq : (p : ℝ) ^ (-(a : ℝ) * x) = r ^ a := by
    dsimp only [r]
    rw [← Real.rpow_natCast ((p : ℝ) ^ (-x)) a, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  rw [hrpow_eq]
  exact mul_le_mul_of_nonneg_right (normSievePrimePow_le_uniform hc hp a) (pow_nonneg hr_nn a)

/-- **Exact local Euler identity at every prime `p` (good or bad)**:
`(1 - p⁻¹) · (localSieveBase c p · ∑'_{a ≥ 0} normSievePrimePow c p a / p^a) = tauAdic c p`. -/
theorem local_euler_sieveWeight_eq_tauAdic {c : CubicCoeffs} (hc : NoRatRoot c)
    {p : ℕ} (hp : p.Prime) :
    (1 - (p : ℝ)⁻¹) *
      (localSieveBase c p * ∑' a : ℕ, normSievePrimePow c p a / ((p : ℝ) ^ a)) =
      tauAdic c p := by
  rw [tauAdic_eq_series hc hp]
  obtain ⟨hlo, _, _⟩ := localSieveBase_bounds c hp
  have hbase_pos : 0 < localSieveBase c p := lt_of_lt_of_le (by norm_num) hlo
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsum_a : Summable (fun a : ℕ => normSievePrimePow c p a / ((p : ℝ) ^ a)) := by
    refine (summable_normSievePrimePow_rpow hc hp zero_lt_one).congr fun a => ?_
    rw [mul_one, Real.rpow_neg hp_pos.le, Real.rpow_natCast, div_eq_mul_inv]
  let u (j : ℕ) : ℝ := (nuCubic c (p ^ (j + 1)) : ℝ) / ((p : ℝ) ^ (j + 1))
  have hu_sum : Summable u := by
    set M_p : ℝ := ((p ^ (2 * padicValNat p (discCubic c).natAbs + 1) : ℕ) : ℝ)
    have hr_nn : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
    have hr_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hgeom : Summable (fun j : ℕ => (M_p * (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ j) :=
      (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left _
    refine hgeom.of_nonneg_of_le (fun j => by dsimp only [u]; positivity) fun j => ?_
    dsimp only [u]
    have hle : (nuCubic c (p ^ (j + 1)) : ℝ) ≤ M_p :=
      Nat.cast_le.mpr (nuCubic_prime_pow_le hc hp (j + 1))
    calc (nuCubic c (p ^ (j + 1)) : ℝ) / ((p : ℝ) ^ (j + 1))
        ≤ M_p / ((p : ℝ) ^ (j + 1)) := div_le_div_of_nonneg_right hle (by positivity)
      _ = (M_p * (p : ℝ)⁻¹) * ((p : ℝ)⁻¹) ^ j := by
          rw [pow_succ', div_eq_mul_inv, mul_inv, inv_pow]; ring
  have hu_shift : Summable (fun j : ℕ => u (j + 1)) :=
    (summable_nat_add_iff 1).mpr hu_sum
  have htsum_shift : (∑' j : ℕ, u (j + 1)) + u 0 = ∑' j : ℕ, u j := by
    have h := hu_sum.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at h
    linarith
  -- Split off a = 0 from hsum_a
  have htsum_a :
      (∑' a : ℕ, normSievePrimePow c p a / ((p : ℝ) ^ a)) =
        1 + ∑' j : ℕ, normSievePrimePow c p (j + 1) / ((p : ℝ) ^ (j + 1)) := by
    have h := (hsum_a.sum_add_tsum_nat_add 1).symm
    rw [Finset.sum_range_one, normSievePrimePow_zero] at h
    simpa using h
  rw [htsum_a, mul_add, mul_one, ← tsum_mul_left]
  have hterm_eq : ∀ j : ℕ,
      localSieveBase c p * (normSievePrimePow c p (j + 1) / ((p : ℝ) ^ (j + 1))) =
        (1 - (p : ℝ)⁻¹) ^ 2 * (u j - (p : ℝ)⁻¹ * u (j + 1)) := by
    intro j
    unfold normSievePrimePow
    rw [ite_eq_right (Nat.succ_ne_zero j)]
    dsimp only [u]
    have hb_ne : localSieveBase c p ≠ 0 := hbase_pos.ne'
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    rw [pow_succ' (p : ℝ) (j + 1)]
    field_simp [hb_ne, hp_ne]
  rw [tsum_congr hterm_eq, tsum_mul_left,
    Summable.tsum_sub hu_sum (hu_shift.mul_left (p : ℝ)⁻¹), tsum_mul_left]
  have hsub_u : (∑' j : ℕ, u j) - (p : ℝ)⁻¹ * (∑' j : ℕ, u (j + 1)) =
      (1 - (p : ℝ)⁻¹) * (∑' j : ℕ, u j) + (p : ℝ)⁻¹ * u 0 := by
    linear_combination -(p : ℝ)⁻¹ * htsum_shift
  rw [hsub_u]
  have hu0 : (p : ℝ)⁻¹ * u 0 = ((p : ℝ)⁻¹) ^ 2 * (nuCubic c p : ℝ) := by
    dsimp only [u]; simp only [zero_add, pow_one]; field_simp [hp_pos.ne']
  rw [hu0]
  unfold localSieveBase
  ring

/-! ### Section 2A: Two-Fold Riesz Perron Kernel, Simple-Pole Contour Shift, and Unsmoothing -/

private lemma integrable_one_add_abs_rpow_sw {r : ℝ} (hr : 1 < r) :
    Integrable (fun t : ℝ => (1 + |t|) ^ (-r)) volume := by
  have hcont : Continuous (fun t : ℝ => (1 + |t|) ^ (-r)) :=
    (continuous_const.add continuous_abs).rpow_const fun t =>
      Or.inl (by change (1 : ℝ) + |t| ≠ 0; linarith [abs_nonneg t])
  have hIoi : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (-r)) (Ioi (0 : ℝ)) volume :=
    (integrableOn_add_rpow_Ioi_of_lt (a := -r) (c := 0) (m := 1) (by linarith)
      (by norm_num)).congr_fun
      (fun t ht => by rw [abs_of_pos (mem_Ioi.mp ht), add_comm]) measurableSet_Ioi
  let f_pos : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun t => (1 + |t|) ^ (-r))
  have hf_pos : Integrable f_pos volume := (integrable_indicator_iff measurableSet_Ioi).mpr hIoi
  have hf_neg : Integrable (fun t : ℝ => f_pos (-t)) volume := hf_pos.comp_neg
  have hIcc : Integrable ((Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (continuous_const.integrableOn_Icc)
  refine ((hf_pos.add hf_neg).add hIcc).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have hnn_pos : ∀ x : ℝ, 0 ≤ f_pos x := fun x =>
    Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (by positivity) _) x
  have hnn_Icc : 0 ≤ (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) t :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) t
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  simp only [Pi.add_apply]
  rcases lt_trichotomy 0 t with hgt | rfl | hlt
  · have hval : f_pos t = (1 + |t|) ^ (-r) := Set.indicator_of_mem (Set.mem_Ioi.mpr hgt) _
    linarith [hnn_pos (-t), hnn_Icc]
  · have hval : (Icc (-1 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ)) 0 = 1 :=
      Set.indicator_of_mem (by simp) _
    have h0 : (1 + |(0 : ℝ)|) ^ (-r) = 1 := by simp
    linarith [hnn_pos 0, hnn_pos (-0)]
  · have hneg_gt : (0 : ℝ) < -t := by linarith
    have hval : f_pos (-t) = (1 + |t|) ^ (-r) := by
      dsimp only [f_pos]
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hneg_gt), abs_neg]
    linarith [hnn_pos t, hnn_Icc]

private lemma norm_pm_add_mul_I_cube_ge_sw {R : ℝ} (hR : 1 ≤ R) (x : ℝ) (hx : |x| = R) (t : ℝ) :
    (R / 4) * (1 + |t|) ^ 2 ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ 3 := by
  set N := ‖(x : ℂ) + (t : ℂ) * Complex.I‖
  have h1 : R ≤ N := by
    have hre : (((x : ℂ) + (t : ℂ) * Complex.I).re) = x := by simp
    rw [← hx, ← hre]
    exact Complex.abs_re_le_norm _
  have h2 : |t| ≤ N := by
    have him : (((x : ℂ) + (t : ℂ) * Complex.I).im) = t := by simp
    rw [← him]
    exact Complex.abs_im_le_norm _
  have hhalf : (1 + |t|) / 2 ≤ N := by linarith
  have hsq : ((1 + |t|) / 2) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) hhalf 2
  have hmul : R * (((1 + |t|) / 2) ^ 2) ≤ N * N ^ 2 :=
    mul_le_mul h1 hsq (by positivity) (zero_le_one.trans (hR.trans h1))
  linarith [show R * (((1 + |t|) / 2) ^ 2) = (R / 4) * (1 + |t|) ^ 2 by ring,
    show N * N ^ 2 = N ^ 3 by ring]

private def rectBoundarySW (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℂ) * Complex.I)) +
    Complex.I • (∫ y : ℝ in (-T)..T, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
    Complex.I • (∫ y : ℝ in (-T)..T, f ((a : ℂ) + (y : ℂ) * Complex.I))

private def rectBorderSW (a b T : ℝ) : Set ℂ :=
  {z : ℂ | (z.re ∈ uIcc a b ∧ (z.im = -T ∨ z.im = T)) ∨
    ((z.re = a ∨ z.re = b) ∧ z.im ∈ uIcc (-T) T)}

private lemma not_mem_rectBorderSW_of_real {a b c₀ T : ℝ}
    (hac : a < c₀) (hcb : c₀ < b) (hT : 0 < T) :
    (c₀ : ℂ) ∉ rectBorderSW a b T := by
  intro hmem
  rcases hmem with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
  · simp at him; linarith
  · simp at him; linarith
  · simp at hre; linarith
  · simp at hre; linarith

private lemma rectBoundarySW_eq_zero_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    {a b T : ℝ}
    (hsub : uIcc a b ×ℂ uIcc (-T) T ⊆ U) (hf : DifferentiableOn ℂ f U) :
    rectBoundarySW f a b T = 0 := by
  let z : ℂ := (a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I
  let w : ℂ := (b : ℂ) + (T : ℂ) * Complex.I
  have hz_re : z.re = a := by simp [z]
  have hz_im : z.im = -T := by simp [z]
  have hw_re : w.re = b := by simp [w]
  have hw_im : w.im = T := by simp [w]
  have hrect : DifferentiableOn ℂ f (uIcc z.re w.re ×ℂ uIcc z.im w.im) := by
    rw [hz_re, hw_re, hz_im, hw_im]
    exact hf.mono hsub
  have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f z w hrect
  simpa only [rectBoundarySW, hz_re, hz_im, hw_re, hw_im] using h0

private lemma continuousOn_horiz_of_rectBorderSW {f : ℂ → ℂ} {a b T : ℝ}
    (hf : ContinuousOn f (rectBorderSW a b T)) :
    ContinuousOn (fun x : ℝ => f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) (uIcc a b) ∧
      ContinuousOn (fun x : ℝ => f ((x : ℂ) + (T : ℂ) * Complex.I)) (uIcc a b) := by
  have h1 : Continuous (fun x : ℝ => (x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have h2 : Continuous (fun x : ℝ => (x : ℂ) + (T : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  refine ⟨hf.comp h1.continuousOn (fun x hx => Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩),
    hf.comp h2.continuousOn (fun x hx => Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)⟩

private lemma continuousOn_vert_of_rectBorderSW {f : ℂ → ℂ} {a b T : ℝ}
    (hf : ContinuousOn f (rectBorderSW a b T)) :
    ContinuousOn (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * Complex.I)) (uIcc (-T) T) ∧
      ContinuousOn (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * Complex.I)) (uIcc (-T) T) := by
  have h1 : Continuous (fun y : ℝ => (a : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have h2 : Continuous (fun y : ℝ => (b : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine ⟨hf.comp h1.continuousOn (fun y hy => Or.inr ⟨Or.inl (by simp), by simpa using hy⟩),
    hf.comp h2.continuousOn (fun y hy => Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)⟩

private lemma rectBoundarySW_congr {f g : ℂ → ℂ} {a b T : ℝ}
    (heq : ∀ z ∈ rectBorderSW a b T, f z = g z) :
    rectBoundarySW f a b T = rectBoundarySW g a b T := by
  unfold rectBoundarySW
  have hb1 : ∀ x ∈ uIcc a b,
      f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) = g ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) :=
    fun x hx => heq _ (Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)
  have hb2 : ∀ x ∈ uIcc a b,
      f ((x : ℂ) + (T : ℂ) * Complex.I) = g ((x : ℂ) + (T : ℂ) * Complex.I) :=
    fun x hx => heq _ (Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
  have hv1 : ∀ y ∈ uIcc (-T) T,
      f ((b : ℂ) + (y : ℂ) * Complex.I) = g ((b : ℂ) + (y : ℂ) * Complex.I) :=
    fun y hy => heq _ (Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)
  have hv2 : ∀ y ∈ uIcc (-T) T,
      f ((a : ℂ) + (y : ℂ) * Complex.I) = g ((a : ℂ) + (y : ℂ) * Complex.I) :=
    fun y hy => heq _ (Or.inr ⟨Or.inl (by simp), by simpa using hy⟩)
  rw [intervalIntegral.integral_congr hb1, intervalIntegral.integral_congr hb2,
    intervalIntegral.integral_congr hv1, intervalIntegral.integral_congr hv2]

private lemma rectBoundarySW_add {f g : ℂ → ℂ} {a b T : ℝ}
    (hf : ContinuousOn f (rectBorderSW a b T)) (hg : ContinuousOn g (rectBorderSW a b T)) :
    rectBoundarySW (fun z => f z + g z) a b T = rectBoundarySW f a b T + rectBoundarySW g a b T := by
  obtain ⟨hfh1, hfh2⟩ := continuousOn_horiz_of_rectBorderSW hf
  obtain ⟨hgh1, hgh2⟩ := continuousOn_horiz_of_rectBorderSW hg
  obtain ⟨hfv1, hfv2⟩ := continuousOn_vert_of_rectBorderSW hf
  obtain ⟨hgv1, hgv2⟩ := continuousOn_vert_of_rectBorderSW hg
  unfold rectBoundarySW
  rw [intervalIntegral.integral_add hfh1.intervalIntegrable hgh1.intervalIntegrable,
    intervalIntegral.integral_add hfh2.intervalIntegrable hgh2.intervalIntegrable,
    intervalIntegral.integral_add hfv2.intervalIntegrable hgv2.intervalIntegrable,
    intervalIntegral.integral_add hfv1.intervalIntegrable hgv1.intervalIntegrable]
  simp only [smul_eq_mul]
  ring

private lemma rectBoundarySW_const_mul (d : ℂ) (f : ℂ → ℂ) (a b T : ℝ) :
    rectBoundarySW (fun z => d * f z) a b T = d * rectBoundarySW f a b T := by
  unfold rectBoundarySW
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

private lemma rectBoundarySW_finset_sum {α : Type*} (S_idx : Finset α) (g : α → ℂ → ℂ)
    {a b T : ℝ} (hg : ∀ i ∈ S_idx, ContinuousOn (g i) (rectBorderSW a b T)) :
    rectBoundarySW (fun z => ∑ i ∈ S_idx, g i z) a b T =
      ∑ i ∈ S_idx, rectBoundarySW (g i) a b T := by
  induction S_idx using Finset.induction_on with
  | empty => simp [rectBoundarySW]
  | @insert i₀ S₀ hi₀ ih =>
    have hgi₀ : ContinuousOn (g i₀) (rectBorderSW a b T) :=
      hg i₀ (Finset.mem_insert_self i₀ S₀)
    have hsum : ContinuousOn (fun z => ∑ i ∈ S₀, g i z) (rectBorderSW a b T) :=
      continuousOn_finsetSum S₀ fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hfn : (fun z => ∑ i ∈ insert i₀ S₀, g i z) =
        fun z => g i₀ z + ∑ i ∈ S₀, g i z := by
      funext z; exact Finset.sum_insert hi₀
    rw [hfn, rectBoundarySW_add hgi₀ hsum, Finset.sum_insert hi₀,
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]

private lemma hasDerivAt_neg_inv_sub_pow_sw {c₀ : ℂ} {k : ℕ} (hk : 2 ≤ k) {z : ℂ} (hzc : z ≠ c₀) :
    HasDerivAt
      (fun w : ℂ => -((((k - 1 : ℕ) : ℂ))⁻¹ * ((w - c₀) ^ (k - 1))⁻¹))
      (((z - c₀) ^ k)⁻¹) z := by
  set m : ℕ := k - 1
  have hm_pos : 0 < m := by omega
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hu_ne : z - c₀ ≠ 0 := sub_ne_zero.mpr hzc
  have hpow_ne : (z - c₀) ^ m ≠ 0 := pow_ne_zero m hu_ne
  have h1 : HasDerivAt (fun w : ℂ => (w - c₀) ^ m) ((m : ℂ) * (z - c₀) ^ (m - 1)) z := by
    have hp : HasDerivAt (fun w : ℂ => (w - c₀) ^ m) ((m : ℂ) * (z - c₀) ^ (m - 1) * 1) z :=
      ((hasDerivAt_id' z).sub_const c₀).pow m
    rwa [mul_one] at hp
  have h2 : HasDerivAt (fun w : ℂ => -(((m : ℂ))⁻¹ * ((w - c₀) ^ m)⁻¹))
      (-((m : ℂ)⁻¹) * (-((m : ℂ) * (z - c₀) ^ (m - 1)) / ((z - c₀) ^ m) ^ 2)) z := by
    have hinv : HasDerivAt (fun w : ℂ => ((w - c₀) ^ m)⁻¹)
        (-((m : ℂ) * (z - c₀) ^ (m - 1)) / ((z - c₀) ^ m) ^ 2) z := h1.inv hpow_ne
    have hcm := hinv.const_mul (-((m : ℂ)⁻¹))
    have hfn : (fun w : ℂ => -((m : ℂ)⁻¹) * ((w - c₀) ^ m)⁻¹) =
        (fun w : ℂ => -(((m : ℂ))⁻¹ * ((w - c₀) ^ m)⁻¹)) := by
      funext w; ring
    rwa [hfn] at hcm
  refine h2.congr_deriv ?_
  have hpow_eq : (z - c₀) ^ (m - 1) * (z - c₀) ^ k = ((z - c₀) ^ m) ^ 2 := by
    rw [← pow_add, ← pow_mul, show m - 1 + k = m * 2 by omega]
  have hpowk_ne : (z - c₀) ^ k ≠ 0 := pow_ne_zero k hu_ne
  have hsq_ne : ((z - c₀) ^ m) ^ 2 ≠ 0 := pow_ne_zero 2 hpow_ne
  rw [← mul_div_assoc, inv_eq_one_div ((z - c₀) ^ k), div_eq_div_iff hsq_ne hpowk_ne]
  calc
    (-((m : ℂ)⁻¹) * -((m : ℂ) * (z - c₀) ^ (m - 1))) * (z - c₀) ^ k
      = ((m : ℂ)⁻¹ * (m : ℂ)) * ((z - c₀) ^ (m - 1) * (z - c₀) ^ k) := by ring
    _ = 1 * ((z - c₀) ^ m) ^ 2 := by rw [inv_mul_cancel₀ hm_ne, hpow_eq]

private lemma rectBoundarySW_sub_pow_inv_eq_zero {a b c₀ T : ℝ}
    (hac : a < c₀) (hcb : c₀ < b) (hT : 0 < T) {k : ℕ} (hk : 2 ≤ k) :
    rectBoundarySW (fun z : ℂ => ((z - (c₀ : ℂ)) ^ k)⁻¹) a b T = 0 := by
  let F (w : ℂ) : ℂ := -((((k - 1 : ℕ) : ℂ))⁻¹ * ((w - (c₀ : ℂ)) ^ (k - 1))⁻¹)
  have hnot := not_mem_rectBorderSW_of_real hac hcb hT
  have hcont_f : ContinuousOn (fun z : ℂ => ((z - (c₀ : ℂ)) ^ k)⁻¹) (rectBorderSW a b T) := by
    refine (((continuous_id'.sub continuous_const).pow k).continuousOn).inv₀ fun z hz => ?_
    refine pow_ne_zero k (sub_ne_zero.mpr fun hEq => hnot ?_)
    change z = (c₀ : ℂ) at hEq
    rwa [← hEq]
  obtain ⟨hch1, hch2⟩ := continuousOn_horiz_of_rectBorderSW hcont_f
  obtain ⟨hcv1, hcv2⟩ := continuousOn_vert_of_rectBorderSW hcont_f
  have hbot :
      (∫ x : ℝ in a..b, (((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - (c₀ : ℂ)) ^ k)⁻¹) =
        F ((b : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) - F ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => F ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      (fun x hx => ?_) hch1.intervalIntegrable
    have hne : (x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I ≠ (c₀ : ℂ) := fun hEq =>
      hnot (hEq ▸ Or.inl ⟨by simpa using hx, Or.inl (by simp)⟩)
    have hc_raw :=
      (hasDerivAt_neg_inv_sub_pow_sw hk hne).comp (x : ℂ)
        ((hasDerivAt_id' (x : ℂ)).add_const (((-T : ℝ) : ℂ) * Complex.I))
    rw [mul_one] at hc_raw
    simpa [F, Function.comp_def] using hc_raw.comp_ofReal
  have htop :
      (∫ x : ℝ in a..b, (((x : ℂ) + (T : ℂ) * Complex.I - (c₀ : ℂ)) ^ k)⁻¹) =
        F ((b : ℂ) + (T : ℂ) * Complex.I) - F ((a : ℂ) + (T : ℂ) * Complex.I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => F ((x : ℂ) + (T : ℂ) * Complex.I))
      (fun x hx => ?_) hch2.intervalIntegrable
    have hne : (x : ℂ) + (T : ℂ) * Complex.I ≠ (c₀ : ℂ) := fun hEq =>
      hnot (hEq ▸ Or.inl ⟨by simpa using hx, Or.inr (by simp)⟩)
    have hc_raw :=
      (hasDerivAt_neg_inv_sub_pow_sw hk hne).comp (x : ℂ)
        ((hasDerivAt_id' (x : ℂ)).add_const ((T : ℂ) * Complex.I))
    rw [mul_one] at hc_raw
    simpa [F, Function.comp_def] using hc_raw.comp_ofReal
  have hright :
      Complex.I • (∫ y : ℝ in (-T)..T, (((b : ℂ) + (y : ℂ) * Complex.I - (c₀ : ℂ)) ^ k)⁻¹) =
        F ((b : ℂ) + (T : ℂ) * Complex.I) - F ((b : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => F ((b : ℂ) + (y : ℂ) * Complex.I))
      (fun y hy => ?_) (hcv2.intervalIntegrable.const_mul Complex.I)
    have hne : (b : ℂ) + (y : ℂ) * Complex.I ≠ (c₀ : ℂ) := fun hEq =>
      hnot (hEq ▸ Or.inr ⟨Or.inr (by simp), by simpa using hy⟩)
    have hlin : HasDerivAt (fun w : ℂ => (b : ℂ) + w * Complex.I) (1 * Complex.I) (y : ℂ) :=
      ((hasDerivAt_id' (y : ℂ)).mul_const Complex.I).const_add (b : ℂ)
    rw [one_mul] at hlin
    have hc_raw := (hasDerivAt_neg_inv_sub_pow_sw hk hne).comp (y : ℂ) hlin
    rw [mul_comm _ Complex.I] at hc_raw
    simpa [F, Function.comp_def] using hc_raw.comp_ofReal
  have hleft :
      Complex.I • (∫ y : ℝ in (-T)..T, (((a : ℂ) + (y : ℂ) * Complex.I - (c₀ : ℂ)) ^ k)⁻¹) =
        F ((a : ℂ) + (T : ℂ) * Complex.I) - F ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
    rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => F ((a : ℂ) + (y : ℂ) * Complex.I))
      (fun y hy => ?_) (hcv1.intervalIntegrable.const_mul Complex.I)
    have hne : (a : ℂ) + (y : ℂ) * Complex.I ≠ (c₀ : ℂ) := fun hEq =>
      hnot (hEq ▸ Or.inr ⟨Or.inl (by simp), by simpa using hy⟩)
    have hlin : HasDerivAt (fun w : ℂ => (a : ℂ) + w * Complex.I) (1 * Complex.I) (y : ℂ) :=
      ((hasDerivAt_id' (y : ℂ)).mul_const Complex.I).const_add (a : ℂ)
    rw [one_mul] at hlin
    have hc_raw := (hasDerivAt_neg_inv_sub_pow_sw hk hne).comp (y : ℂ) hlin
    rw [mul_comm _ Complex.I] at hc_raw
    simpa [F, Function.comp_def] using hc_raw.comp_ofReal
  unfold rectBoundarySW
  rw [hbot, htop, hright, hleft]
  ring

private lemma vertical_inv_integral_sw {δ : ℝ} (hδ : δ ≠ 0) (T : ℝ) :
    (∫ y : ℝ in (-T)..T, ((δ : ℂ) + (y : ℂ) * Complex.I)⁻¹) =
      ((2 * Real.arctan (T / δ) : ℝ) : ℂ) := by
  have hden_pos : ∀ y : ℝ, 0 < δ ^ 2 + y ^ 2 := fun y =>
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hδ) (sq_nonneg y)
  have hinv_eq : ∀ y : ℝ,
      ((δ : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
        ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) -
          Complex.I * ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    intro y
    have hden_ne : δ ^ 2 + y ^ 2 ≠ 0 := (hden_pos y).ne'
    have hden_ne_c : ((δ ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_ne
    have hmul :
        ((δ : ℂ) + (y : ℂ) * Complex.I) *
          (((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ) -
            Complex.I * ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) = 1 := by
      push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        ((δ : ℂ) + (y : ℂ) * Complex.I) *
            ((δ : ℂ) / ((δ ^ 2 : ℂ) + (y ^ 2 : ℂ)) -
              Complex.I * ((y : ℂ) / ((δ ^ 2 : ℂ) + (y ^ 2 : ℂ))))
          = ((δ : ℂ) ^ 2 - (y : ℂ) ^ 2 * (Complex.I * Complex.I)) /
              ((δ : ℂ) ^ 2 + (y : ℂ) ^ 2) := by ring
        _ = ((δ : ℂ) ^ 2 + (y : ℂ) ^ 2) / ((δ : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
            rw [hI2]; ring
        _ = 1 := div_self (by simpa using hden_ne_c)
    have hne_z : (δ : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    apply mul_left_cancel₀ hne_z
    rw [mul_inv_cancel₀ hne_z, hmul]
  simp_rw [hinv_eq]
  have hc1 : Continuous (fun y : ℝ => ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.add (continuous_pow 2)) fun y => (hden_pos y).ne')
  have hc2 : Continuous (fun y : ℝ => Complex.I * ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) :=
    continuous_const.mul
      (Complex.continuous_ofReal.comp
        (continuous_id.div (continuous_const.add (continuous_pow 2)) fun y => (hden_pos y).ne'))
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  have hint_re :
      (∫ y : ℝ in (-T)..T, ((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) =
        ((2 * Real.arctan (T / δ) : ℝ) : ℂ) := by
    have hreal :
        (∫ y : ℝ in (-T)..T, δ / (δ ^ 2 + y ^ 2)) = 2 * Real.arctan (T / δ) := by
      have hInt : IntervalIntegrable (fun y : ℝ => δ / (δ ^ 2 + y ^ 2)) volume (-T) T :=
        (continuous_const.div (continuous_const.add (continuous_pow 2))
          fun y => (hden_pos y).ne').intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => Real.arctan (y / δ))
        (f' := fun y : ℝ => δ / (δ ^ 2 + y ^ 2))
        (fun y _ => by
          have hd := ((hasDerivAt_id' y).div_const δ).arctan
          refine hd.congr_deriv ?_
          have hden_ne : δ ^ 2 + y ^ 2 ≠ 0 := (hden_pos y).ne'
          field_simp [hδ, hden_ne])
        hInt
      rw [hftc, neg_div, Real.arctan_neg]; ring
    rw [intervalIntegral.integral_ofReal, hreal]
  have hint_im :
      (∫ y : ℝ in (-T)..T, ((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) = 0 := by
    have hreal : (∫ y : ℝ in (-T)..T, y / (δ ^ 2 + y ^ 2)) = 0 := by
      have hInt : IntervalIntegrable (fun y : ℝ => y / (δ ^ 2 + y ^ 2)) volume (-T) T :=
        (continuous_id.div (continuous_const.add (continuous_pow 2))
          fun y => (hden_pos y).ne').intervalIntegrable _ _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => (1 / 2 : ℝ) * Real.log (δ ^ 2 + y ^ 2))
        (f' := fun y : ℝ => y / (δ ^ 2 + y ^ 2))
        (fun y _ => by
          have hpoly : HasDerivAt (fun u : ℝ => δ ^ 2 + u ^ 2) (2 * y) y := by
            simpa using ((hasDerivAt_pow 2 y).const_add (δ ^ 2))
          have hd := (hpoly.log (hden_pos y).ne').const_mul (1 / 2 : ℝ)
          refine hd.congr_deriv ?_
          have hden_ne : δ ^ 2 + y ^ 2 ≠ 0 := (hden_pos y).ne'
          field_simp [hden_ne])
        hInt
      rw [hftc, neg_sq, sub_self]
    rw [intervalIntegral.integral_ofReal, hreal, Complex.ofReal_zero]
  rw [hint_re, hint_im, mul_zero, sub_zero]

private lemma tendsto_rectBoundarySW_sub_inv {a b c₀ : ℝ} (hac : a < c₀) (hcb : c₀ < b) :
    Tendsto (fun T : ℝ => rectBoundarySW (fun z : ℂ => (z - (c₀ : ℂ))⁻¹) a b T)
      atTop (𝓝 ((2 * Real.pi : ℂ) * Complex.I)) := by
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto
        (fun T : ℝ => ∫ x : ℝ in a..b, (((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - (c₀ : ℂ))⁻¹))
        atTop (𝓝 0) := by
    intro sgn hsgn
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun T : ℝ => T⁻¹ * |b - a|) atTop (𝓝 0) := by
      simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const |b - a|
    refine squeeze_zero_norm' ?_ hupper
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [norm_norm]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
    rw [norm_inv]
    have him : |(((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - (c₀ : ℂ)).im)| = T := by
      simp [abs_mul, hsgn, abs_of_pos hT]
    have hle : T ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - (c₀ : ℂ)‖ := by
      calc T = |(((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - (c₀ : ℂ)).im)| := him.symm
        _ ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - (c₀ : ℂ)‖ := Complex.abs_im_le_norm _
    exact inv_anti₀ hT hle
  have hbot : Tendsto
      (fun T : ℝ => ∫ x : ℝ in a..b, (((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I - (c₀ : ℂ))⁻¹))
      atTop (𝓝 0) := by simpa using hhoriz (-1) (by norm_num)
  have htop : Tendsto
      (fun T : ℝ => ∫ x : ℝ in a..b, (((x : ℂ) + (T : ℂ) * Complex.I - (c₀ : ℂ))⁻¹))
      atTop (𝓝 0) := by simpa using hhoriz 1 (by norm_num)
  have harc_top : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hδR_pos : 0 < b - c₀ := sub_pos.mpr hcb
  have hδL_pos : 0 < c₀ - a := sub_pos.mpr hac
  have hright : Tendsto
      (fun T : ℝ => Complex.I • ∫ y : ℝ in (-T)..T, (((b : ℂ) + (y : ℂ) * Complex.I - (c₀ : ℂ))⁻¹))
      atTop (𝓝 (Complex.I * (Real.pi : ℂ))) := by
    have heq : ∀ T : ℝ,
        Complex.I • (∫ y : ℝ in (-T)..T, (((b : ℂ) + (y : ℂ) * Complex.I - (c₀ : ℂ))⁻¹)) =
          Complex.I * ((2 * Real.arctan (T / (b - c₀)) : ℝ) : ℂ) := by
      intro T
      rw [smul_eq_mul]; congr 1
      have hcongr : ∀ y : ℝ,
          ((b : ℂ) + (y : ℂ) * Complex.I - (c₀ : ℂ))⁻¹ =
            (((b - c₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹ := by intro y; push_cast; ring_nf
      simp_rw [hcongr]; exact vertical_inv_integral_sw hδR_pos.ne' T
    simp_rw [heq]
    have ht1 : Tendsto (fun T : ℝ => T / (b - c₀)) atTop atTop :=
      tendsto_id.atTop_div_const hδR_pos
    have ht2 : Tendsto (fun T : ℝ => 2 * Real.arctan (T / (b - c₀))) atTop (𝓝 Real.pi) := by
      have h := (harc_top.comp ht1).const_mul (2 : ℝ)
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h
    exact ((Complex.continuous_ofReal.tendsto Real.pi).comp ht2).const_mul Complex.I
  have hleft : Tendsto
      (fun T : ℝ => Complex.I • ∫ y : ℝ in (-T)..T, (((a : ℂ) + (y : ℂ) * Complex.I - (c₀ : ℂ))⁻¹))
      atTop (𝓝 (Complex.I * ((-Real.pi : ℝ) : ℂ))) := by
    have heq : ∀ T : ℝ,
        Complex.I • (∫ y : ℝ in (-T)..T, (((a : ℂ) + (y : ℂ) * Complex.I - (c₀ : ℂ))⁻¹)) =
          Complex.I * ((-2 * Real.arctan (T / (c₀ - a)) : ℝ) : ℂ) := by
      intro T
      rw [smul_eq_mul]; congr 1
      have hcongr : ∀ y : ℝ,
          ((a : ℂ) + (y : ℂ) * Complex.I - (c₀ : ℂ))⁻¹ =
            (((a - c₀ : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹ := by intro y; push_cast; ring_nf
      simp_rw [hcongr]
      rw [vertical_inv_integral_sw (sub_ne_zero.mpr hac.ne) T]
      have hneg : T / (a - c₀) = -(T / (c₀ - a)) := by rw [← div_neg, neg_sub]
      rw [hneg, Real.arctan_neg]; push_cast; ring
    simp_rw [heq]
    have ht1 : Tendsto (fun T : ℝ => T / (c₀ - a)) atTop atTop :=
      tendsto_id.atTop_div_const hδL_pos
    have ht2 : Tendsto (fun T : ℝ => -2 * Real.arctan (T / (c₀ - a))) atTop (𝓝 (-Real.pi)) := by
      have h := (harc_top.comp ht1).const_mul (-2 : ℝ)
      have hpi : (-2 : ℝ) * (Real.pi / 2) = -Real.pi := by ring
      rwa [hpi] at h
    exact ((Complex.continuous_ofReal.tendsto (-Real.pi)).comp ht2).const_mul Complex.I
  have hcomb := ((hbot.sub htop).add hright).sub hleft
  have hlim : (0 : ℂ) - 0 + Complex.I * (Real.pi : ℂ) -
      Complex.I * ((-Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [hlim] at hcomb
  exact hcomb

private lemma shifted_line_laurent_integral_sw
    {U : Set ℂ} {a b c₀ : ℝ} (hac : a < c₀) (hcb : c₀ < b)
    (hsub : ∀ T : ℝ, 0 ≤ T → uIcc a b ×ℂ uIcc (-T) T ⊆ U)
    {M R_hol : ℂ → ℂ} {n : ℕ} (hn : 1 ≤ n) (d : ℕ → ℂ)
    (hR : DifferentiableOn ℂ R_hol U)
    (hM_eq : ∀ {z : ℂ}, z ∈ U → z ≠ (c₀ : ℂ) →
      M z = (∑ k ∈ range n, d k * ((z - (c₀ : ℂ)) ^ (n - k))⁻¹) + R_hol z)
    (hint_a : Integrable (fun t : ℝ => M ((a : ℂ) + (t : ℂ) * Complex.I)) volume)
    (hint_b : Integrable (fun t : ℝ => M ((b : ℂ) + (t : ℂ) * Complex.I)) volume)
    (htop : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, M ((x : ℂ) + (T : ℂ) * Complex.I))
      atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, M ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0)) :
    (∫ t : ℝ, M ((b : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t : ℝ, M ((a : ℂ) + (t : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ) * d (n - 1) := by
  have hborder_sub : ∀ {T : ℝ}, 0 ≤ T → rectBorderSW a b T ⊆ uIcc a b ×ℂ uIcc (-T) T := by
    intro T _ z hz
    have hT_mem1 : (-T : ℝ) ∈ uIcc (-T) T := left_mem_uIcc
    have hT_mem2 : T ∈ uIcc (-T) T := right_mem_uIcc
    have ha_mem : a ∈ uIcc a b := left_mem_uIcc
    have hb_mem : b ∈ uIcc a b := right_mem_uIcc
    rcases hz with ⟨hre, him | him⟩ | ⟨hre | hre, him⟩
    · exact ⟨hre, him ▸ hT_mem1⟩
    · exact ⟨hre, him ▸ hT_mem2⟩
    · exact ⟨hre ▸ ha_mem, him⟩
    · exact ⟨hre ▸ hb_mem, him⟩
  have hrect_T : ∀ {T : ℝ}, 0 < T →
      rectBoundarySW M a b T =
        d (n - 1) * rectBoundarySW (fun z : ℂ => (z - (c₀ : ℂ))⁻¹) a b T := by
    intro T hT
    have hnot := not_mem_rectBorderSW_of_real hac hcb hT
    have hsub_border : rectBorderSW a b T ⊆ U :=
      (hborder_sub hT.le).trans (hsub T hT.le)
    have hcongr_M : rectBoundarySW M a b T =
        rectBoundarySW
          (fun z : ℂ => (∑ k ∈ range n, d k * ((z - (c₀ : ℂ)) ^ (n - k))⁻¹) + R_hol z)
          a b T :=
      rectBoundarySW_congr fun z hz => hM_eq (hsub_border hz) (fun hEq => hnot (hEq ▸ hz))
    have hcont_term : ∀ k ∈ range n,
        ContinuousOn (fun z : ℂ => d k * ((z - (c₀ : ℂ)) ^ (n - k))⁻¹) (rectBorderSW a b T) := by
      intro k _
      refine continuousOn_const.mul ?_
      refine (((continuous_id'.sub continuous_const).pow (n - k)).continuousOn).inv₀ fun z hz => ?_
      refine pow_ne_zero _ (sub_ne_zero.mpr fun hEq => hnot ?_)
      change z = (c₀ : ℂ) at hEq; rwa [← hEq]
    have hcont_sum : ContinuousOn
        (fun z : ℂ => ∑ k ∈ range n, d k * ((z - (c₀ : ℂ)) ^ (n - k))⁻¹) (rectBorderSW a b T) :=
      continuousOn_finsetSum (range n) fun k hk => hcont_term k hk
    have hcont_R : ContinuousOn R_hol (rectBorderSW a b T) :=
      hR.continuousOn.mono hsub_border
    rw [hcongr_M, rectBoundarySW_add hcont_sum hcont_R,
      rectBoundarySW_eq_zero_of_differentiableOn (hsub T hT.le) hR, add_zero,
      rectBoundarySW_finset_sum (range n) _ hcont_term]
    have hsplit_sum :
        (∑ k ∈ range n, rectBoundarySW (fun z : ℂ => d k * ((z - (c₀ : ℂ)) ^ (n - k))⁻¹) a b T) =
          (∑ k ∈ range (n - 1),
            rectBoundarySW (fun z : ℂ => d k * ((z - (c₀ : ℂ)) ^ (n - k))⁻¹) a b T) +
            rectBoundarySW (fun z : ℂ => d (n - 1) * ((z - (c₀ : ℂ)) ^ (n - (n - 1)))⁻¹) a b T := by
      have h := Finset.sum_range_succ
        (fun k => rectBoundarySW (fun z : ℂ => d k * ((z - (c₀ : ℂ)) ^ (n - k))⁻¹) a b T) (n - 1)
      rwa [Nat.sub_add_cancel hn] at h
    rw [hsplit_sum]
    have hlow : ∑ k ∈ range (n - 1),
        rectBoundarySW (fun z : ℂ => d k * ((z - (c₀ : ℂ)) ^ (n - k))⁻¹) a b T = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk2 : 2 ≤ n - k := by have hlt : k < n - 1 := mem_range.mp hk; omega
      rw [rectBoundarySW_const_mul, rectBoundarySW_sub_pow_inv_eq_zero hac hcb hT hk2, mul_zero]
    rw [hlow, zero_add, Nat.sub_sub_self hn, rectBoundarySW_const_mul]
    simp only [pow_one]
  have htend_rhs : Tendsto (fun T : ℝ => rectBoundarySW M a b T)
      atTop (𝓝 (d (n - 1) * ((2 * Real.pi : ℂ) * Complex.I))) := by
    refine ((tendsto_rectBoundarySW_sub_inv hac hcb).const_mul (d (n - 1))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (hrect_T hT).symm
  have htend_vert_b :
      Tendsto (fun T : ℝ => Complex.I • ∫ y : ℝ in (-T)..T, M ((b : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (Complex.I • ∫ t : ℝ, M ((b : ℂ) + (t : ℂ) * Complex.I))) :=
    (intervalIntegral_tendsto_integral hint_b tendsto_neg_atTop_atBot tendsto_id).const_smul
      Complex.I
  have htend_vert_a :
      Tendsto (fun T : ℝ => Complex.I • ∫ y : ℝ in (-T)..T, M ((a : ℂ) + (y : ℂ) * Complex.I))
        atTop (𝓝 (Complex.I • ∫ t : ℝ, M ((a : ℂ) + (t : ℂ) * Complex.I))) :=
    (intervalIntegral_tendsto_integral hint_a tendsto_neg_atTop_atBot tendsto_id).const_smul
      Complex.I
  have htend_lhs : Tendsto (fun T : ℝ => rectBoundarySW M a b T) atTop
      (𝓝 ((0 : ℂ) - 0 +
        Complex.I • (∫ t : ℝ, M ((b : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.I • (∫ t : ℝ, M ((a : ℂ) + (t : ℂ) * Complex.I)))) :=
    ((hbot.sub htop).add htend_vert_b).sub htend_vert_a
  have heq_lim := tendsto_nhds_unique htend_lhs htend_rhs
  simp only [smul_eq_mul, sub_zero, zero_add] at heq_lim
  apply mul_left_cancel₀ Complex.I_ne_zero
  calc
    Complex.I * ((∫ t : ℝ, M ((b : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ t : ℝ, M ((a : ℂ) + (t : ℂ) * Complex.I)))
      = Complex.I * (∫ t : ℝ, M ((b : ℂ) + (t : ℂ) * Complex.I)) -
          Complex.I * (∫ t : ℝ, M ((a : ℂ) + (t : ℂ) * Complex.I)) := by ring
    _ = d (n - 1) * ((2 * Real.pi : ℂ) * Complex.I) := heq_lim
    _ = Complex.I * ((2 * Real.pi : ℂ) * d (n - 1)) := by ring

private lemma ofReal_cpow_eq_exp_sw {y : ℝ} (hy : 0 < y) (s : ℂ) :
    (y : ℂ) ^ s = Complex.exp (s * (Real.log y : ℂ)) := by
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [Complex.cpow_def_of_ne_zero hyc, ← Complex.ofReal_log hy.le, mul_comm]

private lemma norm_ofReal_cpow_line_sw {y : ℝ} (hy : 0 < y) (x t : ℝ) :
    ‖(y : ℂ) ^ ((x : ℂ) + (t : ℂ) * Complex.I)‖ = y ^ x := by
  rw [ofReal_cpow_eq_exp_sw hy, Complex.norm_exp]
  have hre : ((((x : ℂ) + (t : ℂ) * Complex.I) * (Real.log y : ℂ)).re) = x * Real.log y := by
    simp
  rw [hre, Real.rpow_def_of_pos hy, mul_comm]

private lemma ofReal_cpow_neg_mul_ofReal_cpow_sw {H X : ℝ} (hH : 0 < H) (hX : 0 < X) (s : ℂ) :
    (H : ℂ) ^ (-s) * (X : ℂ) ^ s = ((X / H : ℝ) : ℂ) ^ s := by
  have hHc : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
  have hXc : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hXH : 0 < X / H := div_pos hX hH
  have hXHc : ((X / H : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hXH.ne'
  rw [Complex.cpow_def_of_ne_zero hHc, Complex.cpow_def_of_ne_zero hXc,
    Complex.cpow_def_of_ne_zero hXHc, ← Complex.ofReal_log hH.le,
    ← Complex.ofReal_log hX.le, ← Complex.ofReal_log hXH.le,
    Real.log_div hX.ne' hH.ne', ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma norm_exp_line_mul_real_sw (x t u : ℝ) :
    ‖Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))‖ = Real.exp (x * u) := by
  rw [Complex.norm_exp]; congr 1; simp

private lemma continuous_exp_div_cube_line_sw {x : ℝ} (hx : x ≠ 0) (u : ℝ) :
    Continuous (fun t : ℝ =>
      Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
        ((x : ℂ) + (t : ℂ) * Complex.I) ^ 3) := by
  have hL : Continuous (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine ((hL.mul continuous_const).cexp).div (hL.pow 3) fun t => pow_ne_zero 3 fun h0 => ?_
  have hre := congrArg Complex.re h0; simp at hre; exact hx hre

private lemma integrable_exp_div_cube_line_sw {x : ℝ} (hx : x ≠ 0) (u : ℝ) :
    Integrable (fun t : ℝ =>
      Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
        ((x : ℂ) + (t : ℂ) * Complex.I) ^ 3) volume := by
  have hax : 0 < |x| := abs_pos.mpr hx
  let m_x : ℝ := min |x| 1 / 2
  have hm_pos : 0 < m_x := half_pos (lt_min hax zero_lt_one)
  have hdom : Integrable (fun t : ℝ => (Real.exp (x * u) / m_x ^ 3) * (1 + |t|) ^ (-(3 : ℝ)))
      volume :=
    (integrable_one_add_abs_rpow_sw (by norm_num : (1 : ℝ) < 3)).const_mul _
  refine hdom.mono' (continuous_exp_div_cube_line_sw hx u).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_div, norm_pow, norm_exp_line_mul_real_sw]
  have hN_ge : m_x * (1 + |t|) ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ := by
    have h1 : |x| ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ := by
      have hre : |(((x : ℂ) + (t : ℂ) * Complex.I).re)| = |x| := by simp
      exact hre ▸ Complex.abs_re_le_norm _
    have h2 : |t| ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ := by
      have him : |(((x : ℂ) + (t : ℂ) * Complex.I).im)| = |t| := by simp
      exact him ▸ Complex.abs_im_le_norm _
    have hm1 : min |x| 1 ≤ |x| := min_le_left _ _
    have hm2 : min |x| 1 ≤ 1 := min_le_right _ _
    have hmt : (min |x| 1) * |t| ≤ |t| := mul_le_of_le_one_left (abs_nonneg t) hm2
    dsimp only [m_x]; linarith
  have h1t_pos : 0 < 1 + |t| := by linarith [abs_nonneg t]
  have hcube_ge : m_x ^ 3 * (1 + |t|) ^ 3 ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ 3 := by
    calc m_x ^ 3 * (1 + |t|) ^ 3 = (m_x * (1 + |t|)) ^ 3 := (mul_pow _ _ 3).symm
      _ ≤ ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ 3 :=
          pow_le_pow_left₀ (mul_pos hm_pos h1t_pos).le hN_ge 3
  have hrpow : (1 + |t|) ^ (-(3 : ℝ)) = ((1 + |t|) ^ 3)⁻¹ := by
    rw [Real.rpow_neg h1t_pos.le]; norm_cast
  rw [hrpow, ← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le
    (mul_pos (pow_pos hm_pos 3) (pow_pos h1t_pos 3)) hcube_ge

private lemma norm_integral_exp_div_cube_le_sw {R u : ℝ} (hR : 1 ≤ R) {x : ℝ}
    (hx : |x| = R) (hxu : x * u ≤ 0) :
    ‖∫ t : ℝ, Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
        ((x : ℂ) + (t : ℂ) * Complex.I) ^ 3‖ ≤
      (4 / R) * ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ)) := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hdom : Integrable (fun t : ℝ => (4 / R) * (1 + |t|) ^ (-(2 : ℝ))) volume :=
    (integrable_one_add_abs_rpow_sw (by norm_num : (1 : ℝ) < 2)).const_mul (4 / R)
  have hpt : ∀ t : ℝ,
      ‖Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
          ((x : ℂ) + (t : ℂ) * Complex.I) ^ 3‖ ≤
        (4 / R) * (1 + |t|) ^ (-(2 : ℝ)) := by
    intro t
    rw [norm_div, norm_pow, norm_exp_line_mul_real_sw]
    have hexp1 : Real.exp (x * u) ≤ 1 := Real.exp_le_one_iff.mpr hxu
    have h1t_pos : 0 < 1 + |t| := by linarith [abs_nonneg t]
    have hcube := norm_pm_add_mul_I_cube_ge_sw hR x hx t
    have hrpow : (1 + |t|) ^ (-(2 : ℝ)) = ((1 + |t|) ^ 2)⁻¹ := by
      rw [Real.rpow_neg h1t_pos.le]; norm_cast
    rw [hrpow]
    have hden_pos : 0 < (R / 4) * (1 + |t|) ^ 2 := by positivity
    calc Real.exp (x * u) / ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ^ 3
        ≤ 1 / ((R / 4) * (1 + |t|) ^ 2) := div_le_div₀ zero_le_one hexp1 hden_pos hcube
      _ = (4 / R) * ((1 + |t|) ^ 2)⁻¹ := by field_simp [hR_pos.ne', h1t_pos.ne']
  calc
    ‖∫ t : ℝ, Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
        ((x : ℂ) + (t : ℂ) * Complex.I) ^ 3‖
      ≤ ∫ t : ℝ, (4 / R) * (1 + |t|) ^ (-(2 : ℝ)) :=
        MeasureTheory.norm_integral_le_of_norm_le hdom (Eventually.of_forall hpt)
    _ = (4 / R) * ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ)) :=
        MeasureTheory.integral_const_mul (4 / R) _

private lemma tendsto_horiz_exp_div_cube_sw (a b u : ℝ) (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto
      (fun T : ℝ => ∫ x : ℝ in a..b,
        Complex.exp (((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) * (u : ℂ)) /
          ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) ^ 3)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let M_hor : ℝ := Real.exp ((max |a| |b|) * |u|)
  have hupper : Tendsto (fun T : ℝ => (M_hor / T ^ 3) * |b - a|) atTop (𝓝 0) := by
    have hinv3 : Tendsto (fun T : ℝ => (T ^ 3)⁻¹) atTop (𝓝 0) := by
      simpa only [inv_pow, zero_pow (by norm_num : 3 ≠ 0)] using
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 3
    simpa only [div_eq_mul_inv, mul_zero, zero_mul] using
      (hinv3.const_mul M_hor).mul_const |b - a|
  refine squeeze_zero_norm' ?_ hupper
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [norm_norm]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [norm_div, norm_pow, norm_exp_line_mul_real_sw]
  have hx_abs : |x| ≤ max |a| |b| := by
    rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hx) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_le]; constructor <;>
        linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b,
          le_max_left |a| |b|, le_max_right |a| |b|]
    · rw [abs_le]; constructor <;>
        linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b,
          le_max_left |a| |b|, le_max_right |a| |b|]
  have hexp_le : Real.exp (x * u) ≤ M_hor := by
    refine Real.exp_le_exp.mpr ?_
    calc x * u ≤ |x * u| := le_abs_self _
      _ = |x| * |u| := abs_mul x u
      _ ≤ max |a| |b| * |u| := mul_le_mul_of_nonneg_right hx_abs (abs_nonneg u)
  have him : |(((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).im)| = T := by
    simp [abs_mul, hsgn, abs_of_pos hT]
  have hT_le : T ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ := by
    calc T = |(((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).im)| := him.symm
      _ ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
  exact div_le_div₀ (by positivity) hexp_le (pow_pos hT 3)
    (pow_le_pow_left₀ hT.le hT_le 3)

private lemma exp_cubic_rem_holomorphic (L : ℂ) :
    ∃ E_rem : ℂ → ℂ, Differentiable ℂ E_rem ∧
      ∀ z : ℂ, Complex.exp (z * L) =
        (∑ j ∈ range 3, (L ^ j / (j.factorial : ℂ)) * z ^ j) + z ^ 3 * E_rem z := by
  let F₀ (z : ℂ) : ℂ := Complex.exp (z * L) - ∑ j ∈ range 3, (L ^ j / (j.factorial : ℂ)) * z ^ j
  have hF0_diff : Differentiable ℂ F₀ := by
    refine ((differentiable_id.mul_const L).cexp).sub ?_
    intro z; refine DifferentiableAt.fun_sum fun j _ => (differentiableAt_id.pow j).const_mul _
  have hF0_zero : F₀ 0 = 0 := by
    dsimp only [F₀]
    rw [zero_mul, Complex.exp_zero, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num [Nat.factorial]
  have hFE_bound : ∀ {z : ℂ}, ‖z‖ < 1 → ‖F₀ z‖ ≤ (‖L‖ ^ 3 * Real.exp ‖L‖) * ‖z‖ ^ 3 := by
    intro z hz1
    have hsum_eq : (∑ j ∈ range 3, (z * L) ^ j / (j.factorial : ℂ)) =
        ∑ j ∈ range 3, (L ^ j / (j.factorial : ℂ)) * z ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_; rw [mul_pow]; ring
    have hexp := Complex.norm_exp_sub_sum_le_norm_mul_exp (z * L) 3
    rw [hsum_eq] at hexp
    change ‖F₀ z‖ ≤ _ at hexp
    refine hexp.trans ?_
    rw [norm_mul, mul_pow]
    have hexp_le : Real.exp (‖z‖ * ‖L‖) ≤ Real.exp ‖L‖ :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg L) hz1.le)
    calc (‖z‖ ^ 3 * ‖L‖ ^ 3) * Real.exp (‖z‖ * ‖L‖)
        ≤ (‖z‖ ^ 3 * ‖L‖ ^ 3) * Real.exp ‖L‖ :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (‖L‖ ^ 3 * Real.exp ‖L‖) * ‖z‖ ^ 3 := by ring
  let dslope_entire : ∀ {g : ℂ → ℂ}, Differentiable ℂ g → Differentiable ℂ (dslope g 0) :=
    fun hg => differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hg.differentiableOn)
  let F₁ : ℂ → ℂ := dslope F₀ 0
  have hF1_diff : Differentiable ℂ F₁ := dslope_entire hF0_diff
  have hF0_eq : ∀ z : ℂ, F₀ z = z * F₁ z := by
    intro z
    have h := sub_smul_dslope F₀ 0 z
    simp only [sub_zero, smul_eq_mul, hF0_zero] at h
    exact h.symm
  have hball : {z : ℂ | ‖z‖ < 1} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
  have hnorm_tend : Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds).trans (by simp)
  let K_bd : ℝ := ‖L‖ ^ 3 * Real.exp ‖L‖
  have hF1_zero : F₁ 0 = 0 := by
    have ht1 : Tendsto F₁ (𝓝[≠] 0) (𝓝 (F₁ 0)) :=
      hF1_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht0 : Tendsto F₁ (𝓝[≠] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hup : Tendsto (fun z : ℂ => K_bd * ‖z‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (hnorm_tend.pow 2).const_mul K_bd
      refine squeeze_zero_norm' ?_ hup
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hball] with z hzne hz1
      rw [norm_norm]
      have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hzne
      have hbd := hFE_bound hz1
      rw [hF0_eq z, norm_mul] at hbd
      exact le_of_mul_le_mul_left (by linarith [show K_bd * ‖z‖ ^ 3 = ‖z‖ * (K_bd * ‖z‖ ^ 2) by ring]) hzp
    exact tendsto_nhds_unique ht1 ht0
  let F₂ : ℂ → ℂ := dslope F₁ 0
  have hF2_diff : Differentiable ℂ F₂ := dslope_entire hF1_diff
  have hF1_eq : ∀ z : ℂ, F₁ z = z * F₂ z := by
    intro z
    have h := sub_smul_dslope F₁ 0 z
    simp only [sub_zero, smul_eq_mul, hF1_zero] at h
    exact h.symm
  have hF2_zero : F₂ 0 = 0 := by
    have ht1 : Tendsto F₂ (𝓝[≠] 0) (𝓝 (F₂ 0)) :=
      hF2_diff.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht0 : Tendsto F₂ (𝓝[≠] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hup : Tendsto (fun z : ℂ => K_bd * ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
        simpa using hnorm_tend.const_mul K_bd
      refine squeeze_zero_norm' ?_ hup
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hball] with z hzne hz1
      rw [norm_norm]
      have hzp : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hzne) 2
      have hbd := hFE_bound hz1
      rw [hF0_eq z, hF1_eq z, ← mul_assoc, ← sq, norm_mul, norm_pow] at hbd
      exact le_of_mul_le_mul_left (by linarith [show K_bd * ‖z‖ ^ 3 = ‖z‖ ^ 2 * (K_bd * ‖z‖) by ring]) hzp
    exact tendsto_nhds_unique ht1 ht0
  let E_rem : ℂ → ℂ := dslope F₂ 0
  refine ⟨E_rem, dslope_entire hF2_diff, fun z => ?_⟩
  have h2 := sub_smul_dslope F₂ 0 z
  simp only [sub_zero, smul_eq_mul, hF2_zero] at h2
  have htot : F₀ z = z ^ 3 * E_rem z := by
    rw [hF0_eq z, hF1_eq z, ← h2]; ring
  dsimp only [F₀] at htot
  linear_combination htot

private lemma perron_two_fold_kernel_sw {y σ : ℝ} (hy : 0 < y) (hσ : 0 < σ) :
    (∫ t : ℝ, ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
        (((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3)) =
      (2 * Real.pi : ℂ) *
        ((if 1 ≤ y then (1 / 2 : ℝ) * (Real.log y) ^ 2 else 0 : ℝ) : ℂ) := by
  set u : ℝ := Real.log y
  let g (z : ℂ) : ℂ := Complex.exp (z * (u : ℂ)) / z ^ 3
  have hrew : (fun t : ℝ => ((y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) /
      (((σ : ℂ) + (t : ℂ) * Complex.I) ^ 3)) =
      fun t : ℝ => g ((σ : ℂ) + (t : ℂ) * Complex.I) := by
    funext t; dsimp only [g, u]; rw [ofReal_cpow_eq_exp_sw hy]
  rw [hrew]
  let C_int : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ))
  by_cases hy1 : y ≤ 1
  · have hu_le : u ≤ 0 := Real.log_nonpos hy.le hy1
    have hrhs0 : (if 1 ≤ y then (1 / 2 : ℝ) * (Real.log y) ^ 2 else 0 : ℝ) = 0 := by
      split_ifs with h1y
      · have hy_eq : y = 1 := le_antisymm hy1 h1y; simp [hy_eq]
      · rfl
    rw [hrhs0, Complex.ofReal_zero, mul_zero]
    let U : Set ℂ := {z : ℂ | σ / 2 < z.re}
    have hg_diff : DifferentiableOn ℂ g U := by
      refine (((differentiable_id.mul_const (u : ℂ)).cexp).differentiableOn).div
        (differentiable_id.pow 3).differentiableOn fun z hz => pow_ne_zero 3 fun h0 => ?_
      change σ / 2 < z.re at hz; rw [h0, Complex.zero_re] at hz; linarith
    have hshift_eq : ∀ {R : ℝ}, max (σ + 1) 1 ≤ R →
        (∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I)) =
          ∫ t : ℝ, g ((R : ℂ) + (t : ℂ) * Complex.I) := by
      intro R hR_max
      have hσR : σ < R := by linarith [le_max_left (σ + 1) 1]
      have h1R : 1 ≤ R := (le_max_right (σ + 1) 1).trans hR_max
      have hc1 : σ < (σ + R) / 2 := by linarith
      have hc2 : (σ + R) / 2 < R := by linarith
      have hsub : ∀ T : ℝ, 0 ≤ T → uIcc σ R ×ℂ uIcc (-T) T ⊆ U := by
        intro T _ z hz
        have hre : z.re ∈ Icc σ R := by have := hz.1; rwa [uIcc_of_le hσR.le] at this
        change σ / 2 < z.re; linarith [hre.1]
      have hzero := shifted_line_laurent_integral_sw hc1 hc2 hsub
        (M := g) (R_hol := g) (n := 1) le_rfl (fun _ => (0 : ℂ)) hg_diff
        (fun {_} _ _ => by simp)
        (integrable_exp_div_cube_line_sw hσ.ne' u)
        (integrable_exp_div_cube_line_sw (zero_lt_one.trans_le h1R).ne' u)
        (by simpa [g] using tendsto_horiz_exp_div_cube_sw σ R u 1 (by norm_num))
        (by simpa [g] using tendsto_horiz_exp_div_cube_sw σ R u (-1) (by norm_num))
      simp only [mul_zero, sub_eq_zero] at hzero
      exact hzero.symm
    have htend0 : Tendsto (fun R : ℝ => ∫ t : ℝ, g ((R : ℂ) + (t : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hupper : Tendsto (fun R : ℝ => (4 / R) * C_int) atTop (𝓝 0) := by
        simpa [id] using (tendsto_const_nhds.div_atTop tendsto_id).mul_const C_int
      refine squeeze_zero_norm' ?_ hupper
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R h1R
      rw [norm_norm]
      have hR_pos : 0 < R := zero_lt_one.trans_le h1R
      exact norm_integral_exp_div_cube_le_sw h1R (abs_of_pos hR_pos)
        (mul_nonpos_of_nonneg_of_nonpos hR_pos.le hu_le)
    have htend_const : Tendsto (fun R : ℝ => ∫ t : ℝ, g ((R : ℂ) + (t : ℂ) * Complex.I))
        atTop (𝓝 (∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max (σ + 1) 1)] with R hR
      exact hshift_eq hR
    exact tendsto_nhds_unique htend_const htend0
  · have hy_gt : 1 < y := not_le.mp hy1
    rw [ite_eq_left hy_gt.le]
    obtain ⟨E_rem, hE_diff, hE_eq⟩ := exp_cubic_rem_holomorphic (u : ℂ)
    let d (k : ℕ) : ℂ := (u : ℂ) ^ k / (k.factorial : ℂ)
    have hd2 : d 2 = (((1 / 2 : ℝ) * (Real.log y) ^ 2 : ℝ) : ℂ) := by
      dsimp only [d, u]; norm_num [Nat.factorial]; ring
    have hg_laur : ∀ {z : ℂ}, z ∈ (Set.univ : Set ℂ) → z ≠ ((0 : ℝ) : ℂ) →
        g z = (∑ k ∈ range 3, d k * ((z - ((0 : ℝ) : ℂ)) ^ (3 - k))⁻¹) + E_rem z := by
      intro z _ hz0
      have hz : z ≠ 0 := by simpa using hz0
      have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz
      have hexp := hE_eq z
      simp only [Complex.ofReal_zero, sub_zero]
      dsimp only [g, d]
      rw [hexp, add_div, mul_div_cancel_left₀ _ hz3, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hle : k ≤ 3 := (mem_range.mp hk).le
      have hpow_split : z ^ 3 = z ^ k * z ^ (3 - k) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      have hzk : z ^ k ≠ 0 := pow_ne_zero k hz
      have hz3k : z ^ (3 - k) ≠ 0 := pow_ne_zero (3 - k) hz
      rw [hpow_split, mul_div_assoc]; congr 1; field_simp [hzk, hz3k]
    have hshift_L : ∀ {R : ℝ}, 1 ≤ R →
        (∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t : ℝ, g (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
          (2 * Real.pi : ℂ) * (((1 / 2 : ℝ) * (Real.log y) ^ 2 : ℝ) : ℂ) := by
      intro R h1R
      have hR_neg : -R < (0 : ℝ) := by linarith
      have h := shifted_line_laurent_integral_sw hR_neg hσ
        (U := Set.univ) (fun _ _ => Set.subset_univ _)
        (M := g) (R_hol := E_rem) (n := 3) (by norm_num) d
        hE_diff.differentiableOn hg_laur
        (integrable_exp_div_cube_line_sw (by linarith : (-R : ℝ) ≠ 0) u)
        (integrable_exp_div_cube_line_sw hσ.ne' u)
        (by simpa [g] using tendsto_horiz_exp_div_cube_sw (-R) σ u 1 (by norm_num))
        (by simpa [g] using tendsto_horiz_exp_div_cube_sw (-R) σ u (-1) (by norm_num))
      rwa [show (3 : ℕ) - 1 = 2 by rfl, hd2] at h
    have htendL : Tendsto (fun R : ℝ => ∫ t : ℝ, g (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hupper : Tendsto (fun R : ℝ => (4 / R) * C_int) atTop (𝓝 0) := by
        simpa [id] using (tendsto_const_nhds.div_atTop tendsto_id).mul_const C_int
      refine squeeze_zero_norm' ?_ hupper
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R h1R
      rw [norm_norm]
      have hR_pos : 0 < R := zero_lt_one.trans_le h1R
      have habs : |-R| = R := by rw [abs_neg, abs_of_pos hR_pos]
      have hu_pos : 0 < u := Real.log_pos hy_gt
      exact norm_integral_exp_div_cube_le_sw h1R habs (by nlinarith)
    have htend_diff : Tendsto
        (fun R : ℝ => (∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t : ℝ, g (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
        atTop (𝓝 ((∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I)) - 0)) :=
      tendsto_const_nhds.sub htendL
    have htend_val : Tendsto
        (fun R : ℝ => (∫ t : ℝ, g ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          (∫ t : ℝ, g (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)))
        atTop (𝓝 ((2 * Real.pi : ℂ) * (((1 / 2 : ℝ) * (Real.log y) ^ 2 : ℝ) : ℂ))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R h1R
      exact (hshift_L h1R).symm
    simpa only [sub_zero] using tendsto_nhds_unique htend_diff htend_val

private def smoothedWeightSum (w : ℕ → ℝ) (X : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, w m * ((1 / 2 : ℝ) * (Real.log (X / (m : ℝ))) ^ 2)

private lemma perron_smoothed_sum_sw {w : ℕ → ℝ} (hw_nn : ∀ m, 0 ≤ w m)
    {σ_1 : ℝ} (hσ1_ge1 : 1 ≤ σ_1)
    (hw_sum : Summable (fun m : ℕ => if m = 0 then (0 : ℝ) else w m * (m : ℝ) ^ (-σ_1)))
    {Z : ℂ → ℂ}
    (hZ : ∀ {s : ℂ}, σ_1 ≤ s.re →
      Z s = ∑' m : ℕ, if m = 0 then 0 else (w m : ℂ) * (m : ℂ) ^ (-s))
    {X : ℝ} (hX : 0 < X) :
    (∫ t : ℝ, Z ((σ_1 : ℂ) + (t : ℂ) * Complex.I) *
        (((X : ℂ) ^ ((σ_1 : ℂ) + (t : ℂ) * Complex.I)) /
          (((σ_1 : ℂ) + (t : ℂ) * Complex.I) ^ 3))) =
      (2 * Real.pi : ℂ) * (smoothedWeightSum w X : ℂ) := by
  have hσ1_pos : 0 < σ_1 := zero_lt_one.trans_le hσ1_ge1
  let sL (t : ℝ) : ℂ := (σ_1 : ℂ) + (t : ℂ) * Complex.I
  let F (m : ℕ) (t : ℝ) : ℂ :=
    if m = 0 then 0
    else (w m : ℂ) * ((((X / (m : ℝ) : ℝ) : ℂ) ^ (sL t)) / ((sL t) ^ 3))
  have hterm_sum : ∀ t : ℝ,
      Summable (fun m : ℕ => if m = 0 then (0 : ℂ) else (w m : ℂ) * (m : ℂ) ^ (-(sL t))) := by
    intro t
    refine Summable.of_norm_bounded hw_sum fun m => ?_
    split_ifs with hm
    · simp
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn m),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hm)]
      have hre : (-(sL t)).re = -σ_1 := by dsimp only [sL]; simp
      rw [hre]
  have hint_eq : ∀ t : ℝ,
      Z (sL t) * (((X : ℂ) ^ (sL t)) / ((sL t) ^ 3)) = ∑' m : ℕ, F m t := by
    intro t
    have hre : σ_1 ≤ (sL t).re := by dsimp only [sL]; simp
    rw [hZ hre, ← tsum_mul_right]
    refine tsum_congr fun m => ?_
    dsimp only [F]
    split_ifs with hm
    · simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      rw [mul_assoc, mul_div_assoc', ← Complex.ofReal_natCast,
        ofReal_cpow_neg_mul_ofReal_cpow_sw hm_pos hX (sL t)]
  rw [funext hint_eq]
  have hF_int : ∀ m : ℕ, Integrable (F m) volume := by
    intro m
    dsimp only [F]
    split_ifs with hm
    · exact integrable_zero _ _ _
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hy : 0 < X / (m : ℝ) := div_pos hX hm_pos
      have hfn : (fun t : ℝ => (w m : ℂ) * ((((X / (m : ℝ) : ℝ) : ℂ) ^ (sL t)) / ((sL t) ^ 3))) =
          fun t : ℝ => (w m : ℂ) *
            (Complex.exp (((σ_1 : ℂ) + (t : ℂ) * Complex.I) *
              (Real.log (X / (m : ℝ)) : ℂ)) /
              ((σ_1 : ℂ) + (t : ℂ) * Complex.I) ^ 3) := by
        funext t; dsimp only [sL]; rw [ofReal_cpow_eq_exp_sw hy]
      rw [hfn]
      exact (integrable_exp_div_cube_line_sw hσ1_pos.ne' _).const_mul _
  have hF_sum : Summable (fun m : ℕ => ∫ t : ℝ, ‖F m t‖) := by
    let C_int : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(2 : ℝ))
    have hdom_t : Integrable (fun t : ℝ => (4 / σ_1) * (1 + |t|) ^ (-(2 : ℝ))) volume :=
      (integrable_one_add_abs_rpow_sw (by norm_num : (1 : ℝ) < 2)).const_mul (4 / σ_1)
    have hbase : Summable (fun m : ℕ =>
        (X ^ σ_1 * ((4 / σ_1) * C_int)) *
          (if m = 0 then (0 : ℝ) else w m * (m : ℝ) ^ (-σ_1))) :=
      hw_sum.mul_left _
    refine .of_nonneg_of_le (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
      (fun m => ?_) hbase
    dsimp only [F]
    split_ifs with hm
    · simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hy : 0 < X / (m : ℝ) := div_pos hX hm_pos
      let c_m : ℝ := X ^ σ_1 * (w m * (m : ℝ) ^ (-σ_1))
      have hcm_nn : 0 ≤ c_m :=
        mul_nonneg (Real.rpow_nonneg hX.le σ_1)
          (mul_nonneg (hw_nn m) (Real.rpow_nonneg hm_pos.le _))
      have hpt : ∀ t : ℝ,
          ‖(w m : ℂ) * ((((X / (m : ℝ) : ℝ) : ℂ) ^ (sL t)) / ((sL t) ^ 3))‖ ≤
            c_m * ((4 / σ_1) * (1 + |t|) ^ (-(2 : ℝ))) := by
        intro t
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn m),
          norm_div, norm_pow, norm_ofReal_cpow_line_sw hy σ_1 t,
          Real.div_rpow hX.le hm_pos.le σ_1]
        have hc_eq : w m * (X ^ σ_1 / (m : ℝ) ^ σ_1) = c_m := by
          dsimp only [c_m]
          rw [Real.rpow_neg hm_pos.le, div_eq_mul_inv]
          ring
        have h1t_pos : 0 < 1 + |t| := by linarith [abs_nonneg t]
        have hcube := norm_pm_add_mul_I_cube_ge_sw hσ1_ge1 σ_1 (abs_of_pos hσ1_pos) t
        have hrpow : (1 + |t|) ^ (-(2 : ℝ)) = ((1 + |t|) ^ 2)⁻¹ := by
          rw [Real.rpow_neg h1t_pos.le]; norm_cast
        have hsecond : (‖sL t‖ ^ 3)⁻¹ ≤ (4 / σ_1) * (1 + |t|) ^ (-(2 : ℝ)) := by
          rw [hrpow]
          have hden_pos : 0 < (σ_1 / 4) * (1 + |t|) ^ 2 := by positivity
          calc (‖sL t‖ ^ 3)⁻¹ = 1 / ‖(σ_1 : ℂ) + (t : ℂ) * Complex.I‖ ^ 3 := (one_div _).symm
            _ ≤ 1 / ((σ_1 / 4) * (1 + |t|) ^ 2) := div_le_div₀ zero_le_one le_rfl hden_pos hcube
            _ = (4 / σ_1) * ((1 + |t|) ^ 2)⁻¹ := by field_simp [hσ1_pos.ne', h1t_pos.ne']
        rw [div_eq_mul_inv, ← mul_assoc, hc_eq]
        exact mul_le_mul_of_nonneg_left hsecond hcm_nn
      have hint_m : Integrable
          (fun t : ℝ => (w m : ℂ) * ((((X / (m : ℝ) : ℝ) : ℂ) ^ (sL t)) / ((sL t) ^ 3)))
          volume := by
        simpa only [F, ite_eq_right hm] using hF_int m
      calc (∫ t : ℝ, ‖(w m : ℂ) * ((((X / (m : ℝ) : ℝ) : ℂ) ^ (sL t)) / ((sL t) ^ 3))‖)
          ≤ ∫ t : ℝ, c_m * ((4 / σ_1) * (1 + |t|) ^ (-(2 : ℝ))) :=
            MeasureTheory.integral_mono hint_m.norm (hdom_t.const_mul c_m) hpt
        _ = (X ^ σ_1 * ((4 / σ_1) * C_int)) * (w m * (m : ℝ) ^ (-σ_1)) := by
            rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
            dsimp only [c_m, C_int]; ring
  rw [(MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum).tsum_eq.symm]
  have hout : ∀ m ∉ Finset.Icc 1 ⌊X⌋₊, (∫ t : ℝ, F m t) = 0 := by
    intro m hm_not
    by_cases hm0 : m = 0
    · subst hm0; simp [F]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hgt_floor : ⌊X⌋₊ < m := by
        by_contra hle; exact hm_not (Finset.mem_Icc.mpr ⟨hm1, not_lt.mp hle⟩)
      have hgt_X : X < (m : ℝ) := Nat.lt_of_floor_lt hgt_floor
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hnot1 : ¬ (1 ≤ X / (m : ℝ)) := by rw [one_le_div hm_pos]; linarith
      have hfn : F m = fun t : ℝ =>
          (w m : ℂ) * ((((X / (m : ℝ) : ℝ) : ℂ) ^ (sL t)) / ((sL t) ^ 3)) := by
        funext t; simp [F, hm0]
      rw [hfn, MeasureTheory.integral_const_mul]
      have hker := perron_two_fold_kernel_sw (div_pos hX hm_pos) hσ1_pos
      simpa only [sL, ite_eq_right hnot1, Complex.ofReal_zero, mul_zero] using
        congrArg ((w m : ℂ) * ·) hker
  rw [tsum_eq_sum hout]
  unfold smoothedWeightSum
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨hm1, hm_le⟩ := Finset.mem_Icc.mp hm
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hle_X : (m : ℝ) ≤ X := (Nat.le_floor_iff hX.le).mp hm_le
  have h1 : 1 ≤ X / (m : ℝ) := (one_le_div hm_pos).mpr hle_X
  have hfn : F m = fun t : ℝ =>
      (w m : ℂ) * ((((X / (m : ℝ) : ℝ) : ℂ) ^ (sL t)) / ((sL t) ^ 3)) := by
    funext t; simp [F, hm0]
  rw [hfn, MeasureTheory.integral_const_mul]
  have hker := perron_two_fold_kernel_sw (div_pos hX hm_pos) hσ1_pos
  rw [show (∫ t : ℝ, (((X / (m : ℝ) : ℝ) : ℂ) ^ sL t) / (sL t) ^ 3) =
      (2 * Real.pi : ℂ) * (((1 / 2 : ℝ) * (Real.log (X / (m : ℝ))) ^ 2 : ℝ) : ℂ) by
    simpa only [sL, ite_eq_left h1] using hker]
  push_cast; ring

private def psiKernelSW (u : ℝ) : ℝ :=
  if 0 ≤ u then (1 / 2 : ℝ) * u ^ 2 else 0

private lemma psiKernelSW_second_diff_lower {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    (psiKernelSW u - 2 * psiKernelSW (u - τ) + psiKernelSW (u - 2 * τ)) / τ ^ 2 ≤
      if 0 ≤ u then (1 : ℝ) else 0 := by
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  by_cases h0 : 0 ≤ u
  · rw [ite_eq_left h0, div_le_one hτ2]
    by_cases h1 : τ ≤ u
    · by_cases h2 : 2 * τ ≤ u
      · unfold psiKernelSW
        rw [ite_eq_left h0, ite_eq_left (by linarith), ite_eq_left (by linarith)]; nlinarith
      · unfold psiKernelSW
        rw [ite_eq_left h0, ite_eq_left (by linarith), ite_eq_right (by linarith)]
        nlinarith [sq_nonneg (2 * τ - u)]
    · unfold psiKernelSW
      rw [ite_eq_left h0, ite_eq_right (by linarith), ite_eq_right (by linarith)]; nlinarith
  · rw [ite_eq_right h0]
    unfold psiKernelSW
    rw [ite_eq_right h0, ite_eq_right (by linarith), ite_eq_right (by linarith)]; norm_num

private lemma psiKernelSW_second_diff_upper {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    (if 0 ≤ u then (1 : ℝ) else 0) ≤
      (psiKernelSW (u + 2 * τ) - 2 * psiKernelSW (u + τ) + psiKernelSW u) / τ ^ 2 := by
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  by_cases h0 : 0 ≤ u
  · rw [ite_eq_left h0, one_le_div hτ2]
    unfold psiKernelSW
    rw [ite_eq_left (by linarith), ite_eq_left (by linarith), ite_eq_left h0]; nlinarith
  · rw [ite_eq_right h0]
    refine div_nonneg ?_ hτ2.le
    by_cases h1 : 0 ≤ u + τ
    · unfold psiKernelSW
      rw [ite_eq_left (by linarith), ite_eq_left h1, ite_eq_right h0]; nlinarith [sq_nonneg u]
    · by_cases h2 : 0 ≤ u + 2 * τ
      · unfold psiKernelSW
        rw [ite_eq_left h2, ite_eq_right h1, ite_eq_right h0]; nlinarith [sq_nonneg (u + 2 * τ)]
      · unfold psiKernelSW
        rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h0]; norm_num

private lemma smoothedWeightSum_second_diff_sandwich {w : ℕ → ℝ} (hw_nn : ∀ m, 0 ≤ w m)
    {B τ : ℝ} (hB : 0 < B) (hτ : 0 < τ) :
    (smoothedWeightSum w B -
        2 * smoothedWeightSum w (B * Real.exp (-τ)) +
        smoothedWeightSum w (B * Real.exp (-2 * τ))) / τ ^ 2 ≤
      (∑ m ∈ Finset.Icc 1 ⌊B⌋₊, w m) ∧
    (∑ m ∈ Finset.Icc 1 ⌊B⌋₊, w m) ≤
      (smoothedWeightSum w (B * Real.exp (2 * τ)) -
        2 * smoothedWeightSum w (B * Real.exp τ) +
        smoothedWeightSum w B) / τ ^ 2 := by
  set N_max : ℕ := ⌊B * Real.exp (2 * τ)⌋₊
  have hsm_eq : ∀ {c : ℝ}, c ≤ 2 * τ →
      smoothedWeightSum w (B * Real.exp c) =
        ∑ m ∈ Finset.Icc 1 N_max,
          w m * psiKernelSW (Real.log B + c - Real.log (m : ℝ)) := by
    intro c hc
    set X : ℝ := B * Real.exp c
    have hX_pos : 0 < X := mul_pos hB (Real.exp_pos c)
    have hlogX : Real.log X = Real.log B + c := by
      dsimp only [X]; rw [Real.log_mul hB.ne' (Real.exp_pos c).ne', Real.log_exp]
    have hsub : Finset.Icc 1 ⌊X⌋₊ ⊆ Finset.Icc 1 N_max :=
      Finset.Icc_subset_Icc_right
        (Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc) hB.le))
    unfold smoothedWeightSum
    have hcongr : (∑ m ∈ Finset.Icc 1 ⌊X⌋₊, w m * ((1 / 2 : ℝ) * (Real.log (X / (m : ℝ))) ^ 2)) =
        ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, w m * psiKernelSW (Real.log B + c - Real.log (m : ℝ)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨hm1, hm_le⟩ := Finset.mem_Icc.mp hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hleX : (m : ℝ) ≤ X := (Nat.le_floor_iff hX_pos.le).mp hm_le
      have hlog_le : Real.log (m : ℝ) ≤ Real.log B + c := by
        rw [← hlogX]; exact Real.log_le_log hm_pos hleX
      unfold psiKernelSW
      rw [ite_eq_left (sub_nonneg.mpr hlog_le), Real.log_div hX_pos.ne' hm_pos.ne', hlogX]
    rw [hcongr]
    refine Finset.sum_subset hsub fun m hmM hmX => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmM).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hgt : ⌊X⌋₊ < m := by
      by_contra hle; exact hmX (Finset.mem_Icc.mpr ⟨hm1, not_lt.mp hle⟩)
    have hX_lt : X < (m : ℝ) := Nat.lt_of_floor_lt hgt
    have hlog_gt : Real.log B + c < Real.log (m : ℝ) := by
      rw [← hlogX]; exact Real.log_lt_log hX_pos hX_lt
    unfold psiKernelSW
    rw [ite_eq_right (by linarith), mul_zero]
  have hcnt_eq : (∑ m ∈ Finset.Icc 1 ⌊B⌋₊, w m) =
      ∑ m ∈ Finset.Icc 1 N_max,
        w m * (if 0 ≤ Real.log B - Real.log (m : ℝ) then (1 : ℝ) else 0) := by
    have hsub : Finset.Icc 1 ⌊B⌋₊ ⊆ Finset.Icc 1 N_max :=
      Finset.Icc_subset_Icc_right
        (Nat.floor_mono (le_mul_of_one_le_right hB.le (Real.one_le_exp (by linarith))))
    have hcongr : (∑ m ∈ Finset.Icc 1 ⌊B⌋₊, w m) =
        ∑ m ∈ Finset.Icc 1 ⌊B⌋₊,
          w m * (if 0 ≤ Real.log B - Real.log (m : ℝ) then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨hm1, hm_le⟩ := Finset.mem_Icc.mp hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hlog_le : Real.log (m : ℝ) ≤ Real.log B :=
        Real.log_le_log hm_pos ((Nat.le_floor_iff hB.le).mp hm_le)
      rw [ite_eq_left (sub_nonneg.mpr hlog_le), mul_one]
    rw [hcongr]
    refine Finset.sum_subset hsub fun m hmM hmB => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmM).1
    have hgt : ⌊B⌋₊ < m := by
      by_contra hle; exact hmB (Finset.mem_Icc.mpr ⟨hm1, not_lt.mp hle⟩)
    have hlog_gt : Real.log B < Real.log (m : ℝ) := Real.log_lt_log hB (Nat.lt_of_floor_lt hgt)
    rw [ite_eq_right (by linarith), mul_zero]
  have hsm_0 : smoothedWeightSum w B =
      ∑ m ∈ Finset.Icc 1 N_max, w m * psiKernelSW (Real.log B - Real.log (m : ℝ)) := by
    have h := hsm_eq (c := 0) (by linarith : (0 : ℝ) ≤ 2 * τ)
    simpa only [Real.exp_zero, mul_one, add_zero] using h
  rw [hcnt_eq, hsm_0,
    hsm_eq (c := -τ) (by linarith),
    hsm_eq (c := -2 * τ) (by linarith),
    hsm_eq (c := τ) (by linarith),
    hsm_eq (c := 2 * τ) le_rfl]
  constructor
  · have hlhs :
        ((∑ m ∈ Finset.Icc 1 N_max, w m * psiKernelSW (Real.log B - Real.log (m : ℝ))) -
          2 * (∑ m ∈ Finset.Icc 1 N_max, w m * psiKernelSW (Real.log B + -τ - Real.log (m : ℝ))) +
          (∑ m ∈ Finset.Icc 1 N_max, w m * psiKernelSW (Real.log B + -2 * τ - Real.log (m : ℝ)))) /
          τ ^ 2 =
        ∑ m ∈ Finset.Icc 1 N_max,
          w m * ((psiKernelSW (Real.log B - Real.log (m : ℝ)) -
            2 * psiKernelSW (Real.log B - Real.log (m : ℝ) - τ) +
            psiKernelSW (Real.log B - Real.log (m : ℝ) - 2 * τ)) / τ ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h1 : Real.log B + -τ - Real.log (m : ℝ) = Real.log B - Real.log (m : ℝ) - τ := by ring
      have h2 : Real.log B + -2 * τ - Real.log (m : ℝ) =
          Real.log B - Real.log (m : ℝ) - 2 * τ := by ring
      rw [h1, h2]; ring
    rw [hlhs]
    exact Finset.sum_le_sum fun m _ =>
      mul_le_mul_of_nonneg_left (psiKernelSW_second_diff_lower hτ _) (hw_nn m)
  · have hrhs :
        ((∑ m ∈ Finset.Icc 1 N_max, w m * psiKernelSW (Real.log B + 2 * τ - Real.log (m : ℝ))) -
          2 * (∑ m ∈ Finset.Icc 1 N_max, w m * psiKernelSW (Real.log B + τ - Real.log (m : ℝ))) +
          (∑ m ∈ Finset.Icc 1 N_max, w m * psiKernelSW (Real.log B - Real.log (m : ℝ)))) /
          τ ^ 2 =
        ∑ m ∈ Finset.Icc 1 N_max,
          w m * ((psiKernelSW (Real.log B - Real.log (m : ℝ) + 2 * τ) -
            2 * psiKernelSW (Real.log B - Real.log (m : ℝ) + τ) +
            psiKernelSW (Real.log B - Real.log (m : ℝ))) / τ ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h1 : Real.log B + 2 * τ - Real.log (m : ℝ) =
          Real.log B - Real.log (m : ℝ) + 2 * τ := by ring
      have h2 : Real.log B + τ - Real.log (m : ℝ) =
          Real.log B - Real.log (m : ℝ) + τ := by ring
      rw [h1, h2]; ring
    rw [hrhs]
    exact Finset.sum_le_sum fun m _ =>
      mul_le_mul_of_nonneg_left (psiKernelSW_second_diff_upper hτ _) (hw_nn m)

private lemma exp_second_diff_bounds {τ : ℝ} (hτ0 : 0 < τ) (hτ8 : τ ≤ 1 / 8) :
    |((Real.exp (2 * τ) - 2 * Real.exp τ + 1) / τ ^ 2) - 1| ≤ 5 * τ ∧
      |((1 - 2 * Real.exp (-τ) + Real.exp (-2 * τ)) / τ ^ 2) - 1| ≤ 5 * τ := by
  have hτ_ne : τ ≠ 0 := hτ0.ne'
  have hτ2_ne : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ_ne
  have he2 : Real.exp (2 * τ) = (Real.exp τ) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hem2 : Real.exp (-2 * τ) = (Real.exp (-τ)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h1mτ_pos : 0 < 1 - τ := by linarith
  have hexp_lo : 1 + τ ≤ Real.exp τ := by linarith [Real.add_one_le_exp τ]
  have hexpm_lo : 1 - τ ≤ Real.exp (-τ) := by linarith [Real.add_one_le_exp (-τ)]
  have hexp_hi : Real.exp τ ≤ 1 + τ + 2 * τ ^ 2 := by
    have hinv : Real.exp τ = (Real.exp (-τ))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hinv]
    have h1 : (Real.exp (-τ))⁻¹ ≤ (1 - τ)⁻¹ := inv_anti₀ h1mτ_pos hexpm_lo
    have h2 : (1 - τ)⁻¹ ≤ 1 + τ + 2 * τ ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ h1mτ_pos]
      nlinarith
    exact h1.trans h2
  constructor
  · have hsq_eq : (Real.exp (2 * τ) - 2 * Real.exp τ + 1) / τ ^ 2 =
        ((Real.exp τ - 1) / τ) ^ 2 := by
      rw [he2]; field_simp [hτ_ne]; ring
    rw [hsq_eq]
    set q : ℝ := (Real.exp τ - 1) / τ
    have hq_lo : 1 ≤ q := by dsimp only [q]; rw [one_le_div hτ0]; linarith
    have hq_hi : q ≤ 1 + 2 * τ := by
      dsimp only [q]; rw [div_le_iff₀ hτ0]; nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  · have hsq_eq : (1 - 2 * Real.exp (-τ) + Real.exp (-2 * τ)) / τ ^ 2 =
        ((1 - Real.exp (-τ)) / τ) ^ 2 := by
      rw [hem2]; field_simp [hτ_ne]; ring
    rw [hsq_eq]
    set q : ℝ := (1 - Real.exp (-τ)) / τ
    have hq_hi : q ≤ 1 := by dsimp only [q]; rw [div_le_one hτ0]; linarith
    have hexpm_hi : Real.exp (-τ) ≤ 1 - τ + τ ^ 2 := by
      have hprod : (1 + τ) * Real.exp (-τ) ≤ 1 := by
        calc (1 + τ) * Real.exp (-τ)
            ≤ Real.exp τ * Real.exp (-τ) :=
              mul_le_mul_of_nonneg_right hexp_lo (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h1pτ : 0 < 1 + τ := by linarith
      have hdiv : Real.exp (-τ) ≤ 1 / (1 + τ) :=
        (le_div_iff₀ h1pτ).mpr (by linarith)
      have hrat : 1 / (1 + τ) ≤ 1 - τ + τ ^ 2 := by
        rw [div_le_iff₀ h1pτ]; nlinarith
      exact hdiv.trans hrat
    have hq_lo : 1 - τ ≤ q := by
      dsimp only [q]; rw [le_div_iff₀ hτ0]; nlinarith
    rw [abs_le]
    constructor <;> nlinarith

private lemma general_simple_pole_sum_asymptotic
    {w : ℕ → ℝ} (hw_nn : ∀ m, 0 ≤ w m)
    (hw_sum : Summable (fun m : ℕ => if m = 0 then (0 : ℝ) else w m * (m : ℝ) ^ (-(21 / 20 : ℝ))))
    {H : ℂ → ℂ} (hH_diff : DifferentiableOn ℂ H {s : ℂ | (4 / 5 : ℝ) < s.re})
    {C_H : ℝ} (hCH_pos : 0 < C_H)
    (hH_bound : ∀ {s : ℂ}, (4 / 5 : ℝ) < s.re → s.re ≤ 21 / 20 →
      ‖H s‖ ≤ C_H * (2 + |s.im|) ^ (3 / 2 : ℝ))
    {κ : ℝ} (hH1 : H 1 = (κ : ℂ))
    (hZ : ∀ {s : ℂ}, (21 / 20 : ℝ) ≤ s.re →
      (∑' m : ℕ, if m = 0 then 0 else (w m : ℂ) * (m : ℂ) ^ (-s)) = H s / (s - 1)) :
    ∃ C_w : ℝ, 0 < C_w ∧ ∀ M : ℕ,
      |(∑ m ∈ Finset.Icc 1 M, w m) - κ * (M : ℝ)| ≤
        C_w * ((M : ℝ) ^ (59 / 60 : ℝ) + 1) := by
  let U_0 : Set ℂ := {s : ℂ | (4 / 5 : ℝ) < s.re}
  have hU0_open : IsOpen U_0 := isOpen_lt continuous_const Complex.continuous_re
  have h1_mem : (1 : ℂ) ∈ U_0 := by change (4 / 5 : ℝ) < (1 : ℂ).re; simp; norm_num
  set σ_0 : ℝ := 19 / 20
  set σ_1 : ℝ := 21 / 20
  let I_32 : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(3 / 2 : ℝ))
  have hdom_32 : Integrable (fun t : ℝ => (1 + |t|) ^ (-(3 / 2 : ℝ))) volume :=
    integrable_one_add_abs_rpow_sw (by norm_num : (1 : ℝ) < 3 / 2)
  have hI32_nn : 0 ≤ I_32 := MeasureTheory.integral_nonneg fun t => by positivity
  let C_2 : ℝ := (6000 * C_H * (I_32 + 1)) / (2 * Real.pi)
  have hC2_pos : 0 < C_2 := by
    dsimp only [C_2]; exact div_pos (by positivity) (mul_pos zero_lt_two Real.pi_pos)
  -- Step 1: Shifted-contour bound for smoothedWeightSum w X (X > 0)
  have hsm_bound : ∀ {X : ℝ}, 0 < X →
      |smoothedWeightSum w X - κ * X| ≤ C_2 * X ^ σ_0 := by
    intro X hX
    let L : ℝ := Real.log X
    let M_X (z : ℂ) : ℂ := (H z / (z - 1)) * ((X : ℂ) ^ z / z ^ 3)
    let G_X (z : ℂ) : ℂ := H z * (Complex.exp (z * (L : ℂ)) / z ^ 3)
    have hU0_ne0 : ∀ {z : ℂ}, z ∈ U_0 → z ≠ 0 := by
      intro z hz h0; change (4 / 5 : ℝ) < z.re at hz; rw [h0, Complex.zero_re] at hz; norm_num at hz
    have hGX_diff : DifferentiableOn ℂ G_X U_0 := by
      refine hH_diff.mul ?_
      exact (((differentiable_id.mul_const (L : ℂ)).cexp).differentiableOn).div
        (differentiable_id.pow 3).differentiableOn fun z hz => pow_ne_zero 3 (hU0_ne0 hz)
    have hGX_one : G_X 1 = ((κ * X : ℝ) : ℂ) := by
      dsimp only [G_X, L]
      rw [hH1, one_mul, one_pow, div_one, ← Complex.ofReal_exp, Real.exp_log hX,
        Complex.ofReal_mul]
    let R_hol : ℂ → ℂ := dslope G_X 1
    have hR_diff : DifferentiableOn ℂ R_hol U_0 :=
      (Complex.differentiableOn_dslope (hU0_open.mem_nhds h1_mem)).mpr hGX_diff
    let d : ℕ → ℂ := fun _ => ((κ * X : ℝ) : ℂ)
    have hM_laur : ∀ {z : ℂ}, z ∈ U_0 → z ≠ ((1 : ℝ) : ℂ) →
        M_X z = (∑ k ∈ range 1, d k * ((z - ((1 : ℝ) : ℂ)) ^ (1 - k))⁻¹) + R_hol z := by
      intro z hzU hz1
      have hz1' : z ≠ 1 := by simpa using hz1
      have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1'
      have hMX_eq : M_X z = G_X z / (z - 1) := by
        dsimp only [M_X, G_X, L]
        rw [ofReal_cpow_eq_exp_sw hX z, div_mul_eq_mul_div, mul_div_right_comm]
      have hds := sub_smul_dslope G_X 1 z
      simp only [smul_eq_mul] at hds
      change (z - 1) * R_hol z = G_X z - G_X 1 at hds
      have hGX_z : G_X z = ((κ * X : ℝ) : ℂ) + (z - 1) * R_hol z := by
        calc G_X z = G_X 1 + (G_X z - G_X 1) := by ring
          _ = ((κ * X : ℝ) : ℂ) + (z - 1) * R_hol z := by rw [← hds, hGX_one]
      rw [hMX_eq, hGX_z, add_div, mul_div_cancel_left₀ _ hsub_ne, Finset.sum_range_one]
      dsimp only [d]
      simp [div_eq_mul_inv]
    -- Pointwise bound on M_X z whenever 19/20 ≤ z.re ≤ 21/20 and 1/20 ≤ ‖z - 1‖
    have hMX_pt : ∀ {z : ℂ}, σ_0 ≤ z.re → z.re ≤ σ_1 → (1 / 20 : ℝ) ≤ ‖z - 1‖ →
        ‖M_X z‖ ≤ (5120 * C_H * X ^ z.re) * (1 + |z.im|) ^ (-(3 / 2 : ℝ)) := by
      intro z hz0 hz1 hdist
      have hzU : z ∈ U_0 := by change (4 / 5 : ℝ) < z.re; dsimp only [σ_0] at hz0; linarith
      have h1t_pos : 0 < 1 + |z.im| := by linarith [abs_nonneg z.im]
      have h2t_le : (2 + |z.im|) ^ (3 / 2 : ℝ) ≤ 4 * (1 + |z.im|) ^ (3 / 2 : ℝ) := by
        have hle : 2 + |z.im| ≤ 2 * (1 + |z.im|) := by linarith [abs_nonneg z.im]
        calc (2 + |z.im|) ^ (3 / 2 : ℝ)
            ≤ (2 * (1 + |z.im|)) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hle (by norm_num)
          _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (1 + |z.im|) ^ (3 / 2 : ℝ) :=
              Real.mul_rpow zero_le_two h1t_pos.le
          _ ≤ 4 * (1 + |z.im|) ^ (3 / 2 : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have h2_2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
              norm_num at h2_2; exact h2_2
      have hH_le : ‖H z‖ ≤ 4 * C_H * (1 + |z.im|) ^ (3 / 2 : ℝ) := by
        calc ‖H z‖ ≤ C_H * (2 + |z.im|) ^ (3 / 2 : ℝ) := hH_bound hzU hz1
          _ ≤ C_H * (4 * (1 + |z.im|) ^ (3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left h2t_le hCH_pos.le
          _ = 4 * C_H * (1 + |z.im|) ^ (3 / 2 : ℝ) := by ring
      have hinv_sub : (‖z - 1‖)⁻¹ ≤ 20 := by
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 20) hdist
        norm_num at this; exact this
      have hz_ge : (1 / 4 : ℝ) * (1 + |z.im|) ≤ ‖z‖ := by
        have h1 : z.re ≤ ‖z‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm z)
        have h2 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
        dsimp only [σ_0] at hz0; linarith
      have hz3_inv : (‖z ^ 3‖)⁻¹ ≤ 64 * (1 + |z.im|) ^ (-(3 : ℝ)) := by
        rw [norm_pow]
        have hcube : ((1 / 4 : ℝ) * (1 + |z.im|)) ^ 3 ≤ ‖z‖ ^ 3 :=
          pow_le_pow_left₀ (by positivity) hz_ge 3
        have hrpow : (1 + |z.im|) ^ (-(3 : ℝ)) = ((1 + |z.im|) ^ 3)⁻¹ := by
          rw [Real.rpow_neg h1t_pos.le]; norm_cast
        rw [hrpow]
        calc (‖z‖ ^ 3)⁻¹ ≤ (((1 / 4 : ℝ) * (1 + |z.im|)) ^ 3)⁻¹ :=
              inv_anti₀ (pow_pos (by positivity) 3) hcube
          _ = 64 * ((1 + |z.im|) ^ 3)⁻¹ := by rw [mul_pow, mul_inv]; norm_num
      have hXz : ‖(X : ℂ) ^ z‖ = X ^ z.re := by
        rw [ofReal_cpow_eq_exp_sw hX z, Complex.norm_exp, Real.rpow_def_of_pos hX]
        congr 1
        have : (z * (Real.log X : ℂ)).re = z.re * Real.log X := by simp
        rw [this, mul_comm]
      dsimp only [M_X]
      rw [norm_mul, norm_div, norm_div, hXz, div_eq_mul_inv, div_eq_mul_inv]
      calc (‖H z‖ * (‖z - 1‖)⁻¹) * (X ^ z.re * (‖z ^ 3‖)⁻¹)
          ≤ ((4 * C_H * (1 + |z.im|) ^ (3 / 2 : ℝ)) * 20) *
              (X ^ z.re * (64 * (1 + |z.im|) ^ (-(3 : ℝ)))) := by
            refine mul_le_mul (mul_le_mul hH_le hinv_sub (by positivity) (by positivity))
              (mul_le_mul_of_nonneg_left hz3_inv (Real.rpow_nonneg hX.le _))
              (by positivity) (by positivity)
        _ = (5120 * C_H * X ^ z.re) *
              ((1 + |z.im|) ^ (3 / 2 : ℝ) * (1 + |z.im|) ^ (-(3 : ℝ))) := by ring
        _ = (5120 * C_H * X ^ z.re) * (1 + |z.im|) ^ (-(3 / 2 : ℝ)) := by
            rw [← Real.rpow_add h1t_pos]; norm_num
    have hcont_line : ∀ {x : ℝ}, σ_0 ≤ x → x ≤ σ_1 → x ≠ 1 →
        Continuous (fun t : ℝ => M_X ((x : ℂ) + (t : ℂ) * Complex.I)) := by
      intro x hx0 _ hx1
      have hL_cont : Continuous (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hH_c : Continuous (fun t : ℝ => H ((x : ℂ) + (t : ℂ) * Complex.I)) := by
        refine hH_diff.continuousOn.comp_continuous hL_cont fun t => ?_
        change (4 / 5 : ℝ) < ((x : ℂ) + (t : ℂ) * Complex.I).re
        simp; dsimp only [σ_0] at hx0; linarith
      have hsub_ne : ∀ t : ℝ, (x : ℂ) + (t : ℂ) * Complex.I - 1 ≠ 0 := fun t h0 => by
        have := congrArg Complex.re h0; simp at this; exact hx1 (by linarith)
      have hXp_c : Continuous (fun t : ℝ => (X : ℂ) ^ ((x : ℂ) + (t : ℂ) * Complex.I)) := by
        have hfn : (fun t : ℝ => (X : ℂ) ^ ((x : ℂ) + (t : ℂ) * Complex.I)) =
            fun t : ℝ => Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (L : ℂ)) := by
          funext t; exact ofReal_cpow_eq_exp_sw hX _
        rw [hfn]; exact (hL_cont.mul continuous_const).cexp
      have hz3_ne : ∀ t : ℝ, ((x : ℂ) + (t : ℂ) * Complex.I) ^ 3 ≠ 0 := fun t h0 => by
        refine pow_ne_zero 3 (fun h => ?_) h0
        have := congrArg Complex.re h; simp at this; dsimp only [σ_0] at hx0; linarith
      exact (hH_c.div (hL_cont.sub continuous_const) hsub_ne).mul
        (hXp_c.div (hL_cont.pow 3) hz3_ne)
    have hint_0 : Integrable (fun t : ℝ => M_X ((σ_0 : ℂ) + (t : ℂ) * Complex.I)) volume := by
      refine (hdom_32.const_mul (5120 * C_H * X ^ σ_0)).mono'
        (hcont_line le_rfl (by dsimp [σ_0, σ_1]; norm_num)
          (by dsimp [σ_0]; norm_num)).aestronglyMeasurable
        (Eventually.of_forall fun t => ?_)
      have hdist : (1 / 20 : ℝ) ≤ ‖(σ_0 : ℂ) + (t : ℂ) * Complex.I - 1‖ := by
        have hre : |(((σ_0 : ℂ) + (t : ℂ) * Complex.I - 1).re)| = 1 / 20 := by
          simp [σ_0]; norm_num
        exact hre ▸ Complex.abs_re_le_norm _
      simpa using hMX_pt (z := (σ_0 : ℂ) + (t : ℂ) * Complex.I)
        (by simp) (by simp [σ_0, σ_1]; norm_num) hdist
    have hint_1 : Integrable (fun t : ℝ => M_X ((σ_1 : ℂ) + (t : ℂ) * Complex.I)) volume := by
      refine (hdom_32.const_mul (5120 * C_H * X ^ σ_1)).mono'
        (hcont_line (by dsimp [σ_0, σ_1]; norm_num) le_rfl
          (by dsimp [σ_1]; norm_num)).aestronglyMeasurable
        (Eventually.of_forall fun t => ?_)
      have hdist : (1 / 20 : ℝ) ≤ ‖(σ_1 : ℂ) + (t : ℂ) * Complex.I - 1‖ := by
        have hre : |(((σ_1 : ℂ) + (t : ℂ) * Complex.I - 1).re)| = 1 / 20 := by
          simp [σ_1]; norm_num
        exact hre ▸ Complex.abs_re_le_norm _
      simpa using hMX_pt (z := (σ_1 : ℂ) + (t : ℂ) * Complex.I)
        (by simp [σ_0, σ_1]; norm_num) (by simp) hdist
    have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
        Tendsto (fun T : ℝ =>
          ∫ x : ℝ in σ_0..σ_1, M_X ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))
          atTop (𝓝 0) := by
      intro sgn hsgn
      rw [tendsto_zero_iff_norm_tendsto_zero]
      let M_Xmax : ℝ := max (X ^ σ_0) (X ^ σ_1)
      have hup : Tendsto
          (fun T : ℝ => ((5120 * C_H * M_Xmax) * (1 + T) ^ (-(3 / 2 : ℝ))) * |σ_1 - σ_0|)
          atTop (𝓝 0) := by
        have hrp : Tendsto (fun T : ℝ => (1 + T) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
            (tendsto_const_nhds.add_atTop tendsto_id)
        simpa only [mul_zero, zero_mul] using
          (hrp.const_mul (5120 * C_H * M_Xmax)).mul_const |σ_1 - σ_0|
      refine squeeze_zero_norm' ?_ hup
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT1
      rw [norm_norm]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      have hx_mem : x ∈ Icc σ_0 σ_1 := by
        have hle : σ_0 ≤ σ_1 := by dsimp [σ_0, σ_1]; norm_num
        have := Set.uIoc_subset_uIcc hx; rwa [uIcc_of_le hle] at this
      have him : |(((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I).im)| = T := by
        simp [abs_mul, hsgn, abs_of_pos (zero_lt_one.trans_le hT1)]
      have hdist : (1 / 20 : ℝ) ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - 1‖ := by
        have him1 : |(((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - 1).im)| = T := by
          simp [abs_mul, hsgn, abs_of_pos (zero_lt_one.trans_le hT1)]
        calc (1 / 20 : ℝ) ≤ 1 := by norm_num
          _ ≤ T := hT1
          _ = |(((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - 1).im)| := him1.symm
          _ ≤ ‖(x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I - 1‖ := Complex.abs_im_le_norm _
      have hpt := hMX_pt (z := (x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)
        (by simp; exact hx_mem.1) (by simp; exact hx_mem.2) hdist
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, him] at hpt
      have hX_le : X ^ x ≤ M_Xmax := by
        rcases le_or_gt 1 X with h1X | hX1
        · exact (Real.rpow_le_rpow_of_exponent_le h1X hx_mem.2).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hX hX1.le hx_mem.1).trans (le_max_left _ _)
      exact hpt.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hX_le (by positivity)) (by positivity))
    have hsub_U0 : ∀ T : ℝ, 0 ≤ T → uIcc σ_0 σ_1 ×ℂ uIcc (-T) T ⊆ U_0 := by
      intro T _ z hz
      have hle : σ_0 ≤ σ_1 := by dsimp [σ_0, σ_1]; norm_num
      have hre : z.re ∈ Icc σ_0 σ_1 := by have := hz.1; rwa [uIcc_of_le hle] at this
      change (4 / 5 : ℝ) < z.re; dsimp [σ_0] at hre; linarith [hre.1]
    have hshift := shifted_line_laurent_integral_sw
      (a := σ_0) (b := σ_1) (c₀ := 1)
      (by dsimp [σ_0]; norm_num) (by dsimp [σ_1]; norm_num) hsub_U0
      (M := M_X) (R_hol := R_hol) (n := 1) le_rfl d hR_diff hM_laur hint_0 hint_1
      (by simpa using hhoriz 1 (by norm_num)) (by simpa using hhoriz (-1) (by norm_num))
    -- Identify σ_1 line integral with 2π * smoothedWeightSum w X
    have hperron := perron_smoothed_sum_sw hw_nn (by dsimp [σ_1]; norm_num : 1 ≤ σ_1)
      hw_sum (Z := fun s => H s / (s - 1)) (fun hs => (hZ hs).symm) hX
    have hMX_1 : (∫ t : ℝ, M_X ((σ_1 : ℂ) + (t : ℂ) * Complex.I)) =
        (2 * Real.pi : ℂ) * (smoothedWeightSum w X : ℂ) := hperron
    rw [hMX_1, show (1 : ℕ) - 1 = 0 by rfl] at hshift
    dsimp only [d] at hshift
    -- So (2π) * (smoothedWeightSum w X - κ * X) = ∫ t, M_X (σ_0 + i t)
    have hdiff_int :
        (2 * Real.pi : ℂ) * ((smoothedWeightSum w X - κ * X : ℝ) : ℂ) =
          ∫ t : ℝ, M_X ((σ_0 : ℂ) + (t : ℂ) * Complex.I) := by
      rw [Complex.ofReal_sub]
      linear_combination hshift
    have hint0_norm :
        ‖∫ t : ℝ, M_X ((σ_0 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          (5120 * C_H * X ^ σ_0) * I_32 := by
      calc ‖∫ t : ℝ, M_X ((σ_0 : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ ∫ t : ℝ, (5120 * C_H * X ^ σ_0) * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
            refine MeasureTheory.norm_integral_le_of_norm_le
              (hdom_32.const_mul (5120 * C_H * X ^ σ_0)) (Eventually.of_forall fun t => ?_)
            have hdist : (1 / 20 : ℝ) ≤ ‖(σ_0 : ℂ) + (t : ℂ) * Complex.I - 1‖ := by
              have hre : |(((σ_0 : ℂ) + (t : ℂ) * Complex.I - 1).re)| = 1 / 20 := by
                simp [σ_0]; norm_num
              exact hre ▸ Complex.abs_re_le_norm _
            simpa using hMX_pt (z := (σ_0 : ℂ) + (t : ℂ) * Complex.I)
              (by simp) (by simp [σ_0, σ_1]; norm_num) hdist
        _ = (5120 * C_H * X ^ σ_0) * I_32 :=
            MeasureTheory.integral_const_mul _ _
    have hnorm_lhs :
        ‖(2 * Real.pi : ℂ) * ((smoothedWeightSum w X - κ * X : ℝ) : ℂ)‖ =
          (2 * Real.pi) * |smoothedWeightSum w X - κ * X| := by
      have h2pi : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [h2pi, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (mul_pos zero_lt_two Real.pi_pos).le, Real.norm_eq_abs]
    rw [hdiff_int] at hnorm_lhs
    have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
    have hmul_le : (2 * Real.pi) * |smoothedWeightSum w X - κ * X| ≤
        (5120 * C_H * X ^ σ_0) * I_32 := hnorm_lhs ▸ hint0_norm
    calc |smoothedWeightSum w X - κ * X|
        ≤ ((5120 * C_H * X ^ σ_0) * I_32) / (2 * Real.pi) :=
          (le_div_iff₀' h2pi_pos).mpr hmul_le
      _ = ((5120 * C_H * I_32) / (2 * Real.pi)) * X ^ σ_0 := by ring
      _ ≤ C_2 * X ^ σ_0 := by
          dsimp only [C_2]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by nlinarith) h2pi_pos.le)
            (Real.rpow_nonneg hX.le _)
  -- Step 2: Second-difference unsmoothing at B = (M : ℝ) with τ = (1/8) * M^(-1/60)
  let C_w : ℝ := 256 * C_2 * Real.exp σ_0 + |κ| + 1
  have hCw_pos : 0 < C_w := by
    have : 0 ≤ 256 * C_2 * Real.exp σ_0 + |κ| := by positivity
    dsimp only [C_w]; linarith
  refine ⟨C_w, hCw_pos, fun M => ?_⟩
  by_cases hM0 : M = 0
  · subst hM0
    have hIcc0 : Finset.Icc 1 0 = ∅ := by ext x; simp
    rw [hIcc0, Finset.sum_empty, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
    have : (0 : ℝ) ≤ (0 : ℝ) ^ (59 / 60 : ℝ) + 1 := by positivity
    exact mul_nonneg hCw_pos.le this
  · have hM1_nat : 1 ≤ M := Nat.pos_of_ne_zero hM0
    set B : ℝ := (M : ℝ)
    have hB1 : 1 ≤ B := by dsimp only [B]; exact_mod_cast hM1_nat
    have hB_pos : 0 < B := zero_lt_one.trans_le hB1
    have hfloor_B : ⌊B⌋₊ = M := Nat.floor_natCast M
    set τ : ℝ := (1 / 8 : ℝ) * B ^ (-(1 / 60 : ℝ))
    have hτ_pos : 0 < τ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hB_pos _)
    have hτ_le8 : τ ≤ 1 / 8 := by
      have hr1 : B ^ (-(1 / 60 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hB1 (by norm_num)
      dsimp only [τ]; linarith
    have hτ2_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ_pos
    let E_bd : ℝ := C_2 * Real.exp σ_0 * B ^ σ_0
    have herr_c : ∀ {c : ℝ}, c ≤ 1 →
        |smoothedWeightSum w (B * Real.exp c) - κ * (B * Real.exp c)| ≤ E_bd := by
      intro c hc1
      have hX_pos : 0 < B * Real.exp c := mul_pos hB_pos (Real.exp_pos c)
      refine (hsm_bound hX_pos).trans ?_
      dsimp only [E_bd]
      rw [Real.mul_rpow hB_pos.le (Real.exp_pos c).le, ← Real.exp_mul]
      have hexp_le : Real.exp (c * σ_0) ≤ Real.exp σ_0 :=
        Real.exp_le_exp.mpr (by dsimp [σ_0]; linarith)
      calc C_2 * (B ^ σ_0 * Real.exp (c * σ_0))
          ≤ C_2 * (B ^ σ_0 * Real.exp σ_0) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hB_pos.le _)) hC2_pos.le
        _ = C_2 * Real.exp σ_0 * B ^ σ_0 := by ring
    have he_0 : |smoothedWeightSum w B - κ * B| ≤ E_bd := by
      simpa using herr_c (c := 0) zero_le_one
    have he_p1 : |smoothedWeightSum w (B * Real.exp τ) - κ * (B * Real.exp τ)| ≤ E_bd :=
      herr_c (by linarith)
    have he_p2 : |smoothedWeightSum w (B * Real.exp (2 * τ)) - κ * (B * Real.exp (2 * τ))| ≤ E_bd :=
      herr_c (by linarith)
    have he_m1 : |smoothedWeightSum w (B * Real.exp (-τ)) - κ * (B * Real.exp (-τ))| ≤ E_bd :=
      herr_c (by linarith)
    have he_m2 :
        |smoothedWeightSum w (B * Real.exp (-2 * τ)) - κ * (B * Real.exp (-2 * τ))| ≤ E_bd :=
      herr_c (by linarith)
    obtain ⟨hsand_lo, hsand_hi⟩ := smoothedWeightSum_second_diff_sandwich hw_nn hB_pos hτ_pos
    rw [hfloor_B] at hsand_lo hsand_hi
    obtain ⟨htay_hi_raw, htay_lo_raw⟩ := exp_second_diff_bounds hτ_pos hτ_le8
    have htay_hi :
        |((κ * (B * Real.exp (2 * τ)) - 2 * (κ * (B * Real.exp τ)) + κ * B) / τ ^ 2) - κ * B| ≤
          |κ| * B ^ (59 / 60 : ℝ) := by
      have hid : ((κ * (B * Real.exp (2 * τ)) - 2 * (κ * (B * Real.exp τ)) + κ * B) / τ ^ 2) -
          κ * B = (κ * B) * (((Real.exp (2 * τ) - 2 * Real.exp τ + 1) / τ ^ 2) - 1) := by ring
      rw [hid, abs_mul, abs_mul, abs_of_pos hB_pos]
      have hBτ : B * (5 * τ) = (5 / 8 : ℝ) * B ^ (59 / 60 : ℝ) := by
        dsimp only [τ]
        have : B * B ^ (-(1 / 60 : ℝ)) = B ^ (59 / 60 : ℝ) := by
          calc B * B ^ (-(1 / 60 : ℝ))
              = B ^ (1 : ℝ) * B ^ (-(1 / 60 : ℝ)) := by rw [Real.rpow_one]
            _ = B ^ (59 / 60 : ℝ) := by rw [← Real.rpow_add hB_pos]; norm_num
        linarith
      calc (|κ| * B) * |((Real.exp (2 * τ) - 2 * Real.exp τ + 1) / τ ^ 2) - 1|
          ≤ (|κ| * B) * (5 * τ) := mul_le_mul_of_nonneg_left htay_hi_raw (by positivity)
        _ = |κ| * ((5 / 8 : ℝ) * B ^ (59 / 60 : ℝ)) := by linear_combination |κ| * hBτ
        _ ≤ |κ| * B ^ (59 / 60 : ℝ) := by
            have : 0 ≤ |κ| * B ^ (59 / 60 : ℝ) := by positivity
            linarith
    have htay_lo :
        |((κ * B - 2 * (κ * (B * Real.exp (-τ))) + κ * (B * Real.exp (-2 * τ))) / τ ^ 2) -
            κ * B| ≤
          |κ| * B ^ (59 / 60 : ℝ) := by
      have hid : ((κ * B - 2 * (κ * (B * Real.exp (-τ))) + κ * (B * Real.exp (-2 * τ))) /
          τ ^ 2) - κ * B =
          (κ * B) * (((1 - 2 * Real.exp (-τ) + Real.exp (-2 * τ)) / τ ^ 2) - 1) := by ring
      rw [hid, abs_mul, abs_mul, abs_of_pos hB_pos]
      have hBτ : B * (5 * τ) = (5 / 8 : ℝ) * B ^ (59 / 60 : ℝ) := by
        dsimp only [τ]
        have : B * B ^ (-(1 / 60 : ℝ)) = B ^ (59 / 60 : ℝ) := by
          calc B * B ^ (-(1 / 60 : ℝ))
              = B ^ (1 : ℝ) * B ^ (-(1 / 60 : ℝ)) := by rw [Real.rpow_one]
            _ = B ^ (59 / 60 : ℝ) := by rw [← Real.rpow_add hB_pos]; norm_num
        linarith
      calc (|κ| * B) * |((1 - 2 * Real.exp (-τ) + Real.exp (-2 * τ)) / τ ^ 2) - 1|
          ≤ (|κ| * B) * (5 * τ) := mul_le_mul_of_nonneg_left htay_lo_raw (by positivity)
        _ = |κ| * ((5 / 8 : ℝ) * B ^ (59 / 60 : ℝ)) := by linear_combination |κ| * hBτ
        _ ≤ |κ| * B ^ (59 / 60 : ℝ) := by
            have : 0 ≤ |κ| * B ^ (59 / 60 : ℝ) := by positivity
            linarith
    have h4E_div : (4 * E_bd) / τ ^ 2 = (256 * C_2 * Real.exp σ_0) * B ^ (59 / 60 : ℝ) := by
      dsimp only [E_bd, τ, σ_0]
      have hτ2_eq : ((1 / 8 : ℝ) * B ^ (-(1 / 60 : ℝ))) ^ 2 =
          (1 / 64 : ℝ) * B ^ (-(1 / 30 : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (B ^ (-(1 / 60 : ℝ))) 2, ← Real.rpow_mul hB_pos.le]
        norm_num
      rw [hτ2_eq]
      have hBp : 0 < B ^ (-(1 / 30 : ℝ)) := Real.rpow_pos_of_pos hB_pos _
      have hquot : B ^ (19 / 20 : ℝ) / B ^ (-(1 / 30 : ℝ)) = B ^ (59 / 60 : ℝ) := by
        rw [← Real.rpow_sub hB_pos]; norm_num
      calc (4 * (C_2 * Real.exp (19 / 20 : ℝ) * B ^ (19 / 20 : ℝ))) /
              ((1 / 64 : ℝ) * B ^ (-(1 / 30 : ℝ)))
          = (256 * C_2 * Real.exp (19 / 20 : ℝ)) *
              (B ^ (19 / 20 : ℝ) / B ^ (-(1 / 30 : ℝ))) := by
            field_simp [hBp.ne']; ring
        _ = (256 * C_2 * Real.exp (19 / 20 : ℝ)) * B ^ (59 / 60 : ℝ) := by rw [hquot]
    change |(∑ m ∈ Finset.Icc 1 M, w m) - κ * B| ≤ C_w * (B ^ (59 / 60 : ℝ) + 1)
    rw [abs_le]
    constructor
    · have hnum_lo :
          (κ * B - 2 * (κ * (B * Real.exp (-τ))) + κ * (B * Real.exp (-2 * τ))) - 4 * E_bd ≤
            smoothedWeightSum w B - 2 * smoothedWeightSum w (B * Real.exp (-τ)) +
              smoothedWeightSum w (B * Real.exp (-2 * τ)) := by
        linarith [(abs_le.mp he_0).1, (abs_le.mp he_m1).2, (abs_le.mp he_m2).1]
      have hdiv_lo := (div_le_div_of_nonneg_right hnum_lo hτ2_pos.le).trans hsand_lo
      rw [sub_div] at hdiv_lo
      have ht1 := (abs_le.mp htay_lo).1
      have hBp_nn : 0 ≤ B ^ (59 / 60 : ℝ) := Real.rpow_nonneg hB_pos.le _
      dsimp only [C_w]
      linarith [h4E_div, hCw_pos]
    · have hnum_hi :
          smoothedWeightSum w (B * Real.exp (2 * τ)) - 2 * smoothedWeightSum w (B * Real.exp τ) +
            smoothedWeightSum w B ≤
          (κ * (B * Real.exp (2 * τ)) - 2 * (κ * (B * Real.exp τ)) + κ * B) + 4 * E_bd := by
        linarith [(abs_le.mp he_p2).2, (abs_le.mp he_p1).1, (abs_le.mp he_0).2]
      have hdiv_hi := hsand_hi.trans (div_le_div_of_nonneg_right hnum_hi hτ2_pos.le)
      rw [add_div] at hdiv_hi
      have ht2 := (abs_le.mp htay_hi).2
      have hBp_nn : 0 ≤ B ^ (59 / 60 : ℝ) := Real.rpow_nonneg hB_pos.le _
      dsimp only [C_w]
      linarith [h4E_div, hCw_pos]

/-! ### Section 2B: Analytic Continuation, `residueL1 ℚ = 1`, Abel's Theorem, and `SieveWeight` Sum -/

/-- Uniform subpolynomial growth `sieveWeight c m ≤ C_mult * m ^ (1 / 40)` for all `m ≥ 1`. -/
lemma exists_sieveWeight_le_rpow {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_mult : ℝ, 1 ≤ C_mult ∧ ∀ m : ℕ, 1 ≤ m →
      sieveWeight c m ≤ C_mult * (m : ℝ) ^ (1 / 40 : ℝ) := by
  have hdisc_ne : (discCubic c).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discCubic_ne_zero hc)
  -- Opaque threshold N_sm ≥ 12 ^ 40 so whnf never unfolds 12 ^ 40
  obtain ⟨N_sm, hN_sm⟩ : ∃ N_sm : ℕ, 12 ^ 40 + (discCubic c).natAbs + 1 ≤ N_sm := ⟨_, le_rfl⟩
  let B_p (p : ℕ) : ℝ :=
    max 12 (4 * ((p ^ (2 * padicValNat p (discCubic c).natAbs + 1) : ℕ) : ℝ))
  have hBp_ge1 : ∀ p : ℕ, 1 ≤ B_p p := fun p => le_trans (by norm_num) (le_max_left _ _)
  let C_norm : ℝ := ∏ p ∈ (Finset.range N_sm).filter Nat.Prime, B_p p
  have hCnorm_ge1 : 1 ≤ C_norm := by
    dsimp only [C_norm]
    have h1le : ∀ (T : Finset ℕ), (∀ p ∈ T, 1 ≤ B_p p) → 1 ≤ ∏ p ∈ T, B_p p := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact one_le_mul_of_one_le_of_one_le (hT a (Finset.mem_insert_self a s))
          (ih fun p hp => hT p (Finset.mem_insert_of_mem hp))
    exact h1le _ fun p _ => hBp_ge1 p
  refine ⟨max 1 (sieveBaseConst c * C_norm), le_max_left _ _, fun m hm1 => ?_⟩
  have hm0 : m ≠ 0 := by omega
  unfold sieveWeight normSieveMult
  rw [ite_eq_right hm0]
  -- Bound each prime factor p of m:
  -- normSievePrimePow c p (v_p m) ≤ (if p < N_sm then B_p p else 1) * (p^(v_p m))^(1/40)
  have hfac_le : ∀ p ∈ m.primeFactors,
      normSievePrimePow c p (m.factorization p) ≤
        (if p < N_sm then B_p p else 1) *
          (((p ^ (m.factorization p) : ℕ) : ℝ) ^ (1 / 40 : ℝ)) := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
    have ha1 : 1 ≤ m.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp hm0 hdvd
    have hpp_ge1 : (1 : ℝ) ≤ ((p ^ (m.factorization p) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow _ p hp.pos
    have hrpow_ge1 : (1 : ℝ) ≤ ((p ^ (m.factorization p) : ℕ) : ℝ) ^ (1 / 40 : ℝ) :=
      Real.one_le_rpow hpp_ge1 (by norm_num)
    by_cases hlt : p < N_sm
    · rw [ite_eq_left hlt]
      have h1 : normSievePrimePow c p (m.factorization p) ≤ B_p p :=
        (normSievePrimePow_le_uniform hc hp _).trans (le_max_right _ _)
      calc normSievePrimePow c p (m.factorization p)
          ≤ B_p p * 1 := by linarith
        _ ≤ B_p p * (((p ^ (m.factorization p) : ℕ) : ℝ) ^ (1 / 40 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow_ge1 (le_trans zero_le_one (hBp_ge1 p))
    · rw [ite_eq_right hlt, one_mul]
      have hge_N : N_sm ≤ p := not_lt.mp hlt
      have hp_gt_disc : (discCubic c).natAbs < p := by omega
      have hcop : Nat.Coprime p (discCubic c).natAbs := by
        rw [hp.coprime_iff_not_dvd]
        intro hd
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hdisc_ne) hd
        omega
      have hle12 : normSievePrimePow c p (m.factorization p) ≤ 12 :=
        (normSievePrimePow_of_coprime_disc c hp hcop).2.1 ha1
      have hp_ge12 : (12 : ℝ) ^ (40 : ℕ) ≤ ((p ^ (m.factorization p) : ℕ) : ℝ) := by
        have h1 : 12 ^ 40 ≤ p := by omega
        have h2 : p ≤ p ^ (m.factorization p) := Nat.le_self_pow (by omega) p
        exact_mod_cast (h1.trans h2)
      have h12_rpow : (12 : ℝ) ≤ ((p ^ (m.factorization p) : ℕ) : ℝ) ^ (1 / 40 : ℝ) := by
        have h12_eq : (12 : ℝ) = ((12 : ℝ) ^ (40 : ℕ)) ^ (1 / 40 : ℝ) := by
          rw [← Real.rpow_natCast (12 : ℝ) 40, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
          norm_num
        rw [h12_eq]
        exact Real.rpow_le_rpow (by positivity) hp_ge12 (by norm_num)
      exact hle12.trans h12_rpow
  have hprod_le_finset : ∀ (T : Finset ℕ) (f₁ f₂ : ℕ → ℝ),
      (∀ i ∈ T, 0 ≤ f₁ i) → (∀ i ∈ T, f₁ i ≤ f₂ i) →
      (∏ i ∈ T, f₁ i) ≤ ∏ i ∈ T, f₂ i := by
    intro T f₁ f₂ h0 hle
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hprod0 : 0 ≤ ∏ i ∈ s, f₁ i :=
        Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul (hle a (Finset.mem_insert_self a s))
        (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
        hprod0 ((h0 a (Finset.mem_insert_self a s)).trans (hle a (Finset.mem_insert_self a s)))
  have hprod_le :
      (∏ p ∈ m.primeFactors, normSievePrimePow c p (m.factorization p)) ≤
        (∏ p ∈ m.primeFactors, if p < N_sm then B_p p else 1) *
          (∏ p ∈ m.primeFactors, (((p ^ (m.factorization p) : ℕ) : ℝ) ^ (1 / 40 : ℝ))) := by
    rw [← Finset.prod_mul_distrib]
    exact hprod_le_finset m.primeFactors _ _
      (fun p hp => normSievePrimePow_nonneg c (Nat.prime_of_mem_primeFactors hp) _) hfac_le
  -- Bound first product by C_norm
  have hfirst_le : (∏ p ∈ m.primeFactors, if p < N_sm then B_p p else 1) ≤ C_norm := by
    dsimp only [C_norm]
    rw [← Finset.prod_filter, Finset.prod_filter (p := Nat.Prime)]
    have hlhs : (∏ p ∈ m.primeFactors.filter (· < N_sm), B_p p) =
        ∏ p ∈ Finset.range N_sm, if p ∈ m.primeFactors then B_p p else 1 := by
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨h1, h2⟩⟩
    rw [hlhs]
    refine hprod_le_finset (Finset.range N_sm) _ _
      (fun p _ => by
        split_ifs
        · exact le_trans zero_le_one (hBp_ge1 p)
        · exact zero_le_one)
      fun p _ => ?_
    by_cases hpm : p ∈ m.primeFactors
    · rw [ite_eq_left hpm, ite_eq_left (Nat.prime_of_mem_primeFactors hpm)]
    · rw [ite_eq_right hpm]
      split_ifs
      · exact hBp_ge1 p
      · exact le_rfl
  -- Evaluate second product to (m : ℝ) ^ (1 / 40)
  have hsecond_eq :
      (∏ p ∈ m.primeFactors, (((p ^ (m.factorization p) : ℕ) : ℝ) ^ (1 / 40 : ℝ))) =
        (m : ℝ) ^ (1 / 40 : ℝ) := by
    have hprod_nat : (∏ p ∈ m.primeFactors, p ^ (m.factorization p)) = m := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hm0
    have hrpow_prod : ∀ (S : Finset ℕ) (g : ℕ → ℕ),
        (∏ p ∈ S, ((g p : ℝ) ^ (1 / 40 : ℝ))) = ((∏ p ∈ S, g p : ℕ) : ℝ) ^ (1 / 40 : ℝ) := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
    rw [hrpow_prod, hprod_nat]
  have hm_rpow_nn : 0 ≤ (m : ℝ) ^ (1 / 40 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hmult_le :
      (∏ p ∈ m.primeFactors, normSievePrimePow c p (m.factorization p)) ≤
        C_norm * (m : ℝ) ^ (1 / 40 : ℝ) := by
    calc (∏ p ∈ m.primeFactors, normSievePrimePow c p (m.factorization p))
        ≤ (∏ p ∈ m.primeFactors, if p < N_sm then B_p p else 1) * (m : ℝ) ^ (1 / 40 : ℝ) := by
          rwa [hsecond_eq] at hprod_le
      _ ≤ C_norm * (m : ℝ) ^ (1 / 40 : ℝ) :=
          mul_le_mul_of_nonneg_right hfirst_le hm_rpow_nn
  calc sieveBaseConst c * (∏ p ∈ m.primeFactors, normSievePrimePow c p (m.factorization p))
      ≤ sieveBaseConst c * (C_norm * (m : ℝ) ^ (1 / 40 : ℝ)) :=
        mul_le_mul_of_nonneg_left hmult_le (sieveBaseConst_pos c).le
    _ = (sieveBaseConst c * C_norm) * (m : ℝ) ^ (1 / 40 : ℝ) := by ring
    _ ≤ max 1 (sieveBaseConst c * C_norm) * (m : ℝ) ^ (1 / 40 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hm_rpow_nn

/-- **Abel's theorem for Dirichlet series at `0⁺`**:
If `a : ℕ → ℝ` satisfies `a 0 = 0`, `|a n| ≤ C / n` for `n ≥ 1`, and
`∑_{1 ≤ n ≤ N} a n → L` as `N → ∞`, then `∑'_{n ≥ 1} a n * n^{-y} → L` as `y → 0⁺`. -/
private lemma abel_dirichlet_tendsto {a : ℕ → ℝ} (ha0 : a 0 = 0)
    {C : ℝ} (hC : 0 < C) (ha_bd : ∀ n : ℕ, 1 ≤ n → |a n| ≤ C / (n : ℝ))
    {L : ℝ} (hlim : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n) atTop (𝓝 L)) :
    Tendsto (fun y : ℝ => ∑' n : ℕ, a n * (n : ℝ) ^ (-y)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  let S (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, a n
  have hS0 : S 0 = 0 := by
    have hemp : Finset.Icc 1 0 = ∅ := by ext x; simp
    rw [ show S 0 = ∑ n ∈ Finset.Icc 1 0, a n from rfl, hemp, Finset.sum_empty]
  have hS_step : ∀ k : ℕ, a (k + 1) = S (k + 1) - S k := by
    intro k
    dsimp only [S]
    have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp)]; ring
  -- Obtain uniform bound |S N| ≤ M_S for all N : ℕ
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let M_S : ℝ := (|L| + 1) + ∑ k ∈ Finset.range (N₁ + 1), |S k|
  have hMS_pos : 0 < M_S := by
    have : 0 ≤ ∑ k ∈ Finset.range (N₁ + 1), |S k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [M_S]; linarith [abs_nonneg L]
  have hS_le : ∀ N : ℕ, |S N| ≤ M_S := by
    intro N
    by_cases hlt : N < N₁ + 1
    · have hmem : |S N| ≤ ∑ k ∈ Finset.range (N₁ + 1), |S k| :=
        Finset.single_le_sum (f := fun k => |S k|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr hlt)
      dsimp only [M_S]; linarith [abs_nonneg L]
    · have hge : N₁ ≤ N := by omega
      have hd := hN₁ N hge
      rw [Real.dist_eq] at hd
      have : |S N| ≤ |L| + 1 := by
        have htri := abs_add_le (S N - L) L
        rw [sub_add_cancel] at htri; linarith
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (N₁ + 1), |S k| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      dsimp only [M_S]; linarith
  -- Summation by parts identity for y > 0:
  have htsum_eq : ∀ {y : ℝ}, 0 < y →
      (∑' n : ℕ, a n * (n : ℝ) ^ (-y)) =
        ∑' k : ℕ, S (k + 1) * (((k + 1 : ℕ) : ℝ) ^ (-y) - ((k + 2 : ℕ) : ℝ) ^ (-y)) := by
    intro y hy
    have hsum_a : Summable (fun n : ℕ => a n * (n : ℝ) ^ (-y)) := by
      have hmaj : Summable (fun n : ℕ => C * (n : ℝ) ^ (-(1 + y))) :=
        (Real.summable_nat_rpow.mpr (by linarith : -(1 + y) < -1)).mul_left C
      refine Summable.of_norm <| hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      rw [Real.norm_eq_abs]
      by_cases hn0 : n = 0
      · subst hn0; rw [ha0, zero_mul, abs_zero]; positivity
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
        calc |a n| * (n : ℝ) ^ (-y)
            ≤ (C / (n : ℝ)) * (n : ℝ) ^ (-y) :=
              mul_le_mul_of_nonneg_right (ha_bd n hn1) (by positivity)
          _ = C * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-y)) := by
              rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
          _ = C * (n : ℝ) ^ (-(1 + y)) := by
              rw [← Real.rpow_add hn_pos]
              have hneg_add : (-1 : ℝ) + -y = -(1 + y) := by ring
              rw [hneg_add]
    let Δ (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) ^ (-y) - ((k + 2 : ℕ) : ℝ) ^ (-y)
    have hΔ_nn : ∀ k : ℕ, 0 ≤ Δ k := by
      intro k; dsimp only [Δ]
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk2 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + 2)
      rw [Real.rpow_neg hk1.le, Real.rpow_neg (lt_of_lt_of_le hk1 hk2).le]
      exact sub_nonneg.mpr (inv_anti₀ (Real.rpow_pos_of_pos hk1 _) (Real.rpow_le_rpow hk1.le hk2 hy.le))
    have hΔ_tel : ∀ N : ℕ, ∑ k ∈ Finset.range N, Δ k = 1 - ((N + 1 : ℕ) : ℝ) ^ (-y) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; dsimp only [Δ]; ring
    have hΔ_hasSum : HasSum Δ 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg hΔ_nn]
      have ht0 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-y)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop := by
          simpa [Nat.cast_add] using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
        exact (tendsto_rpow_neg_atTop hy).comp h1
      simpa [hΔ_tel] using tendsto_const_nhds.sub ht0
    have hSΔ_sum : Summable (fun k : ℕ => S (k + 1) * Δ k) := by
      refine Summable.of_norm <| (hΔ_hasSum.summable.mul_left M_S).of_nonneg_of_le
        (fun _ => norm_nonneg _) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΔ_nn k)]
      exact mul_le_mul_of_nonneg_right (hS_le (k + 1)) (hΔ_nn k)
    -- Partial-sum Abel identity on range (N + 1):
    have hpart_id : ∀ N : ℕ,
        ∑ n ∈ Finset.range (N + 1), a n * (n : ℝ) ^ (-y) =
          (∑ k ∈ Finset.range N, S (k + 1) * Δ k) + S N * ((N + 1 : ℕ) : ℝ) ^ (-y) := by
      intro N
      induction N with
      | zero => simp [ha0, hS0]
      | succ N ih =>
        rw [Finset.sum_range_succ (fun n => a n * (n : ℝ) ^ (-y)) (N + 1), ih,
          Finset.sum_range_succ (fun k => S (k + 1) * Δ k) N, hS_step N]
        dsimp only [Δ]
        ring
    have hlim_lhs : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), a n * (n : ℝ) ^ (-y))
        atTop (𝓝 (∑' n : ℕ, a n * (n : ℝ) ^ (-y))) :=
      hsum_a.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have ht_rem : Tendsto (fun N : ℕ => S N * ((N + 1 : ℕ) : ℝ) ^ (-y)) atTop (𝓝 0) := by
      have ht0 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-y)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop hy).comp
          (by simpa [Nat.cast_add] using
            (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      simpa only [mul_zero] using hlim.mul ht0
    have hlim_rhs : Tendsto
        (fun N : ℕ => (∑ k ∈ Finset.range N, S (k + 1) * Δ k) + S N * ((N + 1 : ℕ) : ℝ) ^ (-y))
        atTop (𝓝 ((∑' k : ℕ, S (k + 1) * Δ k) + 0)) :=
      hSΔ_sum.hasSum.tendsto_sum_nat.add ht_rem
    rw [add_zero] at hlim_rhs
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun N => (hpart_id N).symm)
  -- Now prove ε-δ convergence as y → 0⁺
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 3) hε3
  let headFn (y : ℝ) : ℝ :=
    ∑ k ∈ Finset.range N₀, (S (k + 1) - L) * (((k + 1 : ℕ) : ℝ) ^ (-y) - ((k + 2 : ℕ) : ℝ) ^ (-y))
  have hconst_rpow_cont : ∀ {b : ℝ}, 0 < b → Continuous (fun y : ℝ => b ^ (-y)) := by
    intro b hb
    have hfn : (fun y : ℝ => b ^ (-y)) = fun y : ℝ => Real.exp (Real.log b * (-y)) := by
      funext y; exact Real.rpow_def_of_pos hb (-y)
    rw [hfn]
    exact ((continuous_id.neg).const_mul (Real.log b)).rexp
  have hhead_cont : Continuous headFn :=
    continuous_finsetSum _ fun k _ =>
      continuous_const.mul
        ((hconst_rpow_cont (by positivity)).sub (hconst_rpow_cont (by positivity)))
  have hhead0 : headFn 0 = 0 := by simp [headFn]
  have hhead_ev : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), |headFn y| < ε / 3 := by
    have h1 := Metric.tendsto_nhds.mp (hhead_cont.tendsto 0) (ε / 3) hε3
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1] with y hy
    simpa [Real.dist_eq, hhead0] using hy
  filter_upwards [self_mem_nhdsWithin, hhead_ev] with y hy_pos hy_head
  change 0 < y at hy_pos
  rw [Real.dist_eq, htsum_eq hy_pos]
  let Δ (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) ^ (-y) - ((k + 2 : ℕ) : ℝ) ^ (-y)
  have hΔ_nn : ∀ k : ℕ, 0 ≤ Δ k := by
    intro k; dsimp only [Δ]
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ k + 2)
    rw [Real.rpow_neg hk1.le, Real.rpow_neg (lt_of_lt_of_le hk1 hk2).le]
    exact sub_nonneg.mpr
      (inv_anti₀ (Real.rpow_pos_of_pos hk1 _) (Real.rpow_le_rpow hk1.le hk2 hy_pos.le))
  have hΔ_tel : ∀ N : ℕ, ∑ k ∈ Finset.range N, Δ k = 1 - ((N + 1 : ℕ) : ℝ) ^ (-y) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; dsimp only [Δ]; ring
  have hΔ_hasSum : HasSum Δ 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hΔ_nn]
    have ht0 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-y)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hy_pos).comp
        (by simpa [Nat.cast_add] using
          (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [hΔ_tel] using tendsto_const_nhds.sub ht0
  have hSΔ_sum : Summable (fun k : ℕ => S (k + 1) * Δ k) := by
    refine Summable.of_norm <| (hΔ_hasSum.summable.mul_left M_S).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΔ_nn k)]
    exact mul_le_mul_of_nonneg_right (hS_le (k + 1)) (hΔ_nn k)
  have hL_eq : L = ∑' k : ℕ, L * Δ k := by
    rw [tsum_mul_left, hΔ_hasSum.tsum_eq, mul_one]
  have hdiff_tsum :
      (∑' k : ℕ, S (k + 1) * Δ k) - L =
        ∑' k : ℕ, (S (k + 1) - L) * Δ k := by
    conv_lhs => rw [hL_eq]
    rw [← Summable.tsum_sub hSΔ_sum (hΔ_hasSum.summable.mul_left L)]
    exact tsum_congr fun k => (sub_mul _ _ _).symm
  have hdiff_sum : Summable (fun k : ℕ => (S (k + 1) - L) * Δ k) := by
    refine (hSΔ_sum.sub (hΔ_hasSum.summable.mul_left L)).congr fun k => (sub_mul _ _ _).symm
  rw [hdiff_tsum, ← hdiff_sum.sum_add_tsum_nat_add N₀]
  change |headFn y + ∑' m : ℕ, (S (m + N₀ + 1) - L) * Δ (m + N₀)| < ε
  have htail_sum : Summable (fun m : ℕ => (ε / 3) * Δ (m + N₀)) :=
    ((summable_nat_add_iff N₀).mpr hΔ_hasSum.summable).mul_left (ε / 3)
  have htail_abs :
      |∑' m : ℕ, (S (m + N₀ + 1) - L) * Δ (m + N₀)| ≤ ε / 3 := by
    have hnorm_sum : Summable (fun m : ℕ => ‖(S (m + N₀ + 1) - L) * Δ (m + N₀)‖) := by
      refine htail_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΔ_nn _)]
      have hd := hN₀ (m + N₀ + 1) (by omega)
      rw [Real.dist_eq] at hd
      exact mul_le_mul_of_nonneg_right hd.le (hΔ_nn _)
    have hle1 : ‖∑' m : ℕ, (S (m + N₀ + 1) - L) * Δ (m + N₀)‖ ≤
        ∑' m : ℕ, (ε / 3) * Δ (m + N₀) :=
      (norm_tsum_le_tsum_norm hnorm_sum).trans
        (Summable.tsum_le_tsum (fun m => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΔ_nn _)]
          have hd := hN₀ (m + N₀ + 1) (by omega)
          rw [Real.dist_eq] at hd
          exact mul_le_mul_of_nonneg_right hd.le (hΔ_nn _)) hnorm_sum htail_sum)
    rw [Real.norm_eq_abs, tsum_mul_left] at hle1
    have hΔ_tail_le1 : (∑' m : ℕ, Δ (m + N₀)) ≤ 1 := by
      have hsplit := hΔ_hasSum.summable.sum_add_tsum_nat_add N₀
      rw [hΔ_hasSum.tsum_eq] at hsplit
      have hnn_head : 0 ≤ ∑ k ∈ Finset.range N₀, Δ k := Finset.sum_nonneg fun k _ => hΔ_nn k
      linarith
    calc |∑' m : ℕ, (S (m + N₀ + 1) - L) * Δ (m + N₀)|
        ≤ (ε / 3) * (∑' m : ℕ, Δ (m + N₀)) := hle1
      _ ≤ (ε / 3) * 1 := mul_le_mul_of_nonneg_left hΔ_tail_le1 hε3.le
      _ = ε / 3 := mul_one _
  calc |headFn y + ∑' m : ℕ, (S (m + N₀ + 1) - L) * Δ (m + N₀)|
      ≤ |headFn y| + |∑' m : ℕ, (S (m + N₀ + 1) - L) * Δ (m + N₀)| := abs_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Exact residue `SphericalGrossenchar.residueL1 ℚ = 1` of the Riemann zeta function `(1 : SphericalGrossenchar ℚ).L`. -/
private lemma residueL1_rat_eq_one : SphericalGrossenchar.residueL1 ℚ = 1 := by
  let finPlaceRatEquivSW : Arith.FinPlace ℚ ≃ Nat.Primes :=
    Equiv.ofBijective Arith.FinPlace.resPrime
      ⟨Arith.FinPlace.resPrime_injective (Module.finrank_self ℚ),
        Arith.FinPlace.resPrime_surjective⟩
  -- For every real x > 1, (1 : SphericalGrossenchar ℚ).L (x : ℂ) = ((∑' n : ℕ, (n : ℝ) ^ (-x)) : ℂ)
  have hLQ_real : ∀ {x : ℝ}, 1 < x →
      (1 : SphericalGrossenchar ℚ).L (x : ℂ) = ((∑' n : ℕ, (n : ℝ) ^ (-x) : ℝ) : ℂ) := by
    intro x hx
    have hs : 1 < (x : ℂ).re := by simpa using hx
    have hp := (1 : SphericalGrossenchar ℚ).L_hasProd hs
    have hcomp := finPlaceRatEquivSW.symm.hasProd_iff.mpr hp
    have hprod_c :
        HasProd (fun p : Nat.Primes => (((1 - (p.val : ℝ) ^ (-x))⁻¹ : ℝ) : ℂ))
          ((1 : SphericalGrossenchar ℚ).L (x : ℂ)) := by
      refine hcomp.congr fun t => Finset.prod_congr rfl fun p _ => ?_
      dsimp only [Function.comp_apply]
      set v : Arith.FinPlace ℚ := finPlaceRatEquivSW.symm p
      have hv_abs : v.asIdeal.absNorm = p.val := by
        rw [v.absNorm_of_rank_one (Module.finrank_self ℚ)]
        exact congrArg Subtype.val (finPlaceRatEquivSW.apply_symm_apply p)
      change ((1 : SphericalGrossenchar ℚ).eulerDen v (x : ℂ))⁻¹ = _
      rw [SphericalGrossenchar.eulerDen, SphericalGrossenchar.euler_one, one_mul, hv_abs]
      set q : ℕ := p.val
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr p.property.pos
      change (1 - (q : ℂ) ^ (-(x : ℂ)))⁻¹ = (((1 - (q : ℝ) ^ (-x))⁻¹ : ℝ) : ℂ)
      rw [← Complex.ofReal_natCast,
        show -(x : ℂ) = ((-x : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hq_pos.le]
      push_cast; rfl
    -- Real Euler product for f n = (n : ℝ) ^ (-x)
    let f (n : ℕ) : ℝ := (n : ℝ) ^ (-x)
    have hf0 : f 0 = 0 := by
      dsimp only [f]; rw [Nat.cast_zero]; exact Real.zero_rpow (by linarith : -x ≠ 0)
    have hf1 : f 1 = 1 := by dsimp [f]; simp
    have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
      intro m n _
      dsimp only [f]
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    have hsum_f : Summable (fun n : ℕ => ‖f n‖) := by
      have hr : Summable f := Real.summable_nat_rpow.mpr (by linarith)
      exact hr.norm
    have hep := EulerProduct.eulerProduct_hasProd hf1 hmul hsum_f hf0
    have hep_geom :
        HasProd (fun p : Nat.Primes => (1 - (p.val : ℝ) ^ (-x))⁻¹) (∑' n : ℕ, f n) := by
      refine hep.congr fun t => Finset.prod_congr rfl fun p _ => ?_
      dsimp only
      set q : ℕ := p.val
      have hq_pr : q.Prime := p.property
      have hp_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pr.pos
      have hp1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pr.one_lt
      have hr_nn : 0 ≤ (q : ℝ) ^ (-x) := Real.rpow_nonneg hp_pos.le _
      have hr_lt1 : (q : ℝ) ^ (-x) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
      have hterm : (fun e : ℕ => f (q ^ e)) = fun e : ℕ => ((q : ℝ) ^ (-x)) ^ e := by
        funext e
        dsimp only [f]
        rw [Nat.cast_pow, ← Real.rpow_natCast ((q : ℝ) ^ (-x)) e,
          ← Real.rpow_mul hp_pos.le, ← Real.rpow_natCast (q : ℝ) e,
          ← Real.rpow_mul hp_pos.le]
        congr 1; ring
      rw [hterm, tsum_geometric_of_lt_one hr_nn hr_lt1]
    have hep_c :
        HasProd (fun p : Nat.Primes => (((1 - (p.val : ℝ) ^ (-x))⁻¹ : ℝ) : ℂ))
          ((∑' n : ℕ, f n : ℝ) : ℂ) := by
      refine ((Complex.continuous_ofReal.tendsto _).comp hep_geom).congr fun t => ?_
      dsimp only [Function.comp_apply]; push_cast; rfl
    exact hprod_c.unique hep_c
  -- Bound 1 ≤ (x - 1) * ∑' n, (n : ℝ) ^ (-x) ≤ x for all x > 1 via MVT on t^(1 - x)
  have hzeta_sandwich : ∀ {x : ℝ}, 1 < x →
      1 ≤ (x - 1) * (∑' n : ℕ, (n : ℝ) ^ (-x)) ∧
        (x - 1) * (∑' n : ℕ, (n : ℝ) ^ (-x)) ≤ x := by
    intro x hx
    have hx_sub : 0 < x - 1 := sub_pos.mpr hx
    have hsum_r : Summable (fun n : ℕ => (n : ℝ) ^ (-x)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have h0 : ((0 : ℕ) : ℝ) ^ (-x) = 0 := by
      simp [Real.zero_rpow (by linarith : -x ≠ 0)]
    have hmvt_step : ∀ k : ℕ, 1 ≤ k →
        (x - 1) * ((k + 1 : ℕ) : ℝ) ^ (-x) ≤
          (k : ℝ) ^ (1 - x) - ((k + 1 : ℕ) : ℝ) ^ (1 - x) ∧
        (k : ℝ) ^ (1 - x) - ((k + 1 : ℕ) : ℝ) ^ (1 - x) ≤
          (x - 1) * (k : ℝ) ^ (-x) := by
      intro k hk1
      set a : ℝ := (k : ℝ)
      set b : ℝ := ((k + 1 : ℕ) : ℝ)
      have ha_pos : 0 < a := by dsimp [a]; exact_mod_cast hk1
      have hab : a < b := by dsimp [a, b]; exact_mod_cast Nat.lt_succ_self k
      have hb_sub : b - a = 1 := by dsimp [a, b]; push_cast; ring
      have hcont : ContinuousOn (fun t : ℝ => t ^ (1 - x)) (Icc a b) :=
        (continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le ha_pos ht.1).ne')
      have hderiv : ∀ t ∈ Ioo a b,
          HasDerivAt (fun u : ℝ => u ^ (1 - x)) ((1 - x) * t ^ (-x)) t := by
        intro t ht
        have ht_pos : 0 < t := ha_pos.trans ht.1
        have hd := Real.hasDerivAt_rpow_const (p := 1 - x) (Or.inl ht_pos.ne')
        refine hd.congr_deriv ?_
        have : 1 - x - 1 = -x := by ring
        rw [this]
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - x))
        (fun t : ℝ => (1 - x) * t ^ (-x)) hab hcont fun t ht => hderiv t ht
      rw [hb_sub, div_one] at hslope
      have hdiff_eq : a ^ (1 - x) - b ^ (1 - x) = (x - 1) * ξ ^ (-x) := by linarith
      have hξ_pos : 0 < ξ := ha_pos.trans hξ.1
      have hlo_ξ : b ^ (-x) ≤ ξ ^ (-x) := by
        rw [Real.rpow_neg (ha_pos.trans hab).le, Real.rpow_neg hξ_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos x) (Real.rpow_le_rpow hξ_pos.le hξ.2.le (by linarith))
      have hhi_ξ : ξ ^ (-x) ≤ a ^ (-x) := by
        rw [Real.rpow_neg hξ_pos.le, Real.rpow_neg ha_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos ha_pos x) (Real.rpow_le_rpow ha_pos.le hξ.1.le (by linarith))
      rw [hdiff_eq]
      exact ⟨mul_le_mul_of_nonneg_left hlo_ξ hx_sub.le,
        mul_le_mul_of_nonneg_left hhi_ξ hx_sub.le⟩
    -- Telescope on k ∈ range N (shifted by +1)
    have htel : ∀ N : ℕ,
        ∑ j ∈ Finset.range N, (((j + 1 : ℕ) : ℝ) ^ (1 - x) - ((j + 2 : ℕ) : ℝ) ^ (1 - x)) =
          1 - ((N + 1 : ℕ) : ℝ) ^ (1 - x) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    constructor
    · -- Lower bound: 1 - (N + 1)^(1 - x) ≤ (x - 1) * ∑' n, n^(-x) for all N, then N → ∞
      have hN_le : ∀ N : ℕ, 1 - ((N + 1 : ℕ) : ℝ) ^ (1 - x) ≤
          (x - 1) * (∑' n : ℕ, (n : ℝ) ^ (-x)) := by
        intro N
        calc 1 - ((N + 1 : ℕ) : ℝ) ^ (1 - x)
            = ∑ j ∈ Finset.range N,
                (((j + 1 : ℕ) : ℝ) ^ (1 - x) - ((j + 2 : ℕ) : ℝ) ^ (1 - x)) := (htel N).symm
          _ ≤ ∑ j ∈ Finset.range N, (x - 1) * ((j + 1 : ℕ) : ℝ) ^ (-x) :=
              Finset.sum_le_sum fun j _ => (hmvt_step (j + 1) (by omega)).2
          _ = (x - 1) * ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) ^ (-x) := (Finset.mul_sum _ _ _).symm
          _ ≤ (x - 1) * (∑' n : ℕ, (n : ℝ) ^ (-x)) := by
              refine mul_le_mul_of_nonneg_left ?_ hx_sub.le
              have hshift_sum : (∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) ^ (-x)) =
                  ∑ n ∈ Finset.range (N + 1), (n : ℝ) ^ (-x) := by
                rw [Finset.sum_range_succ', h0, add_zero]
              rw [hshift_sum]
              exact hsum_r.sum_le_tsum (Finset.range (N + 1)) fun n _ =>
                by by_cases hn : n = 0; · subst hn; rw [h0]
                   · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
      have ht_lim : Tendsto (fun N : ℕ => 1 - ((N + 1 : ℕ) : ℝ) ^ (1 - x)) atTop (𝓝 1) := by
        have ht0 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-(x - 1))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop hx_sub).comp
            (by simpa [Nat.cast_add] using
              (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        have hrew : (fun N : ℕ => 1 - ((N + 1 : ℕ) : ℝ) ^ (1 - x)) =
            fun N : ℕ => 1 - ((N + 1 : ℕ) : ℝ) ^ (-(x - 1)) := by
          funext N; congr 2; ring
        rw [hrew]; simpa using tendsto_const_nhds.sub ht0
      exact le_of_tendsto' ht_lim hN_le
    · -- Upper bound: partial sums ≤ x for all N
      have hpart_le : ∀ N : ℕ,
          (x - 1) * (∑ n ∈ Finset.range (N + 2), (n : ℝ) ^ (-x)) ≤ x := by
        intro N
        have hdecomp : ∑ n ∈ Finset.range (N + 2), (n : ℝ) ^ (-x) =
            1 + ∑ j ∈ Finset.range N, ((j + 2 : ℕ) : ℝ) ^ (-x) := by
          rw [Finset.sum_range_succ' _ (N + 1), h0, add_zero,
            Finset.sum_range_succ' _ N]
          have h1_term : ((0 + 1 : ℕ) : ℝ) ^ (-x) = 1 := by norm_num
          rw [h1_term, add_comm]
        rw [hdecomp, mul_add, mul_one, Finset.mul_sum]
        have hsum_le : ∑ j ∈ Finset.range N, (x - 1) * ((j + 2 : ℕ) : ℝ) ^ (-x) ≤ 1 := by
          calc ∑ j ∈ Finset.range N, (x - 1) * ((j + 2 : ℕ) : ℝ) ^ (-x)
              ≤ ∑ j ∈ Finset.range N,
                  (((j + 1 : ℕ) : ℝ) ^ (1 - x) - ((j + 2 : ℕ) : ℝ) ^ (1 - x)) :=
                Finset.sum_le_sum fun j _ => (hmvt_step (j + 1) (by omega)).1
            _ = 1 - ((N + 1 : ℕ) : ℝ) ^ (1 - x) := htel N
            _ ≤ 1 := by
                have : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ (1 - x) := Real.rpow_nonneg (by positivity) _
                linarith
        linarith
      have hlim_p : Tendsto
          (fun N : ℕ => (x - 1) * ∑ n ∈ Finset.range (N + 2), (n : ℝ) ^ (-x))
          atTop (𝓝 ((x - 1) * ∑' n : ℕ, (n : ℝ) ^ (-x))) :=
        (hsum_r.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)).const_mul (x - 1)
      exact le_of_tendsto' hlim_p hpart_le
  -- Now send x_k = 1 + 1 / (k + 1) → 1
  let xk (k : ℕ) : ℝ := 1 + 1 / ((k : ℝ) + 1)
  have hxk_gt1 : ∀ k : ℕ, 1 < xk k := fun k => by
    dsimp [xk]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
  have hxk_tend : Tendsto xk atTop (𝓝 (1 : ℝ)) := by
    simpa [xk] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hPQ_tend : Tendsto (fun k : ℕ => (SphericalGrossenchar.poleRemovedL1 ℚ (xk k : ℂ)).re)
      atTop (𝓝 (SphericalGrossenchar.residueL1 ℚ)) := by
    have hc : Tendsto (fun k : ℕ => (xk k : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hxk_tend
    have h1 := ((SphericalGrossenchar.differentiable_poleRemovedL1 (F := ℚ)).continuous.tendsto 1).comp hc
    exact (Complex.continuous_re.tendsto _).comp h1
  have hPQ_eq : ∀ k : ℕ,
      (SphericalGrossenchar.poleRemovedL1 ℚ (xk k : ℂ)).re =
        (xk k - 1) * (∑' n : ℕ, (n : ℝ) ^ (-xk k)) := by
    intro k
    have hne : (xk k : ℂ) ≠ 1 := by exact_mod_cast (hxk_gt1 k).ne'
    rw [SphericalGrossenchar.poleRemovedL1_eq_of_ne_one hne, hLQ_real (hxk_gt1 k)]
    have : ((xk k : ℂ) - 1) * ((∑' n : ℕ, (n : ℝ) ^ (-xk k) : ℝ) : ℂ) =
        (((xk k - 1) * ∑' n : ℕ, (n : ℝ) ^ (-xk k) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  simp_rw [hPQ_eq] at hPQ_tend
  have hge1 : 1 ≤ SphericalGrossenchar.residueL1 ℚ :=
    ge_of_tendsto' hPQ_tend fun k => (hzeta_sandwich (hxk_gt1 k)).1
  have hle1 : SphericalGrossenchar.residueL1 ℚ ≤ 1 :=
    le_of_tendsto_of_tendsto' hPQ_tend hxk_tend fun k => (hzeta_sandwich (hxk_gt1 k)).2
  exact le_antisymm hle1 hge1

/-- Coercion from `(Finset.range (N + 1)).filter Nat.Prime` to `Finset Nat.Primes`, exhausting
`Nat.Primes` along `atTop`. -/
private lemma prod_le_prod_real {ι : Type*} (T : Finset ι) (f₁ f₂ : ι → ℝ)
    (h0 : ∀ i ∈ T, 0 ≤ f₁ i) (hle : ∀ i ∈ T, f₁ i ≤ f₂ i) :
    (∏ i ∈ T, f₁ i) ≤ ∏ i ∈ T, f₂ i := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hs0 : 0 ≤ ∏ i ∈ s, f₁ i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hle a (Finset.mem_insert_self a s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
      hs0 ((h0 a (Finset.mem_insert_self a s)).trans (hle a (Finset.mem_insert_self a s)))

private def natPrimesBelowEmb (N : ℕ) :
    ↥((Finset.range (N + 1)).filter Nat.Prime) ↪ Nat.Primes where
  toFun q := ⟨q.1, (Finset.mem_filter.mp q.2).2⟩
  inj' _ _ h := Subtype.ext (congrArg (fun x : Nat.Primes => x.val) h)

private def natPrimesBelow (N : ℕ) : Finset Nat.Primes :=
  ((Finset.range (N + 1)).filter Nat.Prime).attach.map (natPrimesBelowEmb N)

private lemma mem_natPrimesBelow_iff {N : ℕ} {p : Nat.Primes} :
    p ∈ natPrimesBelow N ↔ p.val ≤ N := by
  unfold natPrimesBelow
  constructor
  · intro hp
    rcases Finset.mem_map.mp hp with ⟨q, _, hqp⟩
    have hval : q.1 = p.val := congrArg Subtype.val hqp
    have hlt : q.1 < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp q.2).1
    omega
  · intro hle
    have hmem : p.val ∈ (Finset.range (N + 1)).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), p.property⟩
    exact Finset.mem_map.mpr ⟨⟨p.val, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

private lemma tendsto_natPrimesBelow_atTop :
    Tendsto natPrimesBelow atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro S
  refine ⟨S.sup Subtype.val, fun N hN p hpS => ?_⟩
  exact mem_natPrimesBelow_iff.mpr (le_trans (Finset.le_sup (f := Subtype.val) hpS) hN)

private lemma prod_natPrimesBelow {M : Type*} [CommMonoid M] (N : ℕ) (f : ℕ → M) :
    (∏ p ∈ natPrimesBelow N, f p.val) =
      ∏ q ∈ (Finset.range (N + 1)).filter Nat.Prime, f q := by
  unfold natPrimesBelow
  rw [Finset.prod_map]
  exact Finset.prod_attach ((Finset.range (N + 1)).filter Nat.Prime) f

private lemma norm_finset_prod_sub_one_sw {ι : Type*} (S : Finset ι) (f : ι → ℂ) {ε : ℝ}
    (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hf : ∀ i ∈ S, ‖f i - 1‖ ≤ ε) :
    ‖(∏ i ∈ S, f i) - 1‖ ≤ ((2 : ℝ) ^ S.card - 1) * ε := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hfa : ‖f a - 1‖ ≤ ε := hf a (Finset.mem_insert_self a S)
    have hS : ‖(∏ i ∈ S, f i) - 1‖ ≤ ((2 : ℝ) ^ S.card - 1) * ε :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa_norm : ‖f a‖ ≤ 2 := by
      have h1 := norm_add_le (f a - 1) 1
      rw [sub_add_cancel, norm_one] at h1; linarith
    have hid : f a * (∏ i ∈ S, f i) - 1 = f a * ((∏ i ∈ S, f i) - 1) + (f a - 1) := by ring
    rw [hid]
    calc ‖f a * ((∏ i ∈ S, f i) - 1) + (f a - 1)‖
        ≤ ‖f a‖ * ‖(∏ i ∈ S, f i) - 1‖ + ‖f a - 1‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ 2 * (((2 : ℝ) ^ S.card - 1) * ε) + ε :=
          add_le_add (mul_le_mul hfa_norm hS (norm_nonneg _) zero_le_two) hfa
      _ = ((2 : ℝ) ^ (S.card + 1) - 1) * ε := by rw [pow_succ]; ring

private def primePlaceFiberEquivSW (F : Type*) [Field F] [NumberField F] :
    (Σ p : Nat.Primes, ↥(Arith.pPlaces F p.val)) ≃ Arith.FinPlace F where
  toFun x := x.2.1
  invFun w := ⟨w.resPrime, ⟨w, Arith.mem_pPlaces.mpr rfl⟩⟩
  left_inv x := by
    rcases x with ⟨p, ⟨w, hw⟩⟩
    have hp_eq : w.resPrime = p := Subtype.ext (Arith.mem_pPlaces.mp hw)
    cases hp_eq; rfl
  right_inv _ := rfl

private lemma hasProd_L_primes_sw (F : Type*) [Field F] [NumberField F] {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun p : Nat.Primes =>
        ∏ v ∈ Arith.pPlaces F p.val, (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹)
      ((1 : SphericalGrossenchar F).L s) := by
  have h2_gen : ∀ S_p : Finset (Arith.FinPlace F),
      (∏ c : ↥S_p, ((1 : SphericalGrossenchar F).eulerDen c.1 s)⁻¹) =
        ∏ v ∈ S_p, (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹ := by
    intro S_p
    rw [Finset.univ_eq_attach,
      S_p.prod_attach (fun v => ((1 : SphericalGrossenchar F).eulerDen v s)⁻¹)]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [SphericalGrossenchar.eulerDen, SphericalGrossenchar.euler_one, one_mul]
  have hp := (1 : SphericalGrossenchar F).L_hasProd hs
  refine ((primePlaceFiberEquivSW F).hasProd_iff.mpr hp).sigma fun p => ?_
  have h1 :
      HasProd
        (fun c : ↥(Arith.pPlaces F p.val) =>
          (((fun w => ((1 : SphericalGrossenchar F).eulerDen w s)⁻¹) ∘ primePlaceFiberEquivSW F)
            ⟨p, c⟩))
        (∏ c : ↥(Arith.pPlaces F p.val), ((1 : SphericalGrossenchar F).eulerDen c.1 s)⁻¹) :=
    hasProd_fintype _
  exact (h2_gen (Arith.pPlaces F p.val)) ▸ h1

private lemma norm_natCast_cpow_re_sw {q : ℕ} (hq : 1 ≤ q) (w : ℂ) :
    ‖(q : ℂ) ^ w‖ = (q : ℝ) ^ w.re := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [← Complex.ofReal_natCast, ofReal_cpow_eq_exp_sw hq_pos w, Complex.norm_exp,
    Real.rpow_def_of_pos hq_pos]
  congr 1
  have : (w * (Real.log (q : ℝ) : ℂ)).re = w.re * Real.log (q : ℝ) := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [this, mul_comm]

private lemma natCast_pow_cpow_eq_pow_sw {q : ℕ} (hq : 1 ≤ q) (a : ℕ) (w : ℂ) :
    (((q ^ a : ℕ) : ℂ) ^ w) = ((q : ℂ) ^ w) ^ a := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hqa_pos : (0 : ℝ) < ((q ^ a : ℕ) : ℝ) := by positivity
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast (q : ℕ),
    ofReal_cpow_eq_exp_sw hqa_pos w, ofReal_cpow_eq_exp_sw hq_pos w,
    ← Complex.exp_nat_mul]
  congr 1
  rw [Nat.cast_pow, Real.log_pow]
  push_cast; ring

private def finPlaceRatEquivSW2 : Arith.FinPlace ℚ ≃ Nat.Primes :=
  Equiv.ofBijective Arith.FinPlace.resPrime
    ⟨Arith.FinPlace.resPrime_injective (Module.finrank_self ℚ),
      Arith.FinPlace.resPrime_surjective⟩

private lemma hasProd_L_rat_inv_sw {x : ℝ} (hx1 : 1 < x) :
    HasProd (fun p : Nat.Primes => (1 - (p.val : ℂ) ^ (-(x : ℂ))))
      (((1 : SphericalGrossenchar ℚ).L (x : ℂ))⁻¹) := by
  have hs1 : 1 < (x : ℂ).re := by simpa using hx1
  have hLQ_prod : HasProd (fun p : Nat.Primes => ((1 - (p.val : ℂ) ^ (-(x : ℂ)))⁻¹))
      ((1 : SphericalGrossenchar ℚ).L (x : ℂ)) := by
    refine (finPlaceRatEquivSW2.symm.hasProd_iff.mpr
      ((1 : SphericalGrossenchar ℚ).L_hasProd hs1)).congr fun T =>
      Finset.prod_congr rfl fun p _ => ?_
    dsimp only [Function.comp_apply]
    set v : Arith.FinPlace ℚ := finPlaceRatEquivSW2.symm p
    have hv_abs : v.asIdeal.absNorm = p.val := by
      rw [v.absNorm_of_rank_one (Module.finrank_self ℚ)]
      exact congrArg Subtype.val (finPlaceRatEquivSW2.apply_symm_apply p)
    change ((1 : SphericalGrossenchar ℚ).eulerDen v (x : ℂ))⁻¹ = _
    rw [SphericalGrossenchar.eulerDen, SphericalGrossenchar.euler_one, one_mul, hv_abs]
  -- Nonvanishing of L_ℚ(x) via exp(- ∑_p log(1 - p^(-x)))
  have hlog_sum : Summable (fun n : ℕ => if n.Prime then -Real.log (1 - (n : ℝ) ^ (-x)) else 0) := by
    have hdom : Summable (fun n : ℕ => 2 * (n : ℝ) ^ (-x)) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left 2
    refine hdom.of_nonneg_of_le (fun n => by
        split_ifs with hp
        · have hp1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hp.one_lt
          have hr_lt : (n : ℝ) ^ (-x) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
          have hr_nn : 0 ≤ (n : ℝ) ^ (-x) := Real.rpow_nonneg (zero_lt_one.trans hp1).le _
          exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
        · exact le_rfl)
      fun n => ?_
    split_ifs with hp
    · have hp2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp.two_le
      have hr_le : (n : ℝ) ^ (-x) ≤ 1 / 2 := by
        calc (n : ℝ) ^ (-x) ≤ (n : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = 1 / (n : ℝ) := by rw [Real.rpow_neg_one, one_div]
          _ ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hp2
      have hr_nn : 0 ≤ (n : ℝ) ^ (-x) := Real.rpow_nonneg (by linarith) _
      have hpos : 0 < 1 - (n : ℝ) ^ (-x) := by linarith
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at h1
      have h2 : (1 - (n : ℝ) ^ (-x))⁻¹ - 1 ≤ 2 * (n : ℝ) ^ (-x) := by
        have hid_inv : (1 - (n : ℝ) ^ (-x))⁻¹ - 1 = (n : ℝ) ^ (-x) / (1 - (n : ℝ) ^ (-x)) := by
          field_simp [hpos.ne']; ring
        rw [hid_inv]
        calc (n : ℝ) ^ (-x) / (1 - (n : ℝ) ^ (-x))
            ≤ (n : ℝ) ^ (-x) / (1 / 2) := div_le_div_of_nonneg_left hr_nn (by norm_num) (by linarith)
          _ = 2 * (n : ℝ) ^ (-x) := by ring
      linarith
    · refine mul_nonneg zero_le_two ?_
      by_cases h0 : n = 0
      · subst h0; simp [Real.zero_rpow (by linarith : -x ≠ 0)]
      · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hlog_p : HasSum (fun p : Nat.Primes => ((-Real.log (1 - (p.val : ℝ) ^ (-x)) : ℝ) : ℂ))
      (((∑' n : ℕ, if n.Prime then -Real.log (1 - (n : ℝ) ^ (-x)) else 0 : ℝ)) : ℂ) := by
    have hcomp : ((fun n : ℕ => if n.Prime then -Real.log (1 - (n : ℝ) ^ (-x)) else 0) ∘
        (Subtype.val : Nat.Primes → ℕ)) =
        fun p : Nat.Primes => -Real.log (1 - (p.val : ℝ) ^ (-x)) := by ext p; simp [p.property]
    have hr : HasSum (fun p : Nat.Primes => -Real.log (1 - (p.val : ℝ) ^ (-x)))
        (∑' n : ℕ, if n.Prime then -Real.log (1 - (n : ℝ) ^ (-x)) else 0) := by
      rw [← hcomp]
      refine (Subtype.val_injective.hasSum_iff ?_).mpr hlog_sum.hasSum
      intro n hn; have hnp : ¬ n.Prime := fun hp => hn ⟨⟨n, hp⟩, rfl⟩; simp [hnp]
    refine ((Complex.continuous_ofReal.tendsto _).comp hr).congr fun T => ?_
    dsimp only [Function.comp_apply]; push_cast; rfl
  have hexp_p : HasProd (fun p : Nat.Primes => ((1 - (p.val : ℂ) ^ (-(x : ℂ)))⁻¹))
      (Complex.exp (((∑' n : ℕ, if n.Prime then -Real.log (1 - (n : ℝ) ^ (-x)) else 0 : ℝ)) : ℂ)) := by
    refine hlog_p.cexp.congr fun T => Finset.prod_congr rfl fun p _ => ?_
    dsimp only [Function.comp_apply]
    have hp1 : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
    have hpos : 0 < 1 - (p.val : ℝ) ^ (-x) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
    rw [← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hpos, Complex.ofReal_inv,
      ← Complex.ofReal_natCast (p.val : ℕ),
      show -(x : ℂ) = ((-x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (zero_lt_one.trans hp1).le]
    push_cast; rfl
  have hLQ_ne : (1 : SphericalGrossenchar ℚ).L (x : ℂ) ≠ 0 := by
    rw [hLQ_prod.unique hexp_p]; exact Complex.exp_ne_zero _
  refine ((continuousAt_inv₀ hLQ_ne).tendsto.comp hLQ_prod).congr fun T => ?_
  dsimp only [Function.comp_apply]
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun p _ => inv_inv _

set_option maxHeartbeats 800000 in
private lemma exists_sieveWeight_holomorphic_factor {c : CubicCoeffs} (hc : NoRatRoot c) :
    have : Fact (Irreducible (cubicPolyRat c)) := ⟨irreducible_cubicPolyRat hc⟩
    have : NumberField (CubicField c) := cubicNumberField c
    ∃ G_w : ℂ → ℂ,
      DifferentiableOn ℂ G_w {s : ℂ | (4 / 5 : ℝ) < s.re} ∧
      (∃ C_G : ℝ, 0 < C_G ∧ ∀ s ∈ ({s : ℂ | (4 / 5 : ℝ) < s.re} : Set ℂ), ‖G_w s‖ ≤ C_G) ∧
      ∀ {s : ℂ}, 1 < s.re →
        HasProd
          (fun p : Nat.Primes =>
            ∑' a : ℕ, (normSievePrimePow c p.val a : ℂ) * ((p.val : ℂ) ^ (-s)) ^ a)
          ((1 : SphericalGrossenchar (CubicField c)).L s * G_w s) := by
  have : Fact (Irreducible (cubicPolyRat c)) := ⟨irreducible_cubicPolyRat hc⟩
  let K := CubicField c
  have : NumberField K := cubicNumberField c
  have hK3 : Module.finrank ℚ K = 3 := finrank_cubicField c
  have hdisc_pos : 0 < (discCubic c).natAbs :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (discCubic_ne_zero hc))
  obtain ⟨N_bad, hNbad_pos, hNbad⟩ := exists_bad_index_nuCubic_eq_card_ones hc
  let U_0 : Set ℂ := {s : ℂ | (4 / 5 : ℝ) < s.re}
  have hU0_open : IsOpen U_0 := isOpen_lt continuous_const Complex.continuous_re
  -- Local inverse Dedekind factor and local sieve factor
  let invLK (p : Nat.Primes) (s : ℂ) : ℂ :=
    ∏ v ∈ Arith.pPlaces K p.val, (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))
  let F_loc (p : Nat.Primes) (s : ℂ) : ℂ :=
    ∑' a : ℕ, (normSievePrimePow c p.val a : ℂ) * ((p.val : ℂ) ^ (-s)) ^ a
  let g_loc (p : Nat.Primes) (s : ℂ) : ℂ := invLK p s * F_loc p s
  -- Entirety & nonvanishing of invLK p on Re(s) > 0
  have hcpow_diff : ∀ {q : ℕ}, 2 ≤ q → Differentiable ℂ (fun s : ℂ => (q : ℂ) ^ (-s)) := by
    intro q hq2
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hq2)
    have hfn : (fun s : ℂ => (q : ℂ) ^ (-s)) =
        fun s : ℂ => Complex.exp ((-s) * (Real.log (q : ℝ) : ℂ)) := by
      ext s; rw [← Complex.ofReal_natCast, ofReal_cpow_eq_exp_sw hq_pos (-s)]
    rw [hfn]; exact ((differentiable_id.neg).mul_const _).cexp
  have hinvLK_diff : ∀ p : Nat.Primes, DifferentiableOn ℂ (invLK p) U_0 := by
    intro p
    have h1 := DifferentiableOn.finsetProd (u := Arith.pPlaces K p.val)
      (f := fun (v : Arith.FinPlace K) (s : ℂ) => 1 - (v.asIdeal.absNorm : ℂ) ^ (-s))
      (s := U_0) fun v _ =>
        ((hcpow_diff (NumberField.HeightOneSpectrum.one_lt_absNorm v)).const_sub 1).differentiableOn
    exact h1.congr fun s _ => by simp only [Finset.prod_apply, invLK]
  have hinvLK_ne : ∀ (p : Nat.Primes) {s : ℂ}, 0 < s.re → invLK p s ≠ 0 := by
    intro p s hs
    refine Finset.prod_ne_zero_iff.mpr fun v _ h0 => ?_
    have hq2 : 2 ≤ v.asIdeal.absNorm := NumberField.HeightOneSpectrum.one_lt_absNorm v
    have hq1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le one_lt_two hq2)
    have heq : (v.asIdeal.absNorm : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
    have hn := norm_natCast_cpow_re_sw (by omega : 1 ≤ v.asIdeal.absNorm) (-s)
    rw [heq, norm_one, Complex.neg_re] at hn
    linarith [Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_neg_of_pos hs)]
  have hinvLK_le8 : ∀ (p : Nat.Primes) {s : ℂ}, 0 ≤ s.re → ‖invLK p s‖ ≤ 8 := by
    intro p s hs
    have hcard : (Arith.pPlaces K p.val).card ≤ 3 := by
      have : Fact p.val.Prime := ⟨p.property⟩
      exact (Arith.card_pPlaces_le K p.val).trans hK3.le
    calc ‖invLK p s‖
        = ∏ v ∈ Arith.pPlaces K p.val, ‖1 - (v.asIdeal.absNorm : ℂ) ^ (-s)‖ := by
          dsimp [invLK]; exact norm_prod _ _
      _ ≤ ∏ _v ∈ Arith.pPlaces K p.val, (2 : ℝ) := by
          refine prod_le_prod_real (Arith.pPlaces K p.val)
            (fun v : Arith.FinPlace K => ‖1 - (v.asIdeal.absNorm : ℂ) ^ (-s)‖)
            (fun _ => (2 : ℝ))
            (fun _ _ => norm_nonneg _) (fun v _ => ?_)
          have hq1 : 1 ≤ v.asIdeal.absNorm :=
            le_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)
          calc ‖1 - (v.asIdeal.absNorm : ℂ) ^ (-s)‖
              ≤ ‖(1 : ℂ)‖ + ‖(v.asIdeal.absNorm : ℂ) ^ (-s)‖ := norm_sub_le _ _
            _ = 1 + (v.asIdeal.absNorm : ℝ) ^ (-s.re) := by
                rw [norm_one, ← Complex.neg_re, norm_natCast_cpow_re_sw hq1 (-s)]
            _ ≤ 1 + 1 := add_le_add_right
                (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq1) (by linarith)) 1
            _ = 2 := by norm_num
      _ = (2 : ℝ) ^ (Arith.pPlaces K p.val).card := by simp
      _ ≤ (2 : ℝ) ^ (3 : ℕ) := pow_le_pow_right₀ one_le_two hcard
      _ = 8 := by norm_num
  -- Differentiability & uniform bound of F_loc p on U_0 for EVERY prime p
  have hFloc_diff_and_bd : ∀ p : Nat.Primes,
      DifferentiableOn ℂ (F_loc p) U_0 ∧
        ∃ M_F : ℝ, 0 < M_F ∧ ∀ s ∈ U_0, ‖F_loc p s‖ ≤ M_F := by
    intro p
    let B_p : ℝ := 4 * ((p.val ^ (2 * padicValNat p.val (discCubic c).natAbs + 1) : ℕ) : ℝ)
    have hBp_pos : 0 < B_p := by
      have : 1 ≤ p.val ^ (2 * padicValNat p.val (discCubic c).natAbs + 1) :=
        Nat.one_le_pow _ _ p.property.pos
      dsimp [B_p]; positivity
    set r_p : ℝ := (p.val : ℝ) ^ (-(4 / 5 : ℝ))
    have hp1 : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
    have hrp_nn : 0 ≤ r_p := Real.rpow_nonneg (zero_lt_one.trans hp1).le _
    have hrp_lt1 : r_p < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
    have hmaj : Summable (fun a : ℕ => B_p * r_p ^ a) :=
      (summable_geometric_of_lt_one hrp_nn hrp_lt1).mul_left B_p
    have hterm_bd : ∀ (a : ℕ) {s : ℂ}, s ∈ U_0 →
        ‖(normSievePrimePow c p.val a : ℂ) * ((p.val : ℂ) ^ (-s)) ^ a‖ ≤ B_p * r_p ^ a := by
      intro a s hs
      change (4 / 5 : ℝ) < s.re at hs
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (normSievePrimePow_nonneg c p.property a), norm_pow,
        norm_natCast_cpow_re_sw p.property.one_lt.le (-s), Complex.neg_re]
      have hpow_le : ((p.val : ℝ) ^ (-s.re)) ^ a ≤ r_p ^ a :=
        pow_le_pow_left₀ (Real.rpow_nonneg (zero_lt_one.trans hp1).le _)
          (Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)) a
      exact mul_le_mul (normSievePrimePow_le_uniform hc p.property a) hpow_le
        (by positivity) hBp_pos.le
    have hdiff : DifferentiableOn ℂ (F_loc p) U_0 :=
      Complex.differentiableOn_tsum_of_summable_norm hmaj
        (fun a => (((hcpow_diff p.property.two_le).pow a).const_mul _).differentiableOn)
        hU0_open (fun a s hs => hterm_bd a hs)
    refine ⟨hdiff, ∑' a : ℕ, B_p * r_p ^ a, ?_, fun s hs => ?_⟩
    · rw [tsum_mul_left, tsum_geometric_of_lt_one hrp_nn hrp_lt1]
      exact mul_pos hBp_pos (inv_pos.mpr (sub_pos.mpr hrp_lt1))
    · have hsum_norm : Summable (fun a : ℕ =>
          ‖(normSievePrimePow c p.val a : ℂ) * ((p.val : ℂ) ^ (-s)) ^ a‖) :=
        hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) fun a => hterm_bd a hs
      exact (norm_tsum_le_tsum_norm hsum_norm).trans
        (Summable.tsum_le_tsum (fun a => hterm_bd a hs) hsum_norm hmaj)
  -- Good-prime tail bound: for p.val ≥ N_tail, ‖g_loc p s - 1‖ ≤ 300 * p^(-8/5) ≤ 1/2 on U_0
  obtain ⟨N_tail, hN_tail_ge⟩ :
      ∃ N_tail : ℕ, max 1000 ((discCubic c).natAbs + N_bad + 1) ≤ N_tail := ⟨_, le_rfl⟩
  have hg_tail_bd : ∀ {p : Nat.Primes}, N_tail ≤ p.val → ∀ {s : ℂ}, s ∈ U_0 →
      ‖g_loc p s - 1‖ ≤ 300 * (p.val : ℝ) ^ (-(8 / 5 : ℝ)) ∧
        300 * (p.val : ℝ) ^ (-(8 / 5 : ℝ)) ≤ 1 / 2 := by
    intro p hpN s hs
    change (4 / 5 : ℝ) < s.re at hs
    have hp1000 : 1000 ≤ p.val := le_trans (le_max_left _ _) (hN_tail_ge.trans hpN)
    have hp_gt : (discCubic c).natAbs + N_bad < p.val :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) (hN_tail_ge.trans hpN))
    have hcop_disc : Nat.Coprime p.val (discCubic c).natAbs := by
      rw [p.property.coprime_iff_not_dvd]; intro hd
      have := Nat.le_of_dvd hdisc_pos hd; omega
    have hndvd_bad : ¬ (p.val ∣ N_bad) := by
      intro hd; have := Nat.le_of_dvd hNbad_pos hd; omega
    have hnu_ones : nuCubic c p.val = (Arith.Prime.PIT.ones K p).card :=
      hNbad p.property hndvd_bad
    have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
    have hp_ge1000 : (1000 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast hp1000
    have hp_ge1 : (1 : ℝ) ≤ (p.val : ℝ) := by linarith
    set u : ℂ := (p.val : ℂ) ^ (-s)
    set r45 : ℝ := (p.val : ℝ) ^ (-(4 / 5 : ℝ))
    set r85 : ℝ := (p.val : ℝ) ^ (-(8 / 5 : ℝ))
    have hr45_sq : r45 ^ 2 = r85 := by
      dsimp [r45, r85]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp_pos.le]; norm_num
    have hr85_le : r85 ≤ 1 / 10000 := by
      have h1000 : (1000 : ℝ) ^ (-(8 / 5 : ℝ)) ≤ 1 / 10000 := by
        have h10 : (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) := by norm_num
        rw [h10, ← Real.rpow_natCast (10 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
        calc (10 : ℝ) ^ ((3 : ℝ) * -(8 / 5 : ℝ))
            ≤ (10 : ℝ) ^ (-(4 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 1 / 10000 := by norm_num
      refine le_trans ?_ h1000
      dsimp [r85]
      rw [Real.rpow_neg hp_pos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1000)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_le_rpow (by norm_num) hp_ge1000 (by norm_num))
    have hr85_nn : 0 ≤ r85 := by dsimp [r85]; positivity
    have h300_half : 300 * r85 ≤ 1 / 2 := by linarith
    have hu_le : ‖u‖ ≤ r45 := by
      dsimp [u, r45]; rw [norm_natCast_cpow_re_sw p.property.one_lt.le (-s), Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
    have hu_sq : ‖u‖ ^ 2 ≤ r85 := hr45_sq ▸ pow_le_pow_left₀ (norm_nonneg u) hu_le 2
    have hu_cent : ‖u‖ ≤ 1 / 100 := by
      by_contra hgt; push Not at hgt
      have : (1 / 10000 : ℝ) < ‖u‖ ^ 2 := by nlinarith
      linarith
    -- 1. Bound invLK p s - (1 - ν * u)
    set S_1 : Finset (Arith.FinPlace K) := Arith.Prime.PIT.ones K p
    set S_hi : Finset (Arith.FinPlace K) := (Arith.pPlaces K p.val).filter (fun v => ¬ v.f = 1)
    have hcard_all : (Arith.pPlaces K p.val).card ≤ 3 := by
      have : Fact p.val.Prime := ⟨p.property⟩
      exact (Arith.card_pPlaces_le K p.val).trans hK3.le
    have hhi_le3 : S_hi.card ≤ 3 := (Finset.card_filter_le _ _).trans hcard_all
    set ν : ℕ := nuCubic c p.val
    have hν3 : ν ≤ 3 := nuCubic_prime_le_three c p.property
    have hinv_split : invLK p s =
        (1 - u) ^ ν * ∏ v ∈ S_hi, (1 - (v.asIdeal.absNorm : ℂ) ^ (-s)) := by
      dsimp [invLK]
      rw [← Finset.prod_filter_mul_prod_filter_not (Arith.pPlaces K p.val)
        (fun v : Arith.FinPlace K => v.f = 1)]
      congr 1
      have hS1_eq : (Arith.pPlaces K p.val).filter (fun v => v.f = 1) = S_1 := rfl
      rw [hS1_eq, show ν = S_1.card from hnu_ones, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun v hv => ?_
      obtain ⟨hmem, hf1⟩ := Finset.mem_filter.mp hv
      have habs : v.asIdeal.absNorm = p.val := by
        rw [v.absNorm_eq, Arith.mem_pPlaces.mp hmem, hf1, pow_one]
      rw [habs]
    have h1mu_pow_sub : ‖(1 - u) ^ ν - (1 - (ν : ℂ) * u)‖ ≤ 4 * r85 := by
      rcases (by omega : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3) with hν | hν | hν | hν
      · rw [hν]; simp; positivity
      · rw [hν]; simp; positivity
      · rw [hν]; push_cast
        have : (1 - u) ^ 2 - (1 - 2 * u) = u ^ 2 := by ring
        rw [this, norm_pow]; linarith
      · rw [hν]; push_cast
        have : (1 - u) ^ 3 - (1 - 3 * u) = u ^ 2 * (3 - u) := by ring
        rw [this, norm_mul, norm_pow]
        have h3u : ‖(3 : ℂ) - u‖ ≤ 4 := by
          have h3norm : ‖(3 : ℂ)‖ = 3 := by norm_num
          calc ‖(3 : ℂ) - u‖ ≤ ‖(3 : ℂ)‖ + ‖u‖ := norm_sub_le _ _
            _ ≤ 3 + 1 / 100 := by linarith
            _ ≤ 4 := by norm_num
        nlinarith [sq_nonneg ‖u‖]
    have h1mu_pow_le2 : ‖(1 - u) ^ ν‖ ≤ 2 := by
      have h1 : ‖1 - (ν : ℂ) * u‖ ≤ 3 / 2 := by
        have hνc : ‖(ν : ℂ)‖ ≤ 3 := by
          rw [Complex.norm_natCast]; exact_mod_cast hν3
        calc ‖1 - (ν : ℂ) * u‖ ≤ ‖(1 : ℂ)‖ + ‖(ν : ℂ)‖ * ‖u‖ := by
              rw [← norm_mul]; exact norm_sub_le _ _
          _ ≤ 1 + 3 * (1 / 100) := by rw [norm_one]; nlinarith [norm_nonneg u]
          _ ≤ 3 / 2 := by norm_num
      have h2 := norm_add_le ((1 - u) ^ ν - (1 - (ν : ℂ) * u)) (1 - (ν : ℂ) * u)
      rw [sub_add_cancel] at h2; linarith
    have hShi_sub : ‖(∏ v ∈ S_hi, (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))) - 1‖ ≤ 7 * r85 := by
      have hv_bd : ∀ v ∈ S_hi, ‖(1 - (v.asIdeal.absNorm : ℂ) ^ (-s)) - 1‖ ≤ r85 := by
        intro v hv
        obtain ⟨hmem, hf_ne1⟩ := Finset.mem_filter.mp hv
        have hf2 : 2 ≤ v.f := by have := v.f_pos; omega
        rw [sub_right_comm, sub_self, zero_sub, norm_neg,
          norm_natCast_cpow_re_sw (le_of_lt (NumberField.HeightOneSpectrum.one_lt_absNorm v)),
          Complex.neg_re, v.absNorm_eq, Arith.mem_pPlaces.mp hmem, Nat.cast_pow,
          ← Real.rpow_natCast (p.val : ℝ) v.f, ← Real.rpow_mul hp_pos.le]
        have hexp_le : (v.f : ℝ) * (-s.re) ≤ -(8 / 5 : ℝ) := by
          have hf2' : (2 : ℝ) ≤ (v.f : ℝ) := by exact_mod_cast hf2
          nlinarith
        exact Real.rpow_le_rpow_of_exponent_le hp_ge1 hexp_le
      have h1 := norm_finset_prod_sub_one_sw S_hi _ hr85_nn (by linarith) hv_bd
      have h2pow : (2 : ℝ) ^ S_hi.card ≤ 8 :=
        le_trans (pow_le_pow_right₀ one_le_two hhi_le3) (by norm_num)
      nlinarith
    have hinv_sub : ‖invLK p s - (1 - (ν : ℂ) * u)‖ ≤ 18 * r85 := by
      rw [hinv_split]
      have hid : (1 - u) ^ ν * (∏ v ∈ S_hi, (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))) -
          (1 - (ν : ℂ) * u) =
          (1 - u) ^ ν * ((∏ v ∈ S_hi, (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))) - 1) +
            ((1 - u) ^ ν - (1 - (ν : ℂ) * u)) := by ring
      rw [hid]
      calc ‖(1 - u) ^ ν * ((∏ v ∈ S_hi, (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))) - 1) +
              ((1 - u) ^ ν - (1 - (ν : ℂ) * u))‖
          ≤ ‖(1 - u) ^ ν‖ * ‖(∏ v ∈ S_hi, (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))) - 1‖ +
              ‖(1 - u) ^ ν - (1 - (ν : ℂ) * u)‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ 2 * (7 * r85) + 4 * r85 :=
            add_le_add (mul_le_mul h1mu_pow_le2 hShi_sub (norm_nonneg _) zero_le_two) h1mu_pow_sub
        _ = 18 * r85 := by ring
    have hinv_le3 : ‖invLK p s‖ ≤ 3 := by
      have h1 : ‖1 - (ν : ℂ) * u‖ ≤ 3 / 2 := by
        have hνc : ‖(ν : ℂ)‖ ≤ 3 := by rw [Complex.norm_natCast]; exact_mod_cast hν3
        calc ‖1 - (ν : ℂ) * u‖ ≤ ‖(1 : ℂ)‖ + ‖(ν : ℂ)‖ * ‖u‖ := by
              rw [← norm_mul]; exact norm_sub_le _ _
          _ ≤ 1 + 3 * (1 / 100) := by rw [norm_one]; nlinarith [norm_nonneg u]
          _ ≤ 3 / 2 := by norm_num
      have h2 := norm_add_le (invLK p s - (1 - (ν : ℂ) * u)) (1 - (ν : ℂ) * u)
      rw [sub_add_cancel] at h2; linarith
    -- 2. Closed form & bound for F_loc p s - (1 + ν * u)
    obtain ⟨hconst_a, hle12_a, hdiff60⟩ := normSievePrimePow_of_coprime_disc c p.property hcop_disc
    set α_p : ℝ := normSievePrimePow c p.val 1
    have hα_nn : 0 ≤ α_p := normSievePrimePow_nonneg c p.property 1
    have hα_12 : α_p ≤ 12 := hle12_a le_rfl
    have hFloc_eq : F_loc p s = 1 + (α_p : ℂ) * u * (1 - u)⁻¹ := by
      dsimp [F_loc]
      have hu_lt1 : ‖u‖ < 1 := by linarith
      have hsum_u : Summable (fun a : ℕ => u ^ a) := summable_geometric_of_norm_lt_one hu_lt1
      have hsum_f : Summable (fun a : ℕ => (normSievePrimePow c p.val a : ℂ) * u ^ a) := by
        refine Summable.of_norm <| (summable_geometric_of_lt_one (norm_nonneg u) hu_lt1 |>.mul_left 12).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun a => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (normSievePrimePow_nonneg c p.property a), norm_pow]
        by_cases ha0 : a = 0
        · subst ha0; simp [normSievePrimePow_zero]
        · exact mul_le_mul_of_nonneg_right (hle12_a (Nat.pos_of_ne_zero ha0)) (by positivity)
      rw [hsum_f.tsum_eq_zero_add]
      simp only [normSievePrimePow_zero, Complex.ofReal_one, one_mul, pow_zero]
      congr 1
      have hshift : (fun a : ℕ => (normSievePrimePow c p.val (a + 1) : ℂ) * u ^ (a + 1)) =
          fun a : ℕ => ((α_p : ℂ) * u) * u ^ a := by
        funext a
        have hc1 : normSievePrimePow c p.val (a + 1) = α_p :=
          (hconst_a (by omega)).trans (hconst_a le_rfl).symm
        rw [hc1, pow_succ]; ring
      rw [hshift, tsum_mul_left, tsum_geometric_of_norm_lt_one hu_lt1]
    have h1mu_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - u‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) u
      rw [norm_one] at h1; linarith
    have h1mu_ne : (1 : ℂ) - u ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h1mu_ge; norm_num at h1mu_ge
    have hFloc_sub : ‖F_loc p s - (1 + (ν : ℂ) * u)‖ ≤ 84 * r85 := by
      rw [hFloc_eq]
      have hid : (1 + (α_p : ℂ) * u * (1 - u)⁻¹) - (1 + (ν : ℂ) * u) =
          (((α_p - (ν : ℝ) : ℝ) : ℂ) * u) + ((α_p : ℂ) * u ^ 2) / (1 - u) := by
        push_cast; field_simp [h1mu_ne]; ring
      rw [hid]
      have hp1_r45 : (60 / (p.val : ℝ)) * r45 ≤ 60 * r85 := by
        have h1 : (p.val : ℝ)⁻¹ * r45 = (p.val : ℝ) ^ (-(9 / 5 : ℝ)) := by
          dsimp [r45]
          rw [← Real.rpow_neg_one, ← Real.rpow_add hp_pos]
          norm_num
        have h2 : (p.val : ℝ) ^ (-(9 / 5 : ℝ)) ≤ r85 :=
          Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)
        calc (60 / (p.val : ℝ)) * r45 = 60 * ((p.val : ℝ)⁻¹ * r45) := by ring
          _ = 60 * (p.val : ℝ) ^ (-(9 / 5 : ℝ)) := by rw [h1]
          _ ≤ 60 * r85 := mul_le_mul_of_nonneg_left h2 (by norm_num)
      have hterm1 : ‖(((α_p - (ν : ℝ) : ℝ) : ℂ) * u)‖ ≤ 60 * r85 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul hdiff60 hu_le (norm_nonneg _) (by positivity)).trans hp1_r45
      have hterm2 : ‖((α_p : ℂ) * u ^ 2) / (1 - u)‖ ≤ 24 * r85 := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα_nn, norm_pow]
        calc (α_p * ‖u‖ ^ 2) / ‖1 - u‖
            ≤ (12 * r85) / (1 / 2) :=
              div_le_div₀ (by positivity)
                (mul_le_mul hα_12 hu_sq (sq_nonneg _) (by norm_num)) (by norm_num) h1mu_ge
          _ = 24 * r85 := by ring
      exact (norm_add_le _ _).trans (by linarith)
    -- 3. Combine invLK p s * F_loc p s - 1
    refine ⟨?_, h300_half⟩
    dsimp [g_loc]
    have hid : invLK p s * F_loc p s - 1 =
        invLK p s * (F_loc p s - (1 + (ν : ℂ) * u)) +
          (invLK p s - (1 - (ν : ℂ) * u)) * (1 + (ν : ℂ) * u) - ((ν : ℂ) * u) ^ 2 := by ring
    rw [hid]
    have h1nu_le2 : ‖1 + (ν : ℂ) * u‖ ≤ 2 := by
      have hνc : ‖(ν : ℂ)‖ ≤ 3 := by rw [Complex.norm_natCast]; exact_mod_cast hν3
      calc ‖1 + (ν : ℂ) * u‖ ≤ ‖(1 : ℂ)‖ + ‖(ν : ℂ)‖ * ‖u‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ 1 + 3 * (1 / 100) := by rw [norm_one]; nlinarith [norm_nonneg u]
        _ ≤ 2 := by norm_num
    have hnu_u_sq : ‖((ν : ℂ) * u) ^ 2‖ ≤ 9 * r85 := by
      rw [norm_pow, norm_mul]
      have hνc : ‖(ν : ℂ)‖ ≤ 3 := by rw [Complex.norm_natCast]; exact_mod_cast hν3
      calc (‖(ν : ℂ)‖ * ‖u‖) ^ 2 = ‖(ν : ℂ)‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2
        _ ≤ 3 ^ 2 * r85 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hνc 2) hu_sq
            (sq_nonneg _) (by norm_num)
        _ = 9 * r85 := by norm_num
    have hp1 : ‖invLK p s * (F_loc p s - (1 + (ν : ℂ) * u))‖ ≤ 252 * r85 := by
      rw [norm_mul]
      calc ‖invLK p s‖ * ‖F_loc p s - (1 + (ν : ℂ) * u)‖
          ≤ 3 * (84 * r85) := mul_le_mul hinv_le3 hFloc_sub (norm_nonneg _) (by norm_num)
        _ = 252 * r85 := by ring
    have hp2 : ‖(invLK p s - (1 - (ν : ℂ) * u)) * (1 + (ν : ℂ) * u)‖ ≤ 36 * r85 := by
      rw [norm_mul]
      calc ‖invLK p s - (1 - (ν : ℂ) * u)‖ * ‖1 + (ν : ℂ) * u‖
          ≤ (18 * r85) * 2 := mul_le_mul hinv_sub h1nu_le2 (norm_nonneg _) (by positivity)
        _ = 36 * r85 := by ring
    have htri : ‖invLK p s * (F_loc p s - (1 + (ν : ℂ) * u)) +
        (invLK p s - (1 - (ν : ℂ) * u)) * (1 + (ν : ℂ) * u) - ((ν : ℂ) * u) ^ 2‖ ≤
        ‖invLK p s * (F_loc p s - (1 + (ν : ℂ) * u))‖ +
          ‖(invLK p s - (1 - (ν : ℂ) * u)) * (1 + (ν : ℂ) * u)‖ + ‖((ν : ℂ) * u) ^ 2‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    linarith
  -- Split Nat.Primes into S_head = natPrimesBelow N_tail and its complement
  let S_head : Finset Nat.Primes := natPrimesBelow N_tail
  have hnot_Shead_ge : ∀ p : {p : Nat.Primes // p ∉ S_head}, N_tail ≤ p.1.val := by
    intro p_sub
    by_contra hlt
    exact p_sub.2 (mem_natPrimesBelow_iff.mpr (Nat.le_of_lt (not_le.mp hlt)))
  let G_head (s : ℂ) : ℂ := ∏ p ∈ S_head, g_loc p s
  let logTerm (p : {p : Nat.Primes // p ∉ S_head}) (s : ℂ) : ℂ := Complex.log (g_loc p.1 s)
  let G_tail (s : ℂ) : ℂ := Complex.exp (∑' p : {p : Nat.Primes // p ∉ S_head}, logTerm p s)
  let G_w (s : ℂ) : ℂ := G_head s * G_tail s
  -- Holomorphicity and uniform boundedness of G_w on U_0
  have hGhead_diff : DifferentiableOn ℂ G_head U_0 := by
    have h1 := DifferentiableOn.finsetProd (u := S_head) (f := g_loc) (s := U_0) fun p _ =>
      (hinvLK_diff p).mul (hFloc_diff_and_bd p).1
    exact h1.congr fun s _ => by simp only [Finset.prod_apply, G_head]
  have hGhead_bd : ∃ C_hd : ℝ, 0 < C_hd ∧ ∀ s ∈ U_0, ‖G_head s‖ ≤ C_hd := by
    choose M_F hMF_pos hMF_bd using fun p : Nat.Primes => (hFloc_diff_and_bd p).2
    refine ⟨∏ p ∈ S_head, (8 * M_F p),
      Finset.prod_pos fun p _ => mul_pos (by norm_num) (hMF_pos p), fun s hs => ?_⟩
    change (4 / 5 : ℝ) < s.re at hs
    dsimp [G_head]
    rw [norm_prod]
    refine prod_le_prod_real S_head (fun p : Nat.Primes => ‖g_loc p s‖)
      (fun p : Nat.Primes => 8 * M_F p)
      (fun _ _ => norm_nonneg _) (fun p _ => ?_)
    dsimp [g_loc]; rw [norm_mul]
    exact mul_le_mul (hinvLK_le8 p (by linarith)) (hMF_bd p s hs) (norm_nonneg _) (by norm_num)
  have hmaj_tail : Summable (fun p : {p : Nat.Primes // p ∉ S_head} =>
      450 * (p.1.val : ℝ) ^ (-(8 / 5 : ℝ))) :=
    (((Real.summable_nat_rpow.mpr (by norm_num : -(8 / 5 : ℝ) < -1)).subtype _).subtype _).mul_left 450
  have hlogTerm_bd : ∀ (p : {p : Nat.Primes // p ∉ S_head}) {s : ℂ}, s ∈ U_0 →
      ‖logTerm p s‖ ≤ 450 * (p.1.val : ℝ) ^ (-(8 / 5 : ℝ)) := by
    intro p s hs
    obtain ⟨h1, h2⟩ := hg_tail_bd (hnot_Shead_ge p) hs
    dsimp [logTerm]
    have hrew : g_loc p.1 s = 1 + (g_loc p.1 s - 1) := by ring
    rw [hrew]
    calc ‖Complex.log (1 + (g_loc p.1 s - 1))‖
        ≤ (3 / 2 : ℝ) * ‖g_loc p.1 s - 1‖ :=
          Complex.norm_log_one_add_half_le_self (h1.trans h2)
      _ ≤ (3 / 2 : ℝ) * (300 * (p.1.val : ℝ) ^ (-(8 / 5 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 450 * (p.1.val : ℝ) ^ (-(8 / 5 : ℝ)) := by ring
  have hlogTerm_diff : ∀ p : {p : Nat.Primes // p ∉ S_head},
      DifferentiableOn ℂ (logTerm p) U_0 := by
    intro p s hs
    obtain ⟨h1, h2⟩ := hg_tail_bd (hnot_Shead_ge p) hs
    have hslit : g_loc p.1 s ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      have hre : |((g_loc p.1 s - 1).re)| ≤ 1 / 2 :=
        (Complex.abs_re_le_norm _).trans (h1.trans h2)
      have := (abs_le.mp hre).1
      simp only [Complex.sub_re, Complex.one_re] at this
      linarith
    have hgp_diff : DifferentiableWithinAt ℂ (g_loc p.1) U_0 s :=
      ((hinvLK_diff p.1).mul (hFloc_diff_and_bd p.1).1) s hs
    exact (Complex.differentiableAt_log hslit).comp_differentiableWithinAt s hgp_diff
  have hGtail_diff : DifferentiableOn ℂ G_tail U_0 := by
    have hsum_d : DifferentiableOn ℂ
        (fun s : ℂ => ∑' p : {p : Nat.Primes // p ∉ S_head}, logTerm p s) U_0 :=
      Complex.differentiableOn_tsum_of_summable_norm hmaj_tail
        hlogTerm_diff hU0_open (fun p s hs => hlogTerm_bd p hs)
    exact hsum_d.cexp
  have hGw_diff : DifferentiableOn ℂ G_w U_0 := hGhead_diff.mul hGtail_diff
  obtain ⟨C_hd, hChd_pos, hChd_bd⟩ := hGhead_bd
  let C_G : ℝ := C_hd * Real.exp (∑' p : {p : Nat.Primes // p ∉ S_head},
    450 * (p.1.val : ℝ) ^ (-(8 / 5 : ℝ)))
  have hCG_pos : 0 < C_G := mul_pos hChd_pos (Real.exp_pos _)
  have hGw_bd : ∀ s ∈ U_0, ‖G_w s‖ ≤ C_G := by
    intro s hs
    dsimp [G_w, G_tail, C_G]
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul (hChd_bd s hs) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hChd_pos.le
    have hsn : Summable (fun p : {p : Nat.Primes // p ∉ S_head} => ‖logTerm p s‖) :=
      hmaj_tail.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => hlogTerm_bd p hs
    exact (Complex.re_le_norm _).trans ((norm_tsum_le_tsum_norm hsn).trans
      (Summable.tsum_le_tsum (fun p => hlogTerm_bd p hs) hsn hmaj_tail))
  -- HasProd of g_loc to G_w on ALL of U_0, hence HasProd of F_loc to L_K * G_w on Re(s) > 1
  have hGw_hasProd : ∀ {s : ℂ}, s ∈ U_0 → HasProd (fun p : Nat.Primes => g_loc p s) (G_w s) := by
    intro s hs
    have hsum_log : Summable (fun p : {p : Nat.Primes // p ∉ S_head} => logTerm p s) :=
      Summable.of_norm_bounded hmaj_tail fun p => hlogTerm_bd p hs
    have htail_prod : HasProd (fun p : {p : Nat.Primes // p ∉ S_head} => g_loc p.1 s) (G_tail s) := by
      refine hsum_log.hasSum.cexp.congr fun T => Finset.prod_congr rfl fun p _ => ?_
      dsimp only [Function.comp_apply, logTerm]
      obtain ⟨h1, h2⟩ := hg_tail_bd (hnot_Shead_ge p) hs
      have hne : g_loc p.1 s ≠ 0 := by
        intro h0; rw [h0, zero_sub, norm_neg, norm_one] at h1; linarith
      exact Complex.exp_log hne
    have hhead_prod : HasProd (fun p : ↥S_head => g_loc p.1 s) (G_head s) := by
      have h1 : HasProd (fun p : ↥S_head => g_loc p.1 s) (∏ p : ↥S_head, g_loc p.1 s) :=
        hasProd_fintype _
      rwa [Finset.univ_eq_attach, S_head.prod_attach (fun p => g_loc p s)] at h1
    exact hhead_prod.mul_compl htail_prod
  have hFloc_hasProd : ∀ {s : ℂ}, 1 < s.re →
      HasProd (fun p : Nat.Primes => F_loc p s)
        ((1 : SphericalGrossenchar K).L s * G_w s) := by
    intro s hs1
    have hsU : s ∈ U_0 := by change (4 / 5 : ℝ) < s.re; linarith
    refine ((hasProd_L_primes_sw K hs1).mul (hGw_hasProd hsU)).congr fun T =>
      Finset.prod_congr rfl fun p _ => ?_
    dsimp only
    have hpinv : (∏ v ∈ Arith.pPlaces K p.val, (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) =
        (invLK p s)⁻¹ := by
      dsimp [invLK]; rw [Finset.prod_inv_distrib]
    rw [hpinv]
    dsimp [g_loc]
    exact inv_mul_cancel_left₀ (hinvLK_ne p (zero_lt_one.trans hs1)) (F_loc p s)
  exact ⟨G_w, hGw_diff, ⟨C_G, hCG_pos, hGw_bd⟩, fun hs1 => hFloc_hasProd hs1⟩

set_option maxHeartbeats 1600000 in
/-- **Power-Saving Summatory Asymptotic for `sieveWeight`**:
For every non-split `(1, 3)` smooth quintic del Pezzo surface `S_c` (`NoRatRoot c`),
`|(∑_{1 ≤ m ≤ M} sieveWeight c m) - eulerProductAdic c * M| ≤ C_w * (M^{59/60} + 1)`. -/
theorem abs_sum_sieveWeight_sub_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_w : ℝ, 0 < C_w ∧ ∀ M : ℕ,
      |(∑ m ∈ Finset.Icc 1 M, sieveWeight c m) - eulerProductAdic c * (M : ℝ)| ≤
        C_w * ((M : ℝ) ^ (59 / 60 : ℝ) + 1) := by
  have : Fact (Irreducible (cubicPolyRat c)) := ⟨irreducible_cubicPolyRat hc⟩
  let K := CubicField c
  have : NumberField K := cubicNumberField c
  have hK3 : Module.finrank ℚ K = 3 := finrank_cubicField c
  have hdisc_pos : 0 < (discCubic c).natAbs :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (discCubic_ne_zero hc))
  let U_0 : Set ℂ := {s : ℂ | (4 / 5 : ℝ) < s.re}
  have hU0_open : IsOpen U_0 := isOpen_lt continuous_const Complex.continuous_re
  let F_loc (p : Nat.Primes) (s : ℂ) : ℂ :=
    ∑' a : ℕ, (normSievePrimePow c p.val a : ℂ) * ((p.val : ℂ) ^ (-s)) ^ a
  have hFloc_diff : ∀ p : Nat.Primes, DifferentiableOn ℂ (F_loc p) U_0 := by
    intro p
    have hcpow_d : Differentiable ℂ (fun s : ℂ => (p.val : ℂ) ^ (-s)) := by
      have hq_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
      have hfn : (fun s : ℂ => (p.val : ℂ) ^ (-s)) =
          fun s : ℂ => Complex.exp ((-s) * (Real.log (p.val : ℝ) : ℂ)) := by
        ext s; rw [← Complex.ofReal_natCast, ofReal_cpow_eq_exp_sw hq_pos (-s)]
      rw [hfn]; exact ((differentiable_id.neg).mul_const _).cexp
    let B_p : ℝ := 4 * ((p.val ^ (2 * padicValNat p.val (discCubic c).natAbs + 1) : ℕ) : ℝ)
    have hBp_pos : 0 < B_p := by
      have : 1 ≤ p.val ^ (2 * padicValNat p.val (discCubic c).natAbs + 1) :=
        Nat.one_le_pow _ _ p.property.pos
      dsimp [B_p]; positivity
    set r_p : ℝ := (p.val : ℝ) ^ (-(4 / 5 : ℝ))
    have hp1 : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
    have hrp_nn : 0 ≤ r_p := Real.rpow_nonneg (zero_lt_one.trans hp1).le _
    have hrp_lt1 : r_p < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
    have hmaj : Summable (fun a : ℕ => B_p * r_p ^ a) :=
      (summable_geometric_of_lt_one hrp_nn hrp_lt1).mul_left B_p
    exact Complex.differentiableOn_tsum_of_summable_norm hmaj
      (fun a => (((hcpow_d).pow a).const_mul _).differentiableOn) hU0_open fun a s hs => by
        change (4 / 5 : ℝ) < s.re at hs
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (normSievePrimePow_nonneg c p.property a), norm_pow,
          norm_natCast_cpow_re_sw p.property.one_lt.le (-s), Complex.neg_re]
        exact mul_le_mul (normSievePrimePow_le_uniform hc p.property a)
          (pow_le_pow_left₀ (Real.rpow_nonneg (zero_lt_one.trans hp1).le _)
            (Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)) a)
          (by positivity) hBp_pos.le
  obtain ⟨G_w, hGw_diff, ⟨C_G, hCG_pos, hGw_bd⟩, hFloc_hasProd⟩ :=
    exists_sieveWeight_holomorphic_factor hc
  obtain ⟨N_tail, hN_tail2⟩ :
      ∃ N_tail : ℕ, max 1000 ((discCubic c).natAbs + 1) ≤ N_tail := ⟨_, le_rfl⟩
  -- Define H(s) = sieveBaseConst c * poleRemovedL1 K s * G_w s
  let H (s : ℂ) : ℂ :=
    (sieveBaseConst c : ℂ) * SphericalGrossenchar.poleRemovedL1 K s * G_w s
  have hH_diff : DifferentiableOn ℂ H U_0 :=
    ((SphericalGrossenchar.differentiable_poleRemovedL1 (F := K)).const_mul
      (sieveBaseConst c : ℂ)).differentiableOn.mul hGw_diff
  obtain ⟨C₁, hC₁_pos, hC₁_bd⟩ :=
    SphericalGrossenchar.poleRemovedL1_vertical_strip_convexity (F := K)
      (ε := (1 / 20 : ℝ)) (by norm_num) (by norm_num)
  let C_H : ℝ := sieveBaseConst c * C₁ * C_G
  have hCH_pos : 0 < C_H := mul_pos (mul_pos (sieveBaseConst_pos c) hC₁_pos) hCG_pos
  have hH_bound : ∀ {s : ℂ}, (4 / 5 : ℝ) < s.re → s.re ≤ 21 / 20 →
      ‖H s‖ ≤ C_H * (2 + |s.im|) ^ (3 / 2 : ℝ) := by
    intro s hs_lo hs_hi
    have hsU : s ∈ U_0 := hs_lo
    have hP := hC₁_bd (u := s) (by linarith) (by linarith)
    rw [hK3] at hP
    have h2t_ge1 : (1 : ℝ) ≤ 2 + |s.im| := by linarith [abs_nonneg s.im]
    have hexp_le : 1 + ((3 : ℕ) : ℝ) * (1 + (1 / 20 : ℝ) - s.re) / (3 / 2 + (1 / 20 : ℝ)) ≤
        (3 / 2 : ℝ) := by
      have hden : (3 / 2 : ℝ) + (1 / 20 : ℝ) = 31 / 20 := by norm_num
      rw [hden]; push_cast
      have hnum : 1 + (1 / 20 : ℝ) - s.re ≤ 1 / 4 := by linarith
      have : 3 * (1 + (1 / 20 : ℝ) - s.re) / (31 / 20 : ℝ) ≤ 3 * (1 / 4 : ℝ) / (31 / 20 : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (by norm_num)
      linarith
    have hP_32 : ‖SphericalGrossenchar.poleRemovedL1 K s‖ ≤ C₁ * (2 + |s.im|) ^ (3 / 2 : ℝ) := by
      calc ‖SphericalGrossenchar.poleRemovedL1 K s‖
          ≤ C₁ * ((2 + |s.im|) ^ (1 : ℝ) *
              (2 + |s.im|) ^ (((3 : ℕ) : ℝ) * (1 + (1 / 20 : ℝ) - s.re) / (3 / 2 + (1 / 20 : ℝ)))) := by
            rw [Real.rpow_one]; linarith
        _ = C₁ * (2 + |s.im|) ^
              (1 + ((3 : ℕ) : ℝ) * (1 + (1 / 20 : ℝ) - s.re) / (3 / 2 + (1 / 20 : ℝ))) := by
            rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one h2t_ge1)]
        _ ≤ C₁ * (2 + |s.im|) ^ (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2t_ge1 hexp_le) hC₁_pos.le
    dsimp [H, C_H]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sieveBaseConst_pos c).le]
    calc (sieveBaseConst c * ‖SphericalGrossenchar.poleRemovedL1 K s‖) * ‖G_w s‖
        ≤ (sieveBaseConst c * (C₁ * (2 + |s.im|) ^ (3 / 2 : ℝ))) * C_G :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP_32 (sieveBaseConst_pos c).le)
            (hGw_bd s hsU) (norm_nonneg _)
            (mul_nonneg (sieveBaseConst_pos c).le (mul_nonneg hC₁_pos.le (Real.rpow_nonneg (by positivity) _)))
      _ = (sieveBaseConst c * C₁ * C_G) * (2 + |s.im|) ^ (3 / 2 : ℝ) := by ring
  -- Dirichlet series identity on Re(s) ≥ 21/20
  obtain ⟨C_mult, hCm1, hCm_bd⟩ := exists_sieveWeight_le_rpow hc
  have hCm_pos : 0 < C_mult := zero_lt_one.trans_le hCm1
  have hw_sum : Summable (fun m : ℕ =>
      if m = 0 then (0 : ℝ) else sieveWeight c m * (m : ℝ) ^ (-(21 / 20 : ℝ))) := by
    have hmaj : Summable (fun m : ℕ => C_mult * (m : ℝ) ^ (-(41 / 40 : ℝ))) :=
      (Real.summable_nat_rpow.mpr (by norm_num : -(41 / 40 : ℝ) < -1)).mul_left C_mult
    refine hmaj.of_nonneg_of_le (fun m => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (sieveWeight_nonneg c m) (Real.rpow_nonneg (Nat.cast_nonneg m) _))
      fun m => ?_
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [ite_eq_right hm0]
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      calc sieveWeight c m * (m : ℝ) ^ (-(21 / 20 : ℝ))
          ≤ (C_mult * (m : ℝ) ^ (1 / 40 : ℝ)) * (m : ℝ) ^ (-(21 / 20 : ℝ)) :=
            mul_le_mul_of_nonneg_right (hCm_bd m hm1) (by positivity)
        _ = C_mult * ((m : ℝ) ^ (1 / 40 : ℝ) * (m : ℝ) ^ (-(21 / 20 : ℝ))) := by ring
        _ = C_mult * (m : ℝ) ^ (-(41 / 40 : ℝ)) := by
            rw [← Real.rpow_add hm_pos]; norm_num
  have hZ_id : ∀ {s : ℂ}, (21 / 20 : ℝ) ≤ s.re →
      (∑' m : ℕ, if m = 0 then 0 else (sieveWeight c m : ℂ) * (m : ℂ) ^ (-s)) =
        H s / (s - 1) := by
    intro s hs
    have hs1 : 1 < s.re := by linarith
    have hs_ne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs1; linarith
    let f_m (m : ℕ) : ℂ := if m = 0 then 0 else (normSieveMult c m : ℂ) * (m : ℂ) ^ (-s)
    have hf0 : f_m 0 = 0 := by simp [f_m]
    have hf1 : f_m 1 = 1 := by simp [f_m, normSieveMult_one]
    have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f_m (m * n) = f_m m * f_m n := by
      intro m n hcop
      by_cases hm : m = 0
      · subst hm; simp [f_m]
      · by_cases hn : n = 0
        · subst hn; simp [f_m]
        · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
          dsimp [f_m]
          rw [ite_eq_right hmn, ite_eq_right hm, ite_eq_right hn,
            normSieveMult_mul_of_coprime c hcop, Complex.ofReal_mul]
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have hmn_pow : ((m * n : ℕ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
              ofReal_cpow_eq_exp_sw (by positivity) (-s), ofReal_cpow_eq_exp_sw hm_pos (-s),
              ofReal_cpow_eq_exp_sw hn_pos (-s), ← Complex.exp_add, Nat.cast_mul,
              Real.log_mul hm_pos.ne' hn_pos.ne']
            congr 1; push_cast; ring
          rw [hmn_pow]; ring
    have hsum_fm : Summable (fun m : ℕ => ‖f_m m‖) := by
      have hmaj : Summable (fun m : ℕ => (sieveBaseConst c)⁻¹ *
          (if m = 0 then (0 : ℝ) else sieveWeight c m * (m : ℝ) ^ (-(21 / 20 : ℝ)))) :=
        hw_sum.mul_left (sieveBaseConst c)⁻¹
      refine hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
      by_cases hm0 : m = 0
      · subst hm0; simp [f_m]
      · dsimp [f_m]; rw [ite_eq_right hm0, ite_eq_right hm0, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (normSieveMult_nonneg c m),
          norm_natCast_cpow_re_sw (Nat.pos_of_ne_zero hm0) (-s), Complex.neg_re]
        have heq : normSieveMult c m = (sieveBaseConst c)⁻¹ * sieveWeight c m := by
          unfold sieveWeight; field_simp [(sieveBaseConst_pos c).ne']
        rw [heq, mul_assoc]
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ (sieveWeight_nonneg c m))
          (inv_pos.mpr (sieveBaseConst_pos c)).le
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.pos_of_ne_zero hm0))
          (by linarith)
    have hep := EulerProduct.eulerProduct_hasProd hf1 hmul hsum_fm hf0
    have hep_Floc : HasProd (fun p : Nat.Primes => F_loc p s) (∑' m : ℕ, f_m m) := by
      refine hep.congr fun T => Finset.prod_congr rfl fun p _ => ?_
      dsimp [F_loc]; congr 1; funext a
      dsimp [f_m]
      rw [ite_eq_right (pow_ne_zero a p.property.ne_zero), normSieveMult_prime_pow c p.property a,
        natCast_pow_cpow_eq_pow_sw p.property.one_lt.le a (-s)]
    have htsum_eq : (∑' m : ℕ, f_m m) = (1 : SphericalGrossenchar K).L s * G_w s :=
      hep_Floc.unique (hFloc_hasProd hs1)
    have hsw_eq : (fun m : ℕ => if m = 0 then (0 : ℂ) else (sieveWeight c m : ℂ) * (m : ℂ) ^ (-s)) =
        fun m : ℕ => (sieveBaseConst c : ℂ) * f_m m := by
      funext m; by_cases hm : m = 0
      · subst hm; simp [f_m]
      · dsimp [f_m, sieveWeight]; rw [ite_eq_right hm, ite_eq_right hm]; push_cast; ring
    rw [hsw_eq, tsum_mul_left, htsum_eq]
    have hPK_s : SphericalGrossenchar.poleRemovedL1 K s =
        (s - 1) * (1 : SphericalGrossenchar K).L s :=
      SphericalGrossenchar.poleRemovedL1_eq_of_ne_one hs_ne1
    have hHs : H s = (sieveBaseConst c : ℂ) * ((s - 1) * (1 : SphericalGrossenchar K).L s) * G_w s := by
      dsimp only [H]; rw [hPK_s]
    rw [hHs]
    have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
    generalize (1 : SphericalGrossenchar K).L s = C_K
    generalize G_w s = D_G
    generalize (sieveBaseConst c : ℂ) = B_c
    calc B_c * (C_K * D_G)
        = ((s - 1) * (B_c * (C_K * D_G))) / (s - 1) :=
          (mul_div_cancel_left₀ (B_c * (C_K * D_G)) hsub_ne).symm
      _ = (B_c * ((s - 1) * C_K) * D_G) / (s - 1) := by congr 1; ring
  -- Identify H 1 = (eulerProductAdic c : ℂ) by sending x_k = 1 + 1 / (k + 1) → 1⁺
  have hH1 : H 1 = (eulerProductAdic c : ℂ) := by
    let E_nat (n : ℕ) (x : ℝ) : ℝ :=
      (1 - (n : ℝ) ^ (-x)) * localSieveBase c n *
        (∑' a : ℕ, normSievePrimePow c n a * (n : ℝ) ^ (-(a : ℝ) * x))
    have hEnat_eq_tau_at_one : ∀ {p : ℕ}, p.Prime → E_nat p 1 = tauAdic c p := by
      intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hloc := local_euler_sieveWeight_eq_tauAdic hc hp
      dsimp [E_nat]
      rw [Real.rpow_neg_one, mul_assoc]
      convert hloc using 2; congr 1
      refine tsum_congr fun a => ?_
      rw [mul_one, Real.rpow_neg hp_pos.le, Real.rpow_natCast, div_eq_mul_inv]
    have hEnat_pos : ∀ {p : ℕ}, p.Prime → ∀ {x : ℝ}, 1 ≤ x → 0 < E_nat p x := by
      intro p hp x hx1
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
      have h1_pos : 0 < 1 - (p : ℝ) ^ (-x) :=
        sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
      have h2_pos : 0 < localSieveBase c p :=
        lt_of_lt_of_le (by norm_num) (localSieveBase_bounds c hp).1
      have hsum_a := summable_normSievePrimePow_rpow hc hp (zero_lt_one.trans_le hx1)
      have h3_pos : 0 < ∑' a : ℕ, normSievePrimePow c p a * (p : ℝ) ^ (-(a : ℝ) * x) := by
        rw [hsum_a.tsum_eq_zero_add]
        simp only [normSievePrimePow_zero, Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one]
        have : 0 ≤ ∑' a : ℕ, normSievePrimePow c p (a + 1) * (p : ℝ) ^ (-((a + 1 : ℕ) : ℝ) * x) :=
          tsum_nonneg fun a => mul_nonneg (normSievePrimePow_nonneg c hp _)
            (Real.rpow_nonneg (zero_lt_one.trans hp1).le _)
        linarith
      dsimp [E_nat]; positivity
    -- Connect finite prime products of E_nat to H(x) / poleRemovedL1 ℚ x for every real x > 1
    have hEnat_prod_lim : ∀ {x : ℝ}, 1 < x →
        Tendsto (fun N : ℕ =>
          ((∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, E_nat p x : ℝ) : ℂ))
          atTop (𝓝 (H (x : ℂ) / SphericalGrossenchar.poleRemovedL1 ℚ (x : ℂ))) := by
      intro x hx1
      have hs1 : 1 < (x : ℂ).re := by simpa using hx1
      have hne1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx1.ne'
      -- 1. HasProd of localSieveBase to sieveBaseConst c
      have hbase_sum : HasSum (fun p : Nat.Primes => Real.log (localSieveBase c p.val))
          (∑' n : ℕ, if n.Prime then Real.log (localSieveBase c n) else 0) := by
        have h1 := (summable_log_localSieveBase c).hasSum
        have hcomp : ((fun n : ℕ => if n.Prime then Real.log (localSieveBase c n) else 0) ∘
            (Subtype.val : Nat.Primes → ℕ)) =
            fun p : Nat.Primes => Real.log (localSieveBase c p.val) := by
          ext p; simp [p.property]
        rw [← hcomp]
        refine (Subtype.val_injective.hasSum_iff ?_).mpr h1
        intro n hn_not
        have hnp : ¬ n.Prime := fun hp => hn_not ⟨⟨n, hp⟩, rfl⟩
        simp [hnp]
      have hbase_c : HasProd (fun p : Nat.Primes => (localSieveBase c p.val : ℂ))
          (sieveBaseConst c : ℂ) := by
        have h1 : HasSum (fun p : Nat.Primes => ((Real.log (localSieveBase c p.val) : ℝ) : ℂ))
            (((∑' n : ℕ, if n.Prime then Real.log (localSieveBase c n) else 0 : ℝ)) : ℂ) := by
          refine ((Complex.continuous_ofReal.tendsto _).comp hbase_sum).congr fun T => ?_
          dsimp only [Function.comp_apply]; push_cast; rfl
        have h2 := h1.cexp
        rw [← Complex.ofReal_exp] at h2
        refine h2.congr fun T => Finset.prod_congr rfl fun p _ => ?_
        dsimp only [Function.comp_apply]
        rw [← Complex.ofReal_exp, Real.exp_log
          (lt_of_lt_of_le (by norm_num) (localSieveBase_bounds c p.property).1)]
      -- 2. HasProd of (1 - p^(-x)) to ((1 : SphericalGrossenchar ℚ).L (x : ℂ))⁻¹
      have hLQ_inv := hasProd_L_rat_inv_sw hx1
      -- 3. Combine with hFloc_hasProd
      have h3 := (hLQ_inv.mul hbase_c).mul (hFloc_hasProd hs1)
      have hPK_eq : SphericalGrossenchar.poleRemovedL1 K (x : ℂ) =
          ((x : ℂ) - 1) * (1 : SphericalGrossenchar K).L (x : ℂ) :=
        SphericalGrossenchar.poleRemovedL1_eq_of_ne_one hne1
      have hPQ_eq : SphericalGrossenchar.poleRemovedL1 ℚ (x : ℂ) =
          ((x : ℂ) - 1) * (1 : SphericalGrossenchar ℚ).L (x : ℂ) :=
        SphericalGrossenchar.poleRemovedL1_eq_of_ne_one hne1
      have hH_eq : H (x : ℂ) =
          (sieveBaseConst c : ℂ) * (((x : ℂ) - 1) * (1 : SphericalGrossenchar K).L (x : ℂ)) *
            G_w (x : ℂ) := by
        dsimp only [H]; rw [hPK_eq]
      have hlim_val :
          (((1 : SphericalGrossenchar ℚ).L (x : ℂ))⁻¹ * (sieveBaseConst c : ℂ)) *
              ((1 : SphericalGrossenchar K).L (x : ℂ) * G_w (x : ℂ)) =
            H (x : ℂ) / SphericalGrossenchar.poleRemovedL1 ℚ (x : ℂ) := by
        rw [hH_eq, hPQ_eq]
        have hsub_ne : (x : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hne1
        generalize (1 : SphericalGrossenchar ℚ).L (x : ℂ) = A
        generalize (sieveBaseConst c : ℂ) = B_c
        generalize (1 : SphericalGrossenchar K).L (x : ℂ) = C_K
        generalize G_w (x : ℂ) = D_G
        calc (A⁻¹ * B_c) * (C_K * D_G)
            = (((x : ℂ) - 1) * (B_c * C_K * D_G) / ((x : ℂ) - 1)) * A⁻¹ := by
              rw [mul_div_cancel_left₀ _ hsub_ne]; ring
          _ = (B_c * (((x : ℂ) - 1) * C_K) * D_G) / (((x : ℂ) - 1) * A) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      rw [hlim_val] at h3
      have hseq := h3.comp tendsto_natPrimesBelow_atTop
      refine hseq.congr fun N => ?_
      dsimp only [Function.comp_apply]
      rw [Complex.ofReal_prod, ← prod_natPrimesBelow N (fun q => (E_nat q x : ℂ))]
      refine Finset.prod_congr rfl fun p _ => ?_
      have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
      have hFloc_real : F_loc p (x : ℂ) =
          ((∑' a : ℕ, normSievePrimePow c p.val a * (p.val : ℝ) ^ (-(a : ℝ) * x) : ℝ) : ℂ) := by
        dsimp [F_loc]
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun a => ?_
        rw [Complex.ofReal_mul, ← Complex.ofReal_natCast (p.val : ℕ),
          show -(x : ℂ) = ((-x : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hp_pos.le, ← Complex.ofReal_pow,
          ← Real.rpow_natCast ((p.val : ℝ) ^ (-x)) a, ← Real.rpow_mul hp_pos.le,
          show -x * (a : ℝ) = -(a : ℝ) * x by ring]
      have h1_real : (1 : ℂ) - (p.val : ℂ) ^ (-(x : ℂ)) =
          ((1 - (p.val : ℝ) ^ (-x) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast (p.val : ℕ),
          show -(x : ℂ) = ((-x : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hp_pos.le]; push_cast; rfl
      change ((1 : ℂ) - (p.val : ℂ) ^ (-(x : ℂ))) * (localSieveBase c p.val : ℂ) *
        F_loc p (x : ℂ) = (E_nat p.val x : ℂ)
      rw [h1_real, hFloc_real]
      dsimp [E_nat]; push_cast; ring
    -- Regularized prime factors g_E x n = E_nat n x * exp(-(nuCubic c n - 1) * n^(-x))
    let g_E (x : ℝ) (n : ℕ) : ℝ :=
      if n.Prime then E_nat n x * Real.exp (-(((nuCubic c n : ℝ) - 1) * (n : ℝ) ^ (-x))) else 1
    have hgE_pos : ∀ {x : ℝ}, 1 ≤ x → ∀ n : ℕ, 0 < g_E x n := by
      intro x hx1 n; dsimp [g_E]; split_ifs with hp
      · exact mul_pos (hEnat_pos hp hx1) (Real.exp_pos _)
      · exact zero_lt_one
    -- Uniform tail bound |log(g_E x n)| ≤ 1000 / n^2 for all x ≥ 1 and n ≥ N_tail
    have hlog_gE_tail : ∀ {x : ℝ}, 1 ≤ x → ∀ {n : ℕ}, N_tail ≤ n →
        |Real.log (g_E x n)| ≤ 1000 / (n : ℝ) ^ 2 := by
      intro x hx1 n hnN
      dsimp [g_E]
      split_ifs with hp
      · have hn1000 : 1000 ≤ n := le_trans (le_max_left _ _) (hN_tail2.trans hnN)
        have hn_gt_disc : (discCubic c).natAbs < n := by
          have := le_trans (le_max_right _ _) (hN_tail2.trans hnN); omega
        have hcop : Nat.Coprime n (discCubic c).natAbs := by
          rw [hp.coprime_iff_not_dvd]; intro hd
          have := Nat.le_of_dvd hdisc_pos hd; omega
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hp.pos
        have hn_ge1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
        set u : ℝ := (n : ℝ) ^ (-x)
        have hu_nn : 0 ≤ u := Real.rpow_nonneg hn_pos.le _
        have hu_le_inv : u ≤ (n : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
        have hinv_le : (n : ℝ)⁻¹ ≤ 1 / 1000 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hn_ge1000
        have hu_le : u ≤ 1 / 1000 := hu_le_inv.trans hinv_le
        have hu_sq : u ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
          have : ((n : ℝ)⁻¹) ^ 2 = 1 / (n : ℝ) ^ 2 := by rw [inv_pow, one_div]
          rw [← this]; exact pow_le_pow_left₀ hu_nn hu_le_inv 2
        obtain ⟨hlo_b, hhi_b, hdiff_b⟩ := localSieveBase_bounds c hp
        obtain ⟨hconst_a, hle12_a, hdiff60⟩ := normSievePrimePow_of_coprime_disc c hp hcop
        set α_p : ℝ := normSievePrimePow c n 1
        set ν : ℝ := (nuCubic c n : ℝ)
        have hν0 : 0 ≤ ν := Nat.cast_nonneg _
        have hν3 : ν ≤ 3 := Nat.cast_le.mpr (nuCubic_prime_le_three c hp)
        have htsum_a : (∑' a : ℕ, normSievePrimePow c n a * (n : ℝ) ^ (-(a : ℝ) * x)) =
            1 + α_p * u * (1 - u)⁻¹ := by
          have hsum_a := summable_normSievePrimePow_rpow hc hp (zero_lt_one.trans_le hx1)
          rw [hsum_a.tsum_eq_zero_add]
          simp only [normSievePrimePow_zero, Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one]
          congr 1
          have hshift : (fun a : ℕ => normSievePrimePow c n (a + 1) *
              (n : ℝ) ^ (-((a + 1 : ℕ) : ℝ) * x)) = fun a : ℕ => (α_p * u) * u ^ a := by
            funext a
            have hc1 : normSievePrimePow c n (a + 1) = α_p :=
              (hconst_a (by omega)).trans (hconst_a le_rfl).symm
            have hrp : (n : ℝ) ^ (-((a + 1 : ℕ) : ℝ) * x) = u * u ^ a := by
              dsimp [u]
              rw [← pow_succ', ← Real.rpow_natCast ((n : ℝ) ^ (-x)) (a + 1),
                ← Real.rpow_mul hn_pos.le]
              congr 1; ring
            rw [hc1, hrp]; ring
          rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hu_nn (by linarith)]
        have hF_sub : |(1 + α_p * u * (1 - u)⁻¹) - (1 + ν * u)| ≤ 84 / (n : ℝ) ^ 2 := by
          have h1mu : (1 / 2 : ℝ) ≤ 1 - u := by linarith
          have hid : (1 + α_p * u * (1 - u)⁻¹) - (1 + ν * u) =
              (α_p - ν) * u + (α_p * u ^ 2) / (1 - u) := by
            field_simp [(by linarith : 1 - u ≠ 0)]; ring
          rw [hid]
          have h1 : |(α_p - ν) * u| ≤ 60 / (n : ℝ) ^ 2 := by
            rw [abs_mul, abs_of_nonneg hu_nn]
            calc |α_p - ν| * u ≤ (60 / (n : ℝ)) * (n : ℝ)⁻¹ :=
                  mul_le_mul hdiff60 hu_le_inv hu_nn (by positivity)
              _ = 60 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
          have h2 : |(α_p * u ^ 2) / (1 - u)| ≤ 24 / (n : ℝ) ^ 2 := by
            rw [abs_of_nonneg (div_nonneg (mul_nonneg (normSievePrimePow_nonneg c hp 1) (sq_nonneg u))
              (by linarith))]
            calc (α_p * u ^ 2) / (1 - u) ≤ (12 * (1 / (n : ℝ) ^ 2)) / (1 / 2) :=
                  div_le_div₀ (by positivity)
                    (mul_le_mul (hle12_a le_rfl) hu_sq (sq_nonneg u) (by norm_num))
                    (by norm_num) h1mu
              _ = 24 / (n : ℝ) ^ 2 := by ring
          refine (abs_add_le _ _).trans ?_
          calc |(α_p - ν) * u| + |(α_p * u ^ 2) / (1 - u)|
              ≤ 60 / (n : ℝ) ^ 2 + 24 / (n : ℝ) ^ 2 := add_le_add h1 h2
            _ = 84 / (n : ℝ) ^ 2 := by ring
        have hE_sub : |E_nat n x - (1 + (ν - 1) * u)| ≤ 110 / (n : ℝ) ^ 2 := by
          dsimp [E_nat]; rw [htsum_a]
          set Fv : ℝ := 1 + α_p * u * (1 - u)⁻¹
          set bv : ℝ := localSieveBase c n
          have h1nu_le2 : |1 + ν * u| ≤ 2 := by
            rw [abs_of_nonneg (by positivity)]; nlinarith
          have hbF_sub : |bv * Fv - (1 + ν * u)| ≤ 94 / (n : ℝ) ^ 2 := by
            have hid : bv * Fv - (1 + ν * u) = bv * (Fv - (1 + ν * u)) - (1 - bv) * (1 + ν * u) := by ring
            rw [hid]
            have hbv_abs : |bv| ≤ 1 := by rw [abs_of_pos (lt_of_lt_of_le (by norm_num) hlo_b)]; exact hhi_b
            have h1mb_abs : |1 - bv| ≤ 5 / (n : ℝ) ^ 2 := by
              rw [abs_of_nonneg (by linarith)]; exact hdiff_b
            calc |bv * (Fv - (1 + ν * u)) - (1 - bv) * (1 + ν * u)|
                ≤ |bv| * |Fv - (1 + ν * u)| + |1 - bv| * |1 + ν * u| := by
                  rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
              _ ≤ 1 * (84 / (n : ℝ) ^ 2) + (5 / (n : ℝ) ^ 2) * 2 :=
                  add_le_add (mul_le_mul hbv_abs hF_sub (abs_nonneg _) zero_le_one)
                    (mul_le_mul h1mb_abs h1nu_le2 (abs_nonneg _) (by positivity))
              _ = 94 / (n : ℝ) ^ 2 := by ring
          have hid2 : (1 - u) * bv * Fv - (1 + (ν - 1) * u) =
              (1 - u) * (bv * Fv - (1 + ν * u)) - ν * u ^ 2 := by ring
          rw [hid2]
          have h1mu_abs : |1 - u| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
          calc |(1 - u) * (bv * Fv - (1 + ν * u)) - ν * u ^ 2|
              ≤ |1 - u| * |bv * Fv - (1 + ν * u)| + |ν * u ^ 2| := by
                rw [← abs_mul]; exact abs_sub _ _
            _ ≤ 1 * (94 / (n : ℝ) ^ 2) + 3 * (1 / (n : ℝ) ^ 2) := by
                refine add_le_add (mul_le_mul h1mu_abs hbF_sub (abs_nonneg _) zero_le_one) ?_
                rw [abs_of_nonneg (by positivity)]
                exact mul_le_mul hν3 hu_sq (sq_nonneg u) (by norm_num)
            _ = 97 / (n : ℝ) ^ 2 := by ring
            _ ≤ 110 / (n : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right (by norm_num) (sq_nonneg (n : ℝ))
        have hE_le2 : |E_nat n x| ≤ 2 := by
          have h1 : |1 + (ν - 1) * u| ≤ 3 / 2 := by rw [abs_le]; constructor <;> nlinarith
          have h2 := abs_add_le (E_nat n x - (1 + (ν - 1) * u)) (1 + (ν - 1) * u)
          rw [sub_add_cancel] at h2
          have hn2 : (1000000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          have : 110 / (n : ℝ) ^ 2 ≤ 110 / 1000000 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn2
          linarith
        set y : ℝ := -((ν - 1) * u)
        have hy_abs : |y| ≤ 2 * u := by
          dsimp [y]; rw [abs_neg, abs_mul, abs_of_nonneg hu_nn]
          refine mul_le_mul_of_nonneg_right ?_ hu_nn
          rw [abs_le]; constructor <;> linarith
        have hexp_sub : |Real.exp y - (1 + y)| ≤ 8 / (n : ℝ) ^ 2 := by
          have hc_exp := Complex.norm_exp_sub_sum_le_norm_mul_exp (y : ℂ) 2
          have hsum2 : (∑ m ∈ Finset.range 2, (y : ℂ) ^ m / (m.factorial : ℂ)) =
              ((1 + y : ℝ) : ℂ) := by simp [Finset.sum_range_succ, Nat.factorial]
          rw [hsum2, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hc_exp
          have hexp_y : Real.exp |y| ≤ 2 := by
            have h1 := Real.add_one_le_exp (-|y|)
            rw [Real.exp_neg] at h1
            have : |y| ≤ 2 / 1000 := hy_abs.trans (by linarith)
            have h2 : (1 / 2 : ℝ) ≤ (Real.exp |y|)⁻¹ := by linarith
            have hp_e : 0 < Real.exp |y| := Real.exp_pos _
            have := mul_le_mul_of_nonneg_right h2 hp_e.le
            rw [inv_mul_cancel₀ hp_e.ne'] at this; linarith
          calc |Real.exp y - (1 + y)| ≤ |y| ^ 2 * Real.exp |y| := hc_exp
            _ ≤ (2 * u) ^ 2 * 2 :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) hy_abs 2) hexp_y
                  (Real.exp_pos _).le (by positivity)
            _ = 8 * u ^ 2 := by ring
            _ ≤ 8 * (1 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hu_sq (by norm_num)
            _ = 8 / (n : ℝ) ^ 2 := by ring
        have h1y_le2 : |1 + y| ≤ 2 := by
          have : |y| ≤ 2 / 1000 := hy_abs.trans (by linarith)
          rw [abs_le] at this ⊢; constructor <;> linarith
        have hg_sub : |E_nat n x * Real.exp y - 1| ≤ 500 / (n : ℝ) ^ 2 := by
          have hid : E_nat n x * Real.exp y - 1 =
              E_nat n x * (Real.exp y - (1 + y)) +
                (E_nat n x - (1 + (ν - 1) * u)) * (1 + y) - ((ν - 1) * u) ^ 2 := by
            dsimp [y]; ring
          rw [hid]
          have hp1 : |E_nat n x * (Real.exp y - (1 + y))| ≤ 16 / (n : ℝ) ^ 2 := by
            rw [abs_mul]
            calc |E_nat n x| * |Real.exp y - (1 + y)|
                ≤ 2 * (8 / (n : ℝ) ^ 2) :=
                  mul_le_mul hE_le2 hexp_sub (abs_nonneg _) zero_le_two
              _ = 16 / (n : ℝ) ^ 2 := by ring
          have hp2 : |(E_nat n x - (1 + (ν - 1) * u)) * (1 + y)| ≤ 220 / (n : ℝ) ^ 2 := by
            rw [abs_mul]
            calc |E_nat n x - (1 + (ν - 1) * u)| * |1 + y|
                ≤ (110 / (n : ℝ) ^ 2) * 2 :=
                  mul_le_mul hE_sub h1y_le2 (abs_nonneg _) (by positivity)
              _ = 220 / (n : ℝ) ^ 2 := by ring
          have hp3 : |((ν - 1) * u) ^ 2| ≤ 4 / (n : ℝ) ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg _), mul_pow]
            have : (ν - 1) ^ 2 ≤ 4 := by nlinarith
            calc (ν - 1) ^ 2 * u ^ 2 ≤ 4 * (1 / (n : ℝ) ^ 2) :=
                  mul_le_mul this hu_sq (sq_nonneg _) (by norm_num)
              _ = 4 / (n : ℝ) ^ 2 := by ring
          calc |E_nat n x * (Real.exp y - (1 + y)) +
                (E_nat n x - (1 + (ν - 1) * u)) * (1 + y) - ((ν - 1) * u) ^ 2|
              ≤ |E_nat n x * (Real.exp y - (1 + y))| +
                  |(E_nat n x - (1 + (ν - 1) * u)) * (1 + y)| + |((ν - 1) * u) ^ 2| :=
                (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
            _ ≤ 16 / (n : ℝ) ^ 2 + 220 / (n : ℝ) ^ 2 + 4 / (n : ℝ) ^ 2 :=
                add_le_add (add_le_add hp1 hp2) hp3
            _ = 240 / (n : ℝ) ^ 2 := by ring
            _ ≤ 500 / (n : ℝ) ^ 2 :=
                div_le_div_of_nonneg_right (by norm_num) (sq_nonneg (n : ℝ))
        set v : ℝ := 1 - E_nat n x * Real.exp y
        have hv_abs : |v| ≤ 500 / (n : ℝ) ^ 2 := by dsimp [v]; rwa [abs_sub_comm]
        have hn2 : (1000000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have hv_half : |v| ≤ 1 / 2 := le_trans hv_abs (by
          calc (500 : ℝ) / (n : ℝ) ^ 2 ≤ 500 / 1000000 :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn2
            _ ≤ 1 / 2 := by norm_num)
        have hlog_rem := Real.abs_log_sub_add_sum_range_le (by linarith : |v| < 1) 0
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_one] at hlog_rem
        have h1mv : 1 - v = E_nat n x * Real.exp y := by dsimp [v]; ring
        rw [h1mv] at hlog_rem
        calc |Real.log (E_nat n x * Real.exp y)| ≤ |v| / (1 - |v|) := hlog_rem
          _ ≤ |v| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg v) (by norm_num) (by linarith)
          _ = 2 * |v| := by ring
          _ ≤ 2 * (500 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hv_abs (by norm_num)
          _ = 1000 / (n : ℝ) ^ 2 := by ring
      · rw [Real.log_one, abs_zero]; positivity
    have hlog_gE_sum : ∀ {x : ℝ}, 1 ≤ x → Summable (fun n : ℕ => Real.log (g_E x n)) := by
      intro x hx1
      have hdom : Summable (fun n : ℕ => 1000 / (n : ℝ) ^ 2) := by
        simpa [div_eq_mul_inv] using (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 1000
      rw [← summable_nat_add_iff N_tail]
      rw [← summable_nat_add_iff N_tail] at hdom
      refine Summable.of_norm <| hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
      rw [Real.norm_eq_abs]; exact hlog_gE_tail hx1 (Nat.le_add_left N_tail m)
    -- Product formula at x = 1 and at x > 1
    obtain ⟨L_nu, hL_nu⟩ := tendsto_sum_nuCubic_sub_one_div_prime hc
    have hprod_gE_lim : ∀ {x : ℝ}, 1 ≤ x →
        Tendsto (fun N : ℕ => ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, g_E x p)
          atTop (𝓝 (Real.exp (∑' n : ℕ, Real.log (g_E x n)))) := by
      intro x hx1
      have hp1 := (hlog_gE_sum hx1).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      refine ((Real.continuous_exp.tendsto _).comp hp1).congr fun N => ?_
      dsimp only [Function.comp_apply]
      have hfilt : ∑ n ∈ Finset.range (N + 1), Real.log (g_E x n) =
          ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (g_E x p) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hp : n.Prime
        · rw [ite_eq_left hp]
        · rw [ite_eq_right hp]; dsimp [g_E]; rw [ite_eq_right hp, Real.log_one]
      rw [hfilt, Real.exp_sum]
      exact Finset.prod_congr rfl fun p _ => Real.exp_log (hgE_pos hx1 p)
    have hat1_eq :
        Real.exp (∑' n : ℕ, Real.log (g_E 1 n)) * Real.exp L_nu = eulerProductAdic c := by
      have hlhs : Tendsto (fun N : ℕ =>
          (∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, g_E 1 p) *
            Real.exp (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
              ((nuCubic c p : ℝ) - 1) / (p : ℝ)))
          atTop (𝓝 (Real.exp (∑' n : ℕ, Real.log (g_E 1 n)) * Real.exp L_nu)) :=
        (hprod_gE_lim le_rfl).mul ((Real.continuous_exp.tendsto L_nu).comp hL_nu)
      have hlhs_congr : Tendsto
          (fun N : ℕ => ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, tauAdic c p)
          atTop (𝓝 (Real.exp (∑' n : ℕ, Real.log (g_E 1 n)) * Real.exp L_nu)) := by
        refine hlhs.congr fun N => ?_
        rw [Real.exp_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpr : p.Prime := (Finset.mem_filter.mp hp).2
        dsimp [g_E]; rw [ite_eq_left hpr, hEnat_eq_tau_at_one hpr, Real.rpow_neg_one,
          div_eq_mul_inv, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      exact tendsto_nhds_unique hlhs_congr (tendsto_eulerProductAdic hc)
    let a_nu (n : ℕ) : ℝ := if n.Prime then ((nuCubic c n : ℝ) - 1) / (n : ℝ) else 0
    have ha_nu0 : a_nu 0 = 0 := by simp [a_nu, Nat.not_prime_zero]
    have ha_nu_bd : ∀ n : ℕ, 1 ≤ n → |a_nu n| ≤ 3 / (n : ℝ) := by
      intro n hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      dsimp [a_nu]; split_ifs with hp
      · rw [abs_div, abs_of_pos hn_pos]
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        have h0 : (0 : ℝ) ≤ (nuCubic c n : ℝ) := Nat.cast_nonneg _
        have h3 : (nuCubic c n : ℝ) ≤ 3 := Nat.cast_le.mpr (nuCubic_prime_le_three c hp)
        rw [abs_le]; constructor <;> linarith
      · rw [abs_zero]; positivity
    have hL_nu_Icc : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a_nu n) atTop (𝓝 L_nu) := by
      refine hL_nu.congr fun N => ?_
      rw [Finset.sum_filter]
      have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp [Nat.not_prime_zero, a_nu]
    have hatx_eq : ∀ {x : ℝ}, 1 < x →
        H (x : ℂ) / SphericalGrossenchar.poleRemovedL1 ℚ (x : ℂ) =
          (((Real.exp (∑' n : ℕ, Real.log (g_E x n)) *
            Real.exp (∑' n : ℕ, a_nu n * (n : ℝ) ^ (-(x - 1))) : ℝ)) : ℂ) := by
      intro x hx1
      have hsum_anu : Summable (fun n : ℕ => a_nu n * (n : ℝ) ^ (-(x - 1))) := by
        have hmaj : Summable (fun n : ℕ => 3 * (n : ℝ) ^ (-x)) :=
          (Real.summable_nat_rpow.mpr (by linarith)).mul_left 3
        refine Summable.of_norm <| hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
        rw [Real.norm_eq_abs]
        by_cases hn0 : n = 0
        · subst hn0; simp [ha_nu0]; positivity
        · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
          calc |a_nu n| * (n : ℝ) ^ (-(x - 1))
              ≤ (3 / (n : ℝ)) * (n : ℝ) ^ (-(x - 1)) :=
                mul_le_mul_of_nonneg_right (ha_nu_bd n hn1) (by positivity)
            _ = 3 * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-(x - 1))) := by
                rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
            _ = 3 * (n : ℝ) ^ (-x) := by
                rw [← Real.rpow_add hn_pos]; congr 2; ring
      have hanu_lim : Tendsto (fun N : ℕ =>
          Real.exp (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
            ((nuCubic c p : ℝ) - 1) * (p : ℝ) ^ (-x)))
          atTop (𝓝 (Real.exp (∑' n : ℕ, a_nu n * (n : ℝ) ^ (-(x - 1))))) := by
        have hp1 := hsum_anu.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
        refine ((Real.continuous_exp.tendsto _).comp hp1).congr fun N => ?_
        dsimp only [Function.comp_apply]
        congr 1; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hp : n.Prime
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hp.pos
          dsimp [a_nu]; rw [ite_eq_left hp, ite_eq_left hp, div_eq_mul_inv,
            ← Real.rpow_neg_one (n : ℝ), mul_assoc, ← Real.rpow_add hn_pos]
          congr 2; ring
        · dsimp [a_nu]; rw [ite_eq_right hp, ite_eq_right hp, zero_mul]
      have hreal_lim : Tendsto
          (fun N : ℕ => ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, E_nat p x)
          atTop (𝓝 (Real.exp (∑' n : ℕ, Real.log (g_E x n)) *
            Real.exp (∑' n : ℕ, a_nu n * (n : ℝ) ^ (-(x - 1))))) := by
        refine ((hprod_gE_lim hx1.le).mul hanu_lim).congr fun N => ?_
        rw [Real.exp_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpr : p.Prime := (Finset.mem_filter.mp hp).2
        dsimp [g_E]; rw [ite_eq_left hpr, mul_assoc, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, mul_one]
      have hc_lim := (Complex.continuous_ofReal.tendsto _).comp hreal_lim
      exact tendsto_nhds_unique (hEnat_prod_lim hx1) hc_lim
    -- Now pass to the limit along x_k = 1 + 1 / (k + 1) → 1⁺
    let xk (k : ℕ) : ℝ := 1 + 1 / ((k : ℝ) + 1)
    have hxk_gt1 : ∀ k : ℕ, 1 < xk k := fun k => by
      dsimp [xk]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have hxk_le2 : ∀ k : ℕ, xk k ≤ 2 := fun k => by
      dsimp [xk]
      have : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        (by positivity)
      linarith
    have hxk_tend : Tendsto xk atTop (𝓝 (1 : ℝ)) := by
      simpa [xk] using (tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    -- LHS limit: H(xk k) / poleRemovedL1 ℚ (xk k) → H 1
    have hlhs_k : Tendsto
        (fun k : ℕ => H (xk k : ℂ) / SphericalGrossenchar.poleRemovedL1 ℚ (xk k : ℂ))
        atTop (𝓝 (H 1)) := by
      have hc_k : Tendsto (fun k : ℕ => (xk k : ℂ)) atTop (𝓝 (1 : ℂ)) := by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hxk_tend
      have h1_memU : (1 : ℂ) ∈ U_0 := by change (4 / 5 : ℝ) < (1 : ℂ).re; simp; norm_num
      have hH_k : Tendsto (fun k : ℕ => H (xk k : ℂ)) atTop (𝓝 (H 1)) :=
        ((hH_diff.continuousOn.continuousAt (hU0_open.mem_nhds h1_memU)).tendsto).comp hc_k
      have hPQ_k : Tendsto (fun k : ℕ => SphericalGrossenchar.poleRemovedL1 ℚ (xk k : ℂ))
          atTop (𝓝 1) := by
        have h1 := ((SphericalGrossenchar.differentiable_poleRemovedL1 (F := ℚ)).continuous.tendsto 1).comp hc_k
        rwa [SphericalGrossenchar.poleRemovedL1_one, residueL1_rat_eq_one, Complex.ofReal_one] at h1
      have hdiv_k := hH_k.div hPQ_k one_ne_zero
      rw [div_one] at hdiv_k
      exact hdiv_k.congr fun _ => rfl
    -- RHS limit Part A: Abel's theorem gives ∑' n, a_nu n * n^(-(xk k - 1)) → L_nu
    have hanu_k : Tendsto
        (fun k : ℕ => ∑' n : ℕ, a_nu n * (n : ℝ) ^ (-(xk k - 1))) atTop (𝓝 L_nu) := by
      have habel := abel_dirichlet_tendsto ha_nu0 (by norm_num : (0 : ℝ) < 3) ha_nu_bd hL_nu_Icc
      have hyk_nhds : Tendsto (fun k : ℕ => xk k - 1) atTop (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa [sub_self] using hxk_tend.sub_const (1 : ℝ),
          Eventually.of_forall fun k => sub_pos.mpr (hxk_gt1 k)⟩
      exact habel.comp hyk_nhds
    -- RHS limit Part B: Dominated convergence for ∑' n, log(g_E (xk k) n) → ∑' n, log(g_E 1 n)
    have hgE_cont_at1 : ∀ n : ℕ, Tendsto (fun k : ℕ => Real.log (g_E (xk k) n)) atTop
        (𝓝 (Real.log (g_E 1 n))) := by
      intro n
      by_cases hp : n.Prime
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hp.pos
        have hFloc_c : ContinuousAt (fun x : ℝ => (F_loc ⟨n, hp⟩ (x : ℂ)).re) 1 := by
          have h1_memU : ((1 : ℝ) : ℂ) ∈ U_0 := by change (4 / 5 : ℝ) < (1 : ℂ).re; simp; norm_num
          have hd := ((hFloc_diff ⟨n, hp⟩).continuousOn.continuousAt
            (hU0_open.mem_nhds h1_memU))
          exact Complex.continuous_re.continuousAt.comp (hd.comp Complex.continuous_ofReal.continuousAt)
        have hEnat_eq_re : ∀ {x : ℝ}, 1 ≤ x →
            E_nat n x = (1 - (n : ℝ) ^ (-x)) * localSieveBase c n * (F_loc ⟨n, hp⟩ (x : ℂ)).re := by
          intro x _
          dsimp [E_nat, F_loc]
          congr 1
          have hFloc_r : (∑' a : ℕ, (normSievePrimePow c n a : ℂ) * (((n : ℕ) : ℂ) ^ (-(x : ℂ))) ^ a) =
              ((∑' a : ℕ, normSievePrimePow c n a * (n : ℝ) ^ (-(a : ℝ) * x) : ℝ) : ℂ) := by
            rw [Complex.ofReal_tsum]
            refine tsum_congr fun a => ?_
            rw [Complex.ofReal_mul, ← Complex.ofReal_natCast n,
              show -(x : ℂ) = ((-x : ℝ) : ℂ) by push_cast; rfl,
              ← Complex.ofReal_cpow hn_pos.le, ← Complex.ofReal_pow,
              ← Real.rpow_natCast ((n : ℝ) ^ (-x)) a, ← Real.rpow_mul hn_pos.le,
              show -x * (a : ℝ) = -(a : ℝ) * x by ring]
          change _ = (∑' a : ℕ, (normSievePrimePow c n a : ℂ) * (((n : ℕ) : ℂ) ^ (-(x : ℂ))) ^ a).re
          rw [hFloc_r, Complex.ofReal_re]
        have hrpow_c : Continuous (fun x : ℝ => (n : ℝ) ^ (-x)) := by
          have : (fun x : ℝ => (n : ℝ) ^ (-x)) = fun x : ℝ => Real.exp (Real.log (n : ℝ) * (-x)) := by
            funext x; exact Real.rpow_def_of_pos hn_pos (-x)
          rw [this]; exact ((continuous_id.neg).const_mul _).rexp
        let φ (x : ℝ) : ℝ :=
          ((1 - (n : ℝ) ^ (-x)) * localSieveBase c n * (F_loc ⟨n, hp⟩ (x : ℂ)).re) *
            Real.exp (-(((nuCubic c n : ℝ) - 1) * (n : ℝ) ^ (-x)))
        have hφ_c : ContinuousAt φ 1 := by
          dsimp [φ]
          exact (((continuous_const.sub hrpow_c).continuousAt.mul continuousAt_const).mul hFloc_c).mul
            (((hrpow_c.const_mul _).neg).rexp).continuousAt
        have hφ1_eq : φ 1 = g_E 1 n := by
          dsimp [φ, g_E]
          rw [ite_eq_left hp, hEnat_eq_re le_rfl, Complex.ofReal_one]
        have hφ1_pos : 0 < φ 1 := hφ1_eq.symm ▸ hgE_pos le_rfl n
        have hlog_c : Tendsto (fun k : ℕ => Real.log (φ (xk k))) atTop (𝓝 (Real.log (φ 1))) :=
          ((Real.continuousAt_log hφ1_pos.ne').comp hφ_c).tendsto.comp hxk_tend
        rw [hφ1_eq] at hlog_c
        refine hlog_c.congr fun k => ?_
        dsimp [Function.comp_apply, φ, g_E]
        rw [ite_eq_left hp, hEnat_eq_re (hxk_gt1 k).le]
      · simp [g_E, hp]
    -- Head + tail split at N_tail for ∑' n, log(g_E (xk k) n)
    have hlog_gE_k : Tendsto (fun k : ℕ => ∑' n : ℕ, Real.log (g_E (xk k) n))
        atTop (𝓝 (∑' n : ℕ, Real.log (g_E 1 n))) := by
      have hhead : Tendsto
          (fun k : ℕ => ∑ n ∈ Finset.range N_tail, Real.log (g_E (xk k) n))
          atTop (𝓝 (∑ n ∈ Finset.range N_tail, Real.log (g_E 1 n))) :=
        tendsto_finsetSum _ fun n _ => hgE_cont_at1 n
      have hdom_tail : Summable (fun m : ℕ => 1000 / ((m + N_tail : ℕ) : ℝ) ^ 2) := by
        have h1 : Summable (fun n : ℕ => 1000 / (n : ℝ) ^ 2) := by
          simpa [div_eq_mul_inv] using (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 1000
        exact (summable_nat_add_iff N_tail).mpr h1
      have htail : Tendsto
          (fun k : ℕ => ∑' m : ℕ, Real.log (g_E (xk k) (m + N_tail)))
          atTop (𝓝 (∑' m : ℕ, Real.log (g_E 1 (m + N_tail)))) :=
        tendsto_tsum_of_dominated_convergence hdom_tail
          (fun m => hgE_cont_at1 (m + N_tail))
          (Eventually.of_forall fun k m => by
            rw [Real.norm_eq_abs]
            exact hlog_gE_tail (hxk_gt1 k).le (Nat.le_add_left N_tail m))
      have hcomb := hhead.add htail
      rw [(hlog_gE_sum le_rfl).sum_add_tsum_nat_add N_tail] at hcomb
      refine hcomb.congr fun k => ?_
      exact (hlog_gE_sum (hxk_gt1 k).le).sum_add_tsum_nat_add N_tail
    have hrhs_k : Tendsto
        (fun k : ℕ => H (xk k : ℂ) / SphericalGrossenchar.poleRemovedL1 ℚ (xk k : ℂ))
        atTop (𝓝 (eulerProductAdic c : ℂ)) := by
      have hprod_r : Tendsto
          (fun k : ℕ => Real.exp (∑' n : ℕ, Real.log (g_E (xk k) n)) *
            Real.exp (∑' n : ℕ, a_nu n * (n : ℝ) ^ (-(xk k - 1))))
          atTop (𝓝 (eulerProductAdic c)) := by
        rw [← hat1_eq]
        exact ((Real.continuous_exp.tendsto _).comp hlog_gE_k).mul
          ((Real.continuous_exp.tendsto _).comp hanu_k)
      exact ((Complex.continuous_ofReal.tendsto _).comp hprod_r).congr fun k =>
        (hatx_eq (hxk_gt1 k)).symm
    exact tendsto_nhds_unique hlhs_k hrhs_k
  exact general_simple_pole_sum_asymptotic (sieveWeight_nonneg c) hw_sum hH_diff hCH_pos
    hH_bound hH1 hZ_id

/-- Harmonic-weighted summatory bound on `[1, M]`:
`|(∑_{1 ≤ m ≤ M} sieveWeight c m / m) - eulerProductAdic c * log M| ≤ C_div` for all `M ≥ 1`. -/
theorem abs_sum_sieveWeight_div_Icc_one_le {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_div : ℝ, 0 < C_div ∧ ∀ {M : ℕ}, 1 ≤ M →
      |(∑ m ∈ Finset.Icc 1 M, sieveWeight c m / (m : ℝ)) -
        eulerProductAdic c * Real.log (M : ℝ)| ≤ C_div := by
  obtain ⟨C_w, hCw_pos, hCw_bd⟩ := abs_sum_sieveWeight_sub_le hc
  set κ : ℝ := eulerProductAdic c
  have hκ_pos : 0 < κ := eulerProductAdic_pos hc
  let S (n : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 n, sieveWeight c m
  let E (n : ℕ) : ℝ := S n - κ * (n : ℝ)
  have hS_step : ∀ k : ℕ, sieveWeight c (k + 1) = S (k + 1) - S k := by
    intro k; dsimp [S]
    have hins : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp)]; ring
  have hE_bd : ∀ n : ℕ, 1 ≤ n → |E n| ≤ 2 * C_w * (n : ℝ) ^ (59 / 60 : ℝ) := by
    intro n hn1
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (59 / 60 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    calc |E n| ≤ C_w * ((n : ℝ) ^ (59 / 60 : ℝ) + 1) := hCw_bd n
      _ ≤ C_w * ((n : ℝ) ^ (59 / 60 : ℝ) + (n : ℝ) ^ (59 / 60 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hCw_pos.le
      _ = 2 * C_w * (n : ℝ) ^ (59 / 60 : ℝ) := by ring
  -- Harmonic sum vs log bound: |(1 + ∑_{1 ≤ k ≤ M-1} 1/(k+1)) - log M| ≤ 1 for all M ≥ 1
  have hharm_log : ∀ {M : ℕ}, 1 ≤ M →
      |(∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ))) - Real.log (M : ℝ)| ≤ 1 := by
    intro M hM1
    obtain ⟨K, rfl⟩ : ∃ K : ℕ, M = K + 1 := ⟨M - 1, (Nat.sub_add_cancel hM1).symm⟩
    clear hM1
    have hlog_step : ∀ j : ℕ,
        1 / ((j + 2 : ℕ) : ℝ) ≤ Real.log ((j + 2 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ) ∧
          Real.log ((j + 2 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ) ≤ 1 / ((j + 1 : ℕ) : ℝ) := by
      intro j
      have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hj2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
      constructor
      · have h1 := Real.log_le_sub_one_of_pos (div_pos hj1 hj2)
        rw [Real.log_div hj1.ne' hj2.ne'] at h1
        have h2 : 1 - ((j + 1 : ℕ) : ℝ) / ((j + 2 : ℕ) : ℝ) = 1 / ((j + 2 : ℕ) : ℝ) := by
          field_simp [hj2.ne']; push_cast; ring
        linarith
      · have h1 := Real.log_le_sub_one_of_pos (div_pos hj2 hj1)
        rw [Real.log_div hj2.ne' hj1.ne'] at h1
        have h2 : ((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ) - 1 = 1 / ((j + 1 : ℕ) : ℝ) := by
          field_simp [hj1.ne']; push_cast; ring
        linarith
    have htel_log : ∑ j ∈ Finset.range K,
        (Real.log ((j + 2 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ)) =
          Real.log ((K + 1 : ℕ) : ℝ) := by
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ, ih]; ring
    have hsum_lo : Real.log ((K + 1 : ℕ) : ℝ) ≤ ∑ m ∈ Finset.Icc 1 (K + 1), 1 / (m : ℝ) := by
      rw [← htel_log]
      have hIcc_hi : ∑ j ∈ Finset.range K, (1 / ((j + 1 : ℕ) : ℝ)) ≤
          ∑ m ∈ Finset.Icc 1 (K + 1), 1 / (m : ℝ) := by
        have hsplit : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hbij : ∑ j ∈ Finset.range K, (1 / ((j + 1 : ℕ) : ℝ)) =
            ∑ m ∈ Finset.Icc 1 K, 1 / (m : ℝ) := by
          refine Finset.sum_bij (fun j _ => j + 1) (fun j hj => ?_) (fun _ _ _ _ h => by omega)
            (fun m hm => ⟨m - 1, ?_, by have := (Finset.mem_Icc.mp hm).1; omega⟩) (fun _ _ => rfl)
          · simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
          · simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
        rw [hbij]; linarith [show (0 : ℝ) ≤ 1 / ((K + 1 : ℕ) : ℝ) by positivity]
      exact (Finset.sum_le_sum fun j _ => (hlog_step j).2).trans hIcc_hi
    have hbij2 : ∀ J : ℕ, ∑ m ∈ Finset.Icc 1 (J + 1), 1 / (m : ℝ) =
        1 + ∑ j ∈ Finset.range J, 1 / ((j + 2 : ℕ) : ℝ) := by
      intro J
      induction J with
      | zero => simp
      | succ J ih =>
        have hsplit : Finset.Icc 1 (J + 2) = insert (J + 2) (Finset.Icc 1 (J + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih, Finset.sum_range_succ]; ring
    have hsum_hi : ∑ m ∈ Finset.Icc 1 (K + 1), 1 / (m : ℝ) ≤ 1 + Real.log ((K + 1 : ℕ) : ℝ) := by
      rw [← htel_log, hbij2 K]
      have hle_s := Finset.sum_le_sum (s := Finset.range K) fun j _ => (hlog_step j).1
      linarith
    rw [abs_le]; constructor <;> linarith
  -- Convergent majorant ∑_{k ≥ 1} 2 * C_w * k^(-61/60)
  have hmaj_E : Summable (fun k : ℕ => 2 * C_w * (k : ℝ) ^ (-(61 / 60 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(61 / 60 : ℝ) < -1)).mul_left (2 * C_w)
  let C_div : ℝ := κ + 2 * C_w + (∑' k : ℕ, 2 * C_w * (k : ℝ) ^ (-(61 / 60 : ℝ)))
  have hCdiv_pos : 0 < C_div := by
    have : 0 ≤ ∑' k : ℕ, 2 * C_w * (k : ℝ) ^ (-(61 / 60 : ℝ)) :=
      tsum_nonneg fun k => by positivity
    dsimp [C_div]; linarith
  refine ⟨C_div, hCdiv_pos, fun {M} hM1 => ?_⟩
  -- Summation by parts on Icc 1 M
  have hab_id : ∀ K : ℕ,
      ∑ m ∈ Finset.Icc 1 (K + 1), sieveWeight c m / (m : ℝ) =
        κ * (∑ m ∈ Finset.Icc 1 (K + 1), 1 / (m : ℝ)) +
          E (K + 1) / ((K + 1 : ℕ) : ℝ) +
          ∑ j ∈ Finset.range K,
            E (j + 1) * (1 / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 2 : ℕ) : ℝ)) := by
    intro K
    induction K with
    | zero =>
      have h1 : Finset.Icc 1 1 = {1} := by ext x; simp
      rw [show 0 + 1 = 1 by rfl, h1, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_range_zero]
      dsimp [E, S]; rw [h1, Finset.sum_singleton]; push_cast; ring
    | succ K ih =>
      have hsplit : Finset.Icc 1 (K + 2) = insert (K + 2) (Finset.Icc 1 (K + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [show K + 1 + 1 = K + 2 by omega, hsplit,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih, Finset.sum_range_succ]
      have hw_last : sieveWeight c (K + 2) =
          (E (K + 2) - E (K + 1)) + κ := by
        have hs := hS_step (K + 1)
        dsimp [E]; push_cast at hs ⊢; linarith
      have hk1 : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hk2 : ((K + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hw_last]; field_simp [hk1, hk2]; ring
  obtain ⟨K, rfl⟩ : ∃ K : ℕ, M = K + 1 := ⟨M - 1, (Nat.sub_add_cancel hM1).symm⟩
  rw [hab_id K]
  have h1 : |κ * (∑ m ∈ Finset.Icc 1 (K + 1), 1 / (m : ℝ)) - κ * Real.log ((K + 1 : ℕ) : ℝ)| ≤ κ := by
    rw [← mul_sub, abs_mul, abs_of_pos hκ_pos]
    exact le_trans (mul_le_mul_of_nonneg_left (hharm_log (by omega)) hκ_pos.le) (by linarith)
  have h2 : |E (K + 1) / ((K + 1 : ℕ) : ℝ)| ≤ 2 * C_w := by
    have hk_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    rw [abs_div, abs_of_pos hk_pos]
    calc |E (K + 1)| / ((K + 1 : ℕ) : ℝ)
        ≤ (2 * C_w * ((K + 1 : ℕ) : ℝ) ^ (59 / 60 : ℝ)) / ((K + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (hE_bd (K + 1) (by omega)) hk_pos.le
      _ ≤ (2 * C_w * ((K + 1 : ℕ) : ℝ) ^ (1 : ℝ)) / ((K + 1 : ℕ) : ℝ) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hk_pos.le
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ K + 1)) (by norm_num)
      _ = 2 * C_w := by rw [Real.rpow_one]; field_simp [hk_pos.ne']
  have h3 : |∑ j ∈ Finset.range K,
      E (j + 1) * (1 / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 2 : ℕ) : ℝ))| ≤
      ∑' k : ℕ, 2 * C_w * (k : ℝ) ^ (-(61 / 60 : ℝ)) := by
    calc |∑ j ∈ Finset.range K, E (j + 1) * (1 / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 2 : ℕ) : ℝ))|
        ≤ ∑ j ∈ Finset.range K, |E (j + 1) * (1 / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 2 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range K, 2 * C_w * ((j + 1 : ℕ) : ℝ) ^ (-(61 / 60 : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
          have hj2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
          have hdiff : 1 / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 2 : ℕ) : ℝ) =
              1 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) := by
            field_simp [hj1.ne', hj2.ne']; push_cast; ring
          have hpos_d : 0 < 1 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) := by positivity
          rw [hdiff, abs_mul, abs_of_pos hpos_d]
          have hinv_le : 1 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) ≤
              ((j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
            have hr2 : ((j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) = 1 / (((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
              rw [Real.rpow_neg hj1.le]; norm_cast; rw [sq, one_div]
            rw [hr2]
            exact one_div_le_one_div_of_le (mul_pos hj1 hj1)
              (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : j + 1 ≤ j + 2)) hj1.le)
          calc |E (j + 1)| * (1 / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)))
              ≤ (2 * C_w * ((j + 1 : ℕ) : ℝ) ^ (59 / 60 : ℝ)) * ((j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
                mul_le_mul (hE_bd (j + 1) (by omega)) hinv_le hpos_d.le (by positivity)
            _ = 2 * C_w * (((j + 1 : ℕ) : ℝ) ^ (59 / 60 : ℝ) * ((j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) := by ring
            _ = 2 * C_w * ((j + 1 : ℕ) : ℝ) ^ (-(61 / 60 : ℝ)) := by
                rw [← Real.rpow_add hj1]; norm_num
      _ = ∑ n ∈ Finset.range (K + 1), 2 * C_w * (n : ℝ) ^ (-(61 / 60 : ℝ)) := by
          rw [Finset.sum_range_succ' _ K, Nat.cast_zero,
            Real.zero_rpow (by norm_num : -(61 / 60 : ℝ) ≠ 0), mul_zero, add_zero]
      _ ≤ ∑' k : ℕ, 2 * C_w * (k : ℝ) ^ (-(61 / 60 : ℝ)) :=
          hmaj_E.sum_le_tsum _ fun k _ => by positivity
  set X₁ : ℝ := κ * (∑ m ∈ Finset.Icc 1 (K + 1), 1 / (m : ℝ)) - κ * Real.log ((K + 1 : ℕ) : ℝ)
  set X₂ : ℝ := E (K + 1) / ((K + 1 : ℕ) : ℝ)
  set X₃ : ℝ := ∑ j ∈ Finset.range K, E (j + 1) * (1 / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 2 : ℕ) : ℝ))
  have hid_final :
      (κ * (∑ m ∈ Finset.Icc 1 (K + 1), 1 / (m : ℝ)) +
        E (K + 1) / ((K + 1 : ℕ) : ℝ) +
        ∑ j ∈ Finset.range K, E (j + 1) * (1 / ((j + 1 : ℕ) : ℝ) - 1 / ((j + 2 : ℕ) : ℝ))) -
        κ * Real.log ((K + 1 : ℕ) : ℝ) = X₁ + X₂ + X₃ := by
    dsimp [X₁, X₂, X₃]; ring
  rw [hid_final]
  have ht1 := abs_add_le (X₁ + X₂) X₃
  have ht2 := abs_add_le X₁ X₂
  dsimp [C_div]; linarith

/-- **Interval `1 / m`-Weighted Sieve Asymptotic**:
Uniformly for all `1 ≤ R_lo ≤ R_hi`,
`|(∑_{⌈R_lo⌉₊ ≤ m ≤ ⌊R_hi⌋₊} sieveWeight c m / m) - eulerProductAdic c * (log R_hi - log R_lo)| ≤ C_int`. -/
theorem abs_sum_sieveWeight_div_interval_approx {c : CubicCoeffs} (hc : NoRatRoot c) :
    ∃ C_int : ℝ, 0 < C_int ∧ ∀ {R_lo R_hi : ℝ}, 1 ≤ R_lo → R_lo ≤ R_hi →
      |(∑ m ∈ Finset.Icc (Nat.ceil R_lo) (Nat.floor R_hi), sieveWeight c m / (m : ℝ)) -
        eulerProductAdic c * (Real.log R_hi - Real.log R_lo)| ≤ C_int := by
  obtain ⟨C_div, hCd_pos, hCd_bd⟩ := abs_sum_sieveWeight_div_Icc_one_le hc
  set κ : ℝ := eulerProductAdic c
  have hκ_pos : 0 < κ := eulerProductAdic_pos hc
  refine ⟨2 * C_div + 2 * κ, by positivity, fun {R_lo R_hi} hlo1 hle => ?_⟩
  set N₁ : ℕ := Nat.ceil R_lo
  set N₂ : ℕ := Nat.floor R_hi
  have hRhi_pos : 0 < R_hi := (zero_lt_one.trans_le hlo1).trans_le hle
  have hRlo_pos : 0 < R_lo := zero_lt_one.trans_le hlo1
  have hN₁_ge1 : 1 ≤ N₁ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hRlo_pos).ne'
  have hN₂_ge1 : 1 ≤ N₂ := Nat.le_floor (by exact_mod_cast hlo1.trans hle : ((1 : ℕ) : ℝ) ≤ R_hi)
  have hlog_N₂ : |Real.log R_hi - Real.log (N₂ : ℝ)| ≤ 1 := by
    have hfl_le : (N₂ : ℝ) ≤ R_hi := Nat.floor_le hRhi_pos.le
    have hlt_fl : R_hi < (N₂ : ℝ) + 1 := Nat.lt_floor_add_one R_hi
    have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr hN₂_ge1
    have h0 : 0 ≤ Real.log R_hi - Real.log (N₂ : ℝ) :=
      sub_nonneg.mpr (Real.log_le_log hN₂_pos hfl_le)
    rw [abs_of_nonneg h0, ← Real.log_div hRhi_pos.ne' hN₂_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hRhi_pos hN₂_pos)
    have h2 : R_hi / (N₂ : ℝ) - 1 ≤ 1 := by
      have : R_hi / (N₂ : ℝ) ≤ ((N₂ : ℝ) + 1) / (N₂ : ℝ) :=
        div_le_div_of_nonneg_right hlt_fl.le hN₂_pos.le
      have hN₂_1 : (1 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hN₂_ge1
      have hdiv1 : ((N₂ : ℝ) + 1) / (N₂ : ℝ) = 1 + 1 / (N₂ : ℝ) := by field_simp [hN₂_pos.ne']
      have : 1 / (N₂ : ℝ) ≤ 1 := div_le_one_of_le₀ hN₂_1 hN₂_pos.le
      linarith
    linarith
  by_cases hN_ord : N₁ ≤ N₂
  · by_cases hN₁_eq1 : N₁ = 1
    · have hRlo_eq1 : R_lo = 1 := by
        have hceil_le1 : N₁ ≤ 1 := by omega
        have : R_lo ≤ (1 : ℕ) := Nat.le_of_ceil_le hceil_le1
        norm_cast at this; linarith
      rw [hN₁_eq1, hRlo_eq1, Real.log_one, sub_zero]
      have hid : (∑ m ∈ Finset.Icc 1 N₂, sieveWeight c m / (m : ℝ)) - κ * Real.log R_hi =
          ((∑ m ∈ Finset.Icc 1 N₂, sieveWeight c m / (m : ℝ)) - κ * Real.log (N₂ : ℝ)) -
            κ * (Real.log R_hi - Real.log (N₂ : ℝ)) := by ring
      rw [hid]
      have h1 := hCd_bd hN₂_ge1
      have h2 : |κ * (Real.log R_hi - Real.log (N₂ : ℝ))| ≤ κ := by
        rw [abs_mul, abs_of_pos hκ_pos]
        exact le_trans (mul_le_mul_of_nonneg_left hlog_N₂ hκ_pos.le) (by linarith)
      have htri := abs_sub ((∑ m ∈ Finset.Icc 1 N₂, sieveWeight c m / (m : ℝ)) - κ * Real.log (N₂ : ℝ))
        (κ * (Real.log R_hi - Real.log (N₂ : ℝ)))
      linarith
    · have hN₁_ge2 : 2 ≤ N₁ := by omega
      have hN₁m1_ge1 : 1 ≤ N₁ - 1 := by omega
      have hlog_N₁ : |Real.log R_lo - Real.log ((N₁ - 1 : ℕ) : ℝ)| ≤ 1 := by
        have hcast : (N₁ : ℝ) = ((N₁ - 1 : ℕ) : ℝ) + 1 := by
          have hsub : (N₁ - 1) + 1 = N₁ := Nat.sub_add_cancel (by omega)
          exact_mod_cast hsub.symm
        have hlt_lo : ((N₁ - 1 : ℕ) : ℝ) < R_lo := by
          have := Nat.ceil_lt_add_one hRlo_pos.le
          linarith
        have hle_ceil : R_lo ≤ (N₁ : ℝ) := Nat.le_ceil R_lo
        have hm1_pos : (0 : ℝ) < ((N₁ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hN₁m1_ge1
        have h0 : 0 ≤ Real.log R_lo - Real.log ((N₁ - 1 : ℕ) : ℝ) :=
          sub_nonneg.mpr (Real.log_le_log hm1_pos hlt_lo.le)
        rw [abs_of_nonneg h0, ← Real.log_div hRlo_pos.ne' hm1_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hRlo_pos hm1_pos)
        have hdiv : R_lo / ((N₁ - 1 : ℕ) : ℝ) - 1 ≤ 1 := by
          have : R_lo / ((N₁ - 1 : ℕ) : ℝ) ≤ (((N₁ - 1 : ℕ) : ℝ) + 1) / ((N₁ - 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (hle_ceil.trans_eq hcast) hm1_pos.le
          have h1le : (1 : ℝ) ≤ ((N₁ - 1 : ℕ) : ℝ) := by exact_mod_cast hN₁m1_ge1
          have hd1 : (((N₁ - 1 : ℕ) : ℝ) + 1) / ((N₁ - 1 : ℕ) : ℝ) =
              1 + 1 / ((N₁ - 1 : ℕ) : ℝ) := by field_simp [hm1_pos.ne']
          have : 1 / ((N₁ - 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1le hm1_pos.le
          linarith
        linarith
      have hsplit_sum :
          (∑ m ∈ Finset.Icc N₁ N₂, sieveWeight c m / (m : ℝ)) =
            (∑ m ∈ Finset.Icc 1 N₂, sieveWeight c m / (m : ℝ)) -
              (∑ m ∈ Finset.Icc 1 (N₁ - 1), sieveWeight c m / (m : ℝ)) := by
        have hunion : Finset.Icc 1 N₂ = Finset.Icc 1 (N₁ - 1) ∪ Finset.Icc N₁ N₂ := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (N₁ - 1)) (Finset.Icc N₁ N₂) := by
          rw [Finset.disjoint_left]; intro m hm1 hm2
          simp only [Finset.mem_Icc] at hm1 hm2; omega
        rw [hunion, Finset.sum_union hdisj]; ring
      rw [hsplit_sum]
      have hid :
          ((∑ m ∈ Finset.Icc 1 N₂, sieveWeight c m / (m : ℝ)) -
            (∑ m ∈ Finset.Icc 1 (N₁ - 1), sieveWeight c m / (m : ℝ))) -
            κ * (Real.log R_hi - Real.log R_lo) =
          ((∑ m ∈ Finset.Icc 1 N₂, sieveWeight c m / (m : ℝ)) - κ * Real.log (N₂ : ℝ)) -
            ((∑ m ∈ Finset.Icc 1 (N₁ - 1), sieveWeight c m / (m : ℝ)) -
              κ * Real.log ((N₁ - 1 : ℕ) : ℝ)) -
            κ * (Real.log R_hi - Real.log (N₂ : ℝ)) +
            κ * (Real.log R_lo - Real.log ((N₁ - 1 : ℕ) : ℝ)) := by ring
      rw [hid]
      have h1 := hCd_bd hN₂_ge1
      have h2 := hCd_bd hN₁m1_ge1
      have h3 : |κ * (Real.log R_hi - Real.log (N₂ : ℝ))| ≤ κ := by
        rw [abs_mul, abs_of_pos hκ_pos]
        exact le_trans (mul_le_mul_of_nonneg_left hlog_N₂ hκ_pos.le) (by linarith)
      have h4 : |κ * (Real.log R_lo - Real.log ((N₁ - 1 : ℕ) : ℝ))| ≤ κ := by
        rw [abs_mul, abs_of_pos hκ_pos]
        exact le_trans (mul_le_mul_of_nonneg_left hlog_N₁ hκ_pos.le) (by linarith)
      have htri1 := abs_add_le
        (((∑ m ∈ Finset.Icc 1 N₂, sieveWeight c m / (m : ℝ)) - κ * Real.log (N₂ : ℝ)) -
          ((∑ m ∈ Finset.Icc 1 (N₁ - 1), sieveWeight c m / (m : ℝ)) -
            κ * Real.log ((N₁ - 1 : ℕ) : ℝ)) -
          κ * (Real.log R_hi - Real.log (N₂ : ℝ)))
        (κ * (Real.log R_lo - Real.log ((N₁ - 1 : ℕ) : ℝ)))
      have htri2 := abs_sub
        (((∑ m ∈ Finset.Icc 1 N₂, sieveWeight c m / (m : ℝ)) - κ * Real.log (N₂ : ℝ)) -
          ((∑ m ∈ Finset.Icc 1 (N₁ - 1), sieveWeight c m / (m : ℝ)) -
            κ * Real.log ((N₁ - 1 : ℕ) : ℝ)))
        (κ * (Real.log R_hi - Real.log (N₂ : ℝ)))
      have htri3 := abs_sub
        ((∑ m ∈ Finset.Icc 1 N₂, sieveWeight c m / (m : ℝ)) - κ * Real.log (N₂ : ℝ))
        ((∑ m ∈ Finset.Icc 1 (N₁ - 1), sieveWeight c m / (m : ℝ)) -
          κ * Real.log ((N₁ - 1 : ℕ) : ℝ))
      linarith
  · -- Empty interval N₂ < N₁: R_hi < N₁ < R_lo + 1
    have hlt_N : N₂ < N₁ := Nat.lt_of_not_le hN_ord
    have hemp : Finset.Icc N₁ N₂ = ∅ := Finset.Icc_eq_empty hN_ord
    rw [hemp, Finset.sum_empty, zero_sub, abs_neg, abs_mul, abs_of_pos hκ_pos]
    have hlog_nn : 0 ≤ Real.log R_hi - Real.log R_lo :=
      sub_nonneg.mpr (Real.log_le_log hRlo_pos hle)
    rw [abs_of_nonneg hlog_nn, ← Real.log_div hRhi_pos.ne' hRlo_pos.ne']
    have hRhi_lt : R_hi < R_lo + 1 := by
      have h1 : R_hi < (N₂ : ℝ) + 1 := Nat.lt_floor_add_one R_hi
      have h2 : (N₂ : ℝ) + 1 ≤ (N₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt_N
      have h3 : (N₁ : ℝ) < R_lo + 1 := Nat.ceil_lt_add_one hRlo_pos.le
      linarith
    have hlog_le1 : Real.log (R_hi / R_lo) ≤ 1 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hRhi_pos hRlo_pos)
      have h2 : R_hi / R_lo - 1 ≤ 1 := by
        have : R_hi / R_lo ≤ (R_lo + 1) / R_lo :=
          div_le_div_of_nonneg_right hRhi_lt.le hRlo_pos.le
        have hd : (R_lo + 1) / R_lo = 1 + 1 / R_lo := by field_simp [hRlo_pos.ne']
        have : 1 / R_lo ≤ 1 := div_le_one_of_le₀ hlo1 hRlo_pos.le
        linarith
      linarith
    have := mul_le_mul_of_nonneg_left hlog_le1 hκ_pos.le
    linarith

/-! ### Section 3: Inner-and-Outer Möbius Sieve Truncation, Symmetry, and Completion -/

/-- Convergent Euler product `∏_p (1 - p⁻²) = 6 / π² > 0` representing the primitive lattice density
in `ℤ²`. -/
def invZetaTwo : ℝ :=
  Real.exp (∑' p : ℕ, if p.Prime then Real.log (1 - ((p : ℝ)⁻¹) ^ 2) else 0)

lemma invZetaTwo_pos : 0 < invZetaTwo := Real.exp_pos _

lemma summable_log_one_sub_prime_inv_sq :
    Summable (fun p : ℕ => if p.Prime then Real.log (1 - ((p : ℝ)⁻¹) ^ 2) else 0) := by
  have hdom : Summable (fun p : ℕ => (2 : ℝ) * ((p : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 2
  refine Summable.of_norm <| hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
  rw [Real.norm_eq_abs]
  split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    set x : ℝ := ((p : ℝ)⁻¹) ^ 2
    have hx : x ≤ 1 / 4 := by
      dsimp [x]
      have h1 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le zero_lt_two hp2
      have h0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
      nlinarith
    have hx0 : 0 ≤ x := sq_nonneg _
    have hpos : 0 < 1 - x := by linarith
    rw [abs_of_nonpos (Real.log_nonpos hpos.le (by linarith))]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h1
    have h2 : (1 - x)⁻¹ - 1 = x / (1 - x) := by
      field_simp [hpos.ne']; ring
    calc -Real.log (1 - x)
        ≤ x / (1 - x) := by linarith
      _ ≤ x / (1 / 2) :=
          div_le_div_of_nonneg_left hx0 (by norm_num) (by linarith)
      _ = (2 : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by dsimp [x]; rw [inv_pow]; ring
  · rw [abs_zero]; positivity

lemma invZetaTwo_le_one : invZetaTwo ≤ 1 := by
  unfold invZetaTwo
  rw [Real.exp_le_one_iff]
  refine tsum_nonpos fun p => ?_
  split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have h1 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le zero_lt_two hp2
    have h0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
    exact Real.log_nonpos (by nlinarith) (by nlinarith [sq_nonneg ((p : ℝ)⁻¹)])
  · exact le_rfl

lemma hasProd_invZetaTwo :
    HasProd (fun p : Nat.Primes => 1 - ((p.val : ℝ)⁻¹) ^ 2) invZetaTwo := by
  have hcomp : ((fun n : ℕ => if n.Prime then Real.log (1 - ((n : ℝ)⁻¹) ^ 2) else 0) ∘
      (Subtype.val : Nat.Primes → ℕ)) =
      fun p : Nat.Primes => Real.log (1 - ((p.val : ℝ)⁻¹) ^ 2) := by
    ext p; simp [p.property]
  have hsum : HasSum (fun p : Nat.Primes => Real.log (1 - ((p.val : ℝ)⁻¹) ^ 2))
      (∑' n : ℕ, if n.Prime then Real.log (1 - ((n : ℝ)⁻¹) ^ 2) else 0) := by
    rw [← hcomp]
    refine (Subtype.val_injective.hasSum_iff ?_).mpr summable_log_one_sub_prime_inv_sq.hasSum
    intro n hn; have hnp : ¬ n.Prime := fun hp => hn ⟨⟨n, hp⟩, rfl⟩; simp [hnp]
  refine ((Real.continuous_exp.tendsto _).comp hsum).congr fun S => ?_
  dsimp only [Function.comp_apply]
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun p _ => Real.exp_log ?_
  have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le
  have h1 : (p.val : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le zero_lt_two hp2
  have h0 : 0 ≤ (p.val : ℝ)⁻¹ := by positivity
  nlinarith

/-- Single `k₂`-term of the inner `(p, q)` primitivity Möbius sieve at modulus `M = w₁ * k₁`. -/
def innerK2Term (M k₂ : ℕ) : ℝ :=
  if k₂ = 0 then 0 else ((μ k₂ : ℤ) : ℝ) * (Nat.gcd k₂ M : ℝ) / (k₂ : ℝ) ^ 2

/-- Completed `k₂`-density `∑'_{k₂ ≥ 1} μ(k₂) gcd(k₂, M) / k₂²`. -/
def innerK2Complete (M : ℕ) : ℝ :=
  ∑' k₂ : ℕ, innerK2Term M k₂

private lemma nat_gcd_mul_left_of_coprime {a b M : ℕ} (hcop : Nat.Coprime a b) :
    Nat.gcd (a * b) M = Nat.gcd a M * Nat.gcd b M := by
  apply Nat.dvd_antisymm
  · have h1 : Nat.gcd (a * b) M ∣ a * Nat.gcd b M := by
      have hd1 : Nat.gcd (a * b) M ∣ b * a := mul_comm a b ▸ Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (a * b) M ∣ M * a := (Nat.gcd_dvd_right _ _).trans (Nat.dvd_mul_right M a)
      have h3 := Nat.dvd_gcd hd1 hd2
      rw [Nat.gcd_mul_right] at h3
      exact mul_comm (Nat.gcd b M) a ▸ h3
    have h2 : Nat.gcd (a * b) M ∣ M * Nat.gcd b M :=
      (Nat.gcd_dvd_right _ _).trans (Nat.dvd_mul_right M _)
    have h3 := Nat.dvd_gcd h1 h2
    rwa [Nat.gcd_mul_right] at h3
  · refine Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left a M) (Nat.gcd_dvd_left b M)) ?_
    have hcop_g : Nat.Coprime (Nat.gcd a M) (Nat.gcd b M) :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_left a M)).coprime_dvd_right (Nat.gcd_dvd_left b M)
    exact hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right a M) (Nat.gcd_dvd_right b M)

private lemma abs_moebius_real_le_one (n : ℕ) : |((μ n : ℤ) : ℝ)| ≤ 1 := by
  have h : |μ n| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  exact_mod_cast h

lemma summable_abs_innerK2Term {M : ℕ} (hM : M ≠ 0) :
    Summable (fun k₂ : ℕ => |innerK2Term M k₂|) := by
  have hdom : Summable (fun k₂ : ℕ => (M : ℝ) * ((k₂ : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _
  refine hdom.of_nonneg_of_le (fun _ => abs_nonneg _) fun k₂ => ?_
  by_cases hk0 : k₂ = 0
  · subst hk0; simp [innerK2Term]
  · unfold innerK2Term
    rw [ite_eq_right hk0, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k₂ : ℝ) ^ 2),
      abs_of_nonneg (a := (Nat.gcd k₂ M : ℝ)) (Nat.cast_nonneg (Nat.gcd k₂ M)), div_eq_mul_inv]
    have hgcd_le : (Nat.gcd k₂ M : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (Nat.gcd_dvd_right k₂ M)
    calc (|((μ k₂ : ℤ) : ℝ)| * (Nat.gcd k₂ M : ℝ)) * ((k₂ : ℝ) ^ 2)⁻¹
        ≤ (1 * (M : ℝ)) * ((k₂ : ℝ) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (abs_moebius_real_le_one k₂) hgcd_le (Nat.cast_nonneg _) zero_le_one)
            (by positivity)
      _ = (M : ℝ) * ((k₂ : ℝ) ^ 2)⁻¹ := by ring

private def finsetPrimesEmb (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : ↥S ↪ Nat.Primes where
  toFun q := ⟨q.1, hS q.1 q.2⟩
  inj' _ _ h := Subtype.ext (congrArg (fun x : Nat.Primes => x.val) h)

private def finsetPrimesOfNat (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : Finset Nat.Primes :=
  S.attach.map (finsetPrimesEmb S hS)

private lemma hasProd_finset_primes (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (f : ℕ → ℝ) :
    HasProd (fun p : Nat.Primes => if p.val ∈ S then f p.val else 1)
      (∏ q ∈ S, f q) := by
  let S_p : Finset Nat.Primes := finsetPrimesOfNat S hS
  have hmem_Sp : ∀ p : Nat.Primes, p ∈ S_p ↔ p.val ∈ S := by
    intro p; dsimp [S_p, finsetPrimesOfNat]
    constructor
    · intro hp
      rcases Finset.mem_map.mp hp with ⟨q, _, hqp⟩
      have : q.1 = p.val := congrArg Subtype.val hqp
      exact this ▸ q.2
    · intro hpm
      exact Finset.mem_map.mpr ⟨⟨p.val, hpm⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  have hSp_eq : (∏ p ∈ S_p, if p.val ∈ S then f p.val else 1) = ∏ q ∈ S, f q := by
    dsimp [S_p, finsetPrimesOfNat]
    rw [Finset.prod_map]
    change (∏ x ∈ S.attach, if x.1 ∈ S then f x.1 else 1) = ∏ q ∈ S, f q
    rw [S.prod_attach (fun q => if q ∈ S then f q else 1)]
    exact Finset.prod_congr rfl fun q hq => ite_eq_left hq
  rw [HasProd, SummationFilter.unconditional_filter]
  refine tendsto_nhds_of_eventually_eq ((eventually_ge_atTop S_p).mono fun T hST => ?_)
  rw [← hSp_eq]
  symm
  refine Finset.prod_subset hST fun p _ hp_not => ?_
  have hnotS : p.val ∉ S := fun hm => hp_not ((hmem_Sp p).mpr hm)
  exact ite_eq_right hnotS

set_option maxHeartbeats 600000 in
/-- Closed-form Euler product evaluation of `innerK2Complete M`. -/
theorem innerK2Complete_eq {M : ℕ} (hM : M ≠ 0) :
    innerK2Complete M = invZetaTwo * ∏ p ∈ M.primeFactors, (1 + (p : ℝ)⁻¹)⁻¹ := by
  have hf0 : innerK2Term M 0 = 0 := by simp [innerK2Term]
  have hf1 : innerK2Term M 1 = 1 := by simp [innerK2Term]
  have hmul : ∀ {a b : ℕ}, Nat.Coprime a b →
      innerK2Term M (a * b) = innerK2Term M a * innerK2Term M b := by
    intro a b hcop
    by_cases ha : a = 0
    · subst ha; simp [innerK2Term]
    · by_cases hb : b = 0
      · subst hb; simp [innerK2Term]
      · unfold innerK2Term
        rw [ite_eq_right (mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb,
          ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
            ArithmeticFunction.isMultiplicative_moebius hcop,
          nat_gcd_mul_left_of_coprime hcop]
        push_cast; ring
  have hsum_norm : Summable (fun k₂ : ℕ => ‖innerK2Term M k₂‖) := by
    simpa only [Real.norm_eq_abs] using summable_abs_innerK2Term hM
  have hep := EulerProduct.eulerProduct_hasProd hf1 hmul hsum_norm hf0
  have hep_loc : HasProd
      (fun p : Nat.Primes =>
        (1 - ((p.val : ℝ)⁻¹) ^ 2) *
          (if p.val ∈ M.primeFactors then (1 + (p.val : ℝ)⁻¹)⁻¹ else 1))
      (innerK2Complete M) := by
    refine hep.congr fun T => Finset.prod_congr rfl fun p _ => ?_
    dsimp only
    have hzero_ge2 : ∀ j : ℕ, innerK2Term M (p.val ^ (j + 2)) = 0 := by
      intro j
      unfold innerK2Term
      rw [ite_eq_right (pow_ne_zero _ p.property.ne_zero),
        ArithmeticFunction.moebius_apply_prime_pow p.property (by omega),
        ite_eq_right (by omega)]; simp
    have hsum1 : Summable (fun e : ℕ => innerK2Term M (p.val ^ (e + 1))) := by
      rw [← summable_nat_add_iff 1]
      exact summable_zero.congr fun j => (hzero_ge2 j).symm
    have hsum0 : Summable (fun e : ℕ => innerK2Term M (p.val ^ e)) :=
      (summable_nat_add_iff 1).mp hsum1
    rw [hsum0.tsum_eq_zero_add, hsum1.tsum_eq_zero_add,
      show (fun j : ℕ => innerK2Term M (p.val ^ (j + 1 + 1))) = fun _ => (0 : ℝ) from
        funext hzero_ge2,
      tsum_zero, add_zero, pow_zero, pow_one, hf1]
    unfold innerK2Term
    rw [ite_eq_right p.property.ne_zero, ArithmeticFunction.moebius_apply_prime p.property]
    set u : ℝ := (p.val : ℝ)⁻¹
    have hp_pos : (0 : ℝ) < (p.val : ℝ) := Nat.cast_pos.mpr p.property.pos
    have h1p_pos : (0 : ℝ) < 1 + u := by dsimp [u]; positivity
    by_cases hd : p.val ∣ M
    · have hmem : p.val ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨p.property, hd, hM⟩
      rw [ite_eq_left hmem, Nat.gcd_eq_left hd]
      have hdiv_p : ((-1 : ℤ) : ℝ) * (p.val : ℝ) / (p.val : ℝ) ^ 2 = -u := by
        dsimp [u]; push_cast; field_simp [hp_pos.ne']
      rw [hdiv_p]
      field_simp [h1p_pos.ne']; ring
    · have hnot : p.val ∉ M.primeFactors := fun hm => hd (Nat.dvd_of_mem_primeFactors hm)
      have hcop : Nat.Coprime p.val M := p.property.coprime_iff_not_dvd.mpr hd
      rw [ite_eq_right hnot, hcop.gcd_eq_one, mul_one]
      have hdiv_1 : ((-1 : ℤ) : ℝ) * (1 : ℕ) / (p.val : ℝ) ^ 2 = -u ^ 2 := by
        dsimp [u]; push_cast; field_simp [hp_pos.ne']
      rw [hdiv_1]; ring
  exact hep_loc.unique (hasProd_invZetaTwo.mul
    (hasProd_finset_primes M.primeFactors (fun _ hq => Nat.prime_of_mem_primeFactors hq)
      (fun q => (1 + (q : ℝ)⁻¹)⁻¹)))

set_option maxHeartbeats 600000 in
/-- Quantitative `O(T^{-1/2} ∑_{d ∣ M} d^{-1/2})` inner `k₂`-truncation bound. -/
theorem abs_sum_innerK2_sub_le {M T : ℕ} (hM : 1 ≤ M) (hT : 1 ≤ T) :
    |(∑ k₂ ∈ Finset.Icc 1 T, innerK2Term M k₂) - innerK2Complete M| ≤
      2 * (T : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ d ∈ M.divisors, (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hM0 : M ≠ 0 := by omega
  have hsum_abs := summable_abs_innerK2Term hM0
  have hsum := hsum_abs.of_abs
  have hhead_eq : ∑ k₂ ∈ Finset.Icc 1 T, innerK2Term M k₂ =
      ∑ k₂ ∈ Finset.range (T + 1), innerK2Term M k₂ := by
    have hsplit : Finset.range (T + 1) = insert 0 (Finset.Icc 1 T) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]; simp [innerK2Term]
  have hdiff_eq : (∑ k₂ ∈ Finset.Icc 1 T, innerK2Term M k₂) - innerK2Complete M =
      -(∑' j : ℕ, innerK2Term M (j + (T + 1))) := by
    unfold innerK2Complete
    rw [hhead_eq, ← hsum.sum_add_tsum_nat_add (T + 1)]; ring
  rw [hdiff_eq, abs_neg]
  have htail_abs_sum : Summable (fun j : ℕ => |innerK2Term M (j + (T + 1))|) :=
    (summable_nat_add_iff (T + 1)).mpr hsum_abs
  have hJ_le : ∀ J : ℕ,
      ∑ j ∈ Finset.range J, |innerK2Term M (j + (T + 1))| ≤
        2 * (T : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ d ∈ M.divisors, (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro J
    have hpt : ∀ j ∈ Finset.range J,
        |innerK2Term M (j + (T + 1))| ≤
          ∑ d ∈ M.divisors,
            if d ∣ (j + (T + 1)) then (d : ℝ) / ((j + (T + 1) : ℕ) : ℝ) ^ 2 else 0 := by
      intro j _
      set k₂ : ℕ := j + (T + 1)
      have hk0 : k₂ ≠ 0 := by dsimp [k₂]; omega
      unfold innerK2Term
      rw [ite_eq_right hk0, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k₂ : ℝ) ^ 2),
        abs_of_nonneg (a := (Nat.gcd k₂ M : ℝ)) (Nat.cast_nonneg (Nat.gcd k₂ M))]
      have h1 : |((μ k₂ : ℤ) : ℝ)| * (Nat.gcd k₂ M : ℝ) / (k₂ : ℝ) ^ 2 ≤
          (Nat.gcd k₂ M : ℝ) / (k₂ : ℝ) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (abs_moebius_real_le_one k₂) (Nat.cast_nonneg _)
      refine h1.trans ?_
      set d₀ : ℕ := Nat.gcd k₂ M
      have hd₀_mem : d₀ ∈ M.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k₂ M, hM0⟩
      have hd₀_dvd : d₀ ∣ k₂ := Nat.gcd_dvd_left k₂ M
      have hval : (d₀ : ℝ) / (k₂ : ℝ) ^ 2 =
          if d₀ ∣ k₂ then (d₀ : ℝ) / (k₂ : ℝ) ^ 2 else 0 := (ite_eq_left hd₀_dvd).symm
      rw [hval]
      exact Finset.single_le_sum (f := fun d : ℕ => if d ∣ k₂ then (d : ℝ) / (k₂ : ℝ) ^ 2 else 0) (fun d _ => by split_ifs <;> positivity) hd₀_mem
    calc ∑ j ∈ Finset.range J, |innerK2Term M (j + (T + 1))|
        ≤ ∑ j ∈ Finset.range J, ∑ d ∈ M.divisors,
            (if d ∣ (j + (T + 1)) then (d : ℝ) / ((j + (T + 1) : ℕ) : ℝ) ^ 2 else 0) :=
          Finset.sum_le_sum hpt
      _ = ∑ d ∈ M.divisors, ∑ j ∈ Finset.range J,
            (if d ∣ (j + (T + 1)) then (d : ℝ) / ((j + (T + 1) : ℕ) : ℝ) ^ 2 else 0) :=
          Finset.sum_comm
      _ ≤ ∑ d ∈ M.divisors,
            (2 * (T : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by
          refine Finset.sum_le_sum fun d hd_mem => ?_
          have hd_pos_nat : 0 < d := Nat.pos_of_mem_divisors hd_mem
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos_nat
          set R₀ : ℕ := T / d + 1
          have hR₀_pos_nat : 1 ≤ R₀ := Nat.succ_pos (T / d)
          have hR₀_pos : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr hR₀_pos_nat
          rw [← Finset.sum_filter]
          let φ (j : ℕ) : ℕ := (j + (T + 1)) / d - R₀
          have hφ_mem_and_eq : ∀ j ∈ (Finset.range J).filter (fun j => d ∣ (j + (T + 1))),
              φ j ∈ Finset.range (J + T + 1) ∧ j + (T + 1) = d * (φ j + R₀) := by
            intro j hj
            obtain ⟨hjJ, hdj⟩ := Finset.mem_filter.mp hj
            have hj_lt : j < J := Finset.mem_range.mp hjJ
            set r : ℕ := (j + (T + 1)) / d
            have hdr : d * r = j + (T + 1) := Nat.mul_div_cancel' hdj
            have hR₀_le_r : R₀ ≤ r := by
              by_contra hlt
              have hr_le : r ≤ T / d := by dsimp [R₀] at hlt; omega
              have : d * r ≤ T := (Nat.mul_le_mul_left d hr_le).trans (Nat.mul_div_le T d)
              omega
            have hr_lt : r < J + T + 1 + R₀ := by
              have : r ≤ d * r := Nat.le_mul_of_pos_left r hd_pos_nat
              omega
            refine ⟨Finset.mem_range.mpr (by dsimp [φ]; omega), ?_⟩
            dsimp [φ]; rw [Nat.sub_add_cancel hR₀_le_r, hdr]
          have hinj : Set.InjOn φ ((Finset.range J).filter (fun j => d ∣ (j + (T + 1)))) := by
            intro j₁ hj₁ j₂ hj₂ heq
            have h1 := (hφ_mem_and_eq j₁ hj₁).2
            have h2 := (hφ_mem_and_eq j₂ hj₂).2
            rw [heq] at h1
            omega
          have hsum_img :
              ∑ j ∈ (Finset.range J).filter (fun j => d ∣ (j + (T + 1))),
                  (d : ℝ) / ((j + (T + 1) : ℕ) : ℝ) ^ 2 ≤
                ∑ m ∈ Finset.range (J + T + 1),
                  (1 / (d : ℝ)) * (1 / ((m + R₀ : ℕ) : ℝ) ^ 2) := by
            have heq_img :
                ∑ j ∈ (Finset.range J).filter (fun j => d ∣ (j + (T + 1))),
                    (d : ℝ) / ((j + (T + 1) : ℕ) : ℝ) ^ 2 =
                  ∑ m ∈ ((Finset.range J).filter (fun j => d ∣ (j + (T + 1)))).image φ,
                    (1 / (d : ℝ)) * (1 / ((m + R₀ : ℕ) : ℝ) ^ 2) := by
              rw [Finset.sum_image hinj]
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [(hφ_mem_and_eq j hj).2]
              have hmR_pos : (0 : ℝ) < ((φ j + R₀ : ℕ) : ℝ) := by positivity
              push_cast; field_simp [hd_pos.ne', hmR_pos.ne']
            rw [heq_img]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro m hm
            rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
            exact (hφ_mem_and_eq j hj).1
          have htel_R₀ : ∀ K : ℕ,
              ∑ m ∈ Finset.range K, (1 / ((m + R₀ : ℕ) : ℝ) ^ 2) ≤ 2 / (R₀ : ℝ) := by
            intro K
            have hstep : ∀ m : ℕ,
                1 / ((m + R₀ : ℕ) : ℝ) ^ 2 ≤
                  2 * (1 / ((m + R₀ : ℕ) : ℝ) - 1 / ((m + R₀ + 1 : ℕ) : ℝ)) := by
              intro m
              set r : ℝ := ((m + R₀ : ℕ) : ℝ)
              have hr1 : 1 ≤ r := by dsimp [r]; exact_mod_cast (by omega : 1 ≤ m + R₀)
              have hr_pos : 0 < r := zero_lt_one.trans_le hr1
              have hr1_pos : 0 < r + 1 := by linarith
              have hcast : ((m + R₀ + 1 : ℕ) : ℝ) = r + 1 := by dsimp [r]; push_cast; ring
              rw [hcast]
              have hdiff : 2 * (1 / r - 1 / (r + 1)) - 1 / r ^ 2 =
                  (r - 1) / (r ^ 2 * (r + 1)) := by
                field_simp [hr_pos.ne', hr1_pos.ne']; ring
              have : 0 ≤ (r - 1) / (r ^ 2 * (r + 1)) :=
                div_nonneg (by linarith) (by positivity)
              linarith
            have htel : ∀ K' : ℕ,
                ∑ m ∈ Finset.range K',
                    2 * (1 / ((m + R₀ : ℕ) : ℝ) - 1 / ((m + R₀ + 1 : ℕ) : ℝ)) =
                  2 / (R₀ : ℝ) - 2 / ((K' + R₀ : ℕ) : ℝ) := by
              intro K'
              induction K' with
              | zero => simp
              | succ K' ih =>
                rw [Finset.sum_range_succ, ih]
                have hc : ((K' + 1 + R₀ : ℕ) : ℝ) = ((K' + R₀ + 1 : ℕ) : ℝ) := by
                  congr 1; omega
                rw [hc]; ring
            calc ∑ m ∈ Finset.range K, (1 / ((m + R₀ : ℕ) : ℝ) ^ 2)
                ≤ ∑ m ∈ Finset.range K,
                    2 * (1 / ((m + R₀ : ℕ) : ℝ) - 1 / ((m + R₀ + 1 : ℕ) : ℝ)) :=
                  Finset.sum_le_sum fun m _ => hstep m
              _ = 2 / (R₀ : ℝ) - 2 / ((K + R₀ : ℕ) : ℝ) := htel K
              _ ≤ 2 / (R₀ : ℝ) := by
                  have : (0 : ℝ) ≤ 2 / ((K + R₀ : ℕ) : ℝ) := by positivity
                  linarith
          have hdR_ge : (d : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) * (R₀ : ℝ) := by
            have hd_le : (d : ℝ) ≤ (d : ℝ) * (R₀ : ℝ) := by
              have : (1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hR₀_pos_nat
              nlinarith
            have hT_le : (T : ℝ) ≤ (d : ℝ) * (R₀ : ℝ) := by
              have hnat : T < d * R₀ := by
                dsimp [R₀]; exact Nat.lt_mul_div_succ T hd_pos_nat
              have : (T : ℝ) < ((d * R₀ : ℕ) : ℝ) := by exact_mod_cast hnat
              push_cast at this; exact this.le
            have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
            have hsq_le : ((d : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤
                ((d : ℝ) * (R₀ : ℝ)) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ (1 / 2 : ℝ)) 2,
                ← Real.rpow_natCast ((T : ℝ) ^ (1 / 2 : ℝ)) 2,
                ← Real.rpow_mul hd_pos.le, ← Real.rpow_mul hT_pos.le]
              norm_num
              rw [sq]
              exact mul_le_mul hd_le hT_le hT_pos.le (mul_nonneg hd_pos.le hR₀_pos.le)
            nlinarith [Real.rpow_nonneg hd_pos.le (1 / 2 : ℝ),
              Real.rpow_nonneg hT_pos.le (1 / 2 : ℝ), mul_pos hd_pos hR₀_pos]
          have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
          calc ∑ j ∈ (Finset.range J).filter (fun j => d ∣ (j + (T + 1))),
                  (d : ℝ) / ((j + (T + 1) : ℕ) : ℝ) ^ 2
              ≤ (1 / (d : ℝ)) * ∑ m ∈ Finset.range (J + T + 1),
                  (1 / ((m + R₀ : ℕ) : ℝ) ^ 2) := by
                rwa [← Finset.mul_sum] at hsum_img
            _ ≤ (1 / (d : ℝ)) * (2 / (R₀ : ℝ)) :=
                mul_le_mul_of_nonneg_left (htel_R₀ (J + T + 1)) (by positivity)
            _ = 2 / ((d : ℝ) * (R₀ : ℝ)) := by ring
            _ ≤ 2 / ((d : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (1 / 2 : ℝ)) :=
                div_le_div_of_nonneg_left (by norm_num)
                  (mul_pos (Real.rpow_pos_of_pos hd_pos _) (Real.rpow_pos_of_pos hT_pos _))
                  hdR_ge
            _ = 2 * (T : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
                rw [Real.rpow_neg hT_pos.le, Real.rpow_neg hd_pos.le]
                field_simp [(Real.rpow_pos_of_pos hd_pos (1 / 2 : ℝ)).ne',
                  (Real.rpow_pos_of_pos hT_pos (1 / 2 : ℝ)).ne']
      _ = 2 * (T : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ d ∈ M.divisors, (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Finset.mul_sum]
  have hnorm_sum : Summable (fun j : ℕ => ‖innerK2Term M (j + (T + 1))‖) := by
    simpa only [Real.norm_eq_abs] using htail_abs_sum
  have h1 : |∑' j : ℕ, innerK2Term M (j + (T + 1))| ≤
      ∑' j : ℕ, |innerK2Term M (j + (T + 1))| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
  exact h1.trans (Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) hJ_le)

/-- Base factor `invZetaTwo * ∏_{p ∣ m} (1 + p⁻¹)⁻¹` of the completed inner `(p, q)` sieve. -/
def innerBase (m : ℕ) : ℝ :=
  invZetaTwo * ∏ p ∈ m.primeFactors, (1 + (p : ℝ)⁻¹)⁻¹

/-- Squarefree divisor kernel `γ_m(d)` expanding `innerSieveComplete m w'` over `d ∣ w'`. -/
def gammaInner (m d : ℕ) : ℝ :=
  if d ≠ 0 ∧ Squarefree d then
    ∏ p ∈ d.primeFactors, (if p ∣ m then -(p : ℝ)⁻¹ else -((p : ℝ) + 1)⁻¹)
  else 0

/-- Completed inner `(p, q)` sieve density `α(w₁, w₂) = ∑_{k₁ ∣ w₂} (μ(k₁) / k₁) innerK2Complete(w₁ k₁)`. -/
def innerSieveComplete (w₁ w₂ : ℕ) : ℝ :=
  ∑ k₁ ∈ w₂.divisors, ((μ k₁ : ℤ) : ℝ) / (k₁ : ℝ) * innerK2Complete (w₁ * k₁)

lemma innerBase_pos (m : ℕ) : 0 < innerBase m := by
  unfold innerBase
  exact mul_pos invZetaTwo_pos (Finset.prod_pos fun p hp => by
    have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
    positivity)

private lemma prod_one_add_inv_le_one (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, (1 + (p : ℝ)⁻¹)⁻¹) ≤ 1 := by
  refine (prod_le_prod_real S (fun p : ℕ => (1 + (p : ℝ)⁻¹)⁻¹) (fun _ => (1 : ℝ))
    (fun p hp => by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hS p hp).pos
      positivity)
    fun p hp => ?_).trans (by simp)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hS p hp).pos
  have hinv_nn : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
  exact inv_le_one_of_one_le₀ (by linarith)

lemma innerBase_le_one (m : ℕ) : innerBase m ≤ 1 := by
  unfold innerBase
  calc invZetaTwo * (∏ p ∈ m.primeFactors, (1 + (p : ℝ)⁻¹)⁻¹)
      ≤ 1 * 1 :=
        mul_le_mul invZetaTwo_le_one
          (prod_one_add_inv_le_one m.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp)
          (Finset.prod_nonneg fun p hp => by
            have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
            positivity)
          zero_le_one
    _ = 1 := one_mul 1

lemma abs_gammaInner_le_inv (m : ℕ) {d : ℕ} (hd : d ≠ 0) :
    |gammaInner m d| ≤ 1 / (d : ℝ) := by
  unfold gammaInner
  split_ifs with h
  · rw [Finset.abs_prod]
    have hd_prod : 1 / (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ)⁻¹ := by
      have : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree h.2]
      rw [this, one_div, Finset.prod_inv_distrib]
    rw [hd_prod]
    refine prod_le_prod_real d.primeFactors _ _ (fun _ _ => abs_nonneg _) fun p hp => ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
    split_ifs
    · rw [abs_neg, abs_of_pos (inv_pos.mpr hp_pos)]
    · rw [abs_neg, abs_of_pos (by positivity)]
      exact inv_anti₀ hp_pos (by linarith)
  · rw [abs_zero]; positivity

private lemma moebius_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    μ (∏ p ∈ S, p) = (-1 : ℤ) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have hq_pr : q.Prime := hS q (Finset.mem_insert_self q s)
    have hcop : Nat.Coprime q (∏ p ∈ s, p) := by
      refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
      have hp_pr : p.Prime := hS p (Finset.mem_insert_of_mem hp)
      exact (hq_pr.coprime_iff_not_dvd).mpr fun hdv =>
        hq ((Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).mp hdv ▸ hp)
    rw [Finset.prod_insert hq, Finset.card_insert_of_notMem hq,
      ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
        ArithmeticFunction.isMultiplicative_moebius hcop,
      ArithmeticFunction.moebius_apply_prime hq_pr,
      ih (fun p hp => hS p (Finset.mem_insert_of_mem hp)), pow_succ']

/-- Term-by-term identity equating the `k₁`-term of `innerSieveComplete` to `innerBase * gammaInner`. -/
lemma innerK2Complete_term_eq_gammaInner {w₁ k₁ : ℕ} (hw₁ : w₁ ≠ 0) (hk₁ : k₁ ≠ 0) :
    ((μ k₁ : ℤ) : ℝ) / (k₁ : ℝ) * innerK2Complete (w₁ * k₁) =
      innerBase w₁ * gammaInner w₁ k₁ := by
  rw [innerK2Complete_eq (mul_ne_zero hw₁ hk₁)]
  by_cases hsq : Squarefree k₁
  · unfold innerBase gammaInner
    have hmu_eq : μ k₁ = (-1 : ℤ) ^ k₁.primeFactors.card := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact moebius_prod_primes k₁.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
    rw [ite_eq_left ⟨hk₁, hsq⟩, hmu_eq, Nat.primeFactors_mul hw₁ hk₁]
    have hsdiff :
        (∏ p ∈ w₁.primeFactors ∪ k₁.primeFactors, (1 + (p : ℝ)⁻¹)⁻¹) =
          (∏ p ∈ w₁.primeFactors, (1 + (p : ℝ)⁻¹)⁻¹) *
            (∏ p ∈ k₁.primeFactors, if p ∣ w₁ then 1 else (1 + (p : ℝ)⁻¹)⁻¹) := by
      have hunion : w₁.primeFactors ∪ k₁.primeFactors =
          w₁.primeFactors ∪ (k₁.primeFactors \ w₁.primeFactors) :=
        Finset.union_sdiff_self_eq_union.symm
      rw [hunion, Finset.prod_union Finset.sdiff_disjoint.symm]
      congr 1
      have hflip : (∏ p ∈ k₁.primeFactors, if p ∣ w₁ then 1 else (1 + (p : ℝ)⁻¹)⁻¹) =
          ∏ p ∈ k₁.primeFactors, if ¬ p ∣ w₁ then (1 + (p : ℝ)⁻¹)⁻¹ else 1 :=
        Finset.prod_congr rfl fun p _ => by by_cases h : p ∣ w₁ <;> simp [h]
      rw [hflip, ← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hd => h2 (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors h1, hd, hw₁⟩)⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun hm => h2 (Nat.dvd_of_mem_primeFactors hm)⟩⟩
    rw [hsdiff]
    have hk_prod : (k₁ : ℝ) = ∏ p ∈ k₁.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    have hmu_prod : (((-1 : ℤ) ^ k₁.primeFactors.card : ℤ) : ℝ) =
        ∏ _p ∈ k₁.primeFactors, (-1 : ℝ) := by
      push_cast; simp
    have hcomb : (((-1 : ℤ) ^ k₁.primeFactors.card : ℤ) : ℝ) / (k₁ : ℝ) *
        (∏ p ∈ k₁.primeFactors, if p ∣ w₁ then 1 else (1 + (p : ℝ)⁻¹)⁻¹) =
        ∏ p ∈ k₁.primeFactors, (if p ∣ w₁ then -(p : ℝ)⁻¹ else -((p : ℝ) + 1)⁻¹) := by
      rw [hmu_prod, hk_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
      have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
      have h1p_pos : (0 : ℝ) < 1 + (p : ℝ)⁻¹ := by positivity
      split_ifs
      · ring
      · field_simp [hp_pos.ne', hp1_pos.ne', h1p_pos.ne']
    calc (((-1 : ℤ) ^ k₁.primeFactors.card : ℤ) : ℝ) / (k₁ : ℝ) *
            (invZetaTwo * ((∏ p ∈ w₁.primeFactors, (1 + (p : ℝ)⁻¹)⁻¹) *
              (∏ p ∈ k₁.primeFactors, if p ∣ w₁ then 1 else (1 + (p : ℝ)⁻¹)⁻¹)))
        = (invZetaTwo * ∏ p ∈ w₁.primeFactors, (1 + (p : ℝ)⁻¹)⁻¹) *
            ((((-1 : ℤ) ^ k₁.primeFactors.card : ℤ) : ℝ) / (k₁ : ℝ) *
              (∏ p ∈ k₁.primeFactors, if p ∣ w₁ then 1 else (1 + (p : ℝ)⁻¹)⁻¹)) := by ring
      _ = (invZetaTwo * ∏ p ∈ w₁.primeFactors, (1 + (p : ℝ)⁻¹)⁻¹) *
            (∏ p ∈ k₁.primeFactors, (if p ∣ w₁ then -(p : ℝ)⁻¹ else -((p : ℝ) + 1)⁻¹)) := by
          rw [hcomb]
  · unfold gammaInner
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq,
      ite_eq_right (fun h => hsq h.2)]
    simp

/-- Divisor-sum expansion `innerSieveComplete w₁ w₂ = innerBase w₁ * ∑_{d ∣ w₂} gammaInner w₁ d`. -/
theorem innerSieveComplete_eq_divisor_sum {w₁ w₂ : ℕ} (hw₁ : w₁ ≠ 0) :
    innerSieveComplete w₁ w₂ = innerBase w₁ * ∑ d ∈ w₂.divisors, gammaInner w₁ d := by
  unfold innerSieveComplete
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
  exact innerK2Complete_term_eq_gammaInner hw₁ (Nat.pos_of_mem_divisors hk₁).ne'

private lemma sum_divisors_squarefree_prod {n : ℕ} (hn : n ≠ 0) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, (if d ≠ 0 ∧ Squarefree d then ∏ p ∈ d.primeFactors, f p else 0) =
      ∏ p ∈ n.primeFactors, (1 + f p) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hn rfl).elim
  | one => simp [Squarefree]
  | prime_pow p k hp hk =>
    rw [Nat.divisors_prime_pow hp, Finset.sum_map, Nat.primeFactors_prime_pow hk.ne' hp,
      Finset.prod_singleton]
    have hmap_simp :
        (∑ j ∈ Finset.range (k + 1),
          if ({ toFun := fun x => p ^ x, inj' := Nat.pow_right_injective hp.two_le } : ℕ ↪ ℕ) j ≠ 0 ∧
              Squarefree (({ toFun := fun x => p ^ x, inj' := Nat.pow_right_injective hp.two_le } : ℕ ↪ ℕ) j) then
            ∏ q ∈ (({ toFun := fun x => p ^ x, inj' := Nat.pow_right_injective hp.two_le } : ℕ ↪ ℕ) j).primeFactors, f q
          else 0) =
        ∑ j ∈ Finset.range (k + 1),
          (if p ^ j ≠ 0 ∧ Squarefree (p ^ j) then ∏ q ∈ (p ^ j).primeFactors, f q else 0) :=
      Finset.sum_congr rfl fun j _ => rfl
    rw [hmap_simp]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    rw [Finset.sum_range_succ' _ (m + 1)]
    have h0_term : (if p ^ 0 ≠ 0 ∧ Squarefree (p ^ 0) then
        ∏ q ∈ (p ^ 0).primeFactors, f q else 0) = 1 := by simp
    rw [h0_term, Finset.sum_range_succ' _ m]
    have h1_term : (if p ^ 1 ≠ 0 ∧ Squarefree (p ^ 1) then
        ∏ q ∈ (p ^ 1).primeFactors, f q else 0) = f p := by
      rw [pow_one, ite_eq_left ⟨hp.ne_zero, hp.squarefree⟩, hp.primeFactors, Finset.prod_singleton]
    rw [h1_term]
    have hrest : ∑ j ∈ Finset.range m,
        (if p ^ (j + 2) ≠ 0 ∧ Squarefree (p ^ (j + 2)) then
          ∏ q ∈ (p ^ (j + 2)).primeFactors, f q else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ite_eq_right fun ⟨_, hsq⟩ => ?_
      have hdvd : p * p ∣ p ^ (j + 2) := by
        rw [show j + 2 = 2 + j by omega, pow_add, sq]; exact Nat.dvd_mul_right _ _
      exact hp.not_isUnit (hsq p hdvd)
    rw [hrest]; ring
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : a ≠ 0 := (zero_lt_one.trans ha).ne'
    have hb0 : b ≠ 0 := (zero_lt_one.trans hb).ne'
    rw [Nat.primeFactors_mul ha0 hb0,
      Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop),
      ← iha ha0, ← ihb hb0, Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun (x : ℕ × ℕ) _ => x.1 * x.2)
      (fun x hx => ?_)
      (fun x₁ hx₁ x₂ hx₂ heq => ?_)
      (fun d hd => ?_)
      (fun x hx => ?_)
    · obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hx1)
        (Nat.dvd_of_mem_divisors hx2), mul_ne_zero ha0 hb0⟩
    · obtain ⟨hx11, hx12⟩ := Finset.mem_product.mp hx₁
      obtain ⟨hx21, hx22⟩ := Finset.mem_product.mp hx₂
      have hd11 : x₁.1 ∣ a := Nat.dvd_of_mem_divisors hx11
      have hd12 : x₁.2 ∣ b := Nat.dvd_of_mem_divisors hx12
      have hd21 : x₂.1 ∣ a := Nat.dvd_of_mem_divisors hx21
      have hd22 : x₂.2 ∣ b := Nat.dvd_of_mem_divisors hx22
      have h1_eq : x₁.1 = x₂.1 := by
        have hg1 : Nat.gcd (x₁.1 * x₁.2) a = x₁.1 := by
          have hc : Nat.Coprime x₁.2 a := hcop.symm.coprime_dvd_left hd12
          calc Nat.gcd (x₁.1 * x₁.2) a = Nat.gcd x₁.1 a * Nat.gcd x₁.2 a :=
                nat_gcd_mul_left_of_coprime ((hcop.coprime_dvd_left hd11).coprime_dvd_right hd12)
            _ = x₁.1 * 1 := by rw [Nat.gcd_eq_left hd11, hc.gcd_eq_one]
            _ = x₁.1 := mul_one _
        have hg2 : Nat.gcd (x₂.1 * x₂.2) a = x₂.1 := by
          have hc : Nat.Coprime x₂.2 a := hcop.symm.coprime_dvd_left hd22
          calc Nat.gcd (x₂.1 * x₂.2) a = Nat.gcd x₂.1 a * Nat.gcd x₂.2 a :=
                nat_gcd_mul_left_of_coprime ((hcop.coprime_dvd_left hd21).coprime_dvd_right hd22)
            _ = x₂.1 * 1 := by rw [Nat.gcd_eq_left hd21, hc.gcd_eq_one]
            _ = x₂.1 := mul_one _
        rw [← hg1, ← hg2, heq]
      have hx11_pos : 0 < x₁.1 := Nat.pos_of_mem_divisors hx11
      have h2_eq : x₁.2 = x₂.2 := by
        rw [h1_eq] at heq hx11_pos
        exact Nat.eq_of_mul_eq_mul_left hx11_pos heq
      exact Prod.ext h1_eq h2_eq
    · have hd_dvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
      let d₁ : ℕ := Nat.gcd d a
      let d₂ : ℕ := Nat.gcd d b
      have hd₁_a : d₁ ∣ a := Nat.gcd_dvd_right d a
      have hd₂_b : d₂ ∣ b := Nat.gcd_dvd_right d b
      have hmul_d : d₁ * d₂ = d := by
        dsimp [d₁, d₂]
        rw [Nat.gcd_comm d a, Nat.gcd_comm d b, ← nat_gcd_mul_left_of_coprime hcop,
          Nat.gcd_comm (a * b) d, Nat.gcd_eq_left hd_dvd]
      exact ⟨(d₁, d₂), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁_a, ha0⟩,
        Nat.mem_divisors.mpr ⟨hd₂_b, hb0⟩⟩, hmul_d⟩
    · obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
      have hx10 : x.1 ≠ 0 := (Nat.pos_of_mem_divisors hx1).ne'
      have hx20 : x.2 ≠ 0 := (Nat.pos_of_mem_divisors hx2).ne'
      have hc12 : Nat.Coprime x.1 x.2 :=
        (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx1)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hx2)
      by_cases hsq1 : Squarefree x.1
      · by_cases hsq2 : Squarefree x.2
        · have hsq_m : Squarefree (x.1 * x.2) := (Nat.squarefree_mul hc12).mpr ⟨hsq1, hsq2⟩
          rw [ite_eq_left ⟨hx10, hsq1⟩, ite_eq_left ⟨hx20, hsq2⟩,
            ite_eq_left ⟨mul_ne_zero hx10 hx20, hsq_m⟩,
            Nat.primeFactors_mul hx10 hx20,
            Finset.prod_union (Nat.Coprime.disjoint_primeFactors hc12)]
        · have hnsq : ¬ Squarefree (x.1 * x.2) := fun h => hsq2 ((Nat.squarefree_mul hc12).mp h).2
          rw [ite_eq_right (fun h : x.2 ≠ 0 ∧ Squarefree x.2 => hsq2 h.2), mul_zero,
            ite_eq_right (fun h : x.1 * x.2 ≠ 0 ∧ Squarefree (x.1 * x.2) => hnsq h.2)]
      · have hnsq : ¬ Squarefree (x.1 * x.2) := fun h => hsq1 ((Nat.squarefree_mul hc12).mp h).1
        rw [ite_eq_right (fun h : x.1 ≠ 0 ∧ Squarefree x.1 => hsq1 h.2), zero_mul,
          ite_eq_right (fun h : x.1 * x.2 ≠ 0 ∧ Squarefree (x.1 * x.2) => hnsq h.2)]

/-- **Cremona Symmetry of the Completed Inner Sieve**:
`innerSieveComplete w₁ w₂ = innerSieveComplete w₂ w₁` for all `w₁, w₂ ≥ 1`. -/
theorem innerSieveComplete_comm {w₁ w₂ : ℕ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    innerSieveComplete w₁ w₂ = innerSieveComplete w₂ w₁ := by
  have heval : ∀ {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0),
      innerSieveComplete a b =
        invZetaTwo * ∏ p ∈ a.primeFactors ∪ b.primeFactors,
          (if p ∣ a ∧ p ∣ b then (1 - (p : ℝ)⁻¹) * (1 + (p : ℝ)⁻¹)⁻¹
            else (1 + (p : ℝ)⁻¹)⁻¹) := by
    intro a b ha hb
    rw [innerSieveComplete_eq_divisor_sum ha]
    unfold gammaInner innerBase
    rw [sum_divisors_squarefree_prod hb]
    have hunion : a.primeFactors ∪ b.primeFactors =
        a.primeFactors ∪ (b.primeFactors \ a.primeFactors) :=
      Finset.union_sdiff_self_eq_union.symm
    have hsplit_b :
        ∏ p ∈ b.primeFactors, (1 + (if p ∣ a then -(p : ℝ)⁻¹ else -((p : ℝ) + 1)⁻¹)) =
          (∏ p ∈ b.primeFactors.filter (· ∣ a), (1 - (p : ℝ)⁻¹)) *
            (∏ p ∈ b.primeFactors \ a.primeFactors, (1 + (p : ℝ)⁻¹)⁻¹) := by
      rw [← Finset.prod_filter_mul_prod_filter_not b.primeFactors (fun p => p ∣ a)]
      congr 1
      · refine Finset.prod_congr rfl fun p hp => ?_
        rw [ite_eq_left (Finset.mem_filter.mp hp).2]; ring
      · refine Finset.prod_congr ?_ fun p hp => ?_
        · ext p; simp only [Finset.mem_filter, Finset.mem_sdiff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hm => h2 (Nat.dvd_of_mem_primeFactors hm)⟩,
            fun ⟨h1, h2⟩ => ⟨h1, fun hd => h2 (Nat.mem_primeFactors.mpr
              ⟨Nat.prime_of_mem_primeFactors h1, hd, ha⟩)⟩⟩
        · have hnot : ¬ p ∣ a := fun hd => (Finset.mem_sdiff.mp hp).2
            (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1, hd, ha⟩)
          rw [ite_eq_right hnot]
          have hp_pos : (0 : ℝ) < (p : ℝ) :=
            Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos
          have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
          have h1p_pos : (0 : ℝ) < 1 + (p : ℝ)⁻¹ := by positivity
          field_simp [hp_pos.ne', hp1_pos.ne', h1p_pos.ne']; ring
    have hsplit_a :
        ∏ p ∈ a.primeFactors, (1 + (p : ℝ)⁻¹)⁻¹ =
          (∏ p ∈ a.primeFactors.filter (· ∣ b), (1 + (p : ℝ)⁻¹)⁻¹) *
            (∏ p ∈ a.primeFactors.filter (fun p => ¬ p ∣ b), (1 + (p : ℝ)⁻¹)⁻¹) :=
      (Finset.prod_filter_mul_prod_filter_not a.primeFactors (fun p => p ∣ b) _).symm
    have hsame_inter : b.primeFactors.filter (· ∣ a) = a.primeFactors.filter (· ∣ b) := by
      ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨fun ⟨⟨hp, hpb, _⟩, hpa⟩ => ⟨⟨hp, hpa, ha⟩, hpb⟩,
        fun ⟨⟨hp, hpa, _⟩, hpb⟩ => ⟨⟨hp, hpb, hb⟩, hpa⟩⟩
    rw [hsplit_b, hsplit_a, hsame_inter]
    conv_rhs => rw [hunion, Finset.prod_union Finset.sdiff_disjoint.symm,
      ← Finset.prod_filter_mul_prod_filter_not a.primeFactors (fun p => p ∣ b)]
    have h1 : ∏ p ∈ a.primeFactors.filter (· ∣ b),
        (if p ∣ a ∧ p ∣ b then (1 - (p : ℝ)⁻¹) * (1 + (p : ℝ)⁻¹)⁻¹ else (1 + (p : ℝ)⁻¹)⁻¹) =
        (∏ p ∈ a.primeFactors.filter (· ∣ b), (1 + (p : ℝ)⁻¹)⁻¹) *
          (∏ p ∈ a.primeFactors.filter (· ∣ b), (1 - (p : ℝ)⁻¹)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      obtain ⟨hpa, hpb⟩ := Finset.mem_filter.mp hp
      rw [ite_eq_left ⟨Nat.dvd_of_mem_primeFactors hpa, hpb⟩, mul_comm]
    have h2 : ∏ p ∈ a.primeFactors.filter (fun p => ¬ p ∣ b),
        (if p ∣ a ∧ p ∣ b then (1 - (p : ℝ)⁻¹) * (1 + (p : ℝ)⁻¹)⁻¹ else (1 + (p : ℝ)⁻¹)⁻¹) =
        ∏ p ∈ a.primeFactors.filter (fun p => ¬ p ∣ b), (1 + (p : ℝ)⁻¹)⁻¹ :=
      Finset.prod_congr rfl fun p hp => ite_eq_right fun h => (Finset.mem_filter.mp hp).2 h.2
    have h3 : ∏ p ∈ b.primeFactors \ a.primeFactors,
        (if p ∣ a ∧ p ∣ b then (1 - (p : ℝ)⁻¹) * (1 + (p : ℝ)⁻¹)⁻¹ else (1 + (p : ℝ)⁻¹)⁻¹) =
        ∏ p ∈ b.primeFactors \ a.primeFactors, (1 + (p : ℝ)⁻¹)⁻¹ :=
      Finset.prod_congr rfl fun p hp => ite_eq_right fun h => (Finset.mem_sdiff.mp hp).2
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1, h.1, ha⟩)
    rw [h1, h2, h3]; ring
  rw [heval hw₁ hw₂, heval hw₂ hw₁, Finset.union_comm]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases h1 : p ∣ w₁ <;> by_cases h2 : p ∣ w₂ <;> simp [h1, h2]

/-- Asymptotic 2D lattice density in `ℤ²` of primitive pairs `z` (`IsPrim2 z`) satisfying
`M ∣ evalCubic c z.1 z.2`:
`outerPrimCubicDensity c M = invZetaTwo * (nuCubic c M / M) * ∏_{p ∣ M} (1 + p⁻¹)⁻¹`. -/
def outerPrimCubicDensity (c : CubicCoeffs) (M : ℕ) : ℝ :=
  if M = 0 then 0
  else invZetaTwo * ((nuCubic c M : ℝ) / (M : ℝ)) * ∏ p ∈ M.primeFactors, (1 + (p : ℝ)⁻¹)⁻¹

lemma outerPrimCubicDensity_nonneg (c : CubicCoeffs) (M : ℕ) :
    0 ≤ outerPrimCubicDensity c M := by
  unfold outerPrimCubicDensity
  split_ifs with hM
  · exact le_rfl
  · refine mul_nonneg (mul_nonneg invZetaTwo_pos.le (by positivity))
      (Finset.prod_nonneg fun p hp => ?_)
    have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
    positivity

private lemma nuCubic_prod_primeFactors (c : CubicCoeffs) {m : ℕ} (hm : m ≠ 0) :
    nuCubic c m = ∏ p ∈ m.primeFactors, nuCubic c (p ^ (m.factorization p)) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hm rfl).elim
  | one => simp
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton, hp.factorization_pow,
      Finsupp.single_eq_same]
  | coprime a b ha hb hcop iha ihb =>
    have ha_pos : 0 < a := zero_lt_one.trans ha
    have hb_pos : 0 < b := zero_lt_one.trans hb
    have ha0 : a ≠ 0 := ha_pos.ne'
    have hb0 : b ≠ 0 := hb_pos.ne'
    rw [nuCubic_mul_of_coprime c ha_pos hb_pos hcop, iha ha0, ihb hb0,
      Nat.primeFactors_mul ha0 hb0, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop),
      Nat.factorization_mul ha0 hb0]
    congr 1
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hnb : p ∉ b.primeFactors :=
        Finset.disjoint_left.mp (Nat.Coprime.disjoint_primeFactors hcop) hp
      have hfb0 : b.factorization p = 0 := by
        by_contra hne
        exact hnb (Nat.support_factorization b ▸ Finsupp.mem_support_iff.mpr hne)
      simp [hfb0]
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hna : p ∉ a.primeFactors :=
        Finset.disjoint_right.mp (Nat.Coprime.disjoint_primeFactors hcop) hp
      have hfa0 : a.factorization p = 0 := by
        by_contra hne
        exact hna (Nat.support_factorization a ▸ Finsupp.mem_support_iff.mpr hne)
      simp [hfa0]

private lemma nuCubic_eq_zero_of_dvd {c : CubicCoeffs} {m M : ℕ} (hm : m ≠ 0) (hM : M ≠ 0)
    (hdvd : m ∣ M) (h0 : nuCubic c m = 0) : nuCubic c M = 0 := by
  have : NeZero m := ⟨hm⟩
  have : NeZero M := ⟨hM⟩
  rw [nuCubic_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0 ⊢
  intro t _ ht
  let φ : ZMod M →+* ZMod m := ZMod.castHom hdvd (ZMod m)
  have hmap := map_evalCubicRing φ c t
  rw [ht, map_zero] at hmap
  exact h0 (Finset.mem_univ (φ t)) hmap.symm

private lemma factorization_eq_one_of_squarefree {d p : ℕ} (hsq : Squarefree d)
    (hp : p ∈ d.primeFactors) : d.factorization p = 1 := by
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hd0 : d ≠ 0 := by rintro rfl; simp at hp
  have hge1 : 1 ≤ d.factorization p :=
    hp_pr.factorization_pos_of_dvd hd0 (Nat.dvd_of_mem_primeFactors hp)
  by_contra hne
  have hge2 : 2 ≤ d.factorization p := by omega
  have hdvd : p * p ∣ d := by
    calc p * p = p ^ 2 := (sq p).symm
      _ ∣ p ^ (d.factorization p) := pow_dvd_pow p hge2
      _ ∣ d := Nat.ordProj_dvd d p
  exact hp_pr.not_isUnit (hsq p hdvd)

private lemma nuCubic_mul_squarefree_eq_prod (c : CubicCoeffs) {m d : ℕ}
    (hm : m ≠ 0) (hd : d ≠ 0) (hsq : Squarefree d) (hnu_ne : nuCubic c m ≠ 0) :
    (nuCubic c (m * d) : ℝ) / (nuCubic c m : ℝ) =
      ∏ p ∈ d.primeFactors,
        ((nuCubic c (p ^ (m.factorization p + 1)) : ℝ) /
          (nuCubic c (p ^ (m.factorization p)) : ℝ)) := by
  have hmd0 : m * d ≠ 0 := mul_ne_zero hm hd
  have hm_ext : nuCubic c m =
      ∏ p ∈ m.primeFactors ∪ d.primeFactors, nuCubic c (p ^ m.factorization p) := by
    have hunion : m.primeFactors ∪ d.primeFactors =
        m.primeFactors ∪ (d.primeFactors \ m.primeFactors) :=
      Finset.union_sdiff_self_eq_union.symm
    rw [nuCubic_prod_primeFactors c hm, hunion,
      Finset.prod_union Finset.sdiff_disjoint.symm]
    have h1 : ∏ p ∈ d.primeFactors \ m.primeFactors, nuCubic c (p ^ m.factorization p) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hnm : p ∉ m.primeFactors := (Finset.mem_sdiff.mp hp).2
      have hfm0 : m.factorization p = 0 := by
        by_contra hne
        exact hnm (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hne)
      rw [hfm0, pow_zero, nuCubic_one]
    rw [h1, mul_one]
  have hfac_pos : ∀ p ∈ m.primeFactors ∪ d.primeFactors,
      (nuCubic c (p ^ m.factorization p) : ℝ) ≠ 0 := by
    intro p hp h0
    apply hnu_ne
    rw [hm_ext]
    exact Finset.prod_eq_zero hp (Nat.cast_eq_zero.mp h0)
  have hpart : m.primeFactors ∪ d.primeFactors =
      (m.primeFactors \ d.primeFactors) ∪ d.primeFactors := by
    ext p; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (m.primeFactors \ d.primeFactors) d.primeFactors := Finset.sdiff_disjoint
  have hnum : (nuCubic c (m * d) : ℝ) =
      (∏ p ∈ m.primeFactors \ d.primeFactors, (nuCubic c (p ^ m.factorization p) : ℝ)) *
        (∏ p ∈ d.primeFactors, (nuCubic c (p ^ (m.factorization p + 1)) : ℝ)) := by
    rw [nuCubic_prod_primeFactors c hmd0, Nat.primeFactors_mul hm hd,
      Nat.factorization_mul hm hd, Nat.cast_prod, hpart, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hnd : p ∉ d.primeFactors := (Finset.mem_sdiff.mp hp).2
      have hfd0 : d.factorization p = 0 := by
        by_contra hne
        exact hnd (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr hne)
      simp [hfd0]
    · refine Finset.prod_congr rfl fun p hp => ?_
      simp [factorization_eq_one_of_squarefree hsq hp]
  have hden : (nuCubic c m : ℝ) =
      (∏ p ∈ m.primeFactors \ d.primeFactors, (nuCubic c (p ^ m.factorization p) : ℝ)) *
        (∏ p ∈ d.primeFactors, (nuCubic c (p ^ m.factorization p) : ℝ)) := by
    rw [hm_ext, Nat.cast_prod, hpart, Finset.prod_union hdisj]
  have hleft_ne : (∏ p ∈ m.primeFactors \ d.primeFactors,
      (nuCubic c (p ^ m.factorization p) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp =>
      hfac_pos p (Finset.mem_union_left _ (Finset.mem_sdiff.mp hp).1)
  rw [hnum, hden, mul_div_mul_left _ _ hleft_ne, Finset.prod_div_distrib]

private lemma nuCubic_mul_squarefree_le {c : CubicCoeffs} (hc : NoRatRoot c)
    {m d : ℕ} (hm : m ≠ 0) (hd : d ≠ 0) (hsq : Squarefree d) :
    (nuCubic c (m * d) : ℝ) ≤
      (((discCubic c).natAbs : ℝ) * (3 ^ 81 : ℝ)) * (nuCubic c m : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) := by
  have hdisc_pos : 0 < (discCubic c).natAbs :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (discCubic_ne_zero hc))
  by_cases hnu0 : nuCubic c m = 0
  · rw [nuCubic_eq_zero_of_dvd hm (mul_ne_zero hm hd) (Nat.dvd_mul_right m d) hnu0, hnu0]
    simp
  · have hnu_pos : (0 : ℝ) < (nuCubic c m : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnu0)
    have hq := nuCubic_mul_squarefree_eq_prod c hm hd hsq hnu0
    have hmul_eq : (nuCubic c (m * d) : ℝ) = (nuCubic c m : ℝ) *
        ∏ p ∈ d.primeFactors,
          ((nuCubic c (p ^ (m.factorization p + 1)) : ℝ) /
            (nuCubic c (p ^ m.factorization p) : ℝ)) := by
      rw [← hq, mul_div_cancel₀ _ hnu_pos.ne']
    rw [hmul_eq]
    have hfac : ∀ p ∈ d.primeFactors,
        ((nuCubic c (p ^ (m.factorization p + 1)) : ℝ) /
          (nuCubic c (p ^ m.factorization p) : ℝ)) ≤
          (if p ∣ (discCubic c).natAbs then (p : ℝ) else 1) *
            ((if p < 81 then (3 : ℝ) else 1) * (p : ℝ) ^ (1 / 4 : ℝ)) := by
      intro p hp_mem
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
      have hrp1 : (1 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hp1 (by norm_num)
      have h3_bound : (3 : ℝ) ≤ (if p < 81 then (3 : ℝ) else 1) * (p : ℝ) ^ (1 / 4 : ℝ) := by
        split_ifs with h81
        · linarith
        · rw [one_mul]
          have hp81 : (81 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (not_lt.mp h81)
          have h3_eq : (3 : ℝ) = (81 : ℝ) ^ (1 / 4 : ℝ) := by
            have : (81 : ℝ) = (3 : ℝ) ^ (4 : ℕ) := by norm_num
            rw [this, ← Real.rpow_natCast (3 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
            norm_num
          rw [h3_eq]; exact Real.rpow_le_rpow (by norm_num) hp81 (by norm_num)
      have hrat_le :
          ((nuCubic c (p ^ (m.factorization p + 1)) : ℝ) /
            (nuCubic c (p ^ m.factorization p) : ℝ)) ≤
            (if p ∣ (discCubic c).natAbs then (p : ℝ) else 1) * 3 := by
        by_cases ha0 : m.factorization p = 0
        · rw [ha0, zero_add, pow_zero, pow_one, nuCubic_one, Nat.cast_one, div_one]
          have hle3 : (nuCubic c p : ℝ) ≤ 3 := Nat.cast_le.mpr (nuCubic_prime_le_three c hp)
          have h1le : (1 : ℝ) ≤ if p ∣ (discCubic c).natAbs then (p : ℝ) else 1 := by
            split_ifs
            · exact hp1
            · exact le_rfl
          nlinarith
        · by_cases hpd : p ∣ (discCubic c).natAbs
          · rw [ite_eq_left hpd]
            have hden_nn : (0 : ℝ) ≤ (nuCubic c (p ^ m.factorization p) : ℝ) := Nat.cast_nonneg _
            by_cases hden0 : (nuCubic c (p ^ m.factorization p) : ℝ) = 0
            · rw [hden0, div_zero]; positivity
            · have hden_pos : 0 < (nuCubic c (p ^ m.factorization p) : ℝ) :=
                lt_of_le_of_ne hden_nn (Ne.symm hden0)
              rw [div_le_iff₀ hden_pos]
              have hsucc : (nuCubic c (p ^ (m.factorization p + 1)) : ℝ) ≤
                  (p : ℝ) * (nuCubic c (p ^ m.factorization p) : ℝ) := by
                exact_mod_cast nuCubic_prime_pow_succ_le c hp (m.factorization p)
              nlinarith
          · rw [ite_eq_right hpd, one_mul]
            have hcop : Nat.Coprime p (discCubic c).natAbs := hp.coprime_iff_not_dvd.mpr hpd
            rw [nuCubic_prime_pow_of_coprime_disc c hp hcop (by omega),
              nuCubic_prime_pow_of_coprime_disc c hp hcop (Nat.pos_of_ne_zero ha0)]
            by_cases h0' : (nuCubic c p : ℝ) = 0
            · rw [h0', div_zero]; norm_num
            · rw [div_self h0']; norm_num
      refine hrat_le.trans (mul_le_mul_of_nonneg_left h3_bound ?_)
      split_ifs <;> positivity
    have hprod_le :
        (∏ p ∈ d.primeFactors,
          ((nuCubic c (p ^ (m.factorization p + 1)) : ℝ) /
            (nuCubic c (p ^ m.factorization p) : ℝ))) ≤
          (∏ p ∈ d.primeFactors, if p ∣ (discCubic c).natAbs then (p : ℝ) else 1) *
            (∏ p ∈ d.primeFactors, if p < 81 then (3 : ℝ) else 1) *
            (∏ p ∈ d.primeFactors, (p : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact prod_le_prod_real d.primeFactors _ _ (fun _ _ => by positivity) hfac
    have hdisc_prod :
        (∏ p ∈ d.primeFactors, if p ∣ (discCubic c).natAbs then (p : ℝ) else 1) ≤
          ((discCubic c).natAbs : ℝ) := by
      rw [← Finset.prod_filter]
      have hsub : d.primeFactors.filter (· ∣ (discCubic c).natAbs) ⊆
          (discCubic c).natAbs.primeFactors := by
        intro p hp
        obtain ⟨hpd, hdiv⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpd, hdiv, hdisc_pos.ne'⟩
      have h1_nat :
          (∏ p ∈ d.primeFactors.filter (· ∣ (discCubic c).natAbs), p) ≤
            ∏ p ∈ (discCubic c).natAbs.primeFactors, p :=
        Finset.prod_le_prod_of_subset_of_one_le hsub
          (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      have h2_nat : (∏ p ∈ (discCubic c).natAbs.primeFactors, p) ≤ (discCubic c).natAbs := by
        have hdvd : (∏ p ∈ (discCubic c).natAbs.primeFactors, p) ∣ (discCubic c).natAbs := by
          conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hdisc_pos.ne']
          change (∏ p ∈ (discCubic c).natAbs.primeFactors, p) ∣
            ∏ p ∈ (discCubic c).natAbs.factorization.support,
              p ^ ((discCubic c).natAbs.factorization p)
          rw [Nat.support_factorization]
          exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
            dvd_pow_self p
              ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hdisc_pos.ne'
                (Nat.dvd_of_mem_primeFactors hp)).ne'
        exact Nat.le_of_dvd hdisc_pos hdvd
      have h12 : (∏ p ∈ d.primeFactors.filter (· ∣ (discCubic c).natAbs), p) ≤
          (discCubic c).natAbs := h1_nat.trans h2_nat
      rw [← Nat.cast_prod]
      exact_mod_cast h12
    have h81_prod :
        (∏ p ∈ d.primeFactors, if p < 81 then (3 : ℝ) else 1) ≤ (3 ^ 81 : ℝ) := by
      rw [← Finset.prod_filter]
      have hsub : d.primeFactors.filter (· < 81) ⊆ Finset.range 81 := by
        intro p hp; exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      have hcard : (d.primeFactors.filter (· < 81)).card ≤ 81 :=
        (Finset.card_le_card hsub).trans (by simp)
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ (by norm_num) hcard
    have hd_rpow :
        (∏ p ∈ d.primeFactors, (p : ℝ) ^ (1 / 4 : ℝ)) = (d : ℝ) ^ (1 / 4 : ℝ) := by
      have hrp : ∀ (S : Finset ℕ),
          (∏ p ∈ S, (p : ℝ) ^ (1 / 4 : ℝ)) = ((∏ p ∈ S, p : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
            Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
      rw [hrp, Nat.prod_primeFactors_of_squarefree hsq]
    rw [hd_rpow] at hprod_le
    have hd4_nn : 0 ≤ (d : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg d) _
    have hprod_comb :
        (∏ p ∈ d.primeFactors,
          ((nuCubic c (p ^ (m.factorization p + 1)) : ℝ) /
            (nuCubic c (p ^ m.factorization p) : ℝ))) ≤
          (((discCubic c).natAbs : ℝ) * (3 ^ 81 : ℝ)) * (d : ℝ) ^ (1 / 4 : ℝ) :=
      hprod_le.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hdisc_prod h81_prod (by positivity) (by positivity)) hd4_nn)
    calc (nuCubic c m : ℝ) * _
        ≤ (nuCubic c m : ℝ) * ((((discCubic c).natAbs : ℝ) * (3 ^ 81 : ℝ)) * (d : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_comb hnu_pos.le
      _ = (((discCubic c).natAbs : ℝ) * (3 ^ 81 : ℝ)) * (nuCubic c m : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ) := by
          ring

set_option maxHeartbeats 800000 in
/-- **Master Outer Sieve Completion and Quantitative Truncation Theorem**:
For every non-split `(1, 3)` smooth quintic del Pezzo surface `S_c` (`NoRatRoot c`), the completed
inner-and-outer congruence sublattice density sums identically to `sieveWeight c m / m` for every
`m ≥ 1`, with uniform `O_c((nuCubic c m / m) T^{-1/2})` truncation error at `d ≤ T`. -/
theorem outer_sieveWeight_completion {c : CubicCoeffs} (hc : NoRatRoot c) :
    (∀ {m : ℕ}, 1 ≤ m →
      Summable (fun d : ℕ => |gammaInner m d * outerPrimCubicDensity c (m * d)|) ∧
        innerBase m * (∑' d : ℕ, gammaInner m d * outerPrimCubicDensity c (m * d)) =
          sieveWeight c m / (m : ℝ)) ∧
    (∃ C_out : ℝ, 0 < C_out ∧ ∀ {m T : ℕ}, 1 ≤ m → 1 ≤ T →
      |(innerBase m * ∑ d ∈ Finset.Icc 1 T, gammaInner m d * outerPrimCubicDensity c (m * d)) -
        sieveWeight c m / (m : ℝ)| ≤
        C_out * ((nuCubic c m : ℝ) / (m : ℝ)) * (T : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hdisc_pos : 0 < (discCubic c).natAbs :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (discCubic_ne_zero hc))
  obtain ⟨C_bd, hCbd_ge⟩ :
      ∃ C_bd : ℝ, ((discCubic c).natAbs : ℝ) * (3 ^ 81 : ℝ) + 1 ≤ C_bd := ⟨_, le_rfl⟩
  have hCbd_pos : 0 < C_bd := lt_of_lt_of_le (by positivity) hCbd_ge
  have hterm_bd : ∀ {m : ℕ}, 1 ≤ m → ∀ d : ℕ,
      |gammaInner m d * outerPrimCubicDensity c (m * d)| ≤
        C_bd * ((nuCubic c m : ℝ) / (m : ℝ)) * (d : ℝ) ^ (-(7 / 4 : ℝ)) := by
    intro m hm1 d
    have hm0 : m ≠ 0 := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    by_cases hd0 : d = 0
    · subst hd0
      have : (0 : ℝ) ^ (-(7 / 4 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
      simp [gammaInner, this]
    · by_cases hsq : Squarefree d
      · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
        rw [abs_mul, abs_of_nonneg (outerPrimCubicDensity_nonneg c (m * d))]
        have hg_le := abs_gammaInner_le_inv m hd0
        have hout_le : outerPrimCubicDensity c (m * d) ≤
            (nuCubic c (m * d) : ℝ) / ((m : ℝ) * (d : ℝ)) := by
          unfold outerPrimCubicDensity
          rw [ite_eq_right (mul_ne_zero hm0 hd0), Nat.cast_mul]
          have hp1 : invZetaTwo ≤ 1 := invZetaTwo_le_one
          have hp2 : (∏ p ∈ (m * d).primeFactors, (1 + (p : ℝ)⁻¹)⁻¹) ≤ 1 :=
            prod_one_add_inv_le_one (m * d).primeFactors
              fun _ hp => Nat.prime_of_mem_primeFactors hp
          calc invZetaTwo * ((nuCubic c (m * d) : ℝ) / ((m : ℝ) * (d : ℝ))) *
                  (∏ p ∈ (m * d).primeFactors, (1 + (p : ℝ)⁻¹)⁻¹)
              = ((nuCubic c (m * d) : ℝ) / ((m : ℝ) * (d : ℝ))) *
                  (invZetaTwo * ∏ p ∈ (m * d).primeFactors, (1 + (p : ℝ)⁻¹)⁻¹) := by ring
            _ ≤ ((nuCubic c (m * d) : ℝ) / ((m : ℝ) * (d : ℝ))) * (1 * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hp1 hp2
                    (Finset.prod_nonneg fun p hp => by
                      have : (0 : ℝ) < (p : ℝ) :=
                        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
                      positivity)
                    zero_le_one)
                  (by positivity)
            _ = (nuCubic c (m * d) : ℝ) / ((m : ℝ) * (d : ℝ)) := by ring
        have hnu_le := (nuCubic_mul_squarefree_le hc hm0 hd0 hsq).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith : ((discCubic c).natAbs : ℝ) * (3 ^ 81 : ℝ) ≤ C_bd)
              (Nat.cast_nonneg _))
            (Real.rpow_nonneg hd_pos.le _))
        have hrpow_id : (1 / (d : ℝ)) * ((d : ℝ) ^ (1 / 4 : ℝ) / (d : ℝ)) =
            (d : ℝ) ^ (-(7 / 4 : ℝ)) := by
          have h1 : (1 / (d : ℝ)) * ((d : ℝ) ^ (1 / 4 : ℝ) / (d : ℝ)) =
              (d : ℝ) ^ (1 / 4 : ℝ) * ((d : ℝ) ^ (-1 : ℝ) * (d : ℝ) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; field_simp [hd_pos.ne']
          rw [h1, ← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]; norm_num
        calc |gammaInner m d| * outerPrimCubicDensity c (m * d)
            ≤ (1 / (d : ℝ)) * ((nuCubic c (m * d) : ℝ) / ((m : ℝ) * (d : ℝ))) :=
              mul_le_mul hg_le hout_le (outerPrimCubicDensity_nonneg c _) (by positivity)
          _ ≤ (1 / (d : ℝ)) *
                ((C_bd * (nuCubic c m : ℝ) * (d : ℝ) ^ (1 / 4 : ℝ)) / ((m : ℝ) * (d : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hnu_le (by positivity)) (by positivity)
          _ = C_bd * ((nuCubic c m : ℝ) / (m : ℝ)) *
                ((1 / (d : ℝ)) * ((d : ℝ) ^ (1 / 4 : ℝ) / (d : ℝ))) := by ring
          _ = C_bd * ((nuCubic c m : ℝ) / (m : ℝ)) * (d : ℝ) ^ (-(7 / 4 : ℝ)) := by rw [hrpow_id]
      · unfold gammaInner
        rw [ite_eq_right (fun h => hsq h.2), zero_mul, abs_zero]
        positivity
  have hsum_74 : Summable (fun d : ℕ => (d : ℝ) ^ (-(7 / 4 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hsum_54 : Summable (fun d : ℕ => (d : ℝ) ^ (-(5 / 4 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hpart1 : ∀ {m : ℕ}, 1 ≤ m →
      Summable (fun d : ℕ => |gammaInner m d * outerPrimCubicDensity c (m * d)|) ∧
        innerBase m * (∑' d : ℕ, gammaInner m d * outerPrimCubicDensity c (m * d)) =
          sieveWeight c m / (m : ℝ) := by
    intro m hm1
    have hm0 : m ≠ 0 := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hsum_m : Summable (fun d : ℕ => |gammaInner m d * outerPrimCubicDensity c (m * d)|) :=
      (hsum_74.mul_left (C_bd * ((nuCubic c m : ℝ) / (m : ℝ)))).of_nonneg_of_le
        (fun _ => abs_nonneg _) (hterm_bd hm1)
    refine ⟨hsum_m, ?_⟩
    by_cases hnu0 : nuCubic c m = 0
    · have hlhs0 : (∑' d : ℕ, gammaInner m d * outerPrimCubicDensity c (m * d)) = 0 := by
        refine (tsum_congr fun d => ?_).trans tsum_zero
        by_cases hd0 : d = 0
        · subst hd0; simp [gammaInner]
        · unfold outerPrimCubicDensity
          rw [ite_eq_right (mul_ne_zero hm0 hd0),
            nuCubic_eq_zero_of_dvd hm0 (mul_ne_zero hm0 hd0) (Nat.dvd_mul_right m d) hnu0]
          simp
      have hrhs0 : sieveWeight c m = 0 := by
        unfold sieveWeight normSieveMult
        rw [ite_eq_right hm0]
        have hprod0 := nuCubic_prod_primeFactors c hm0
        rw [hnu0] at hprod0
        obtain ⟨p, hp_mem, hp_zero⟩ := Finset.prod_eq_zero_iff.mp hprod0.symm
        have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have ha_ne : m.factorization p ≠ 0 :=
          (hp_pr.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp_mem)).ne'
        have hsucc0 : nuCubic c (p ^ (m.factorization p + 1)) = 0 := by
          have := nuCubic_prime_pow_succ_le c hp_pr (m.factorization p)
          rw [hp_zero, mul_zero] at this; omega
        have hfac0 : normSievePrimePow c p (m.factorization p) = 0 := by
          unfold normSievePrimePow
          rw [ite_eq_right ha_ne, hp_zero, hsucc0]; simp
        rw [Finset.prod_eq_zero hp_mem hfac0, mul_zero]
      rw [hlhs0, hrhs0, mul_zero, zero_div]
    · have hnu_pos : (0 : ℝ) < (nuCubic c m : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnu0)
      have hout_m_pos : 0 < outerPrimCubicDensity c m := by
        unfold outerPrimCubicDensity
        rw [ite_eq_right hm0]
        refine mul_pos (mul_pos invZetaTwo_pos (div_pos hnu_pos hm_pos))
          (Finset.prod_pos fun p hp => ?_)
        have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
        positivity
      let g_d (d : ℕ) : ℝ :=
        (gammaInner m d * outerPrimCubicDensity c (m * d)) / outerPrimCubicDensity c m
      have hgd_eq : ∀ {d : ℕ}, d ≠ 0 → Squarefree d →
          g_d d =
            ∏ p ∈ d.primeFactors,
              ((if p ∣ m then -(p : ℝ)⁻¹ else -((p : ℝ) + 1)⁻¹) *
                (p : ℝ)⁻¹ *
                ((nuCubic c (p ^ (m.factorization p + 1)) : ℝ) /
                  (nuCubic c (p ^ m.factorization p) : ℝ)) *
                (if p ∣ m then 1 else (1 + (p : ℝ)⁻¹)⁻¹)) := by
        intro d hd0 hsq
        dsimp [g_d]
        unfold gammaInner outerPrimCubicDensity
        rw [ite_eq_left ⟨hd0, hsq⟩, ite_eq_right (mul_ne_zero hm0 hd0), ite_eq_right hm0,
          Nat.primeFactors_mul hm0 hd0]
        have hsdiff :
            (∏ p ∈ m.primeFactors ∪ d.primeFactors, (1 + (p : ℝ)⁻¹)⁻¹) =
              (∏ p ∈ m.primeFactors, (1 + (p : ℝ)⁻¹)⁻¹) *
                (∏ p ∈ d.primeFactors, if p ∣ m then 1 else (1 + (p : ℝ)⁻¹)⁻¹) := by
          have hunion : m.primeFactors ∪ d.primeFactors =
              m.primeFactors ∪ (d.primeFactors \ m.primeFactors) :=
            Finset.union_sdiff_self_eq_union.symm
          rw [hunion, Finset.prod_union Finset.sdiff_disjoint.symm]
          congr 1
          have hflip : (∏ p ∈ d.primeFactors, if p ∣ m then 1 else (1 + (p : ℝ)⁻¹)⁻¹) =
              ∏ p ∈ d.primeFactors, if ¬ p ∣ m then (1 + (p : ℝ)⁻¹)⁻¹ else 1 :=
            Finset.prod_congr rfl fun p _ => by by_cases h : p ∣ m <;> simp [h]
          rw [hflip, ← Finset.prod_filter]
          refine Finset.prod_congr ?_ fun _ _ => rfl
          ext p; simp only [Finset.mem_sdiff, Finset.mem_filter]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hd => h2 (Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors h1, hd, hm0⟩)⟩,
            fun ⟨h1, h2⟩ => ⟨h1, fun hm => h2 (Nat.dvd_of_mem_primeFactors hm)⟩⟩
        rw [hsdiff]
        have hpm_ne : (∏ p ∈ m.primeFactors, (1 + (p : ℝ)⁻¹)⁻¹) ≠ 0 :=
          (Finset.prod_pos fun p hp => by
            have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
            positivity).ne'
        have hd_inv : ((d : ℝ))⁻¹ = ∏ p ∈ d.primeFactors, (p : ℝ)⁻¹ := by
          have : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
            rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
          rw [this, Finset.prod_inv_distrib]
        have hnu_q := nuCubic_mul_squarefree_eq_prod c hm0 hd0 hsq hnu0
        set P_g : ℝ := ∏ p ∈ d.primeFactors, (if p ∣ m then -(p : ℝ)⁻¹ else -((p : ℝ) + 1)⁻¹)
        set P_m : ℝ := ∏ p ∈ m.primeFactors, (1 + (p : ℝ)⁻¹)⁻¹
        set P_d : ℝ := ∏ p ∈ d.primeFactors, if p ∣ m then 1 else (1 + (p : ℝ)⁻¹)⁻¹
        have halg :
            (P_g * (invZetaTwo * ((nuCubic c (m * d) : ℝ) / ((m * d : ℕ) : ℝ)) * (P_m * P_d))) /
              (invZetaTwo * ((nuCubic c m : ℝ) / (m : ℝ)) * P_m) =
            P_g * (d : ℝ)⁻¹ * ((nuCubic c (m * d) : ℝ) / (nuCubic c m : ℝ)) * P_d := by
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
          push_cast
          field_simp [invZetaTwo_pos.ne', hm_pos.ne', hd_pos.ne', hnu_pos.ne', hpm_ne]
        rw [halg, hd_inv, hnu_q]
        dsimp [P_g, P_d]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      have hgd0 : g_d 0 = 0 := by simp [g_d, gammaInner]
      have hgd1 : g_d 1 = 1 := by rw [hgd_eq one_ne_zero squarefree_one]; simp
      have hgd_mul : ∀ {a b : ℕ}, Nat.Coprime a b → g_d (a * b) = g_d a * g_d b := by
        intro a b hcop
        by_cases ha0 : a = 0
        · subst ha0; simp [hgd0]
        · by_cases hb0 : b = 0
          · subst hb0; simp [hgd0]
          · by_cases hsqa : Squarefree a
            · by_cases hsqb : Squarefree b
              · have hsqab : Squarefree (a * b) := (Nat.squarefree_mul hcop).mpr ⟨hsqa, hsqb⟩
                rw [hgd_eq (mul_ne_zero ha0 hb0) hsqab, hgd_eq ha0 hsqa, hgd_eq hb0 hsqb,
                  Nat.primeFactors_mul ha0 hb0,
                  Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]
              · have hnsq : ¬ Squarefree (a * b) := fun h => hsqb ((Nat.squarefree_mul hcop).mp h).2
                dsimp only [g_d]; unfold gammaInner
                rw [ite_eq_right (fun h : b ≠ 0 ∧ Squarefree b => hsqb h.2),
                  ite_eq_right (fun h : a * b ≠ 0 ∧ Squarefree (a * b) => hnsq h.2)]; simp
            · have hnsq : ¬ Squarefree (a * b) := fun h => hsqa ((Nat.squarefree_mul hcop).mp h).1
              dsimp only [g_d]; unfold gammaInner
              rw [ite_eq_right (fun h : a ≠ 0 ∧ Squarefree a => hsqa h.2),
                ite_eq_right (fun h : a * b ≠ 0 ∧ Squarefree (a * b) => hnsq h.2)]; simp
      have hgd_sum : Summable (fun d : ℕ => ‖g_d d‖) := by
        refine (hsum_m.mul_right (outerPrimCubicDensity c m)⁻¹).congr fun d => ?_
        rw [Real.norm_eq_abs]
        dsimp only [g_d]
        rw [abs_div, abs_of_pos hout_m_pos, div_eq_mul_inv]
      have hep := EulerProduct.eulerProduct_hasProd hgd1 hgd_mul hgd_sum hgd0
      have hep_loc : HasProd
          (fun p : Nat.Primes =>
            (localSieveBase c p.val / (1 - ((p.val : ℝ)⁻¹) ^ 2) ^ 2) *
              (if p.val ∈ m.primeFactors then
                normSievePrimePow c p.val (m.factorization p.val) *
                  (1 + (p.val : ℝ)⁻¹) ^ 2 /
                  (nuCubic c (p.val ^ m.factorization p.val) : ℝ)
              else 1))
          (∑' d : ℕ, g_d d) := by
        refine hep.congr fun T => Finset.prod_congr rfl fun p _ => ?_
        dsimp only
        have hzero_ge2 : ∀ j : ℕ, g_d (p.val ^ (j + 2)) = 0 := by
          intro j
          have hnsq : ¬ Squarefree (p.val ^ (j + 2)) := by
            intro hsq
            have hdvd : p.val * p.val ∣ p.val ^ (j + 2) := by
              rw [show j + 2 = 2 + j by omega, pow_add, sq]; exact Nat.dvd_mul_right _ _
            exact p.property.not_isUnit (hsq p.val hdvd)
          dsimp only [g_d]; unfold gammaInner
          rw [ite_eq_right (fun h => hnsq h.2)]; simp
        have hs1 : Summable (fun e : ℕ => g_d (p.val ^ (e + 1))) := by
          rw [← summable_nat_add_iff 1]
          exact summable_zero.congr fun j => (hzero_ge2 j).symm
        have hs0 : Summable (fun e : ℕ => g_d (p.val ^ e)) := (summable_nat_add_iff 1).mp hs1
        rw [hs0.tsum_eq_zero_add, hs1.tsum_eq_zero_add,
          show (fun j : ℕ => g_d (p.val ^ (j + 1 + 1))) = fun _ => (0 : ℝ) from funext hzero_ge2,
          tsum_zero, add_zero, pow_zero, pow_one, hgd1,
          hgd_eq p.property.ne_zero p.property.squarefree,
          p.property.primeFactors, Finset.prod_singleton]
        have hp2 : (2 : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le
        have hp_pos : (0 : ℝ) < (p.val : ℝ) := by linarith
        set u : ℝ := (p.val : ℝ)⁻¹
        have hu_pos : 0 < u := inv_pos.mpr hp_pos
        have hu_le : u ≤ 1 / 2 := by
          dsimp [u]; rw [inv_eq_one_div]; exact one_div_le_one_div_of_le zero_lt_two hp2
        have h1mu_ne : 1 - u ≠ 0 := by linarith
        have h1pu_ne : 1 + u ≠ 0 := by linarith
        have h1mu2_ne : 1 - u ^ 2 ≠ 0 := by nlinarith
        have hbase_pos : 0 < localSieveBase c p.val :=
          lt_of_lt_of_le (by norm_num) (localSieveBase_bounds c p.property).1
        by_cases hdv : p.val ∣ m
        · have hmem : p.val ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨p.property, hdv, hm0⟩
          have ha_ne : m.factorization p.val ≠ 0 :=
            (p.property.factorization_pos_of_dvd hm0 hdv).ne'
          have hnu_pa_ne : (nuCubic c (p.val ^ m.factorization p.val) : ℝ) ≠ 0 := by
            intro h0
            apply hnu0
            rw [nuCubic_prod_primeFactors c hm0]
            exact Finset.prod_eq_zero hmem (Nat.cast_eq_zero.mp h0)
          rw [ite_eq_left hdv, ite_eq_left hdv, ite_eq_left hmem]
          unfold normSievePrimePow
          rw [ite_eq_right ha_ne]
          change 1 + -u * u * ((nuCubic c (p.val ^ (m.factorization p.val + 1)) : ℝ) /
              (nuCubic c (p.val ^ m.factorization p.val) : ℝ)) * 1 =
            (localSieveBase c p.val / (1 - u ^ 2) ^ 2) *
              (((1 - u) ^ 2 *
                ((nuCubic c (p.val ^ m.factorization p.val) : ℝ) -
                  u ^ 2 * (nuCubic c (p.val ^ (m.factorization p.val + 1)) : ℝ)) /
                localSieveBase c p.val) * (1 + u) ^ 2 /
                (nuCubic c (p.val ^ m.factorization p.val) : ℝ))
          set B_loc : ℝ := localSieveBase c p.val
          have hB_ne : B_loc ≠ 0 := hbase_pos.ne'
          set ν₀ : ℝ := (nuCubic c (p.val ^ m.factorization p.val) : ℝ)
          set ν₁ : ℝ := (nuCubic c (p.val ^ (m.factorization p.val + 1)) : ℝ)
          have hν₀_ne : ν₀ ≠ 0 := hnu_pa_ne
          have hfac_u2 : (1 - u ^ 2) ^ 2 = (1 - u) ^ 2 * (1 + u) ^ 2 := by ring
          rw [hfac_u2]
          field_simp [hB_ne, h1mu_ne, h1pu_ne, hν₀_ne]
          ring
        · have hnot : p.val ∉ m.primeFactors := fun hm => hdv (Nat.dvd_of_mem_primeFactors hm)
          have hfa0 : m.factorization p.val = 0 := by
            by_contra hne
            exact hnot (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hne)
          rw [ite_eq_right hdv, ite_eq_right hdv, ite_eq_right hnot, hfa0, zero_add,
            pow_zero, pow_one, nuCubic_one, Nat.cast_one, div_one, mul_one]
          have hu_step : -((p.val : ℝ) + 1)⁻¹ * (p.val : ℝ)⁻¹ = -(u ^ 2 * (1 + u)⁻¹) := by
            dsimp [u]
            have hp1_pos : (0 : ℝ) < (p.val : ℝ) + 1 := by positivity
            have h1p_pos : (0 : ℝ) < 1 + (p.val : ℝ)⁻¹ := by positivity
            field_simp [hp_pos.ne', hp1_pos.ne', h1p_pos.ne']
          rw [hu_step]
          unfold localSieveBase
          change 1 + -(u ^ 2 * (1 + u)⁻¹) * (nuCubic c p.val : ℝ) * (1 + u)⁻¹ =
            ((1 - u ^ 2) ^ 2 - u ^ 2 * (1 - u) ^ 2 * (nuCubic c p.val : ℝ)) / (1 - u ^ 2) ^ 2
          set ν_p : ℝ := (nuCubic c p.val : ℝ)
          have hfac_u2 : (1 - u ^ 2) ^ 2 = (1 - u) ^ 2 * (1 + u) ^ 2 := by ring
          rw [hfac_u2]
          field_simp [h1mu_ne, h1pu_ne]
          ring
      have hbase_hp : HasProd (fun p : Nat.Primes => localSieveBase c p.val) (sieveBaseConst c) := by
        have hcomp : ((fun n : ℕ => if n.Prime then Real.log (localSieveBase c n) else 0) ∘
            (Subtype.val : Nat.Primes → ℕ)) =
            fun p : Nat.Primes => Real.log (localSieveBase c p.val) := by
          ext p; simp [p.property]
        have hs : HasSum (fun p : Nat.Primes => Real.log (localSieveBase c p.val))
            (∑' n : ℕ, if n.Prime then Real.log (localSieveBase c n) else 0) := by
          rw [← hcomp]
          refine (Subtype.val_injective.hasSum_iff ?_).mpr (summable_log_localSieveBase c).hasSum
          intro n hn; have hnp : ¬ n.Prime := fun hp => hn ⟨⟨n, hp⟩, rfl⟩; simp [hnp]
        refine ((Real.continuous_exp.tendsto _).comp hs).congr fun S => ?_
        dsimp only [Function.comp_apply]; rw [Real.exp_sum]
        exact Finset.prod_congr rfl fun p _ => Real.exp_log
          (lt_of_lt_of_le (by norm_num) (localSieveBase_bounds c p.property).1)
      have hz2_inv_hp : HasProd (fun p : Nat.Primes => ((1 - ((p.val : ℝ)⁻¹) ^ 2) ^ 2)⁻¹)
          ((invZetaTwo ^ 2)⁻¹) := by
        have hsq_p := hasProd_invZetaTwo.mul hasProd_invZetaTwo
        rw [← sq] at hsq_p
        refine ((continuousAt_inv₀ (pow_ne_zero 2 invZetaTwo_pos.ne')).tendsto.comp hsq_p).congr
          fun S => ?_
        dsimp only [Function.comp_apply]
        rw [← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun p _ => by ring
      have hfin_hp := hasProd_finset_primes m.primeFactors
        (fun _ hq => Nat.prime_of_mem_primeFactors hq)
        (fun q => normSievePrimePow c q (m.factorization q) * (1 + (q : ℝ)⁻¹) ^ 2 /
          (nuCubic c (q ^ m.factorization q) : ℝ))
      have hrhs_hp : HasProd
          (fun p : Nat.Primes =>
            (localSieveBase c p.val / (1 - ((p.val : ℝ)⁻¹) ^ 2) ^ 2) *
              (if p.val ∈ m.primeFactors then
                normSievePrimePow c p.val (m.factorization p.val) *
                  (1 + (p.val : ℝ)⁻¹) ^ 2 /
                  (nuCubic c (p.val ^ m.factorization p.val) : ℝ)
              else 1))
          ((sieveBaseConst c * (invZetaTwo ^ 2)⁻¹) *
            ∏ q ∈ m.primeFactors,
              (normSievePrimePow c q (m.factorization q) * (1 + (q : ℝ)⁻¹) ^ 2 /
                (nuCubic c (q ^ m.factorization q) : ℝ))) := by
        refine ((hbase_hp.mul hz2_inv_hp).mul hfin_hp).congr fun S =>
          Finset.prod_congr rfl fun p _ => ?_
        dsimp only; ring
      have hgd_val := hep_loc.unique hrhs_hp
      have htsum_unwrap :
          (∑' d : ℕ, gammaInner m d * outerPrimCubicDensity c (m * d)) =
            outerPrimCubicDensity c m * (∑' d : ℕ, g_d d) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun d => ?_
        dsimp [g_d]; exact (mul_div_cancel₀ _ hout_m_pos.ne').symm
      rw [htsum_unwrap, hgd_val]
      unfold innerBase outerPrimCubicDensity sieveWeight normSieveMult
      rw [ite_eq_right hm0, ite_eq_right hm0]
      have hnu_prod_r : (nuCubic c m : ℝ) =
          ∏ q ∈ m.primeFactors, (nuCubic c (q ^ m.factorization q) : ℝ) := by
        rw [nuCubic_prod_primeFactors c hm0, Nat.cast_prod]
      have hpm_ne : (∏ p ∈ m.primeFactors, (1 + (p : ℝ)⁻¹)⁻¹) ≠ 0 :=
        (Finset.prod_pos fun p hp => by
          have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
          positivity).ne'
      have hprod_simp :
          (∏ q ∈ m.primeFactors,
            (normSievePrimePow c q (m.factorization q) * (1 + (q : ℝ)⁻¹) ^ 2 /
              (nuCubic c (q ^ m.factorization q) : ℝ))) =
            ((∏ q ∈ m.primeFactors, normSievePrimePow c q (m.factorization q)) *
              (∏ q ∈ m.primeFactors, (1 + (q : ℝ)⁻¹)⁻¹)⁻¹ ^ 2) / (nuCubic c m : ℝ) := by
        rw [hnu_prod_r, Finset.prod_div_distrib, Finset.prod_mul_distrib]
        congr 2
        rw [← Finset.prod_inv_distrib, sq, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q _ => ?_
        rw [inv_inv, sq]
      rw [hprod_simp]
      set P_inv : ℝ := ∏ p ∈ m.primeFactors, (1 + (p : ℝ)⁻¹)⁻¹
      set P_sw : ℝ := ∏ q ∈ m.primeFactors, normSievePrimePow c q (m.factorization q)
      field_simp [invZetaTwo_pos.ne', hm_pos.ne', hnu_pos.ne', hpm_ne]
  refine ⟨fun hm1 => hpart1 hm1, ?_⟩
  let C_out : ℝ := C_bd * (∑' d : ℕ, (d : ℝ) ^ (-(5 / 4 : ℝ))) + 1
  have hCout_pos : 0 < C_out := by
    have : 0 ≤ ∑' d : ℕ, (d : ℝ) ^ (-(5 / 4 : ℝ)) := tsum_nonneg fun _ => by positivity
    dsimp [C_out]; nlinarith
  refine ⟨C_out, hCout_pos, fun {m T} hm1 hT1 => ?_⟩
  obtain ⟨hsum_abs, hcomp_eq⟩ := hpart1 hm1
  have hsum := hsum_abs.of_abs
  have hhead : ∑ d ∈ Finset.Icc 1 T, gammaInner m d * outerPrimCubicDensity c (m * d) =
      ∑ d ∈ Finset.range (T + 1), gammaInner m d * outerPrimCubicDensity c (m * d) := by
    have hsplit : Finset.range (T + 1) = insert 0 (Finset.Icc 1 T) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]; simp [gammaInner]
  rw [← hcomp_eq, ← mul_sub, hhead, ← hsum.sum_add_tsum_nat_add (T + 1)]
  have hsub_tail :
      (∑ d ∈ Finset.range (T + 1), gammaInner m d * outerPrimCubicDensity c (m * d)) -
        ((∑ d ∈ Finset.range (T + 1), gammaInner m d * outerPrimCubicDensity c (m * d)) +
          ∑' j : ℕ, gammaInner m (j + (T + 1)) * outerPrimCubicDensity c (m * (j + (T + 1)))) =
      -(∑' j : ℕ, gammaInner m (j + (T + 1)) * outerPrimCubicDensity c (m * (j + (T + 1)))) := by
    ring
  rw [hsub_tail, mul_neg, abs_neg, abs_mul, abs_of_pos (innerBase_pos m)]
  have htail_abs : Summable (fun j : ℕ =>
      |gammaInner m (j + (T + 1)) * outerPrimCubicDensity c (m * (j + (T + 1)))|) :=
    (summable_nat_add_iff (T + 1)).mpr hsum_abs
  have htail_maj : Summable (fun j : ℕ =>
      (C_bd * ((nuCubic c m : ℝ) / (m : ℝ)) * (T : ℝ) ^ (-(1 / 2 : ℝ))) *
        ((j + (T + 1) : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))) :=
    ((summable_nat_add_iff (T + 1)).mpr hsum_54).mul_left _
  have hnorm_s : Summable (fun j : ℕ =>
      ‖gammaInner m (j + (T + 1)) * outerPrimCubicDensity c (m * (j + (T + 1)))‖) := by
    simpa only [Real.norm_eq_abs] using htail_abs
  have hle_tail :
      |∑' j : ℕ, gammaInner m (j + (T + 1)) * outerPrimCubicDensity c (m * (j + (T + 1)))| ≤
        (C_bd * ((nuCubic c m : ℝ) / (m : ℝ)) * (T : ℝ) ^ (-(1 / 2 : ℝ))) *
          (∑' d : ℕ, (d : ℝ) ^ (-(5 / 4 : ℝ))) := by
    have h1 : |∑' j : ℕ, gammaInner m (j + (T + 1)) * outerPrimCubicDensity c (m * (j + (T + 1)))| ≤
        ∑' j : ℕ, |gammaInner m (j + (T + 1)) * outerPrimCubicDensity c (m * (j + (T + 1)))| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_s
    have h2 : (∑' j : ℕ, |gammaInner m (j + (T + 1)) * outerPrimCubicDensity c (m * (j + (T + 1)))|) ≤
        ∑' j : ℕ, (C_bd * ((nuCubic c m : ℝ) / (m : ℝ)) * (T : ℝ) ^ (-(1 / 2 : ℝ))) *
          ((j + (T + 1) : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
      refine Summable.tsum_le_tsum (fun j => ?_) htail_abs htail_maj
      have hbd := hterm_bd hm1 (j + (T + 1))
      have hd_pos : (0 : ℝ) < ((j + (T + 1) : ℕ) : ℝ) := by positivity
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT1
      have hT_le_d : (T : ℝ) ≤ ((j + (T + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : T ≤ j + (T + 1))
      have hrp_split : ((j + (T + 1) : ℕ) : ℝ) ^ (-(7 / 4 : ℝ)) ≤
          (T : ℝ) ^ (-(1 / 2 : ℝ)) * ((j + (T + 1) : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
        have heq : ((j + (T + 1) : ℕ) : ℝ) ^ (-(7 / 4 : ℝ)) =
            ((j + (T + 1) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
              ((j + (T + 1) : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
          rw [← Real.rpow_add hd_pos]; norm_num
        rw [heq]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Real.rpow_neg hd_pos.le, Real.rpow_neg hT_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hT_pos _)
          (Real.rpow_le_rpow hT_pos.le hT_le_d (by norm_num))
      calc |gammaInner m (j + (T + 1)) * outerPrimCubicDensity c (m * (j + (T + 1)))|
          ≤ C_bd * ((nuCubic c m : ℝ) / (m : ℝ)) * ((j + (T + 1) : ℕ) : ℝ) ^ (-(7 / 4 : ℝ)) := hbd
        _ ≤ C_bd * ((nuCubic c m : ℝ) / (m : ℝ)) *
              ((T : ℝ) ^ (-(1 / 2 : ℝ)) * ((j + (T + 1) : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hrp_split (by positivity)
        _ = (C_bd * ((nuCubic c m : ℝ) / (m : ℝ)) * (T : ℝ) ^ (-(1 / 2 : ℝ))) *
              ((j + (T + 1) : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by ring
    rw [tsum_mul_left] at h2
    have htail_le_all : (∑' j : ℕ, ((j + (T + 1) : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))) ≤
        ∑' d : ℕ, (d : ℝ) ^ (-(5 / 4 : ℝ)) := by
      have hsp := hsum_54.sum_add_tsum_nat_add (T + 1)
      have hnn : 0 ≤ ∑ d ∈ Finset.range (T + 1), (d : ℝ) ^ (-(5 / 4 : ℝ)) :=
        Finset.sum_nonneg fun d _ => by
          by_cases hd0 : d = 0
          · subst hd0; simp [Real.zero_rpow (by norm_num : -(5 / 4 : ℝ) ≠ 0)]
          · exact Real.rpow_nonneg (Nat.cast_nonneg d) _
      linarith
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left htail_le_all (by positivity))
  calc innerBase m *
          |∑' j : ℕ, gammaInner m (j + (T + 1)) * outerPrimCubicDensity c (m * (j + (T + 1)))|
      ≤ 1 * ((C_bd * ((nuCubic c m : ℝ) / (m : ℝ)) * (T : ℝ) ^ (-(1 / 2 : ℝ))) *
          (∑' d : ℕ, (d : ℝ) ^ (-(5 / 4 : ℝ)))) :=
        mul_le_mul (innerBase_le_one m) hle_tail (abs_nonneg _) zero_le_one
    _ = (C_bd * (∑' d : ℕ, (d : ℝ) ^ (-(5 / 4 : ℝ)))) *
          ((nuCubic c m : ℝ) / (m : ℝ)) * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ C_out * ((nuCubic c m : ℝ) / (m : ℝ)) * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
        dsimp [C_out]
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (Real.rpow_nonneg (Nat.cast_nonneg T) _)

end QuinticDelPezzoOneThreeManin
