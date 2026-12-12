import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.Partrec

/-!
# The `d = 1` Boundary of `EffectiveRidout`: Non-Vacuity, Asymmetric Linear Weak `abc`, Two-Variable Cancellation Blindness, and Tower-3 Growth

Formalizes `EffectiveRidout.lean` from Levent Alpöge's December 7, 2026 release verbatim
(`coefficientNorm`, `logSum`, `RidoutBound`, `RidoutWith`, `ridoutExplicit`,
`ridoutWith_explicit`) and proves four exact structural theorems clarifying both why
`RidoutWith` restricts to `2 ≤ d` and why deriving the full `abc` conjecture requires stepping
from two-variable `EffectiveRidout` to three-variable `EffectiveSubspace`:

1. **Exact `p`-adic Norm Collapse Over `n.primeFactors` (`prod_padicNorm_primeFactors_eq_inv`,
   `prod_padicNorm_mul_primeFactors_eq_inv`)**:
   For every nonzero `n : ℕ`, `∏ l ∈ n.primeFactors, padicNorm l (n : ℚ) = (n : ℚ)⁻¹`, and for
   every `a, c > 0`, `∏ l ∈ (a * c).primeFactors, (padicNorm l a * padicNorm l c) = ((a * c : ℚ))⁻¹`.
2. **Automatic Root Exclusion / Non-Vacuity of `RidoutBound 1 ε C` for `1 ≤ C`
   (`ridout_degree_one_threshold_excludes_rational_root`)**:
   Even though `RidoutBound d ε C` omits an explicit `α ≠ x / y` hypothesis (automatic for
   irreducible `d ≥ 2`), at `d = 1` with `1 ≤ C` the threshold
   `C * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log y` implies `|f.coeff 1| < y`,
   which together with `IsCoprime x y` strictly excludes `α = x / y` (`0 < |α - x / y|`). Thus
   `RidoutBound 1 ε C` is never vacuously falsified by hitting the rational root `α`.
3. **Asymmetric Linear Weak `abc` vs. Balanced Two-Variable Blindness at `d = 1`
   (`ridout_degree_one_x_sub_one_forces_asymmetric_linear_weak_abc`,
   `ridout_degree_one_x_sub_one_consecutive_radical_bound`,
   `ridout_degree_one_x_sub_one_holds_trivially_on_balanced_triples`)**:
   - Extending `RidoutBound 1 ε C` (`C > 0`, `ε > 0`) even to the single polynomial
     `f(X) = X - 1` (`α = 1`) forces the linear weak `abc` bound
     `Real.log c < C * (1 + Real.log 2 + Real.log (natRadical (a * b * c)))` on every coprime
     positive triple `a + b = c` with `b * c ^ ε ≤ a` (and at `ε = 1 / 2`, on all consecutive
     pairs `(c - 1, 1, c)` for `c ≥ 3`).
   - Conversely, on every balanced coprime positive triple `a + b = c` satisfying
     `(c : ℝ) ^ (-ε) < (b : ℝ) / (a : ℝ)` (e.g. `c / 3 ≤ a ≤ b` for large `c`), the
     two-variable `RidoutBound 1 ε C` conclusion at `(X - 1, α = 1, S = (a * c).primeFactors,
     x = a, y = c)` holds unconditionally *regardless* of how small `natRadical (a * b * c)` is,
     because `|a|_l * |c|_l` is blind to primes dividing `b = c - a`. Full `abc` therefore
     requires three-variable `EffectiveSubspace` where `(a, b, -c)` enter the `S`-adic product
     simultaneously.
4. **Computability and Height-3 Quadratic-in-`(t + 1)` Tower Lower Bound for `ridoutExplicit`
   (`primrec₂_ridoutExplicit`, `computable₂_ridoutExplicit`,
   `tower_three_quadratic_lt_ridoutExplicit`)**:
   Proves `Primrec₂ ridoutExplicit` (hence `Computable₂ ridoutExplicit`) and the strict
   height-3 exponential lower bound `2 ^ 2 ^ 2 ^ (24 * (t + 1) ^ 2) < ridoutExplicit d t`.
-/

set_option autoImplicit false

namespace TruthMines.MaurerCartanRidoutSkolemReductions

/-! ## Section 1: Verbatim `EffectiveRidout` Definitions -/

/-- Verbatim `Arithmetic.Roth.coefficientNorm` from `EffectiveRidout.lean`. -/
noncomputable def coefficientNorm (f : Polynomial ℤ) : ℝ :=
  ∑ i ∈ f.support, |(f.coeff i : ℝ)|

/-- Verbatim `Arithmetic.Roth.logSum` from `EffectiveRidout.lean`. -/
noncomputable def logSum (S : Finset ℕ) : ℝ :=
  ∑ l ∈ S, Real.log l

/-- Verbatim `Arithmetic.Roth.RidoutBound` from `EffectiveRidout.lean`. -/
def RidoutBound (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime) →
      ∀ x y : ℤ, x ≠ 0 → 0 < y → IsCoprime x y →
        C * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log y →
        (y : ℝ) ^ (-2 - ε) <
          |α - x / y| * ∏ l ∈ S, ((padicNorm l (x : ℚ) * padicNorm l (y : ℚ) : ℚ) : ℝ)

/-- Verbatim `Arithmetic.Roth.RidoutWith` from `EffectiveRidout.lean` (`2 ≤ d`). -/
def RidoutWith (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ d t : ℕ, 2 ≤ d → RidoutBound d (1 / ((t : ℝ) + 1)) (C d t)

/-- Verbatim `Arithmetic.Roth.ridoutExplicit` from `EffectiveRidout.lean`. -/
def ridoutExplicit (d t : ℕ) : ℕ :=
  2 ^ ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000

/-- Verbatim `Arithmetic.Roth.ridoutWith_explicit` (`EffectiveRidout.Statement`). -/
def ridoutWith_explicit : Prop := RidoutWith ridoutExplicit

/-- Squarefree radical `rad(n) = ∏_{l ∈ n.primeFactors} l` on `ℕ`. -/
def natRadical (n : ℕ) : ℕ :=
  ∏ l ∈ n.primeFactors, l

/-! ## Section 2: Exact `p`-adic Product Collapse & Radical Monotonicity -/

lemma natRadical_pos (n : ℕ) : 0 < natRadical n := by
  unfold natRadical
  refine Finset.prod_pos fun l hl => (Nat.prime_of_mem_primeFactors hl).pos

lemma natRadical_le_of_dvd {m n : ℕ} (hn : n ≠ 0) (hdvd : m ∣ n) :
    natRadical m ≤ natRadical n := by
  unfold natRadical
  refine Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono hdvd hn) ?_
  intro l hl _
  exact (Nat.prime_of_mem_primeFactors hl).one_lt.le

lemma logSum_nonneg {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) : 0 ≤ logSum S := by
  unfold logSum
  refine Finset.sum_nonneg fun l hl => ?_
  exact Real.log_nonneg (Nat.one_le_cast.mpr (hS l hl).one_lt.le)

lemma logSum_primeFactors_eq_log_natRadical (n : ℕ) :
    logSum n.primeFactors = Real.log (natRadical n) := by
  unfold logSum natRadical
  rw [Nat.cast_prod, Real.log_prod]
  intro l hl
  exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hl).ne_zero

/-- **Exact `p`-adic Norm Product Collapse**:
For every nonzero natural number `n`, the product of `|n|_l` over `l ∈ n.primeFactors` equals
`n⁻¹` in `ℚ`. -/
theorem prod_padicNorm_primeFactors_eq_inv {n : ℕ} (hn : n ≠ 0) :
    (∏ l ∈ n.primeFactors, padicNorm l (n : ℚ)) = (n : ℚ)⁻¹ := by
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hterm : ∀ l ∈ n.primeFactors,
      padicNorm l (n : ℚ) = (((l ^ n.factorization l : ℕ) : ℚ))⁻¹ := by
    intro l hl
    have hprime : l.Prime := Nat.prime_of_mem_primeFactors hl
    rw [padicNorm.eq_zpow_of_nonzero hnq, padicValRat.of_nat, ← Nat.factorization_def n hprime,
      zpow_neg, zpow_natCast, Nat.cast_pow]
  rw [Finset.prod_congr rfl hterm, Finset.prod_inv_distrib, ← Nat.cast_prod,
    ← Nat.prod_primeFactors_pow_factorization hn]

/-- Multiplicative two-factor `p`-adic product collapse over `(a * c).primeFactors`. -/
theorem prod_padicNorm_mul_primeFactors_eq_inv {a c : ℕ} (ha : a ≠ 0) (hc : c ≠ 0) :
    (∏ l ∈ (a * c).primeFactors, ((padicNorm l (a : ℚ) * padicNorm l (c : ℚ) : ℚ) : ℝ)) =
      ((a : ℝ) * (c : ℝ))⁻¹ := by
  have hac : a * c ≠ 0 := mul_ne_zero ha hc
  have hcongr :
      (∏ l ∈ (a * c).primeFactors, (padicNorm l (a : ℚ) * padicNorm l (c : ℚ))) =
        ∏ l ∈ (a * c).primeFactors, padicNorm l ((a * c : ℕ) : ℚ) := by
    refine Finset.prod_congr rfl fun l hl => ?_
    have : Fact l.Prime := ⟨Nat.prime_of_mem_primeFactors hl⟩
    rw [Nat.cast_mul, padicNorm.mul]
  have hrat :
      (∏ l ∈ (a * c).primeFactors, ((padicNorm l (a : ℚ) * padicNorm l (c : ℚ) : ℚ) : ℝ)) =
        (((∏ l ∈ (a * c).primeFactors, (padicNorm l (a : ℚ) * padicNorm l (c : ℚ))) : ℚ) : ℝ) := by
    rw [Rat.cast_prod]
  rw [hrat, hcongr, prod_padicNorm_primeFactors_eq_inv hac, Rat.cast_inv, Rat.cast_natCast,
    Nat.cast_mul]

/-! ## Section 3: Non-Vacuity of `RidoutBound 1 ε C` (`1 ≤ C`) Without Explicit `α ≠ x / y` -/

/-- **Non-Vacuity of `RidoutBound 1 ε C` at `1 ≤ C`**:
For any degree-1 integer polynomial `f` with real root `α`, coprime integers `(x, y)` (`y > 0`),
prime set `S`, and `1 ≤ C`, the height threshold
`C * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log y` implies `|f.coeff 1| < y` and
therefore strictly excludes `α = x / y`. -/
theorem ridout_degree_one_threshold_excludes_rational_root
    {f : Polynomial ℤ} (hdeg : f.natDegree = 1) {α : ℝ} (hroot : Polynomial.aeval α f = 0)
    {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) {x y : ℤ} (hy : 0 < y) (hcop : IsCoprime x y)
    {C : ℝ} (hC : 1 ≤ C)
    (hthresh : C * (1 + Real.log (coefficientNorm f) + logSum S) ≤ Real.log y) :
    α ≠ (x : ℝ) / (y : ℝ) := by
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    exact one_ne_zero hdeg.symm
  have ha1_ne : f.coeff 1 ≠ 0 := by
    have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
    rwa [Polynomial.leadingCoeff, hdeg] at hlc
  have h1_mem : (1 : ℕ) ∈ f.support := Polynomial.mem_support_iff.mpr ha1_ne
  have ha1_pos_int : (1 : ℤ) ≤ |f.coeff 1| := Int.one_le_abs ha1_ne
  have ha1_one_le : (1 : ℝ) ≤ |(f.coeff 1 : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast ha1_pos_int
  have ha1_le_norm : |(f.coeff 1 : ℝ)| ≤ coefficientNorm f := by
    unfold coefficientNorm
    exact Finset.single_le_sum (f := fun i => |(f.coeff i : ℝ)|) (fun i _ => abs_nonneg _) h1_mem
  have hnorm_pos : 0 < coefficientNorm f := lt_of_lt_of_le zero_lt_one (ha1_one_le.trans ha1_le_norm)
  have hlog_a1_le : Real.log |(f.coeff 1 : ℝ)| ≤ Real.log (coefficientNorm f) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one ha1_one_le) ha1_le_norm
  have hlog_norm_nonneg : 0 ≤ Real.log (coefficientNorm f) :=
    Real.log_nonneg (ha1_one_le.trans ha1_le_norm)
  have hlogS_nonneg : 0 ≤ logSum S := logSum_nonneg hS
  have hinner_nonneg : 0 ≤ 1 + Real.log (coefficientNorm f) + logSum S := by linarith
  have hlog_lt : Real.log |(f.coeff 1 : ℝ)| < Real.log y := by
    have h1 : 1 + Real.log (coefficientNorm f) + logSum S ≤
        C * (1 + Real.log (coefficientNorm f) + logSum S) := by nlinarith
    linarith
  have hy_real_pos : (0 : ℝ) < (y : ℝ) := Int.cast_pos.mpr hy
  have ha1_lt_y : |(f.coeff 1 : ℝ)| < (y : ℝ) :=
    (Real.log_lt_log_iff (lt_of_lt_of_le zero_lt_one ha1_one_le) hy_real_pos).mp hlog_lt
  intro hxy
  rw [hxy] at hroot
  have hfeq : f = Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le
  have heval : (f.coeff 1 : ℝ) * ((x : ℝ) / (y : ℝ)) + (f.coeff 0 : ℝ) = 0 := by
    have h0 := hroot
    rw [hfeq] at h0
    simpa [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using h0
  have hint_real : ((f.coeff 1 * x + f.coeff 0 * y : ℤ) : ℝ) = 0 := by
    push_cast
    have hy_ne : (y : ℝ) ≠ 0 := ne_of_gt hy_real_pos
    calc
      (f.coeff 1 : ℝ) * (x : ℝ) + (f.coeff 0 : ℝ) * (y : ℝ)
        = ((f.coeff 1 : ℝ) * ((x : ℝ) / (y : ℝ)) + (f.coeff 0 : ℝ)) * (y : ℝ) := by
          field_simp [hy_ne]
      _ = 0 := by rw [heval, zero_mul]
  have hint : f.coeff 1 * x + f.coeff 0 * y = 0 := Int.cast_eq_zero.mp hint_real
  have hdvd_mul : y ∣ f.coeff 1 * x := ⟨-f.coeff 0, by linarith⟩
  have hdvd : y ∣ f.coeff 1 := hcop.symm.dvd_of_dvd_mul_right hdvd_mul
  rcases hdvd with ⟨k, hk⟩
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, mul_zero] at hk
    exact ha1_ne hk
  have hy_le_abs : y ≤ |f.coeff 1| := by
    rw [hk, abs_mul, abs_of_pos hy]
    have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
    nlinarith
  have hy_le_real : (y : ℝ) ≤ |(f.coeff 1 : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hy_le_abs
  linarith

/-! ## Section 4: `f(X) = X - 1` Properties, Asymmetric Linear Weak `abc`, & Two-Variable Blindness -/

lemma natDegree_X_sub_one_int : (Polynomial.X - 1 : Polynomial ℤ).natDegree = 1 := by
  simpa using Polynomial.natDegree_X_sub_C (1 : ℤ)

lemma irreducible_map_X_sub_one_rat :
    Irreducible ((Polynomial.X - 1 : Polynomial ℤ).map (Int.castRingHom ℚ)) := by
  simpa using Polynomial.irreducible_X_sub_C (1 : ℚ)

lemma aeval_one_X_sub_one_int :
    Polynomial.aeval (1 : ℝ) (Polynomial.X - 1 : Polynomial ℤ) = 0 := by
  simp

lemma coefficientNorm_X_sub_one_int :
    coefficientNorm (Polynomial.X - 1 : Polynomial ℤ) = 2 := by
  unfold coefficientNorm
  have hsupp : (Polynomial.X - 1 : Polynomial ℤ).support = ({0, 1} : Finset ℕ) := by
    ext i
    rw [Polynomial.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    rcases i with _ | _ | i
    · simp [Polynomial.coeff_one]
    · simp [Polynomial.coeff_one]
    · simp [Polynomial.coeff_X, Polynomial.coeff_one]
  rw [hsupp, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  simp [Polynomial.coeff_one]
  norm_num

/-- **Exact Evaluation of the `RidoutBound` Right-Hand Side on `(X - 1, α = 1, S = (ac).primeFactors)`**:
For any positive `a + b = c`, the two-variable `RidoutBound` right-hand side at
`f(X) = X - 1`, `α = 1`, `S = (a * c).primeFactors`, `x = a`, `y = c` simplifies identically to
`b / (a * c ^ 2)`. -/
lemma ridout_rhs_X_sub_one_eq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) :
    |(1 : ℝ) - (a : ℤ) / (c : ℤ)| *
      (∏ l ∈ (a * c).primeFactors,
        ((padicNorm l ((a : ℤ) : ℚ) * padicNorm l ((c : ℤ) : ℚ) : ℚ) : ℝ)) =
      (b : ℝ) / ((a : ℝ) * (c : ℝ) ^ 2) := by
  have hc : 0 < c := by omega
  have ha_real : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb_real : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hc_real : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hcast_abc : (a : ℝ) + (b : ℝ) = (c : ℝ) := by exact_mod_cast habc
  have habs : |(1 : ℝ) - ((a : ℤ) : ℝ) / ((c : ℤ) : ℝ)| = (b : ℝ) / (c : ℝ) := by
    simp only [Int.cast_natCast]
    have hdiff : (1 : ℝ) - (a : ℝ) / (c : ℝ) = (b : ℝ) / (c : ℝ) := by
      field_simp [ne_of_gt hc_real]
      linarith
    rw [hdiff, abs_of_pos (div_pos hb_real hc_real)]
  have hprod :
      (∏ l ∈ (a * c).primeFactors,
        ((padicNorm l ((a : ℤ) : ℚ) * padicNorm l ((c : ℤ) : ℚ) : ℚ) : ℝ)) =
        ((a : ℝ) * (c : ℝ))⁻¹ := by
    simpa only [Int.cast_natCast] using
      prod_padicNorm_mul_primeFactors_eq_inv (Nat.pos_iff_ne_zero.mp ha) (Nat.pos_iff_ne_zero.mp hc)
  rw [habs, hprod]
  field_simp [ne_of_gt ha_real, ne_of_gt hc_real]

private lemma rpow_neg_two_sub_lt_iff {a b c : ℕ} (ha : 0 < a) (hc : 0 < c) (ε : ℝ) :
    ((c : ℝ) ^ (-2 - ε) < (b : ℝ) / ((a : ℝ) * (c : ℝ) ^ 2)) ↔
      (a : ℝ) < (b : ℝ) * (c : ℝ) ^ ε := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hce_pos : (0 : ℝ) < (c : ℝ) ^ ε := Real.rpow_pos_of_pos hc_pos ε
  have hc2_pos : (0 : ℝ) < (c : ℝ) ^ 2 := sq_pos_of_pos hc_pos
  have hpow_split : (c : ℝ) ^ (-2 - ε) * ((c : ℝ) ^ 2 * (c : ℝ) ^ ε) = 1 := by
    have h2 : (c : ℝ) ^ (2 : ℕ) = (c : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast (c : ℝ) 2).symm
    rw [h2, ← Real.rpow_add hc_pos, ← Real.rpow_add hc_pos]
    have hexp : (-2 - ε) + (2 + ε) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hlhs_eq : (c : ℝ) ^ (-2 - ε) = 1 / ((c : ℝ) ^ 2 * (c : ℝ) ^ ε) := by
    refine (eq_div_iff (ne_of_gt (mul_pos hc2_pos hce_pos))).mpr hpow_split
  rw [hlhs_eq, div_lt_div_iff₀ (mul_pos hc2_pos hce_pos) (mul_pos ha_pos hc2_pos)]
  constructor <;> intro h <;> nlinarith

/-- **`d = 1` Boundary Theorem — Asymmetric Linear Weak `abc` From `RidoutBound 1 ε C` on `X - 1`**:
If `RidoutBound 1 ε C` held even for the single linear polynomial `f(X) = X - 1` (`α = 1`), then
every coprime positive triple `a + b = c` with `(b : ℝ) * (c : ℝ) ^ ε ≤ (a : ℝ)` would satisfy
both the two-factor radical bound `Real.log c < C * (1 + Real.log 2 + Real.log (natRadical (a * c)))`
and the linear weak `abc` bound
`Real.log c < C * (1 + Real.log 2 + Real.log (natRadical (a * b * c)))`. -/
theorem ridout_degree_one_x_sub_one_forces_asymmetric_linear_weak_abc
    {ε C : ℝ} (hC : 0 < C) (hRidout : RidoutBound 1 ε C)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) (habc : a + b = c)
    (hasym : (b : ℝ) * (c : ℝ) ^ ε ≤ (a : ℝ)) :
    Real.log c < C * (1 + Real.log 2 + Real.log (natRadical (a * c))) ∧
      Real.log c < C * (1 + Real.log 2 + Real.log (natRadical (a * b * c))) := by
  have hc : 0 < c := by omega
  have hcop_ac : Nat.Coprime a c := by
    rw [← habc]
    exact Nat.coprime_self_add_right.mpr hcop
  have hiscop : IsCoprime (a : ℤ) (c : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_ac
  have hS_prime : ∀ l ∈ (a * c).primeFactors, l.Prime :=
    fun _ hl => Nat.prime_of_mem_primeFactors hl
  have hnot_thresh :
      ¬ (C * (1 + Real.log (coefficientNorm (Polynomial.X - 1)) +
          logSum (a * c).primeFactors) ≤ Real.log ((c : ℤ) : ℝ)) := by
    intro hthresh
    have hineq := hRidout (Polynomial.X - 1) natDegree_X_sub_one_int
      irreducible_map_X_sub_one_rat 1 aeval_one_X_sub_one_int (a * c).primeFactors hS_prime
      (a : ℤ) (c : ℤ) (Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ha))
      (Int.natCast_pos.mpr hc) hiscop hthresh
    rw [ridout_rhs_X_sub_one_eq ha hb habc] at hineq
    simp only [Int.cast_natCast] at hineq
    have hlt : (a : ℝ) < (b : ℝ) * (c : ℝ) ^ ε := (rpow_neg_two_sub_lt_iff ha hc ε).mp hineq
    linarith
  rw [coefficientNorm_X_sub_one_int, logSum_primeFactors_eq_log_natRadical, Int.cast_natCast]
    at hnot_thresh
  have hlt_ac : Real.log c < C * (1 + Real.log 2 + Real.log (natRadical (a * c))) :=
    lt_of_not_ge hnot_thresh
  refine ⟨hlt_ac, ?_⟩
  have habc_ne : a * b * c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.pos_iff_ne_zero.mp ha) (Nat.pos_iff_ne_zero.mp hb))
      (Nat.pos_iff_ne_zero.mp hc)
  have hdvd : a * c ∣ a * b * c := ⟨b, by ring⟩
  have hrad_le : (natRadical (a * c) : ℝ) ≤ (natRadical (a * b * c) : ℝ) :=
    Nat.cast_le.mpr (natRadical_le_of_dvd habc_ne hdvd)
  have hlog_le : Real.log (natRadical (a * c)) ≤ Real.log (natRadical (a * b * c)) :=
    Real.log_le_log (Nat.cast_pos.mpr (natRadical_pos (a * c))) hrad_le
  nlinarith

/-- **Consecutive-Integer Radical Corollary at `ε = 1 / 2` (`t = 1` in `RidoutWith`)**:
If `RidoutBound 1 (1 / 2) C` (`C > 0`) held, then every integer `c ≥ 3` would satisfy the
uniform radical lower bound `Real.log c < C * (1 + Real.log 2 + Real.log (natRadical ((c - 1) * c)))`. -/
theorem ridout_degree_one_x_sub_one_consecutive_radical_bound
    {C : ℝ} (hC : 0 < C) (hRidout : RidoutBound 1 (1 / 2) C)
    {c : ℕ} (hc3 : 3 ≤ c) :
    Real.log c < C * (1 + Real.log 2 + Real.log (natRadical ((c - 1) * c))) := by
  have ha : 0 < c - 1 := by omega
  have hb : 0 < (1 : ℕ) := Nat.zero_lt_one
  have habc : (c - 1) + 1 = c := by omega
  have hcop : Nat.Coprime (c - 1) 1 := Nat.coprime_one_right _
  have hc_real : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc3
  have hasym : ((1 : ℕ) : ℝ) * (c : ℝ) ^ ((1 : ℝ) / 2) ≤ ((c - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_one, one_mul, ← Real.sqrt_eq_rpow, Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]
    have hnonneg : (0 : ℝ) ≤ (c : ℝ) - 1 := by linarith
    rw [← Real.sqrt_sq hnonneg]
    refine Real.sqrt_le_sqrt ?_
    nlinarith
  exact (ridout_degree_one_x_sub_one_forces_asymmetric_linear_weak_abc hC hRidout
    ha hb hcop habc hasym).1

/-- **Two-Variable Cancellation Blindness on Balanced Coprime Triples**:
On every positive triple `a + b = c` with `(a : ℝ) < (b : ℝ) * (c : ℝ) ^ ε` (including every
balanced triple `c / 3 ≤ a ≤ b` once `c ^ ε > 1`), the two-variable `RidoutBound 1 ε C` conclusion
at `(f(X) = X - 1, α = 1, S = (a * c).primeFactors, x = a, y = c)` holds unconditionally with no
lower bound on `natRadical (a * b * c)` whatsoever, because `|a|_l * |c|_l` cannot discount prime
factors dividing the difference `b = c - a`. -/
theorem ridout_degree_one_x_sub_one_holds_trivially_on_balanced_triples
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c)
    {ε : ℝ} (hbal : (a : ℝ) < (b : ℝ) * (c : ℝ) ^ ε) :
    ((c : ℤ) : ℝ) ^ (-2 - ε) <
      |(1 : ℝ) - (a : ℤ) / (c : ℤ)| *
        ∏ l ∈ (a * c).primeFactors,
          ((padicNorm l ((a : ℤ) : ℚ) * padicNorm l ((c : ℤ) : ℚ) : ℚ) : ℝ) := by
  have hc : 0 < c := by omega
  rw [ridout_rhs_X_sub_one_eq ha hb habc]
  simp only [Int.cast_natCast]
  exact (rpow_neg_two_sub_lt_iff ha hc ε).mpr hbal

/-! ## Section 5: Computability and Height-3 Tower Lower Bound on `ridoutExplicit` -/

lemma primrec₂_ridoutExplicit : Primrec₂ ridoutExplicit := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hd : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have ht : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have hbase1 : Primrec (fun p : ℕ × ℕ => p.1 + p.2 + 2) :=
    Primrec.nat_add.comp (Primrec.nat_add.comp hd ht) (Primrec.const 2)
  have hbase2 : Primrec (fun p : ℕ × ℕ => 2 * p.1 + 4) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hd) (Primrec.const 4)
  have ht1 : Primrec (fun p : ℕ × ℕ => p.2 + 1) :=
    Primrec.nat_add.comp ht (Primrec.const 1)
  have hexp3 : Primrec (fun p : ℕ × ℕ => 24 * (p.2 + 1) ^ 2 + 2) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 24) (hpow.comp ht1 (Primrec.const 2)))
      (Primrec.const 2)
  have hmid : Primrec (fun p : ℕ × ℕ =>
      (p.1 + p.2 + 2) ^ ((2 * p.1 + 4) ^ (24 * (p.2 + 1) ^ 2 + 2)) + 2) :=
    Primrec.nat_add.comp (hpow.comp hbase1 (hpow.comp hbase2 hexp3)) (Primrec.const 2)
  have hall : Primrec (fun p : ℕ × ℕ =>
      2 ^ (((p.1 + p.2 + 2) ^ ((2 * p.1 + 4) ^ (24 * (p.2 + 1) ^ 2 + 2)) + 2) ^ 16000)) :=
    hpow.comp (Primrec.const 2) (hpow.comp hmid (Primrec.const 16000))
  exact Primrec₂.uncurry.mp (hall.of_eq fun ⟨_, _⟩ => rfl)

theorem computable₂_ridoutExplicit : Computable₂ ridoutExplicit :=
  primrec₂_ridoutExplicit.to_comp

/-- **Height-3 Quadratic-in-`(t + 1)` Exponential Lower Bound on `ridoutExplicit`**:
For every `(d, t)`, `2 ^ 2 ^ 2 ^ (24 * (t + 1) ^ 2) < ridoutExplicit d t`, contrasting the
height-3 `O(ε⁻²)` tower of `EffectiveRidout` with the height-2 `O(ε⁻⁶)` constant of
`EffectiveRoth`. -/
private lemma lt_pow_of_le (M n : ℕ) (hn : 1 ≤ n) : M < (M + 2) ^ n := by
  have hpos : 0 < M + 2 := by omega
  calc
    M < (M + 2) ^ 1 := by
      rw [Nat.pow_one]
      omega
    _ ≤ (M + 2) ^ n := Nat.pow_le_pow_right hpos hn

theorem tower_three_quadratic_lt_ridoutExplicit (d t : ℕ) :
    2 ^ 2 ^ 2 ^ (24 * (t + 1) ^ 2) < ridoutExplicit d t := by
  unfold ridoutExplicit
  have he1 : 2 ^ (24 * (t + 1) ^ 2) ≤ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) := by
    calc
      2 ^ (24 * (t + 1) ^ 2)
        ≤ 2 ^ (24 * (t + 1) ^ 2 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) := Nat.pow_le_pow_left (by omega) _
  have he2 : 2 ^ 2 ^ (24 * (t + 1) ^ 2) ≤
      (d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) := by
    calc
      2 ^ 2 ^ (24 * (t + 1) ^ 2)
        ≤ 2 ^ ((2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) := Nat.pow_le_pow_right (by omega) he1
      _ ≤ (d + t + 2) ^ ((2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2)) :=
        Nat.pow_le_pow_left (by omega) _
  have hMlt : (d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) <
      ((d + t + 2) ^ (2 * d + 4) ^ (24 * (t + 1) ^ 2 + 2) + 2) ^ 16000 :=
    lt_pow_of_le _ 16000 (by omega)
  exact Nat.pow_lt_pow_right Nat.one_lt_two (lt_of_le_of_lt he2 hMlt)

end TruthMines.MaurerCartanRidoutSkolemReductions
