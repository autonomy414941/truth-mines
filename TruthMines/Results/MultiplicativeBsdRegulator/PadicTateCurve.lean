module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.IntervalCases
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.MetricSpace.Contracting

set_option autoImplicit false

/-!
# Convergent `p`-adic Tate Elliptic Curve and Ultrametric `j`-Inversion

Over any complete nonarchimedean (ultrametric) normed field `K` (including `ℚ_[p]` and `ℂ_[p]` for
**all** primes `p ≥ 2`, with no exclusion of `p = 2` or `p = 3`), this module constructs the
convergent `p`-adic Tate elliptic curve `E_q` (`0 < ‖q‖ < 1`) directly as a genuine Mathlib
`WeierstrassCurve K` and establishes ultrametric Banach-contraction inversion of the `j`-series for
every elliptic curve `E` with multiplicative reduction (`1 < ‖E.j‖`):

1. **Integral Tate Coefficient Divisibility (`twelve_dvd_five_cube_add_seven_fifth`)**:
   For every `n : ℕ`, `12 ∣ 5 * n³ + 7 * n⁵`, so both `a₄(q) = -5 s₃(q)` and
   `a₆(q) = -(5 s₃(q) + 7 s₅(q)) / 12` expand as `ℤ`-integral Lambert series
   `∑_{n ≥ 1} c_n q^n / (1 - q^n)` (`c_n ∈ ℤ`), converging across **all** residue characteristics
   including `p = 2` and `p = 3`.
2. **Ultrametric Discriminant, Ellipticity, and `j`-Norm (`tateWeierstrassCurve`)**:
   For `0 < ‖q‖ < 1`, `E_q : y² + x y = x³ + a₄(q) x + a₆(q)` satisfies `‖E_q.c₄‖ = 1`,
   `‖E_q.Δ - q‖ ≤ ‖q‖²`, `‖E_q.Δ‖ = ‖q‖ > 0` (`E_q.IsElliptic`), and `‖E_q.j‖ = ‖q‖⁻¹ > 1`.
3. **Unique Tate Period Extraction (`existsUnique_tatePeriod_of_one_lt_norm`)**:
   Because `q ↦ E_q.Δ / E_q.c₄³ - q` has Lipschitz constant `≤ r` on `{q : K | ‖q‖ ≤ r}` (`r < 1`),
   Banach contraction on `Metric.closedBall 0 ‖J‖⁻¹` proves that every `J ∈ K` with `1 < ‖J‖`
   admits a **unique** `q ∈ K` with `0 < ‖q‖ < 1` and `E_q.j = J` (`‖q‖ = ‖J‖⁻¹`), commuting with
   every isometric field embedding (in particular `ℚ_[p] ↪ ℂ_[p]`).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.MultiplicativeBsdRegulator

open Filter Topology
open scoped BigOperators NNReal

/-! ## Section 1: Arithmetic Integrality of Tate's `a₆(q)` Lambert Coefficients -/

/-- Exact divisibility `12 ∣ 5 n³ + 7 n⁵` for all `n : ℕ`, ensuring that the Tate curve coefficient
`a₆(q) = -∑_{n ≥ 1} ((5 n³ + 7 n⁵) / 12) q^n / (1 - q^n)` has `ℤ`-integral coefficients in every
residue characteristic (including `p = 2` and `p = 3`). -/
theorem twelve_dvd_five_cube_add_seven_fifth (n : ℕ) :
    12 ∣ 5 * n ^ 3 + 7 * n ^ 5 := by
  have hmod : (5 * (n % 12) ^ 3 + 7 * (n % 12) ^ 5) % 12 = 0 := by
    have hlt : n % 12 < 12 := Nat.mod_lt n (by decide)
    revert hlt
    generalize n % 12 = r
    intro hlt
    interval_cases r <;> decide
  apply Nat.dvd_of_mod_eq_zero
  have hcong : (5 * n ^ 3 + 7 * n ^ 5) % 12 =
      (5 * (n % 12) ^ 3 + 7 * (n % 12) ^ 5) % 12 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  exact hcong.trans hmod

/-- The `n`-th positive integer Lambert coefficient `(5 n³ + 7 n⁵) / 12` of `-a₆(q)`. -/
def tateA6Coeff (n : ℕ) : ℕ :=
  (5 * n ^ 3 + 7 * n ^ 5) / 12

theorem twelve_mul_tateA6Coeff (n : ℕ) :
    12 * tateA6Coeff n = 5 * n ^ 3 + 7 * n ^ 5 :=
  Nat.mul_div_cancel' (twelve_dvd_five_cube_add_seven_fifth n)

@[simp] theorem tateA6Coeff_zero : tateA6Coeff 0 = 0 := rfl

@[simp] theorem tateA6Coeff_one : tateA6Coeff 1 = 1 := by decide

/-! ## Section 2: Ultrametric Triangle Identities and Integral Lambert Series -/

section UltrametricHelpers

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- In any ultrametric normed field, every integer cast has norm `≤ 1`. -/
theorem norm_intCast_le_one (m : ℤ) : ‖(m : K)‖ ≤ 1 := by
  cases m with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using
      IsUltrametricDist.norm_natCast_le_one K k
  | negSucc k =>
    rw [Int.cast_negSucc, norm_neg]
    exact IsUltrametricDist.norm_natCast_le_one K (k + 1)

/-- Ultrametric isosceles principle: if `‖b‖ < ‖a‖`, then `‖a + b‖ = ‖a‖`. -/
theorem ultrametric_norm_add_eq_left_of_lt {a b : K} (h : ‖b‖ < ‖a‖) :
    ‖a + b‖ = ‖a‖ := by
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max a b).trans_eq (max_eq_left h.le)
  · have ha : ‖a‖ ≤ max ‖a + b‖ ‖-b‖ := by
      simpa only [add_neg_cancel_right] using IsUltrametricDist.norm_add_le_max (a + b) (-b)
    rw [norm_neg] at ha
    rcases le_max_iff.mp ha with hab | hb
    · exact hab
    · exact (not_lt_of_ge hb h).elim

/-- Ultrametric isosceles principle for subtraction: if `‖b‖ < ‖a‖`, then `‖a - b‖ = ‖a‖`. -/
theorem ultrametric_norm_sub_eq_left_of_lt {a b : K} (h : ‖b‖ < ‖a‖) :
    ‖a - b‖ = ‖a‖ := by
  rw [sub_eq_add_neg]
  exact ultrametric_norm_add_eq_left_of_lt ((norm_neg b).trans_lt h)

/-- For `‖q‖ < 1` and `n ≥ 1`, `‖1 - q ^ n‖ = 1` and `1 - q ^ n ≠ 0`. -/
theorem norm_one_sub_pow_eq_one {q : K} (hq : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖(1 : K) - q ^ n‖ = 1 := by
  have hpow : ‖q ^ n‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  simpa only [norm_one] using ultrametric_norm_sub_eq_left_of_lt (a := (1 : K)) (b := q ^ n)
    (by simpa only [norm_one] using hpow)

theorem one_sub_pow_ne_zero {q : K} (hq : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    (1 : K) - q ^ n ≠ 0 := by
  intro h0
  have h1 := norm_one_sub_pow_eq_one hq hn
  rw [h0, norm_zero] at h1
  norm_num at h1

/-- Ultrametric difference-of-powers Lipschitz bound:
for `‖x‖ ≤ r`, `‖y‖ ≤ r` (`0 ≤ r`) and `n ≥ 1`, `‖x ^ n - y ^ n‖ ≤ r ^ (n - 1) * ‖x - y‖`. -/
theorem norm_pow_sub_pow_le {x y : K} {r : ℝ} (hr : 0 ≤ r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ∀ {n : ℕ}, 1 ≤ n → ‖x ^ n - y ^ n‖ ≤ r ^ (n - 1) * ‖x - y‖
  | 0, hn => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have hsplit : x ^ (n + 2) - y ^ (n + 2) =
        x * (x ^ (n + 1) - y ^ (n + 1)) + (x - y) * y ^ (n + 1) := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖x‖ * ‖x ^ (n + 1) - y ^ (n + 1)‖
          ≤ r * (r ^ n * ‖x - y‖) :=
            mul_le_mul hx (norm_pow_sub_pow_le hr hx hy (by omega)) (norm_nonneg _) hr
        _ = r ^ (n + 1) * ‖x - y‖ := by rw [pow_succ', mul_assoc]
    · rw [norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg y) hy (n + 1))
        (norm_nonneg (x - y))

end UltrametricHelpers

/-! ## Section 3: Convergent `ℤ`-Integral Lambert Series and Lipschitz Contraction -/

section LambertSeries

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Single `n`-th term `(c n) * q ^ n / (1 - q ^ n)` (`0` at `n = 0`) of an integral Lambert series. -/
def lambertTerm (c : ℕ → ℤ) (q : K) (n : ℕ) : K :=
  if n = 0 then 0 else (c n : K) * q ^ n / (1 - q ^ n)

omit [IsUltrametricDist K] in
@[simp] theorem lambertTerm_zero (c : ℕ → ℤ) (q : K) :
    lambertTerm c q 0 = 0 := rfl

theorem norm_lambertTerm_le (c : ℕ → ℤ) {q : K} (hq : ‖q‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖lambertTerm c q n‖ ≤ ‖q‖ ^ n := by
  have hne0 : n ≠ 0 := by omega
  simp only [lambertTerm, hne0, ↓reduceIte, norm_div, norm_mul, norm_pow,
    norm_one_sub_pow_eq_one hq hn, div_one]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) n) (norm_intCast_le_one (c n))

theorem norm_lambertTerm_sub_le (c : ℕ → ℤ) {q₁ q₂ : K} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hq₁ : ‖q₁‖ ≤ r) (hq₂ : ‖q₂‖ ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    ‖lambertTerm c q₁ n - lambertTerm c q₂ n‖ ≤ r ^ (n - 1) * ‖q₁ - q₂‖ := by
  have hne0 : n ≠ 0 := by omega
  have hlt₁ : ‖q₁‖ < 1 := hq₁.trans_lt hr1
  have hlt₂ : ‖q₂‖ < 1 := hq₂.trans_lt hr1
  have hd₁ : (1 : K) - q₁ ^ n ≠ 0 := one_sub_pow_ne_zero hlt₁ hn
  have hd₂ : (1 : K) - q₂ ^ n ≠ 0 := one_sub_pow_ne_zero hlt₂ hn
  have hrew : lambertTerm c q₁ n - lambertTerm c q₂ n =
      (c n : K) * (q₁ ^ n - q₂ ^ n) / ((1 - q₁ ^ n) * (1 - q₂ ^ n)) := by
    simp only [lambertTerm, hne0, ↓reduceIte]
    field_simp [hd₁, hd₂]
    ring
  rw [hrew, norm_div, norm_mul, norm_mul, norm_one_sub_pow_eq_one hlt₁ hn,
    norm_one_sub_pow_eq_one hlt₂ hn, mul_one, div_one]
  calc ‖(c n : K)‖ * ‖q₁ ^ n - q₂ ^ n‖
      ≤ 1 * (r ^ (n - 1) * ‖q₁ - q₂‖) :=
        mul_le_mul (norm_intCast_le_one (c n)) (norm_pow_sub_pow_le hr0 hq₁ hq₂ hn)
          (norm_nonneg _) zero_le_one
    _ = r ^ (n - 1) * ‖q₁ - q₂‖ := one_mul _

variable [CompleteSpace K]

theorem summable_lambertTerm (c : ℕ → ℤ) {q : K} (hq : ‖q‖ < 1) :
    Summable (lambertTerm c q) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm' ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact norm_lambertTerm_le c hq hn

/-- An integral Lambert series `∑_{n ≥ 1} c_n q^n / (1 - q^n)` over `K`. -/
def lambertSeries (c : ℕ → ℤ) (q : K) : K :=
  ∑' n : ℕ, lambertTerm c q n

omit [CompleteSpace K] in
theorem norm_lambertSeries_le (c : ℕ → ℤ) {q : K} (hq : ‖q‖ < 1) :
    ‖lambertSeries c q‖ ≤ ‖q‖ := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [norm_nonneg q]
  · calc ‖lambertTerm c q n‖
        ≤ ‖q‖ ^ n := norm_lambertTerm_le c hq hn
      _ ≤ ‖q‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg q) hq.le hn
      _ = ‖q‖ := pow_one _

omit [CompleteSpace K] in
/-- If `c 1 = 0`, then `‖lambertSeries c q‖ ≤ ‖q‖ ^ 2`. -/
theorem norm_lambertSeries_le_sq_of_c1_zero {c : ℕ → ℤ} (hc1 : c 1 = 0) {q : K} (hq : ‖q‖ < 1) :
    ‖lambertSeries c q‖ ≤ ‖q‖ ^ 2 := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n ↦ ?_
  rcases n with _ | _ | m
  · simp [sq_nonneg ‖q‖]
  · simp [lambertTerm, hc1, sq_nonneg ‖q‖]
  · calc ‖lambertTerm c q (m + 2)‖
        ≤ ‖q‖ ^ (m + 2) := norm_lambertTerm_le c hq (by omega)
      _ ≤ ‖q‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)

/-- Global `1`-Lipschitz bound for any integral Lambert series on `‖q₁‖, ‖q₂‖ ≤ r < 1`. -/
theorem norm_lambertSeries_sub_le (c : ℕ → ℤ) {q₁ q₂ : K} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hq₁ : ‖q₁‖ ≤ r) (hq₂ : ‖q₂‖ ≤ r) :
    ‖lambertSeries c q₁ - lambertSeries c q₂‖ ≤ ‖q₁ - q₂‖ := by
  have hlt₁ : ‖q₁‖ < 1 := hq₁.trans_lt hr1
  have hlt₂ : ‖q₂‖ < 1 := hq₂.trans_lt hr1
  rw [lambertSeries, lambertSeries,
    ← (summable_lambertTerm c hlt₁).tsum_sub (summable_lambertTerm c hlt₂)]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · calc ‖lambertTerm c q₁ n - lambertTerm c q₂ n‖
        ≤ r ^ (n - 1) * ‖q₁ - q₂‖ := norm_lambertTerm_sub_le c hr0 hr1 hq₁ hq₂ hn
      _ ≤ 1 * ‖q₁ - q₂‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hr0 hr1.le) (norm_nonneg _)
      _ = ‖q₁ - q₂‖ := one_mul _

/-- Strict `r`-Lipschitz contraction bound for any integral Lambert series with `c 1 = 0`. -/
theorem norm_lambertSeries_sub_le_of_c1_zero {c : ℕ → ℤ} (hc1 : c 1 = 0) {q₁ q₂ : K} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hq₁ : ‖q₁‖ ≤ r) (hq₂ : ‖q₂‖ ≤ r) :
    ‖lambertSeries c q₁ - lambertSeries c q₂‖ ≤ r * ‖q₁ - q₂‖ := by
  have hlt₁ : ‖q₁‖ < 1 := hq₁.trans_lt hr1
  have hlt₂ : ‖q₂‖ < 1 := hq₂.trans_lt hr1
  rw [lambertSeries, lambertSeries,
    ← (summable_lambertTerm c hlt₁).tsum_sub (summable_lambertTerm c hlt₂)]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n ↦ ?_
  rcases n with _ | _ | m
  · simp [mul_nonneg hr0 (norm_nonneg _)]
  · simp [lambertTerm, hc1, mul_nonneg hr0 (norm_nonneg _)]
  · calc ‖lambertTerm c q₁ (m + 2) - lambertTerm c q₂ (m + 2)‖
        ≤ r ^ (m + 1) * ‖q₁ - q₂‖ := norm_lambertTerm_sub_le c hr0 hr1 hq₁ hq₂ (by omega)
      _ ≤ r ^ 1 * ‖q₁ - q₂‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1.le (by omega)) (norm_nonneg _)
      _ = r * ‖q₁ - q₂‖ := by rw [pow_one]

theorem map_lambertSeries {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
    (i : K →+* L) (hi : Isometry i) (c : ℕ → ℤ) {q : K} (hq : ‖q‖ < 1) :
    i (lambertSeries c q) = lambertSeries c (i q) := by
  unfold lambertSeries
  have hsum := ((summable_lambertTerm c hq).hasSum.map i hi.continuous).tsum_eq
  rw [← hsum]
  congr 1
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lambertTerm]
  · have hne0 : n ≠ 0 := by omega
    simp [lambertTerm, hne0]

end LambertSeries

/-! ## Section 4: Convergent Tate Weierstrass Curve `E_q` in All Residue Characteristics -/

section TateCurve

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Functions `f : K → K` bounded by `‖q‖` on the open unit ball and `1`-Lipschitz on every closed
ball `‖q‖ ≤ r < 1`. -/
structure SubLinearLip (f : K → K) : Prop where
  norm_le : ∀ {q : K}, ‖q‖ < 1 → ‖f q‖ ≤ ‖q‖
  lip_le : ∀ {q₁ q₂ : K} {r : ℝ}, 0 ≤ r → r < 1 → ‖q₁‖ ≤ r → ‖q₂‖ ≤ r →
    ‖f q₁ - f q₂‖ ≤ ‖q₁ - q₂‖

/-- Functions `f : K → K` bounded by `‖q‖²` on the open unit ball and strictly `r`-Lipschitz on
every closed ball `‖q‖ ≤ r < 1`. -/
structure SubQuadraticLip (f : K → K) : Prop where
  norm_le : ∀ {q : K}, ‖q‖ < 1 → ‖f q‖ ≤ ‖q‖ ^ 2
  lip_le : ∀ {q₁ q₂ : K} {r : ℝ}, 0 ≤ r → r < 1 → ‖q₁‖ ≤ r → ‖q₂‖ ≤ r →
    ‖f q₁ - f q₂‖ ≤ r * ‖q₁ - q₂‖

omit [IsUltrametricDist K] in
theorem SubLinearLip.id : SubLinearLip (fun q : K ↦ q) :=
  ⟨fun _ ↦ le_rfl, fun _ _ _ _ ↦ le_rfl⟩

theorem SubQuadraticLip.add {f g : K → K} (hf : SubQuadraticLip f) (hg : SubQuadraticLip g) :
    SubQuadraticLip (fun q ↦ f q + g q) where
  norm_le hq := (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hf.norm_le hq) (hg.norm_le hq))
  lip_le {q₁ q₂ r} hr0 hr1 hq₁ hq₂ := by
    have hsplit : (f q₁ + g q₁) - (f q₂ + g q₂) = (f q₁ - f q₂) + (g q₁ - g q₂) := by ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf.lip_le hr0 hr1 hq₁ hq₂) (hg.lip_le hr0 hr1 hq₁ hq₂))

theorem SubQuadraticLip.intCast_mul (m : ℤ) {f : K → K} (hf : SubQuadraticLip f) :
    SubQuadraticLip (fun q ↦ (m : K) * f q) where
  norm_le hq := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_le_one m)).trans (hf.norm_le hq)
  lip_le {q₁ q₂ r} hr0 hr1 hq₁ hq₂ := by
    rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_le_one m)).trans
      (hf.lip_le hr0 hr1 hq₁ hq₂)

theorem SubLinearLip.mul {f g : K → K} (hf : SubLinearLip f) (hg : SubLinearLip g) :
    SubQuadraticLip (fun q ↦ f q * g q) where
  norm_le hq := by
    rw [norm_mul, sq]
    exact mul_le_mul (hf.norm_le hq) (hg.norm_le hq) (norm_nonneg _) (norm_nonneg _)
  lip_le {q₁ q₂ r} hr0 hr1 hq₁ hq₂ := by
    have hsplit : f q₁ * g q₁ - f q₂ * g q₂ =
        f q₁ * (g q₁ - g q₂) + (f q₁ - f q₂) * g q₂ := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul ((hf.norm_le (hq₁.trans_lt hr1)).trans hq₁)
        (hg.lip_le hr0 hr1 hq₁ hq₂) (norm_nonneg _) hr0
    · rw [norm_mul, mul_comm]
      exact mul_le_mul ((hg.norm_le (hq₂.trans_lt hr1)).trans hq₂)
        (hf.lip_le hr0 hr1 hq₁ hq₂) (norm_nonneg _) hr0

theorem SubQuadraticLip.mul_linear {f g : K → K} (hf : SubQuadraticLip f) (hg : SubLinearLip g) :
    SubQuadraticLip (fun q ↦ f q * g q) where
  norm_le {q} hq := by
    rw [norm_mul]
    calc ‖f q‖ * ‖g q‖
        ≤ ‖q‖ ^ 2 * 1 := mul_le_mul (hf.norm_le hq) ((hg.norm_le hq).trans hq.le)
          (norm_nonneg _) (sq_nonneg _)
      _ = ‖q‖ ^ 2 := mul_one _
  lip_le {q₁ q₂ r} hr0 hr1 hq₁ hq₂ := by
    have hsplit : f q₁ * g q₁ - f q₂ * g q₂ =
        f q₁ * (g q₁ - g q₂) + (f q₁ - f q₂) * g q₂ := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      have hfq₁ : ‖f q₁‖ ≤ r := by
        calc ‖f q₁‖ ≤ ‖q₁‖ ^ 2 := hf.norm_le (hq₁.trans_lt hr1)
          _ ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq₁ 2
          _ ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr1.le (by omega)
          _ = r := pow_one _
      exact mul_le_mul hfq₁ (hg.lip_le hr0 hr1 hq₁ hq₂) (norm_nonneg _) hr0
    · rw [norm_mul]
      calc ‖f q₁ - f q₂‖ * ‖g q₂‖
          ≤ (r * ‖q₁ - q₂‖) * 1 := mul_le_mul (hf.lip_le hr0 hr1 hq₁ hq₂)
            ((hg.norm_le (hq₂.trans_lt hr1)).trans (hq₂.trans hr1.le))
            (norm_nonneg _) (mul_nonneg hr0 (norm_nonneg _))
        _ = r * ‖q₁ - q₂‖ := mul_one _

theorem SubQuadraticLip.div_unit {f d : K → K} (hf : SubQuadraticLip f)
    (hd_norm : ∀ {q : K}, ‖q‖ < 1 → ‖d q‖ = 1)
    (hd_lip : ∀ {q₁ q₂ : K} {r : ℝ}, 0 ≤ r → r < 1 → ‖q₁‖ ≤ r → ‖q₂‖ ≤ r →
      ‖d q₁ - d q₂‖ ≤ ‖q₁ - q₂‖) :
    SubQuadraticLip (fun q ↦ f q / d q) where
  norm_le hq := by
    rw [norm_div, hd_norm hq, div_one]
    exact hf.norm_le hq
  lip_le {q₁ q₂ r} hr0 hr1 hq₁ hq₂ := by
    have hlt₁ : ‖q₁‖ < 1 := hq₁.trans_lt hr1
    have hlt₂ : ‖q₂‖ < 1 := hq₂.trans_lt hr1
    have hd₁ : d q₁ ≠ 0 := fun h0 ↦ by simpa [h0] using hd_norm hlt₁
    have hd₂ : d q₂ ≠ 0 := fun h0 ↦ by simpa [h0] using hd_norm hlt₂
    have hsplit : f q₁ / d q₁ - f q₂ / d q₂ =
        ((f q₁ - f q₂) * d q₂ - f q₂ * (d q₁ - d q₂)) / (d q₁ * d q₂) := by
      field_simp [hd₁, hd₂]
      ring
    rw [hsplit, norm_div, norm_mul, hd_norm hlt₁, hd_norm hlt₂, mul_one, div_one, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, hd_norm hlt₂, mul_one]
      exact hf.lip_le hr0 hr1 hq₁ hq₂
    · rw [norm_neg, norm_mul]
      have hfq₂ : ‖f q₂‖ ≤ r := by
        calc ‖f q₂‖ ≤ ‖q₂‖ ^ 2 := hf.norm_le hlt₂
          _ ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq₂ 2
          _ ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr1.le (by omega)
          _ = r := pow_one _
      exact mul_le_mul hfq₂ (hd_lip hr0 hr1 hq₁ hq₂) (norm_nonneg _) hr0

variable [CompleteSpace K]

theorem SubLinearLip.lambert (c : ℕ → ℤ) : SubLinearLip (lambertSeries c : K → K) :=
  ⟨fun hq ↦ norm_lambertSeries_le c hq, fun hr0 hr1 hq₁ hq₂ ↦
    norm_lambertSeries_sub_le c hr0 hr1 hq₁ hq₂⟩

theorem SubQuadraticLip.lambert_of_c1_zero {c : ℕ → ℤ} (hc1 : c 1 = 0) :
    SubQuadraticLip (lambertSeries c : K → K) :=
  ⟨fun hq ↦ norm_lambertSeries_le_sq_of_c1_zero hc1 hq, fun hr0 hr1 hq₁ hq₂ ↦
    norm_lambertSeries_sub_le_of_c1_zero hc1 hr0 hr1 hq₁ hq₂⟩

/-- Lambert series `s_k(q) = ∑_{n ≥ 1} n^k q^n / (1 - q^n)`. -/
def tateS (k : ℕ) (q : K) : K :=
  lambertSeries (fun n ↦ (n : ℤ) ^ k) q

/-- Tate Weierstrass coefficient `a₄(q) = -5 s₃(q) = ∑_{n ≥ 1} (-5 n³) q^n / (1 - q^n)`. -/
def tateA4 (q : K) : K :=
  lambertSeries (fun n ↦ -5 * (n : ℤ) ^ 3) q

/-- Tate Weierstrass coefficient `a₆(q) = -∑_{n ≥ 1} ((5 n³ + 7 n⁵) / 12) q^n / (1 - q^n)`. -/
def tateA6 (q : K) : K :=
  lambertSeries (fun n ↦ -(tateA6Coeff n : ℤ)) q

/-- The convergent Tate Weierstrass curve `E_q : y² + x y = x³ + a₄(q) x + a₆(q)`. -/
def tateWeierstrassCurve (q : K) : WeierstrassCurve K :=
  ⟨1, 0, 0, tateA4 q, tateA6 q⟩

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateA4_eq_neg_five_mul_tateS (q : K) :
    tateA4 q = -5 * tateS 3 q := by
  unfold tateA4 tateS lambertSeries
  rw [← tsum_mul_left]
  congr 1
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lambertTerm]
  · have hne0 : n ≠ 0 := by omega
    simp [lambertTerm, hne0]
    ring

theorem twelve_mul_tateA6_eq {q : K} (hq : ‖q‖ < 1) :
    12 * tateA6 q = -(5 * tateS 3 q + 7 * tateS 5 q) := by
  unfold tateA6 tateS lambertSeries
  have hs3 := (summable_lambertTerm (fun n ↦ (n : ℤ) ^ 3) hq).mul_left (5 : K)
  have hs5 := (summable_lambertTerm (fun n ↦ (n : ℤ) ^ 5) hq).mul_left (7 : K)
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← hs3.tsum_add hs5, ← tsum_neg]
  congr 1
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lambertTerm]
  · have hne0 : n ≠ 0 := by omega
    have h12 : (12 : K) * (tateA6Coeff n : K) = 5 * (n : K) ^ 3 + 7 * (n : K) ^ 5 := by
      have hnat := congrArg (Nat.cast : ℕ → K) (twelve_mul_tateA6Coeff n)
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hnat
    simp only [lambertTerm, hne0, ↓reduceIte, Int.cast_neg, Int.cast_natCast, Int.cast_pow]
    calc (12 : K) * (-(tateA6Coeff n : K) * q ^ n / (1 - q ^ n))
        = -(((12 : K) * (tateA6Coeff n : K)) * q ^ n / (1 - q ^ n)) := by ring
      _ = -((5 * (n : K) ^ 3 + 7 * (n : K) ^ 5) * q ^ n / (1 - q ^ n)) := by rw [h12]
      _ = -(5 * ((n : K) ^ 3 * q ^ n / (1 - q ^ n)) +
            7 * ((n : K) ^ 5 * q ^ n / (1 - q ^ n))) := by ring

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateWeierstrassCurve_c4 (q : K) :
    (tateWeierstrassCurve q).c₄ = 1 - 48 * tateA4 q := by
  simp only [tateWeierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateWeierstrassCurve_Δ (q : K) :
    (tateWeierstrassCurve q).Δ =
      -tateA6 q + tateA4 q ^ 2 - 64 * tateA4 q ^ 3 - 432 * tateA6 q ^ 2 +
        72 * tateA4 q * tateA6 q := by
  simp only [tateWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

omit [CompleteSpace K] in
theorem norm_tateWeierstrassCurve_c4 {q : K} (hq : ‖q‖ < 1) :
    ‖(tateWeierstrassCurve q).c₄‖ = 1 := by
  rw [tateWeierstrassCurve_c4]
  have hlt : ‖(48 : K) * tateA4 q‖ < ‖(1 : K)‖ := by
    rw [norm_one, norm_mul]
    have h48 : ‖(48 : K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 48
    calc ‖(48 : K)‖ * ‖tateA4 q‖
        ≤ 1 * ‖q‖ := mul_le_mul h48 (norm_lambertSeries_le _ hq)
          (norm_nonneg _) zero_le_one
      _ = ‖q‖ := one_mul _
      _ < 1 := hq
  simpa only [norm_one] using ultrametric_norm_sub_eq_left_of_lt hlt

omit [CompleteSpace K] in
theorem norm_tateWeierstrassCurve_c4_cube {q : K} (hq : ‖q‖ < 1) :
    ‖(tateWeierstrassCurve q).c₄ ^ 3‖ = 1 := by
  rw [norm_pow, norm_tateWeierstrassCurve_c4 hq, one_pow]

omit [CompleteSpace K] in
theorem tateWeierstrassCurve_c4_ne_zero {q : K} (hq : ‖q‖ < 1) :
    (tateWeierstrassCurve q).c₄ ≠ 0 := by
  intro h0
  have h1 := norm_tateWeierstrassCurve_c4 hq
  rw [h0, norm_zero] at h1
  norm_num at h1

theorem lipschitz_tateWeierstrassCurve_c4_cube {q₁ q₂ : K} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hq₁ : ‖q₁‖ ≤ r) (hq₂ : ‖q₂‖ ≤ r) :
    ‖(tateWeierstrassCurve q₁).c₄ ^ 3 - (tateWeierstrassCurve q₂).c₄ ^ 3‖ ≤ ‖q₁ - q₂‖ := by
  have hc₁ : ‖(tateWeierstrassCurve q₁).c₄‖ ≤ 1 :=
    (norm_tateWeierstrassCurve_c4 (hq₁.trans_lt hr1)).le
  have hc₂ : ‖(tateWeierstrassCurve q₂).c₄‖ ≤ 1 :=
    (norm_tateWeierstrassCurve_c4 (hq₂.trans_lt hr1)).le
  calc ‖(tateWeierstrassCurve q₁).c₄ ^ 3 - (tateWeierstrassCurve q₂).c₄ ^ 3‖
      ≤ (1 : ℝ) ^ (3 - 1) * ‖(tateWeierstrassCurve q₁).c₄ - (tateWeierstrassCurve q₂).c₄‖ :=
        norm_pow_sub_pow_le zero_le_one hc₁ hc₂ (by omega)
    _ = ‖(-48 : ℤ) * (tateA4 q₁ - tateA4 q₂)‖ := by
        simp only [one_pow, one_mul, tateWeierstrassCurve_c4, Int.cast_neg, Int.cast_ofNat]
        congr 1
        ring
    _ ≤ 1 * ‖tateA4 q₁ - tateA4 q₂‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_intCast_le_one (-48)) (norm_nonneg _)
    _ ≤ ‖q₁ - q₂‖ := by
        rw [one_mul]
        exact norm_lambertSeries_sub_le _ hr0 hr1 hq₁ hq₂

theorem subLinearLip_one_sub_tateC4_cube :
    SubLinearLip (fun q : K ↦ 1 - (tateWeierstrassCurve q).c₄ ^ 3) where
  norm_le {q} hq := by
    have hc : ‖(tateWeierstrassCurve q).c₄‖ ≤ 1 := (norm_tateWeierstrassCurve_c4 hq).le
    calc ‖(1 : K) - (tateWeierstrassCurve q).c₄ ^ 3‖
        = ‖(1 : K) ^ 3 - (tateWeierstrassCurve q).c₄ ^ 3‖ := by rw [one_pow]
      _ ≤ (1 : ℝ) ^ (3 - 1) * ‖(1 : K) - (tateWeierstrassCurve q).c₄‖ :=
          norm_pow_sub_pow_le zero_le_one (by simp) hc (by omega)
      _ = ‖(48 : ℤ) * tateA4 q‖ := by
          simp only [one_pow, one_mul, tateWeierstrassCurve_c4, Int.cast_ofNat]
          congr 1
          ring
      _ ≤ 1 * ‖tateA4 q‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_intCast_le_one 48) (norm_nonneg _)
      _ ≤ ‖q‖ := by
          rw [one_mul]
          exact norm_lambertSeries_le _ hq
  lip_le {q₁ q₂ r} hr0 hr1 hq₁ hq₂ := by
    have hrew : (1 - (tateWeierstrassCurve q₁).c₄ ^ 3) -
        (1 - (tateWeierstrassCurve q₂).c₄ ^ 3) =
        -((tateWeierstrassCurve q₁).c₄ ^ 3 - (tateWeierstrassCurve q₂).c₄ ^ 3) := by ring
    rw [hrew, norm_neg]
    exact lipschitz_tateWeierstrassCurve_c4_cube hr0 hr1 hq₁ hq₂

/-- Tail Lambert coefficients of `-a₆(q)` starting at `n = 2`. -/
def tateA6TailCoeff (n : ℕ) : ℤ :=
  if n ≤ 1 then 0 else (tateA6Coeff n : ℤ)

@[simp] theorem tateA6TailCoeff_one : tateA6TailCoeff 1 = 0 := rfl

/-- Single `n = 1` indicator Lambert coefficient giving `q / (1 - q)`. -/
def tateLeadCoeff (n : ℕ) : ℤ :=
  if n = 1 then 1 else 0

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem lambertSeries_tateLeadCoeff (q : K) :
    lambertSeries tateLeadCoeff q = q / (1 - q) := by
  unfold lambertSeries
  rw [tsum_eq_single 1]
  · simp [lambertTerm, tateLeadCoeff]
  · intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [lambertTerm]
    · have hne0 : n ≠ 0 := by omega
      simp [lambertTerm, tateLeadCoeff, hne0, hn]

theorem neg_tateA6_sub_eq {q : K} (hq : ‖q‖ < 1) :
    -tateA6 q - q = q * lambertSeries tateLeadCoeff q + lambertSeries tateA6TailCoeff q := by
  have hsum : -tateA6 q =
      lambertSeries tateLeadCoeff q + lambertSeries tateA6TailCoeff q := by
    unfold tateA6 lambertSeries
    rw [← tsum_neg,
      ← (summable_lambertTerm tateLeadCoeff hq).tsum_add (summable_lambertTerm tateA6TailCoeff hq)]
    congr 1
    ext n
    rcases n with _ | _ | m
    · simp [lambertTerm]
    · simp [lambertTerm, tateLeadCoeff, tateA6TailCoeff, tateA6Coeff_one]
      ring
    · simp [lambertTerm, tateLeadCoeff, tateA6TailCoeff, neg_div]
  rw [hsum, lambertSeries_tateLeadCoeff]
  have hd : (1 : K) - q ≠ 0 := by
    simpa only [pow_one] using one_sub_pow_ne_zero hq (n := 1) (by omega)
  field_simp [hd]
  ring

theorem subQuadraticLip_neg_tateA6_sub_id :
    SubQuadraticLip (fun q : K ↦ -tateA6 q - q) where
  norm_le {q} hq := by
    rw [neg_tateA6_sub_eq hq]
    exact ((SubLinearLip.id.mul (SubLinearLip.lambert tateLeadCoeff)).add
      (SubQuadraticLip.lambert_of_c1_zero tateA6TailCoeff_one)).norm_le hq
  lip_le {q₁ q₂ r} hr0 hr1 hq₁ hq₂ := by
    rw [neg_tateA6_sub_eq (hq₁.trans_lt hr1), neg_tateA6_sub_eq (hq₂.trans_lt hr1)]
    exact ((SubLinearLip.id.mul (SubLinearLip.lambert tateLeadCoeff)).add
      (SubQuadraticLip.lambert_of_c1_zero tateA6TailCoeff_one)).lip_le hr0 hr1 hq₁ hq₂

theorem subQuadraticLip_tateDelta_sub_id :
    SubQuadraticLip (fun q : K ↦ (tateWeierstrassCurve q).Δ - q) := by
  have ha4 : SubLinearLip (tateA4 : K → K) := SubLinearLip.lambert _
  have ha6 : SubLinearLip (tateA6 : K → K) := SubLinearLip.lambert _
  have hcomb : SubQuadraticLip (fun q : K ↦
      (-tateA6 q - q) + tateA4 q * tateA4 q + ((-64 : ℤ) : K) * ((tateA4 q * tateA4 q) * tateA4 q) +
        ((-432 : ℤ) : K) * (tateA6 q * tateA6 q) + ((72 : ℤ) : K) * (tateA4 q * tateA6 q)) :=
    ((((subQuadraticLip_neg_tateA6_sub_id.add (ha4.mul ha4)).add
      (((ha4.mul ha4).mul_linear ha4).intCast_mul (-64))).add
      ((ha6.mul ha6).intCast_mul (-432))).add
      ((ha4.mul ha6).intCast_mul 72))
  have heq : (fun q : K ↦ (tateWeierstrassCurve q).Δ - q) = fun q : K ↦
      (-tateA6 q - q) + tateA4 q * tateA4 q + ((-64 : ℤ) : K) * ((tateA4 q * tateA4 q) * tateA4 q) +
        ((-432 : ℤ) : K) * (tateA6 q * tateA6 q) + ((72 : ℤ) : K) * (tateA4 q * tateA6 q) := by
    ext q
    rw [tateWeierstrassCurve_Δ]
    push_cast
    ring
  rwa [heq]

theorem norm_tateWeierstrassCurve_Δ_sub_le {q : K} (hq : ‖q‖ < 1) :
    ‖(tateWeierstrassCurve q).Δ - q‖ ≤ ‖q‖ ^ 2 :=
  subQuadraticLip_tateDelta_sub_id.norm_le hq

theorem norm_tateWeierstrassCurve_Δ {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    ‖(tateWeierstrassCurve q).Δ‖ = ‖q‖ := by
  have hlt : ‖(tateWeierstrassCurve q).Δ - q‖ < ‖q‖ := by
    calc ‖(tateWeierstrassCurve q).Δ - q‖
        ≤ ‖q‖ ^ 2 := norm_tateWeierstrassCurve_Δ_sub_le hq1
      _ < ‖q‖ := by
          rw [sq]
          exact mul_lt_of_lt_one_right hq0 hq1
  have hrew : (tateWeierstrassCurve q).Δ = q + ((tateWeierstrassCurve q).Δ - q) := by ring
  rw [hrew]
  exact ultrametric_norm_add_eq_left_of_lt hlt

theorem tateWeierstrassCurve_Δ_ne_zero {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (tateWeierstrassCurve q).Δ ≠ 0 := by
  intro h0
  have hnorm := norm_tateWeierstrassCurve_Δ hq0 hq1
  rw [h0, norm_zero] at hnorm
  linarith

theorem tateWeierstrassCurve_isElliptic {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    (tateWeierstrassCurve q).IsElliptic :=
  ⟨(tateWeierstrassCurve_Δ_ne_zero hq0 hq1).isUnit⟩

theorem norm_tateWeierstrassCurve_j {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    letI := tateWeierstrassCurve_isElliptic hq0 hq1
    ‖(tateWeierstrassCurve q).j‖ = ‖q‖⁻¹ := by
  have := tateWeierstrassCurve_isElliptic hq0 hq1
  rw [WeierstrassCurve.j_eq, norm_mul, norm_inv, norm_tateWeierstrassCurve_Δ hq0 hq1,
    norm_tateWeierstrassCurve_c4_cube hq1, mul_one]

theorem map_tateWeierstrassCurve {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
    (i : K →+* L) (hi : Isometry i) {q : K} (hq : ‖q‖ < 1) :
    (tateWeierstrassCurve q).map i = tateWeierstrassCurve (i q) := by
  simp only [tateWeierstrassCurve, WeierstrassCurve.map, map_one, map_zero, tateA4, tateA6,
    map_lambertSeries i hi _ hq]

end TateCurve

/-! ## Section 5: Ultrametric Banach Contraction `j`-Inversion and Unique Tate Period `q_E` -/

section TateJInversion

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Reciprocal `j`-series `j(E_q)⁻¹ = E_q.Δ / E_q.c₄³`. -/
def tateJInvSeries (q : K) : K :=
  (tateWeierstrassCurve q).Δ / (tateWeierstrassCurve q).c₄ ^ 3

/-- Sub-quadratic remainder `h(q) = E_q.Δ / E_q.c₄³ - q` in `j(E_q)⁻¹ = q + h(q)`. -/
def tateJInvRem (q : K) : K :=
  tateJInvSeries q - q

omit [CompleteSpace K] in
theorem tateJInvRem_eq_of_norm_lt_one {q : K} (hq : ‖q‖ < 1) :
    tateJInvRem q =
      (((tateWeierstrassCurve q).Δ - q) + q * (1 - (tateWeierstrassCurve q).c₄ ^ 3)) /
        (tateWeierstrassCurve q).c₄ ^ 3 := by
  unfold tateJInvRem tateJInvSeries
  have hc : (tateWeierstrassCurve q).c₄ ≠ 0 := tateWeierstrassCurve_c4_ne_zero hq
  field_simp [hc]
  ring

theorem subQuadraticLip_tateJInvRem : SubQuadraticLip (tateJInvRem : K → K) where
  norm_le {q} hq := by
    rw [tateJInvRem_eq_of_norm_lt_one hq]
    exact ((subQuadraticLip_tateDelta_sub_id.add
      (SubLinearLip.id.mul subLinearLip_one_sub_tateC4_cube)).div_unit
      (fun hq' ↦ norm_tateWeierstrassCurve_c4_cube hq')
      (fun hr0 hr1 hq₁ hq₂ ↦ lipschitz_tateWeierstrassCurve_c4_cube hr0 hr1 hq₁ hq₂)).norm_le hq
  lip_le {q₁ q₂ r} hr0 hr1 hq₁ hq₂ := by
    rw [tateJInvRem_eq_of_norm_lt_one (hq₁.trans_lt hr1),
      tateJInvRem_eq_of_norm_lt_one (hq₂.trans_lt hr1)]
    exact ((subQuadraticLip_tateDelta_sub_id.add
      (SubLinearLip.id.mul subLinearLip_one_sub_tateC4_cube)).div_unit
      (fun hq' ↦ norm_tateWeierstrassCurve_c4_cube hq')
      (fun hr0' hr1' hq₁' hq₂' ↦
        lipschitz_tateWeierstrassCurve_c4_cube hr0' hr1' hq₁' hq₂')).lip_le hr0 hr1 hq₁ hq₂

theorem tateWeierstrassCurve_j_inv {q : K} (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    letI := tateWeierstrassCurve_isElliptic hq0 hq1
    ((tateWeierstrassCurve q).j)⁻¹ = tateJInvSeries q := by
  have := tateWeierstrassCurve_isElliptic hq0 hq1
  rw [WeierstrassCurve.j_eq, mul_inv_rev, inv_inv, mul_comm, ← div_eq_mul_inv, tateJInvSeries]

/-- **Ultrametric Tate `j`-Inversion Theorem**:
For every `J ∈ K` with `1 < ‖J‖` over any complete ultrametric field `K` (including residue
characteristics `2` and `3`), there exists a **unique** Tate period `q ∈ K` with `0 < ‖q‖ < 1`
such that `E_q.j = J` (and automatically `‖q‖ = ‖J‖⁻¹`). -/
theorem existsUnique_tatePeriod_of_one_lt_norm {J : K} (hJ : 1 < ‖J‖) :
    ∃! q : K, 0 < ‖q‖ ∧ ‖q‖ < 1 ∧
      ∃ (hE : (tateWeierstrassCurve q).IsElliptic),
        @WeierstrassCurve.j K _ (tateWeierstrassCurve q) hE = J := by
  have hJ_pos : 0 < ‖J‖ := zero_lt_one.trans hJ
  have hJ_ne : J ≠ 0 := norm_pos_iff.mp hJ_pos
  let r : ℝ := ‖J‖⁻¹
  have hr0 : 0 < r := inv_pos.mpr hJ_pos
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hJ
  let s : Set K := Metric.closedBall (0 : K) r
  let Φ : K → K := fun q ↦ J⁻¹ - tateJInvRem q
  have hsf : Set.MapsTo Φ s s := by
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right] at hq ⊢
    have hrem : ‖tateJInvRem q‖ ≤ r := by
      calc ‖tateJInvRem q‖
          ≤ ‖q‖ ^ 2 := subQuadraticLip_tateJInvRem.norm_le (hq.trans_lt hr1)
        _ ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg q) hq 2
        _ ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
        _ = r := pow_one r
    have hJinv : ‖J⁻¹‖ = r := norm_inv J
    rw [show Φ q = J⁻¹ + (-tateJInvRem q) from sub_eq_add_neg _ _]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hJinv.le ((norm_neg _).trans_le hrem))
  have hKlt : (⟨r, hr0.le⟩ : ℝ≥0) < 1 := by
    exact Subtype.mk_lt_mk.mpr hr1
  have hlip : LipschitzWith ⟨r, hr0.le⟩ (hsf.restrict Φ s s) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hx : ‖x.1‖ ≤ r := by simpa only [s, Metric.mem_closedBall, dist_zero_right] using x.2
    have hy : ‖y.1‖ ≤ r := by simpa only [s, Metric.mem_closedBall, dist_zero_right] using y.2
    change dist (Φ x.1) (Φ y.1) ≤ r * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm,
      show Φ x.1 - Φ y.1 = -(tateJInvRem x.1 - tateJInvRem y.1) by simp only [Φ]; ring,
      norm_neg]
    exact subQuadraticLip_tateJInvRem.lip_le hr0.le hr1 hx hy
  have hf : ContractingWith ⟨r, hr0.le⟩ (hsf.restrict Φ s s) := ⟨hKlt, hlip⟩
  have : CompleteSpace s := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  have : Nonempty s := ⟨⟨0, Metric.mem_closedBall_self hr0.le⟩⟩
  let q_sub : s := ContractingWith.fixedPoint (hsf.restrict Φ s s) hf
  have hfix_sub : Function.IsFixedPt (hsf.restrict Φ s s) q_sub :=
    ContractingWith.fixedPoint_isFixedPt hf
  let q : K := q_sub.1
  have hq_le : ‖q‖ ≤ r := by simpa only [q, s, Metric.mem_closedBall, dist_zero_right] using q_sub.2
  have hfix : Φ q = q := congrArg Subtype.val hfix_sub
  have hq_lt1 : ‖q‖ < 1 := hq_le.trans_lt hr1
  have hrem_lt : ‖tateJInvRem q‖ < ‖J⁻¹‖ := by
    rw [norm_inv]
    calc ‖tateJInvRem q‖
        ≤ ‖q‖ ^ 2 := subQuadraticLip_tateJInvRem.norm_le hq_lt1
      _ ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg q) hq_le 2
      _ < r := by
          rw [sq]
          exact mul_lt_of_lt_one_right hr0 hr1
  have hq_norm : ‖q‖ = r := by
    rw [← hfix]
    simpa only [Φ, norm_inv] using ultrametric_norm_sub_eq_left_of_lt hrem_lt
  have hq_pos : 0 < ‖q‖ := hq_norm.symm ▸ hr0
  have hseries : tateJInvSeries q = J⁻¹ := by
    have h1 : J⁻¹ - (tateJInvSeries q - q) = q := hfix
    linear_combination -h1
  have hEll : (tateWeierstrassCurve q).IsElliptic := tateWeierstrassCurve_isElliptic hq_pos hq_lt1
  have hj : @WeierstrassCurve.j K _ (tateWeierstrassCurve q) hEll = J := by
    have hjinv := tateWeierstrassCurve_j_inv hq_pos hq_lt1
    change (@WeierstrassCurve.j K _ (tateWeierstrassCurve q) hEll)⁻¹ = tateJInvSeries q at hjinv
    rw [hseries] at hjinv
    exact inv_injective hjinv
  refine ⟨q, ⟨hq_pos, hq_lt1, hEll, hj⟩, ?_⟩
  rintro q' ⟨hq'_pos, hq'_lt1, hEll', hj'⟩
  have hEll_eq : hEll' = tateWeierstrassCurve_isElliptic hq'_pos hq'_lt1 := Subsingleton.elim _ _
  subst hEll_eq
  have hnorm_j' := norm_tateWeierstrassCurve_j hq'_pos hq'_lt1
  change ‖@WeierstrassCurve.j K _ (tateWeierstrassCurve q')
    (tateWeierstrassCurve_isElliptic hq'_pos hq'_lt1)‖ = ‖q'‖⁻¹ at hnorm_j'
  rw [hj'] at hnorm_j'
  have hq'_norm : ‖q'‖ = r := by
    simpa only [r, inv_inv] using congrArg Inv.inv hnorm_j'.symm
  have hq'_mem : q' ∈ s := by
    simp [s, Metric.mem_closedBall, dist_zero_right, hq'_norm]
  have hj'_inv := tateWeierstrassCurve_j_inv hq'_pos hq'_lt1
  change (@WeierstrassCurve.j K _ (tateWeierstrassCurve q')
    (tateWeierstrassCurve_isElliptic hq'_pos hq'_lt1))⁻¹ = tateJInvSeries q' at hj'_inv
  rw [hj'] at hj'_inv
  have hfix' : Function.IsFixedPt (hsf.restrict Φ s s) ⟨q', hq'_mem⟩ := by
    apply Subtype.ext
    show J⁻¹ - (tateJInvSeries q' - q') = q'
    rw [← hj'_inv]
    ring
  exact congrArg Subtype.val (ContractingWith.fixedPoint_unique hf hfix')

/-- The unique Tate period `q ∈ K` (`0 < ‖q‖ < 1`) with `E_q.j = J` for `1 < ‖J‖`. -/
def tatePeriodOf {J : K} (hJ : 1 < ‖J‖) : K :=
  (existsUnique_tatePeriod_of_one_lt_norm hJ).choose

theorem tatePeriodOf_norm_pos {J : K} (hJ : 1 < ‖J‖) :
    0 < ‖tatePeriodOf hJ‖ :=
  (existsUnique_tatePeriod_of_one_lt_norm hJ).choose_spec.1.1

theorem tatePeriodOf_norm_lt_one {J : K} (hJ : 1 < ‖J‖) :
    ‖tatePeriodOf hJ‖ < 1 :=
  (existsUnique_tatePeriod_of_one_lt_norm hJ).choose_spec.1.2.1

theorem tatePeriodOf_ne_zero {J : K} (hJ : 1 < ‖J‖) :
    tatePeriodOf hJ ≠ 0 :=
  norm_pos_iff.mp (tatePeriodOf_norm_pos hJ)

theorem tateWeierstrassCurve_tatePeriodOf_isElliptic {J : K} (hJ : 1 < ‖J‖) :
    (tateWeierstrassCurve (tatePeriodOf hJ)).IsElliptic :=
  tateWeierstrassCurve_isElliptic (tatePeriodOf_norm_pos hJ) (tatePeriodOf_norm_lt_one hJ)

theorem tateWeierstrassCurve_tatePeriodOf_j {J : K} (hJ : 1 < ‖J‖) :
    letI := tateWeierstrassCurve_tatePeriodOf_isElliptic hJ
    (tateWeierstrassCurve (tatePeriodOf hJ)).j = J := by
  rcases (existsUnique_tatePeriod_of_one_lt_norm hJ).choose_spec.1.2.2 with ⟨hE, hj⟩
  have hEq : hE = tateWeierstrassCurve_tatePeriodOf_isElliptic hJ := Subsingleton.elim _ _
  subst hEq
  exact hj

theorem tatePeriodOf_eq_iff {J q : K} (hJ : 1 < ‖J‖)
    (hq0 : 0 < ‖q‖) (hq1 : ‖q‖ < 1) :
    letI := tateWeierstrassCurve_isElliptic hq0 hq1
    q = tatePeriodOf hJ ↔ (tateWeierstrassCurve q).j = J := by
  have := tateWeierstrassCurve_isElliptic hq0 hq1
  constructor
  · rintro rfl
    exact tateWeierstrassCurve_tatePeriodOf_j hJ
  · intro hj
    exact (existsUnique_tatePeriod_of_one_lt_norm hJ).unique
      ⟨hq0, hq1, tateWeierstrassCurve_isElliptic hq0 hq1, hj⟩
      (existsUnique_tatePeriod_of_one_lt_norm hJ).choose_spec.1

/-- Functoriality of the unique Tate period under any isometric field embedding (such as
`algebraMap ℚ_[p] ℂ_[p]`). -/
theorem map_tatePeriodOf {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
    (i : K →+* L) (hi : Isometry i) {J : K} (hJ : 1 < ‖J‖) :
    have hJi : 1 < ‖i J‖ := by rwa [hi.norm_map_of_map_zero (map_zero i)]
    i (tatePeriodOf hJ) = tatePeriodOf hJi := by
  have hnorm : ∀ x : K, ‖i x‖ = ‖x‖ := hi.norm_map_of_map_zero (map_zero i)
  have hJi : 1 < ‖i J‖ := by rwa [hnorm]
  have hq0 : 0 < ‖i (tatePeriodOf hJ)‖ := by
    rw [hnorm]
    exact tatePeriodOf_norm_pos hJ
  have hq1 : ‖i (tatePeriodOf hJ)‖ < 1 := by
    rw [hnorm]
    exact tatePeriodOf_norm_lt_one hJ
  refine (tatePeriodOf_eq_iff hJi hq0 hq1).mpr ?_
  have := tateWeierstrassCurve_tatePeriodOf_isElliptic hJ
  have := tateWeierstrassCurve_isElliptic hq0 hq1
  rw [WeierstrassCurve.j_eq]
  have hmap := map_tateWeierstrassCurve i hi (tatePeriodOf_norm_lt_one hJ)
  rw [← hmap, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, ← map_inv₀, ← map_pow, ← map_mul,
    ← WeierstrassCurve.j_eq]
  exact congrArg i (tateWeierstrassCurve_tatePeriodOf_j hJ)

end TateJInversion

/-! ## Section 6: Positive `p`-adic Valuation of Tate Periods in `ℚ_[p]` -/

section TatePeriodValuation

variable {p : ℕ} [hp : Fact p.Prime]

theorem padic_valuation_pos_of_norm_lt_one {q : ℚ_[p]} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    0 < q.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation hq0] at hq1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hneg : -q.valuation < 0 := by
    by_contra hge
    exact not_le_of_gt hq1 (one_le_zpow₀ hp1.le (not_lt.mp hge))
  omega

end TatePeriodValuation

end TruthMines.Results.MultiplicativeBsdRegulator
