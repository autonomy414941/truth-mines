module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactKernelIntegral
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransferKernel
public import Mathlib.Analysis.Matrix.Order
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonLoopReflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# A Gaussian kinetic kernel with polynomial insertions

Real Frobenius coordinates turn the Wilson one-step kinetic kernel into
a Gaussian. The algebraic feature series below proves the contraction
identity for arbitrary finite lists of multivariate monomials. No
asymptotic Taylor approximation or small field cutoff is used.
The final section applies the coordinate estimate to a crossing
plaquette on the actual Wilson torus, at every positive coupling.
-/

@[expose] public section
noncomputable section

open Finset
namespace WilsonScreening.Gaussian

/-- Univariate Wick pairing. Arguments m and n are the two powers. -/
def wick (s x y : ℝ) : ℕ → ℕ → ℝ
  | 0, n => x ^ n
  | m+1, n => y * wick s x y m n + s * n * wick s x y m (n-1)

/-- Coefficient of a monomial times an exponential vector, in the
unnormalized basis. -/
private def coef (s x : ℝ) : ℕ → ℕ → ℝ
  | 0, k => x ^ k
  | _ + 1, 0 => 0
  | m + 1, k + 1 => s * (k + 1 : ℝ) * coef s x m k

private lemma mul_coef (s x : ℝ) (m k : ℕ) :
    x * coef s x (m+1) k = s * ((k : ℝ) - m) * coef s x m k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [coef]
    | succ k => simp only [coef, Nat.cast_succ, Nat.cast_zero, pow_succ]; ring
  | succ m ih =>
    cases k with
    | zero => simp [coef]
    | succ k =>
      simp only [coef, Nat.cast_succ]
      rw [mul_left_comm x, ih k]
      ring

private lemma coef_step (s x : ℝ) (m k : ℕ) :
    coef s x m (k+1) = x * coef s x m k + s * m * coef s x (m-1) k := by
  cases m with
  | zero => simp [coef, pow_succ, mul_comm]
  | succ m =>
    rw [mul_coef]
    simp only [coef, Nat.cast_succ, Nat.add_sub_cancel]
    ring

private def term (s x y : ℝ) (m n k : ℕ) : ℝ :=
    (s ^ k * k.factorial)⁻¹ * coef s x m k * coef s y n k

private lemma term_step {s : ℝ} (hs : 0 < s) (x y : ℝ) (m n k : ℕ) :
    term s x y (m+1) n (k+1) =
      y * term s x y m n k + s * n * term s x y m (n-1) k := by
  unfold term
  rw [coef_step s y n k, coef, pow_succ, Nat.factorial_succ]
  push_cast
  field_simp

private lemma term_flip (s x y : ℝ) (m n k : ℕ) :
    term s x y m n k = term s y x n m k := by
  unfold term
  ring

private theorem pairing_series {s : ℝ} (hs : 0 < s) (x y : ℝ) (m n : ℕ) :
    HasSum (term s x y m n) (Real.exp (x*y/s) * wick s x y m n) := by
  induction m generalizing n with
  | zero =>
    induction n with
    | zero =>
      simp only [wick, pow_zero, mul_one, Real.exp_eq_exp_ℝ]
      refine (NormedSpace.expSeries_div_hasSum_exp (x*y/s)).congr_fun ?_
      intro k
      simp only [term, coef, mul_pow, div_pow]
      ring
    | succ n ih =>
      rw [← hasSum_nat_add_iff' 1]
      simp only [sum_range_one, wick, term, coef, mul_zero, sub_zero, pow_succ]
      convert ih.mul_left x using 1
      · funext k
        have h := term_step hs y x n 0 k
        rw [term_flip s y x (n+1) 0 (k+1), term_flip s y x n 0 k] at h
        simpa only [Nat.cast_zero, mul_zero, zero_mul, add_zero, term, coef, pow_succ] using h
      · simp only [wick]
        ring
  | succ m ih =>
    rw [← hasSum_nat_add_iff' 1]
    have h0 : term s x y (m+1) n 0 = 0 := by simp [term, coef]
    rw [sum_range_one, h0, sub_zero, wick]
    convert ((ih n).mul_left y).add ((ih (n-1)).mul_left (s*n)) using 1
    · funext k
      exact term_step hs x y m n k
    · ring

variable {I : Type*} [Fintype I] {s : ℝ}

private lemma series_matrix {M : Matrix I I ℝ}
    (w : ℕ → ℝ) (f : ℕ → I → ℝ) (hw : ∀ k, 0 ≤ w k)
    (ht : ∀ i j, HasSum (fun k => w k * f k i * f k j) (M i j)) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    apply (ht j i).unique
    apply (ht i j).congr_fun
    intro k
    ring
  · intro v
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial, Finset.mul_sum]
    have ha (i j : I) := ((ht i j).mul_right (v j)).mul_left (v i)
    have h := hasSum_sum (s := univ) (fun i _ =>
      hasSum_sum (s := univ) (fun j _ => ha i j))
    apply h.nonneg
    intro k
    have he : (∑ i, ∑ j, v i * (w k * f k i * f k j * v j)) =
        w k * (∑ i, v i * f k i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [he]
    exact mul_nonneg (hw k) (sq_nonneg _)

private theorem wick_line (hs : 0 < s) (x : I → ℝ) (m : I → ℕ) :
    (Matrix.of fun i j =>
      Real.exp (x i * x j / s) * wick s (x i) (x j) (m i) (m j)).PosSemidef := by
  refine series_matrix (fun k => (s ^ k * k.factorial)⁻¹)
    (fun k i => coef s (x i) (m i) k) (fun k => by positivity) ?_
  intro i j
  exact pairing_series hs (x i) (x j) (m i) (m j)

private lemma outer_psd (v : I → ℝ) :
    (Matrix.of (fun i j => v i * v j)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp [mul_comm]
  · intro z
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    convert sq_nonneg (∑ i, z i * v i) using 1
    rw [sq, Finset.sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

private lemma prod_psd {D : Type*} (f : D → I → I → ℝ)
    (h : ∀ d, (Matrix.of (f d)).PosSemidef) (t : Finset D) :
    (Matrix.of fun i j => ∏ d ∈ t, f d i j).PosSemidef := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using outer_psd (fun _ : I => (1:ℝ))
  | @insert a t ha ih =>
    convert (h a).hadamard ih using 1
    ext i j
    simp [prod_insert ha, Matrix.hadamard_apply]

variable {D : Type*} [Fintype D]

/-- Gaussian on real coordinates with covariance parameter s. -/
def kinetic (s : ℝ) (x y : D → ℝ) : ℝ :=
  Real.exp (-(∑ d, (x d - y d)^2) / (2*s))

def pairing (s : ℝ) (x y : D → ℝ) (m n : D → ℕ) : ℝ :=
  ∏ d, wick s (x d) (y d) (m d) (n d)

/-- Positive joint kernel, allowing a different power at every sample point. -/
theorem polynomial_features (hs : 0 < s) (x : I → D → ℝ) (m : I → D → ℕ) :
    (Matrix.of fun i j =>
        kinetic s (x i) (x j) * pairing s (x i) (x j) (m i) (m j)).PosSemidef := by
  let v (i : I) := Real.exp (-(∑ d, (x i d)^2) / (2*s))
  have hp := prod_psd (fun d i j =>
      Real.exp (x i d * x j d / s) * wick s (x i d) (x j d) (m i d) (m j d))
    (fun d => wick_line hs (fun i => x i d) (fun i => m i d)) univ
  convert (outer_psd v).hadamard hp using 1
  ext i j
  simp only [Matrix.hadamard_apply, Matrix.of_apply, prod_mul_distrib, pairing, kinetic, v]
  rw [← Real.exp_sum, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
  congr 2
  have he : ∑ d, (x i d - x j d)^2 =
      (∑ d, (x i d)^2) + (∑ d, (x j d)^2) - 2 * ∑ d, x i d * x j d := by
    rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    ring
  rw [he, ← Finset.sum_div]
  ring

variable {A : Type*} [Fintype A]

def monomial (m : D → ℕ) (x : D → ℝ) : ℝ := ∏ d, x d ^ m d

def value (c : A → ℝ) (m : A → D → ℕ) (x : D → ℝ) : ℝ :=
  ∑ a, c a * monomial (m a) x

def contraction (s : ℝ) (c b : A → ℝ) (m : A → D → ℕ) (x y : D → ℝ) : ℝ :=
  ∑ a, ∑ r, c a * b r * pairing s x y (m a) (m r)

/-- Subtract the zero-order contribution from the polynomial pairing. -/
def remainder (s : ℝ) (c : A → ℝ) (m : A → D → ℕ) (x y : D → ℝ) : ℝ :=
  contraction s c c m x y - value c m x * value c m y

theorem contracted_features (hs : 0 < s) (x : I → D → ℝ)
    (m : A → D → ℕ) (b : I → A → ℝ) :
    (Matrix.of fun i j => kinetic s (x i) (x j) *
      contraction s (b i) (b j) m (x i) (x j)).PosSemidef := by
  classical
  let W := Matrix.of fun (i : I) (q : I × A) =>
    if i = q.1 then b i q.2 else (0:ℝ)
  have hp := polynomial_features hs (fun q : I × A => x q.1) (fun q => m q.2)
  convert hp.mul_mul_conjTranspose_same W using 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    W, Fintype.sum_prod_type, star_trivial, ite_mul, zero_mul, mul_ite, mul_zero,
    ← ite_sum_zero, Finset.sum_ite_eq, mem_univ, ite_true]
  simp only [contraction, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => ?_
  ring

@[simp] lemma wick_left (s x y : ℝ) (n : ℕ) :
    wick s x y 0 n = x ^ n := by rw [wick]

@[simp] lemma wick_right (s x y : ℝ) (n : ℕ) :
    wick s x y n 0 = y ^ n := by
  induction n with
  | zero => simp [wick]
  | succ n ih => simp [wick, ih, pow_succ, mul_comm]

@[simp] lemma pair_left (s : ℝ) (x y : D → ℝ) (m : D → ℕ) :
    pairing s x y 0 m = monomial m x := by simp [pairing, monomial]

@[simp] lemma pair_right (s : ℝ) (x y : D → ℝ) (m : D → ℕ) :
    pairing s x y m 0 = monomial m y := by simp [pairing, monomial]


private def extended (c : A → ℝ) (a b : ℝ) : Option A → ℝ
  | none => a
  | some j => b * c j

private def extendPower (m : A → D → ℕ) : Option A → D → ℕ
  | none => 0
  | some j => m j

private lemma contraction_extend (s : ℝ) (c : A → ℝ) (m : A → D → ℕ)
    (x y : D → ℝ) (a b d e : ℝ) :
    contraction s (extended c a b) (extended c d e) (extendPower m) x y =
        a*d + a*e*value c m x + b*d*value c m y + b*e*contraction s c c m x y := by
  have hz (z : D → ℝ) : monomial (0 : D → ℕ) z = 1 := by simp [monomial]
  simp only [contraction, value, Fintype.sum_option, extended, extendPower,
    pair_left, pair_right, hz, mul_one, sum_add_distrib, mul_sum, add_assoc]
  conv_rhs => rhs; rw [add_left_comm]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_))
  · refine sum_congr rfl fun i _ => ?_
    ring
  · refine sum_congr rfl fun i _ => ?_
    ring
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

private theorem two_features (hs : 0 < s) (x : I → D → ℝ) (m : A → D → ℕ)
    (c : A → ℝ) (u v : I → ℝ) :
    (Matrix.of fun i j => kinetic s (x i) (x j) *
        (u i * u j + (u i * v j - v i * u j) * (value c m (x i) - value c m (x j)) +
          v i * v j * (remainder s c m (x i) (x j) -
              (value c m (x i) - value c m (x j))^2))).PosSemidef := by
  have h := contracted_features hs x (extendPower m)
    (fun i => extended c (u i - v i * value c m (x i)) (v i))
  convert h using 1
  ext i j
  simp only [Matrix.of_apply, contraction_extend, remainder]
  ring

/-- The polynomial Gaussian difference inequality in positive kernel form. -/
theorem difference_psd (hs : 0 < s) (x : I → D → ℝ) (m : A → D → ℕ)
    (c : A → ℝ) :
    (Matrix.of fun i j => kinetic s (x i) (x j) *
        (remainder s c m (x i) (x j) -
          (value c m (x i) - value c m (x j))^2)).PosSemidef := by
  simpa using two_features hs x m c (fun _ => 0) (fun _ => 1)

/-- For any positive semidefinite closing weight the actual kinetic cost of
the squared increment is bounded by the Wick contraction. -/
theorem difference_bound (hs : 0 < s) (x : I → D → ℝ) (m : A → D → ℕ)
    (c : A → ℝ) {L : Matrix I I ℝ} (hL : L.PosSemidef) :
    (∑ i, ∑ j, L i j * kinetic s (x i) (x j) * (value c m (x i) - value c m (x j))^2)
      ≤ ∑ i, ∑ j, L i j * kinetic s (x i) (x j) * remainder s c m (x i) (x j) := by
  have hp := (hL.hadamard (difference_psd hs x m c)).dotProduct_mulVec_nonneg
    (fun _ => (1:ℝ))
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial, Matrix.hadamard_apply,
    Matrix.of_apply, mul_one, one_mul, ← mul_assoc, mul_sub, sum_sub_distrib] at hp
  exact sub_nonneg.mp hp


/-- A block completion for a real tilt. The sign indexes the two lists. -/
def blockEntry (s r : ℝ) (c : A → ℝ) (m : A → D → ℕ)
    (x y : D → ℝ) (i j : ℝ) : ℝ :=
  kinetic s x y * (1 + (i-j)/2 * (value c m x - value c m y) +
    i*j * (remainder s c m x y - (value c m x - value c m y)^2) + r)

theorem block_psd (hs : 0 < s) {r : ℝ} (hr : 0 ≤ r)
    (x : I → D → ℝ) (m : A → D → ℕ) (c : A → ℝ) (sign : I → ℝ) :
    (Matrix.of fun i j =>
      blockEntry s r c m (x i) (x j) (sign i) (sign j)).PosSemidef := by
  have a := two_features hs x m c (fun _ => 1) (fun i => -sign i/2)
  have b := two_features hs x m c (fun _ => 0) sign
  have d := two_features hs x m c (fun _ => 1) (fun _ => 0)
  convert (a.add (b.smul (show (0 : ℝ) ≤ 3/4 by norm_num))).add (d.smul hr) using 1
  ext i j
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, blockEntry]
  ring

theorem block_bounds {r : ℝ} (c : A → ℝ) (m : A → D → ℕ) (x y : D → ℝ)
    (h : |remainder s c m x y| ≤ r) (hv : |value c m x - value c m y| ≤ 1) :
    kinetic s x y * Real.exp (value c m x - value c m y) ≤
      blockEntry s r c m x y 1 (-1) ∧
    (∀ i : ℝ, i^2 = 1 →
        0 ≤ blockEntry s r c m x y i i ∧
        blockEntry s r c m x y i i ≤ kinetic s x y * (1+2*r)) := by
  have hk : 0 ≤ kinetic s x y := (Real.exp_pos _).le
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  constructor
  · apply mul_le_mul_of_nonneg_left _ hk
    have h₃ := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hv)).2
    linarith
  · intro i hi
    unfold blockEntry
    rw [← sq, hi]
    have h₃ : (value c m x - value c m y)^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) hv 2
    constructor
    · apply mul_nonneg hk
      linarith
    · apply mul_le_mul_of_nonneg_left _ hk
      linarith [sq_nonneg (value c m x - value c m y)]

def summand (s x y : ℝ) (m n k : ℕ) : ℝ :=
  m.choose k * (n.descFactorial k : ℝ) * s^k * x^(n-k) * y^(m-k)

private lemma summand_recur (s x y : ℝ) (m n k : ℕ) :
    summand s x y (m+1) n (k+1) = y * summand s x y m n (k+1)
        + s * n * summand s x y m (n-1) k := by
  cases n with
  | zero => simp [summand]
  | succ n =>
    unfold summand
    rw [Nat.choose_succ_succ, Nat.succ_descFactorial_succ]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
      Nat.succ_eq_add_one, pow_succ]
    by_cases h : k < m
    · have he : m - k = m - (k+1) + 1 := by omega
      rw [he, pow_succ]
      ring
    · rw [Nat.choose_eq_zero_of_lt (show m < k+1 by omega)]
      push_cast
      ring

theorem wick_expansion (s x y : ℝ) (m n : ℕ) :
    wick s x y m n = ∑ k ∈ range (m+1), summand s x y m n k := by
  induction m generalizing n with
  | zero => simp [wick, summand]
  | succ m ih =>
    rw [wick, ih, ih, sum_range_succ' _ (m+1)]
    simp only [summand_recur, sum_add_distrib, ← mul_sum]
    have hz : summand s x y m n (m+1) = 0 := by simp [summand]
    have h0 : summand s x y (m+1) n 0 = y * summand s x y m n 0 := by
      simp [summand, pow_succ]; ring
    have he : (∑ k ∈ range (m+1), summand s x y m n (k+1)) +
        summand s x y m n 0 = ∑ k ∈ range (m+1), summand s x y m n k := by
      rw [← sum_range_succ', sum_range_succ _ (m+1), hz, add_zero]
    rw [h0, ← he]
    ring

/-- A monomial after the indicated coordinate derivatives. -/
def partialPower (m k : D → ℕ) (x : D → ℝ) : ℝ :=
    ∏ d, (m d).descFactorial (k d) * (x d) ^ (m d - k d)

/-- Mixed partial of a polynomial, written directly in its power basis. -/
def partialValue (c : A → ℝ) (m : A → D → ℕ) (k : D → ℕ) (x : D → ℝ) : ℝ :=
    ∑ a, c a * partialPower (m a) k x

def weight (s : ℝ) (k : D → ℕ) : ℝ := ∏ d, s^(k d) / (k d).factorial

private theorem wick_weighted (s x y : ℝ) (m n K : ℕ) (h : m ≤ K) :
    wick s x y m n = ∑ k ∈ range (K+1),
      (s^k / k.factorial) * (m.descFactorial k * y^(m-k)) *
      (n.descFactorial k * x^(n-k)) := by
  rw [wick_expansion]
  have he : ∑ k ∈ range (m+1), summand s x y m n k =
      ∑ k ∈ range (K+1), summand s x y m n k := by
    refine sum_subset (range_mono (by omega)) ?_
    intro k hk hkm
    simp only [mem_range] at hkm
    simp [summand, Nat.choose_eq_zero_of_lt (show m < k by omega)]
  rw [he]
  refine sum_congr rfl fun k _ => ?_
  unfold summand
  rw [Nat.descFactorial_eq_factorial_mul_choose m, Nat.cast_mul]
  field_simp

open scoped Classical in
private theorem pairing_expansion (s : ℝ) (x y : D → ℝ)
    (m n : D → ℕ) (K : ℕ) (h : ∀ d, m d ≤ K) :
    pairing s x y m n =
      ∑ k ∈ Fintype.piFinset (fun _ : D => range (K+1)),
        weight s k * partialPower m k y * partialPower n k x := by
  classical
  unfold pairing
  simp_rw [fun d => wick_weighted s (x d) (y d) (m d) (n d) K (h d)]
  rw [Finset.prod_univ_sum]
  simp only [prod_mul_distrib, weight, partialPower]


open scoped Classical in
def orders (D : Type*) [Fintype D] (K : ℕ) : Finset (D → ℕ) :=
  (Fintype.piFinset (fun _ : D => range (K+1))).erase 0

/-- The Wick remainder is exactly the sum of the nonconstant derivative
terms with the reciprocal multi-factorial weights, in any number of variables. -/
theorem remainder_expansion (s : ℝ) (c : A → ℝ) (m : A → D → ℕ)
    (x y : D → ℝ) (K : ℕ) (h : ∀ a d, m a d ≤ K) :
    remainder s c m x y =
       ∑ k ∈ orders D K, weight s k * partialValue c m k x * partialValue c m k y := by
  classical
  let S := Fintype.piFinset (fun _ : D => range (K+1))
  have hz : (0 : D → ℕ) ∈ S := by simp [S, Fintype.mem_piFinset]
  unfold remainder orders
  rw [sum_erase_eq_sub hz]
  congr 1
  · unfold contraction
    simp_rw [fun a b => pairing_expansion s x y (m a) (m b) K (h a), Finset.mul_sum]
    conv_lhs =>
      arg 2
      ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => ?_
    unfold partialValue
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  · simp [weight, partialValue, partialPower, monomial, value]

theorem remainder_psd (hs : 0 < s) (x : I → D → ℝ) (m : A → D → ℕ)
    (c : A → ℝ) :
    (Matrix.of fun i j => remainder s c m (x i) (x j)).PosSemidef := by
  classical
  let K := univ.sup fun a => univ.sup (m a)
  have h (a : A) (d : D) : m a d ≤ K :=
    le_trans (le_sup (f := m a) (mem_univ d))
      (le_sup (f := fun i => univ.sup (m i)) (mem_univ a))
  have hp (k : D → ℕ) : 0 ≤ weight s k := by
    unfold weight
    apply Finset.prod_nonneg
    intro i hi
    positivity
  have hf (k : D → ℕ) := (outer_psd (fun i => partialValue c m k (x i))).smul (hp k)
  convert Matrix.posSemidef_sum (orders D K) (fun k _ => hf k) using 1
  ext i j
  rw [Matrix.of_apply, remainder_expansion s c m (x i) (x j) K h]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_assoc]

theorem remainder_abs_le (hs : 0 < s) (x y : D → ℝ) (m : A → D → ℕ) (c : A → ℝ)
    {r : ℝ} (hx : remainder s c m x x ≤ r) (hy : remainder s c m y y ≤ r) :
    |remainder s c m x y| ≤ r := by
  let z : Fin 2 → D → ℝ := ![x,y]
  have hp := remainder_psd hs z m c
  have hsym := Matrix.IsHermitian.apply hp.isHermitian 0 1
  have hplus := hp.dotProduct_mulVec_nonneg ![1,1]
  have hminus := hp.dotProduct_mulVec_nonneg ![1,-1]
  simp [z, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hsym hplus hminus
  exact abs_le.mpr ⟨by linarith, by linarith⟩



open MeasureTheory
open scoped ComplexOrder
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

private lemma ofReal_psd {M : Matrix I I ℝ} (hM : M.PosSemidef) :
    (Matrix.of fun i j => (M i j : ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    have h := hM.isHermitian.apply i j
    rw [star_trivial] at h
    simp [h]
  intro z
  have hr := hM.dotProduct_mulVec_nonneg (fun i => (z i).re)
  have hi := hM.dotProduct_mulVec_nonneg (fun i => (z i).im)
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial, Finset.mul_sum] at hr hi
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.of_apply, Finset.mul_sum,
    Complex.nonneg_iff, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    zero_mul, sub_zero, add_zero]
  constructor
  · convert add_nonneg hr hi using 1
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    ring
  · have hswap (i j : I) : M j i = M i j := by
      simpa using hM.isHermitian.apply i j
    simp only [neg_mul, ← sub_eq_add_neg, sum_sub_distrib]
    rw [eq_comm, sub_eq_zero, Finset.sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hswap j i]
    ring

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

omit [SecondCountableTopology X] in
private theorem integral_psd (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X × X → ℝ} (hf : Continuous f)
    (h : ∀ (n : ℕ) (x : Fin n → X), (Matrix.of fun i j => f (x i, x j)).PosSemidef) :
    0 ≤ ∫ p, f p ∂(μ.prod μ) := by
  let L : C(X × X, ℂ) := ⟨fun p => f p, Complex.continuous_ofReal.comp hf⟩
  have hg := kernelQuadratic_nonneg_of_gram μ L
      (fun n y => ofReal_psd (h n y)) 1
  rw [kernelQuadratic_apply, Complex.nonneg_iff] at hg
  simpa [L, integral_complex_ofReal] using hg.1

lemma continuous_value (c : A → ℝ) (m : A → D → ℕ) :
    Continuous (value c m) := by
  unfold value monomial
  exact continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_finsetProd _ fun d _ => (continuous_apply d).pow _)

lemma continuous_kinetic (s : ℝ) :
    Continuous (fun p : (D → ℝ) × (D → ℝ) => kinetic s p.1 p.2) := by
  unfold kinetic
  fun_prop

lemma continuous_remainder (s : ℝ) (c : A → ℝ) (m : A → D → ℕ) :
    Continuous (fun p : (D → ℝ) × (D → ℝ) => remainder s c m p.1 p.2) := by
  classical
  let K := univ.sup fun a => univ.sup (m a)
  have h (a : A) (d : D) : m a d ≤ K :=
    le_trans (le_sup (f := m a) (mem_univ d))
      (le_sup (f := fun i => univ.sup (m i)) (mem_univ a))
  simp_rw [fun p : (D → ℝ) × (D → ℝ) => remainder_expansion s c m p.1 p.2 K h]
  unfold partialValue partialPower
  fun_prop


/-- Integrated difference bound for arbitrary continuous positive semidefinite
closing kernels. No assumption on the size of the coefficients is made. -/
theorem integral_difference (μ : Measure X) [IsProbabilityMeasure μ] (hs : 0 < s)
    {x : X → D → ℝ} (hx : Continuous x) (m : A → D → ℕ) (c : A → ℝ)
    {L : X × X → ℝ} (hL : Continuous L)
    (hp : ∀ (n : ℕ) (u : Fin n → X), (Matrix.of fun i j => L (u i, u j)).PosSemidef) :
    (∫ p, L p * kinetic s (x p.1) (x p.2) *
        (value c m (x p.1) - value c m (x p.2))^2 ∂(μ.prod μ)) ≤
      ∫ p, L p * kinetic s (x p.1) (x p.2) *
        remainder s c m (x p.1) (x p.2) ∂(μ.prod μ) := by
  let W (p : X × X) := L p * kinetic s (x p.1) (x p.2)
  let F (p : X × X) := (value c m (x p.1) - value c m (x p.2))^2
  let R (p : X × X) := remainder s c m (x p.1) (x p.2)
  have hxx : Continuous (fun p : X × X => (x p.1, x p.2)) :=
    (hx.comp continuous_fst).prodMk (hx.comp continuous_snd)
  have hw : Continuous W := by
    dsimp only [W, kinetic]
    fun_prop
  have hf : Continuous F :=
    (((continuous_value c m).comp (hx.comp continuous_fst)).sub
      ((continuous_value c m).comp (hx.comp continuous_snd))).pow 2
  have hr : Continuous R := by
    exact (continuous_remainder s c m).comp
      (f := fun p : X × X => (x p.1, x p.2)) hxx
  change (∫ p, (W * F) p ∂(μ.prod μ)) ≤ ∫ p, (W * R) p ∂(μ.prod μ)
  rw [← sub_nonneg, ← integral_sub
    ((hw.mul hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hw.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  change 0 ≤ ∫ p, (W * R - W * F) p ∂(μ.prod μ)
  apply integral_psd μ ((hw.mul hr).sub (hw.mul hf))
  intro n u
  convert (hp n u).hadamard (difference_psd hs (x ∘ u) m c) using 1
  ext i j
  simp only [Matrix.of_apply, Matrix.hadamard_apply, Pi.mul_apply, Pi.sub_apply, W, F, R, Function.comp_apply]
  ring

lemma kinetic_symm (s : ℝ) (x y : D → ℝ) : kinetic s x y = kinetic s y x := by
  unfold kinetic
  have h (d : D) : (x d - y d)^2 = (y d - x d)^2 := by ring
  simp_rw [h]

private lemma rem_mid (hs : 0 < s) (x y : D → ℝ) (m : A → D → ℕ) (c : A → ℝ) :
    2 * remainder s c m x y ≤ remainder s c m x x + remainder s c m y y := by
  let z : Fin 2 → D → ℝ := ![x,y]
  have hp := remainder_psd hs z m c
  have hsym := Matrix.IsHermitian.apply hp.isHermitian 0 1
  have hminus := hp.dotProduct_mulVec_nonneg ![1,-1]
  simp [z, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hsym hminus
  linarith

/-- Charge transport costs at most the expected diagonal contraction in
one marginal. The two integrations are with the unnormalized joint law. -/
theorem integral_difference_marginal (μ : Measure X) [IsProbabilityMeasure μ]
    (hs : 0 < s) {x : X → D → ℝ} (hx : Continuous x) (m : A → D → ℕ) (c : A → ℝ)
    {L : X × X → ℝ} (hL : Continuous L) (h0 : ∀ p, 0 ≤ L p)
    (hp : ∀ (n : ℕ) (u : Fin n → X), (Matrix.of fun i j => L (u i, u j)).PosSemidef) :
    (∫ p, L p * kinetic s (x p.1) (x p.2) *
        (value c m (x p.1) - value c m (x p.2))^2 ∂(μ.prod μ)) ≤
      ∫ p, L p * kinetic s (x p.1) (x p.2) *
        remainder s c m (x p.1) (x p.1) ∂(μ.prod μ) := by
  apply (integral_difference μ hs hx m c hL hp).trans
  let W (p : X × X) := L p * kinetic s (x p.1) (x p.2)
  let R (p : X × X) := remainder s c m (x p.1) (x p.2)
  let B (p : X × X) := W p * R (p.1, p.1)
  have hxx : Continuous (fun p : X × X => (x p.1, x p.2)) :=
    (hx.comp continuous_fst).prodMk (hx.comp continuous_snd)
  have hw : Continuous W := by
    dsimp only [W, kinetic]
    fun_prop
  have hr : Continuous R := by
    exact (continuous_remainder s c m).comp
      (f := fun p : X × X => (x p.1, x p.2)) hxx
  have hb : Continuous B := hw.mul (hr.comp (continuous_fst.prodMk continuous_fst))
  have hw' (p : X × X) : W p.swap = W p := by
    have ha := (hp 2 ![p.1,p.2]).isHermitian.apply 0 1
    simp at ha
    change L (p.2, p.1) * kinetic s (x p.2) (x p.1) = _
    rw [ha, kinetic_symm s (x p.2) (x p.1)]
  have hi (f : X × X → ℝ) (hf : Continuous f) : Integrable f (μ.prod μ) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : (∫ p, 2 * (W p * R p) ∂(μ.prod μ)) ≤
      ∫ p, B p + B p.swap ∂(μ.prod μ) := by
    apply integral_mono (hi _ (continuous_const.mul (hw.mul hr)))
      (hi _ (hb.add (hb.comp continuous_swap)))
    intro p
    change 2 * (W p * R p) ≤ B p + B p.swap
    dsimp only [B]
    rw [hw']
    have hn : 0 ≤ W p := mul_nonneg (h0 p) (Real.exp_pos _).le
    have ha := mul_le_mul_of_nonneg_left (rem_mid hs (x p.1) (x p.2) m c) hn
    simp only [R, Prod.fst_swap]
    linarith
  rw [integral_const_mul, integral_add (hi _ hb)
    (hi (fun p => B p.swap) (hb.comp continuous_swap)),
    integral_prod_swap B] at hle
  change (∫ p, W p * R p ∂(μ.prod μ)) ≤ ∫ p, B p ∂(μ.prod μ)
  linarith


section Wilson
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer

variable {E : Type*} [Fintype E] {N : ℕ}

abbrev Coordinates (E : Type*) (N : ℕ) := E × Fin N × Fin N × Fin 2

/-- The unscaled real and imaginary entries, with the Frobenius metric. -/
def entry (u : E → SUN N) (d : Coordinates E N) : ℝ :=
  cPart d.2.2.2 ((u d.1).1 d.2.1 d.2.2.1)

omit [Fintype E] in
theorem continuous_entry : Continuous (entry (N := N) (E := E)) := by
  apply continuous_pi
  intro d
  exact (continuous_cPart _).comp ((continuous_apply d.2.2.1).comp
    ((continuous_apply d.2.1).comp ((continuous_apply d.1).subtype_val)))

private lemma entry_dot (u v : E → SUN N) :
    ∑ d, entry u d * entry v d = ∑ e, ((u e * (v e)⁻¹).1.trace).re := by
  simp only [entry, Fintype.sum_prod_type]
  exact sum_congr rfl fun e _ => (re_trace_mul_inv_eq_sum_cPart (u e) (v e)).symm

private lemma entry_norm (u : E → SUN N) :
    ∑ d, entry u d ^ 2 = (Fintype.card E : ℝ) * N := by
  simp_rw [sq]
  rw [entry_dot]
  simp

/-- Exact relation with the physical spatial-link kinetic energy in the
Wilson transfer convention, at every positive coupling. -/
theorem kinetic_wilson [NeZero N] {β : ℝ} (hb : 0 < β) (u v : E → SUN N) :
    kinetic (N/β) (entry u) (entry v) = Real.exp (-β * wilsonKernelEnergy u v) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hs : (∑ d, (entry u d - entry v d)^2) =
       (∑ d, entry u d ^ 2) + (∑ d, entry v d ^ 2) - 2 * ∑ d, entry u d * entry v d := by
    rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun _ _ => ?_
    ring
  unfold kinetic wilsonKernelEnergy
  rw [hs, entry_dot, entry_norm, entry_norm, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← sum_div]
  congr 1
  field_simp
  ring

/-- One-step Haar integral with the actual Wilson kinetic action and
an arbitrary nonnegative Gram closing kernel. The result applies
componentwise to polynomial spatial transporters. -/
theorem wilson_increment [NeZero N] {β : ℝ} (hb : 0 < β)
    (m : A → Coordinates E N → ℕ) (c : A → ℝ)
    {L : (E → SUN N) × (E → SUN N) → ℝ} (hL : Continuous L) (h0 : ∀ p, 0 ≤ L p)
    (hp : ∀ (n : ℕ) (u : Fin n → E → SUN N),
      (Matrix.of fun i j => L (u i, u j)).PosSemidef) :
    (∫ p, L p * Real.exp (-β * wilsonKernelEnergy p.1 p.2) *
        (value c m (entry p.1) - value c m (entry p.2))^2
        ∂((sunProductHaar N E).prod (sunProductHaar N E))) ≤
    ∫ p, L p * Real.exp (-β * wilsonKernelEnergy p.1 p.2) *
        remainder (N/β) c m (entry p.1) (entry p.1)
        ∂((sunProductHaar N E).prod (sunProductHaar N E)) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have h := integral_difference_marginal (sunProductHaar N E) (div_pos hn hb)
      continuous_entry m c hL h0 hp
  simp_rw [kinetic_wilson hb] at h
  exact h

end Wilson


/-! ## An unconditional plaquette bound for the Wilson law -/

section GaussianPlaquette
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
open Filter Topology MeasureTheory

/-- The coordinate specialization does not discard the sign of the
Gaussian polynomial remainder. -/
theorem coordinate_psd {J D : Type*} [Fintype J] [Fintype D]
    {s : ℝ} (hs : 0 < s) (x : J → D → ℝ) (d : D) :
    (Matrix.of fun i j => kinetic s (x i) (x j) *
      (s - (x i d - x j d)^2)).PosSemidef := by
  classical
  let m (_ : Unit) (e : D) := if d = e then 1 else (0:ℕ)
  let c (_ : Unit) := (1:ℝ)
  have hv (y : D → ℝ) : value c m y = y d := by
    simp only [value, c, monomial, Fintype.sum_unique, one_mul]
    rw [prod_eq_single d]
    · simp [m]
    · intro e _ he
      simp [m,he.symm]
    · simp
  have hc (y z : D → ℝ) : contraction s c c m y z = z d * y d + s := by
    simp only [contraction, c, Fintype.sum_unique, one_mul, pairing]
    rw [prod_eq_single d]
    · simp [m, wick]
    · intro b _ hb
      simp [m,hb.symm]
    · simp
  have hr (y z : D → ℝ) : remainder s c m y z = s := by
    rw [remainder, hc, hv, hv]
    ring
  simpa only [hr,hv] using difference_psd hs x m c

variable {M N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private lemma squared_chord (u v : SUN N) :
    (∑ a : Fin N × Fin N × Fin 2,
      (cPart a.2.2 (u.1 a.1 a.2.1) - cPart a.2.2 (v.1 a.1 a.2.1))^2) =
      2 * (N:ℝ) - 2 * ((u*v⁻¹).1.trace).re := by
  let f (g : SUN N) (a : Fin N × Fin N × Fin 2) := cPart a.2.2 (g.1 a.1 a.2.1)
  have ht (g h : SUN N) : ∑ a, f g a * f h a = ((g*h⁻¹).1.trace).re := by
    simp only [f, Fintype.sum_prod_type, re_trace_mul_inv_eq_sum_cPart]
  have hn (g : SUN N) : ∑ a, (f g a)^2 = (N:ℝ) := by
    simp_rw [sq]
    rw [ht]
    simp
  calc
    _ = (∑ a, (f u a)^2) + (∑ a, (f v a)^2) - 2 * ∑ a, f u a * f v a := by
      rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      unfold f
      ring
    _ = _ := by rw [hn,hn,ht]; ring

private theorem block_coordinates {B D J : Type*} [Fintype B] [Fintype D] [Fintype J]
    {s : ℝ} (hs : 0 < s) (x : J → D → ℝ) (d : B → D) :
    (Matrix.of fun i j => kinetic s (x i) (x j) *
      ((Fintype.card B : ℝ)*s - ∑ b, (x i (d b)-x j (d b))^2)).PosSemidef := by
  let K (b : B) : Matrix J J ℝ := Matrix.of fun i j =>
    kinetic s (x i) (x j) * (s - (x i (d b)-x j (d b))^2)
  have h : (∑ b, K b).PosSemidef :=
    Matrix.posSemidef_sum _ fun b _ => coordinate_psd hs x (d b)
  convert h using 1
  ext i j
  rw [Matrix.sum_apply]
  simp only [K,Matrix.of_apply]
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]

private lemma half_chord (s : ℝ) (u v : SUN N) :
    (1/2:ℝ)*((Fintype.card (Fin N × Fin N × Fin 2) : ℝ)*s -
      ∑ a : Fin N × Fin N × Fin 2, (cPart a.2.2 (u.1 a.1 a.2.1) -
        cPart a.2.2 (v.1 a.1 a.2.1))^2) =
      ((u*v⁻¹).1.trace).re - ((N:ℝ) - N^2*s) := by
  rw [squared_chord]
  simp only [Fintype.card_prod,Fintype.card_fin]
  push_cast
  ring

private lemma marked_link {E J : Type*} [Fintype E] [Fintype J]
    {s : ℝ} (hs : 0 < s) (x : J → E → SUN N) (e : E) :
    (Matrix.of fun i j => kinetic s (entry (x i)) (entry (x j)) *
       (((x i e * (x j e)⁻¹).1.trace).re - ((N:ℝ) - N^2*s))).PosSemidef := by
  have h := block_coordinates hs (fun i => entry (x i))
    (fun d : Fin N × Fin N × Fin 2 => (e,d))
  convert h.smul (by norm_num : (0:ℝ) ≤ 1/2) using 1
  ext i j
  rw [Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul,
    mul_left_comm, ← half_chord s (x i e) (x j e)]
  rfl

/-- Split at the two link reflection planes. In real integrals of
gauge invariant functions the independent crossing Haars drop out.
Only integrability of the original observable is required. -/
theorem integral_pair (h : L 0 = 2 * M) (hM : 2 ≤ M)
    {G : GaugeConfig N L → ℝ} (hi : Integrable G (configHaar N L))
    (hg : ∀ g U, G (gaugeTransform g U) = G U) :
    (∫ U, G U ∂configHaar N L) =
      ∫ x, G (pairLinkCfg h hM x.1 x.2)
        ∂((sunProductHaar N (LinkPosSub M L)).prod (sunProductHaar N (LinkPosSub M L))) := by
  let C := sunProductHaar N (CrossingSub M L)
  let B := sunProductHaar N (NonCrossingSub M L)
  let P := sunProductHaar N (LinkPosSub M L)
  let Q := sunProductHaar N (LinkNegSub M L)
  let cut := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => SUN N) (IsCrossingLink M)
  let side := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : NonCrossingSub M L => SUN N) (IsPosNonCrossing M)
  have hc : MeasurePreserving cut (configHaar N L) (C.prod B) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ => sunHaar N) (IsCrossingLink M)
  have hs : MeasurePreserving side B (P.prod Q) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ => sunHaar N) (IsPosNonCrossing M)
  have hf : Integrable (fun z => G (cut.symm z)) (C.prod B) :=
    hc.symm.integrable_comp_of_integrable hi
  rw [← hc.symm.integral_comp' G, integral_prod _ hf]
  have hn : IsProbabilityMeasure C := by unfold C sunProductHaar; infer_instance
  let T := (MeasurableEquiv.refl (LinkPosSub M L → SUN N)).prodCongr
    (posToNegLinkMeasurableEquiv N h hM)
  have hT : MeasurePreserving T (P.prod P) (P.prod Q) :=
    (MeasurePreserving.id P).prod (measurePreserving_posToNegLink N h hM)
  let J := fun z : (LinkPosSub M L → SUN N) × (LinkNegSub M L → SUN N) =>
    G (assembleLinkCfg (fun _ => 1) z.1 z.2)
  have hstep (b : CrossingSub M L → SUN N) :
      (∫ y, G (cut.symm (b,y)) ∂B) = ∫ z, J z ∂(P.prod Q) := by
    rw [← hs.symm.integral_comp' (fun y => G (cut.symm (b,y)))]
    let g := crossingGauge h hM b
    let p := leftRightMulPiEquiv (fun e : LinkPosSub M L => g e.1.1.1)
      (fun e => (g (shiftSite e.1.1.1 e.1.1.2))⁻¹)
    let q := leftRightMulPiEquiv (fun e : LinkNegSub M L => g e.1.1.1)
      (fun e => (g (shiftSite e.1.1.1 e.1.1.2))⁻¹)
    have hrot : MeasurePreserving (p.prodCongr q) (P.prod Q) (P.prod Q) :=
      (measurePreserving_leftRightMulPiEquiv _ _).prod
        (measurePreserving_leftRightMulPiEquiv _ _)
    rw [← hrot.integral_comp' J]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change G (assembleLinkCfg b z.1 z.2) = _
    rw [← hg g (assembleLinkCfg b z.1 z.2)]
    unfold g
    rw [gaugeTransform_crossingGauge_eq]
    rfl
  simp_rw [hstep]
  rw [integral_const, probReal_univ, one_smul, ← hT.integral_comp' J]
  rfl

private def across (h : L 0 = 2*M) (hM : 2 ≤ M)
    (u : LinkPosSub M L → SUN N) : CrossingPlaqSub M L → SUN N :=
  u ∘ crossPosLink h hM

/-- Gaussian form of the kinetic factor on precisely the two cuts.
It is immaterial here whether all spatial links are distinct. -/
private theorem split_weight [NeZero N] (h : L 0 = 2*M) (hM : 2 ≤ M)
    {β : ℝ} (hb : 0 < β) (u v : LinkPosSub M L → SUN N) :
    boltzmannWeight β (pairLinkCfg h hM u v) =
      Real.exp (-actionLinkPos h hM β u) * Real.exp (-actionLinkPos h hM β v) *
        kinetic (N/β) (entry (across h hM u)) (entry (across h hM v)) := by
  rw [kinetic_wilson hb, boltzmannWeight, wilsonAction_pairLinkCfg_split,
    ← Real.exp_add, ← Real.exp_add]
  have he := entry_dot (across h hM u) (across h hM v)
  change (∑ α, crossEntryFn h hM α u * crossEntryFn h hM α v) = _ at he
  rw [he, wilsonKernelEnergy, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← sum_div]
  congr 1
  ring

/-- A marked crossing plaquette in the genuine gauge integral.
In particular this is independent of the size of the transverse section. -/
theorem crossing_floor [NeZero N] (h : L 0 = 2*M) (hM : 2 ≤ M)
    {β : ℝ} (hb : 0 < β) (e : CrossingPlaqSub M L) :
    (N:ℝ) - N^2*(N/β) ≤
      wilsonExpectation N L β (fun U => (plaquetteHolonomy U e.1).1.trace.re) := by
  let b := (N:ℝ) - N^2*(N/β)
  let r (U : GaugeConfig N L) := (plaquetteHolonomy U e.1).1.trace.re
  let G (U : GaugeConfig N L) := (r U-b) * boltzmannWeight β U
  have hr : Continuous r :=
    Complex.continuous_re.comp (continuous_plaquetteHolonomy e.1).subtype_val.matrix_trace
  have hG : Continuous G := (hr.sub continuous_const).mul (continuous_boltzmannWeight β)
  have hgi : Integrable G (configHaar N L) :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg (g : Site4D L → SUN N) (U : GaugeConfig N L) : G (gaugeTransform g U) = G U := by
    simp only [G,r,boltzmannWeight,wilsonAction_gaugeTransform,trace_plaquetteHolonomy_gaugeTransform]
  have hn : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hpos : 0 ≤ ∫ U, G U ∂configHaar N L := by
    rw [integral_pair h hM hgi hg]
    apply integral_psd _ (hG.comp (continuous_pairLinkCfg h hM))
    intro n y
    have H := (outer_psd (fun i => Real.exp (-actionLinkPos h hM β (y i)))).hadamard
      (marked_link (div_pos hn hb) (across h hM ∘ y) e)
    convert H using 1
    ext i j
    simp only [Matrix.of_apply, Matrix.hadamard_apply, G, r, b,
      crossingPlaquette_trace_pairLinkCfg, split_weight h hM hb, Function.comp_apply]
    dsimp only [across, Function.comp_apply]
    ring
  have hi : Integrable (boltzmannWeight β) (configHaar N L) :=
    (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hrw : Integrable (fun U => r U * boltzmannWeight β U) (configHaar N L) :=
    (hr.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [G,sub_mul] at hpos
  rw [integral_sub hrw (hi.const_mul _), integral_const_mul] at hpos
  exact (le_div_iff₀ (partitionFunction_pos N L β)).mpr (sub_nonneg.mp hpos)

private theorem first_floor [NeZero N] {β : ℝ} (hb : 0 < β)
    (he : Even (L 0)) (h4 : 4 ≤ L 0) {ν : Fin 4} (hν : ν ≠ 0) (x : Site4D L) :
    (N:ℝ) - N^2*(N/β) ≤
      wilsonExpectation N L β (fun U => (rectangleHolonomy U x 0 ν 1 1).1.trace.re) := by
  obtain ⟨m,hm⟩ := he
  rw [← two_mul] at hm
  have hv := Fin.pos_of_ne_zero hν
  let e : CrossingPlaqSub m L := ⟨⟨(0,0,ν), hv⟩,rfl,Or.inl (by simp)⟩
  have ht := wilsonExpectation_rectangle_base (N := N) β
    (φ := fun z => z) continuous_id x 0 0 ν 1 1
  rw [ht]
  simp only [rectangleHolonomy_one_one _ _ hv]
  exact crossing_floor hm (by omega) hb e

/-- Normalized plaquette on any torus even in one in-plane direction,
with that period at least four. No thermodynamic or pressure hypothesis. -/
theorem plaquette_floor [NeZero N] {β : ℝ} (hb : 0 < β) {μ ν : Fin 4}
    (hμν : μ ≠ ν) (he : Even (L μ)) (h4 : 4 ≤ L μ) (x : Site4D L) :
    1 - (N:ℝ)^2 / β ≤ (wilsonExpectation N L β
      (fun U => (rectangleHolonomy U x μ ν 1 1).1.trace.re)) / N := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap μ 0
  have ht : spacetimePermDim σ L 0 = L μ := by simp [σ, spacetimePermDim]
  have hν : σ ν ≠ 0 := fun hh => hμν (σ.injective (by rw [hh]; exact Equiv.swap_apply_left μ 0))
  have hn : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  rw [le_div_iff₀ hn, ← wilsonExpectation_pullSpacetimePerm N σ L β]
  simp only [rectangleHolonomy_pullSpacetimePerm, σ, Equiv.swap_apply_left]
  rw [show (1 - (N:ℝ)^2 / β) * N = N - (N:ℝ)^2*(N/β) by ring]
  exact first_floor (L := spacetimePermDim σ L) hb (by rwa [ht]) (by rwa [ht]) hν _
end GaussianPlaquette
end WilsonScreening.Gaussian
