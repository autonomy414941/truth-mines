-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.MonogenicLocalGoodOrder4
public import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticDedekind
public import TruthMines.Core.NumberTheory.Arith.Prime.Summable

/-! # Absolute local tail estimates for the global fixed-order zeta series

At the genuinely maximal places the positive-index masses are bounded
by a constant times the true prime norm to the negative real part.
The actual finitely many conductor corrections are treated separately. -/

@[expose] public noncomputable section
set_option autoImplicit false

open NumberField Polynomial Filter
open scoped Classical BigOperators Polynomial Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory

namespace TruthMines.Results.GL4BeyondEndoscopy

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)]

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "N" => Module.finrank ℚ E₀

/-- The actual Dirichlet-series variable at a rational prime. -/
def localYunVariable4 (v : FinPlace ℚ) (s : ℂ) : ℂ :=
  (v.asIdeal.absNorm : ℂ)^(-s)

theorem localYunVariable4_ne_zero (v : FinPlace ℚ) (s : ℂ) :
    localYunVariable4 v s ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr
    (rationalLocalAbsNorm_prime4 v).ne_zero))

theorem localYunVariable4_norm (v : FinPlace ℚ) (s : ℂ) :
    ‖localYunVariable4 v s‖ = (v.asIdeal.absNorm : ℝ)^(-s.re) := by
  unfold localYunVariable4
  rw [Complex.norm_natCast_cpow_of_pos (rationalLocalAbsNorm_prime4 v).pos,Complex.neg_re]

theorem localYunVariable4_norm_lt_one (v : FinPlace ℚ) {s : ℂ} (hs : 0 < s.re) :
    ‖localYunVariable4 v s‖ < 1 := by
  rw [localYunVariable4_norm]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (rationalLocalAbsNorm_prime4 v).one_lt)
    (neg_lt_zero.mpr hs)

theorem localYunVariable4_norm_le_half (v : FinPlace ℚ) {s : ℂ} (hs : 1 < s.re) :
    ‖localYunVariable4 v s‖ ≤ 1/2 := by
  rw [localYunVariable4_norm]
  have hq : (2 : ℝ) ≤ v.asIdeal.absNorm := by
    exact_mod_cast (rationalLocalAbsNorm_prime4 v).two_le
  calc
    _ ≤ (2 : ℝ)^(-s.re) := Real.rpow_le_rpow_of_nonpos (by norm_num) hq (by linarith)
    _ ≤ (2 : ℝ)^(-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by rw [Real.rpow_neg_one]; norm_num

def localYunDirichletTerm4 (v : FinPlace ℚ) (s : ℂ) (k : ℕ) : ℂ :=
  (localOrderIdealIndexCount4 P v k : ℂ)*localYunVariable4 v s^k

omit [Fact (Irreducible (Polynomial.map (algebraMap ℤ ℚ) P))] [NumberField E₀] in
theorem localOrderIdealIndexCount4_zero (v : FinPlace ℚ) :
    localOrderIdealIndexCount4 P v 0 = 1 := by
  unfold localOrderIdealIndexCount4
  rw [pow_zero]
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨⊤,by simp⟩,?_⟩
  intro I
  apply Subtype.ext
  let : Subsingleton (AdjoinRoot (monogenicLocalIntegralPoly4 P v) ⧸ I.val) :=
    (Nat.card_eq_one_iff_unique.mp I.property).1
  exact (Ideal.eq_top_iff_one _).mpr
    (Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _))

omit [Fact (Irreducible (Polynomial.map (algebraMap ℤ ℚ) P))] [NumberField E₀] in
theorem localYunDirichletTerm4_zero (v : FinPlace ℚ) (s : ℂ) :
    localYunDirichletTerm4 P v s 0 = 1 := by
  simp [localYunDirichletTerm4,localOrderIdealIndexCount4_zero]

theorem localYunDirichletTerm4_summable (hP : P.Monic) (v : FinPlace ℚ)
    {s : ℂ} (hs : 0 < s.re) :
    Summable (localYunDirichletTerm4 P v s) :=
  (localOrderIdealIndexCount4_euler P v hP _ (localYunVariable4_ne_zero v s)
    (localYunVariable4_norm_lt_one v hs)).1

theorem localYunDirichletTerm4_euler (hP : P.Monic) (v : FinPlace ℚ)
    {s : ℂ} (hs : 0 < s.re) :
    localOrderEulerDenominator4 P v (localYunVariable4 v s) *
      (∑' k,localYunDirichletTerm4 P v s k) =
        (localOrderEulerNumerator4 P v hP).eval (localYunVariable4 v s) :=
  (localOrderIdealIndexCount4_euler P v hP _ (localYunVariable4_ne_zero v s)
    (localYunVariable4_norm_lt_one v hs)).2

/-- The local denominator is nonzero in this region. -/
theorem localYunEulerDenominator4_ne_zero (v : FinPlace ℚ) {s : ℂ} (hs : 0 < s.re) :
    localOrderEulerDenominator4 P v (localYunVariable4 v s) ≠ 0 := by
  unfold localOrderEulerDenominator4
  apply Finset.prod_ne_zero_iff.mpr
  intro w _
  have hn : ‖localYunVariable4 v s^(localProductInertiaDegree4 P v w)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (localYunVariable4_norm_lt_one v hs)
      (localProductInertiaDegree4_pos P v w).ne'
  intro h
  rw [(sub_eq_zero.mp h).symm,norm_one] at hn
  exact (lt_irrefl _) hn

/-- There are no more actual primes above v than the true extension
degree. -/
theorem localMonogenicAbove_card_le4 (v : FinPlace ℚ) :
    Fintype.card (Place.Above (algebraMap ℚ E₀) v.place) ≤ N := by
  calc
    _ = ∑ _ : Place.Above (algebraMap ℚ E₀) v.place, (1 : ℕ) := by simp
    _ ≤ ∑ w : Place.Above (algebraMap ℚ E₀) v.place, w.val.relDeg (algebraMap ℚ E₀) :=
      Finset.sum_le_sum (fun w _ => Nat.succ_le_of_lt (Place.relDeg_pos (algebraMap ℚ E₀) w.val))
    _ = _ := Place.sum_relDeg ℚ E₀ v.place

/-- Uniform bound for the absolute positive-index mass at every place
where the actual conductor numerator equals one. -/
theorem localYunDirichletTail4_le (hP : P.Monic) (v : FinPlace ℚ)
    {s : ℂ} (hs : 1 < s.re) (hgood : localOrderEulerNumerator4 P v hP = 1) :
    (∑' k : ℕ, ‖localYunDirichletTerm4 P v s (k+1)‖) ≤
      (2 : ℝ)^N*(N : ℝ)*‖localYunVariable4 v s‖ := by
  let x := ‖localYunVariable4 v s‖
  let W := Place.Above (algebraMap ℚ E₀) v.place
  let f := localProductInertiaDegree4 P v
  let d : ℝ := ∏ w : W, (1-x^(f w))
  let a (k : ℕ) : ℝ := (localOrderIdealIndexCount4 P v k : ℝ)*x^k
  have hx0 : 0 < x := norm_pos_iff.mpr (localYunVariable4_ne_zero v s)
  have hx : x ≤ 1/2 := localYunVariable4_norm_le_half v hs
  have hx1 : x < 1 := hx.trans_lt (by norm_num)
  have hae (k : ℕ) : ‖localYunDirichletTerm4 P v s k‖ = a k := by
    simp [localYunDirichletTerm4,a,x,norm_pow]
  have ha : Summable a :=
    (localYunDirichletTerm4_summable P hP v (zero_lt_one.trans hs)).norm.congr hae
  have hsum := (localOrderIdealIndexCount4_euler P v hP (x : ℂ)
    (Complex.ofReal_ne_zero.mpr hx0.ne') (by simpa [abs_of_pos hx0] using hx1)).2
  rw [hgood,Polynomial.eval_one] at hsum
  have hdSum : d*(∑' k, a k) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_tsum,Complex.ofReal_one]
    simpa [d,a,localOrderEulerDenominator4,Complex.ofReal_prod] using hsum
  let T := ∑' k : ℕ, a (k+1)
  have ht0 : 0 ≤ T := tsum_nonneg fun k => by dsimp [a]; positivity
  have he : (∑' k, a k) = 1+T := by
    rw [ha.tsum_eq_zero_add]
    simp [a,T,localOrderIdealIndexCount4_zero]
  rw [he,mul_add,mul_one] at hdSum
  have hdt : d*T = 1-d := by linarith
  have hdlow : (1-x)^N ≤ d := by
    calc
      _ ≤ (1-x)^(Fintype.card W) :=
        pow_le_pow_of_le_one (by linarith) (by linarith) (localMonogenicAbove_card_le4 P v)
      _ = ∏ _ : W, (1-x) := by simp
      _ ≤ d := by
        apply Finset.prod_le_prod₀ (fun _ _ => by linarith)
        intro w _
        apply sub_le_sub_left
        exact (pow_le_pow_of_le_one hx0.le hx1.le
          (localProductInertiaDegree4_pos P v w)).trans_eq (pow_one _)
  have hdb : (1/2 : ℝ)^N ≤ d :=
    (pow_le_pow_left₀ (by norm_num) (by linarith) _).trans hdlow
  have hbern : 1-(N : ℝ)*x ≤ (1-x)^N := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -x) (by linarith) N
  have htd : (1/2 : ℝ)^N*T ≤ (N : ℝ)*x := by
    refine (mul_le_mul_of_nonneg_right hdb ht0).trans ?_
    rw [hdt]
    linarith [hbern.trans hdlow]
  have hmult : (2 : ℝ)^N*(1/2 : ℝ)^N = 1 := by rw [←mul_pow]; norm_num
  simp_rw [hae]
  change T ≤ _
  calc
    T = (2 : ℝ)^N*((1/2 : ℝ)^N*T) := by rw [←mul_assoc,hmult,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left htd (by positivity)
    _ = _ := by ring

/-- The sum of all local positive-index masses is finite for the fixed
actual monogenic order. Finite conductor places are harmless, and the
cofinite maximal-order places satisfy the uniform prime-norm bound. -/
theorem localYunDirichletTail4_summable (hP : P.Monic) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun v : FinPlace ℚ => ∑' k : ℕ, ‖localYunDirichletTerm4 P v s (k+1)‖) := by
  have hmaj : Summable (fun v : FinPlace ℚ => (2 : ℝ)^N*(N : ℝ)*‖localYunVariable4 v s‖) := by
    simp_rw [localYunVariable4_norm]
    exact (FinPlace.summable_absNorm ℚ hs).mul_left _
  refine hmaj.of_norm_bounded_eventually ?_
  filter_upwards [monogenicLocalOrderEulerNumerator4_cofinite_eq_one P hP] with v hv
  rw [Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  exact localYunDirichletTail4_le P hP v hs hv

end TruthMines.Results.GL4BeyondEndoscopy
