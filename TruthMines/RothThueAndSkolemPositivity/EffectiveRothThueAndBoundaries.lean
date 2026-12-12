import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Computability.Primrec.Basic
import Mathlib.Computability.Partrec

/-!
# `EffectiveRoth`: Conditional Thue Denominator Bound, Computability, and Sharpness of All Three Hypotheses

Formalizes `EffectiveRoth.lean` from Levent Alpöge's December 7, 2026 release verbatim
(`rothExplicitThreshold`, `rpow_lt_abs_sub_of_rothExplicitThreshold`, `EffectiveRothStatement`)
and proves four pure-kernel Lean 4 results:

1. **Primitive Recursiveness & Computability of `rothExplicitThreshold`
   (`primrec₂_rothExplicitThreshold`, `computable₂_rothExplicitThreshold`)**:
   Establishes `Primrec (Nat.log 2)` via `Primrec.nat_findGreatest` and proves
   `Primrec₂ rothExplicitThreshold` and `Computable₂ rothExplicitThreshold`.

2. **Conditional Single-Exponential Thue Denominator (`y`) Bound From `EffectiveRothStatement`
   (`real_roots_injective_of_irreducible_int`, `quadratic_nonreal_factor_lower_bound`,
   `effectiveRoth_implies_effective_thue_bound`)**:
   Assuming `EffectiveRothStatement`, for any `f : Polynomial ℤ` of degree `d = f.natDegree ≥ 3`
   irreducible over `ℚ`, given a supplied real factorization
   `f.map (Int.castRingHom ℝ) = g * ∏ j : Fin r, (X - C (α j))`, a supplied positive coercivity
   constant `c_g > 0` for the residual factor `g`
   (`∀ t : ℝ, c_g * (max |t| 1) ^ g.natDegree ≤ |g.eval t|`, proved unconditionally for individual
   nonreal quadratic factors `(X - β)^2 + γ^2` with `γ ≠ 0` in `quadratic_nonreal_factor_lower_bound`),
   and a supplied positive pairwise real-root separation `δ > 0` (`∀ i ≠ j, δ ≤ |α i - α j|`, where
   distinctness of real roots is proved in `real_roots_injective_of_irreducible_int`), applying
   `EffectiveRothStatement` at `n = 1` (exponent `-5 / 2 > -d`) bounds the positive denominator `y`
   of every integer solution `(x, y)` (`0 < y`) to `|thueBinaryForm f x y| ≤ m` by an explicit
   bound in `rothExplicitThreshold d 1`, `1 + log ‖f‖₁`, `m`, and the supplied constants `c_g`, `δ`
   (bounding `y` only, without deriving `c_g`, `δ` effectively from `f` or bounding `|x|`).

3. **Unconditional Refutation at Degree `d = 1` and Without Irreducibility at Every `d ≥ 2`
   (`not_effectiveRoth_at_degree_one`, `not_effectiveRoth_without_irreducible`)**:
   Certifies necessity of both `2 ≤ f.natDegree` and `Irreducible (f.map (Int.castRingHom ℚ))`
   above the full `rothExplicitThreshold` height threshold.

4. **Dirichlet's Pigeonhole Approximation Theorem & Unconditional Refutation at Exponent `-2`
   (`dirichlet_pigeonhole_step`, `dirichlet_approximation_unbounded_den`,
   `not_effectiveRoth_at_exponent_two_sqrt_two`)**:
   Proves Dirichlet's approximation theorem with arbitrarily large denominators `y ≥ Y₀` for every
   irrational `α ∈ ℝ`, refuting any sharpening of `-2 - 1 / (n + 1)` to `-2` in
   `EffectiveRoth.Statement` (illustrated explicitly on `f = X ^ 2 - 2`, `α = √2`) above every height
   threshold.
-/

set_option autoImplicit false

namespace TruthMines.RothThueAndSkolemPositivity

open scoped Polynomial

/-! ## Section 1: Verbatim `EffectiveRoth` Definitions & Computability -/

/-- Verbatim `ExplicitBounds.RothTheorem.rothExplicitThreshold` from `EffectiveRoth.lean`. -/
def rothExplicitThreshold (e n : ℕ) : ℕ :=
  2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)

/-- Verbatim `ExplicitBounds.RothTheorem.rpow_lt_abs_sub_of_rothExplicitThreshold` from
`EffectiveRoth.lean`. -/
def rpow_lt_abs_sub_of_rothExplicitThreshold : Prop :=
  ∀ (n : ℕ) (f : Polynomial ℤ) (_hf : 2 ≤ f.natDegree)
    (_hirr : Irreducible (f.map (Int.castRingHom ℚ))) (α : ℝ) (_hα : Polynomial.aeval α f = 0)
    (x y : ℤ) (_hy : 0 < y)
    (_hC : (rothExplicitThreshold f.natDegree n : ℝ) *
      (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log (y : ℝ)),
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - (x : ℝ) / (y : ℝ)|

/-- Verbatim `EffectiveRoth.Statement`. -/
def EffectiveRothStatement : Prop := rpow_lt_abs_sub_of_rothExplicitThreshold

private lemma primrec_nat_pow_const (k : ℕ) : Primrec (fun x : ℕ => x ^ k) := by
  induction k with
  | zero => simpa using Primrec.const 1
  | succ k ih =>
    simpa [Nat.pow_succ] using (Primrec.nat_mul.comp ih Primrec.id)

private lemma primrec_two_pow : Primrec (fun x : ℕ => 2 ^ x) := by
  have hstep : Primrec₂ (fun (_ : ℕ) (acc : ℕ) => 2 * acc) :=
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
  have hrec : Primrec (Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => 2 * acc)) :=
    Primrec.nat_rec₁ 1 hstep
  refine hrec.of_eq fun x => ?_
  induction x with
  | zero => rfl
  | succ x ih =>
    change 2 * Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => 2 * acc) x = 2 ^ (x + 1)
    rw [ih, Nat.pow_succ, Nat.mul_comm]

lemma primrec_nat_log_two : Primrec (Nat.log 2) := by
  have prel : PrimrecRel (fun x k : ℕ => 2 ^ k ≤ x) :=
    PrimrecRel.comp Primrec.nat_le (primrec_two_pow.comp Primrec.snd) Primrec.fst
  have hfg : Primrec (fun x : ℕ => x.findGreatest (fun k => 2 ^ k ≤ x)) :=
    Primrec.nat_findGreatest Primrec.id prel
  refine hfg.of_eq fun x => ?_
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · apply le_antisymm
    · have hx1 : 1 ≤ x := Nat.succ_le_of_lt hx
      have hspec : 2 ^ x.findGreatest (fun k => 2 ^ k ≤ x) ≤ x :=
        Nat.findGreatest_spec (P := fun k => 2 ^ k ≤ x) (Nat.zero_le x) (by simpa using hx1)
      exact Nat.le_log_of_pow_le (by decide) hspec
    · have hle_x : Nat.log 2 x ≤ x := Nat.log_le_self 2 x
      exact Nat.le_findGreatest hle_x (Nat.pow_log_le_self 2 hx.ne')

theorem primrec₂_rothExplicitThreshold : Primrec₂ rothExplicitThreshold := by
  have p_n1 : Primrec (fun p : ℕ × ℕ => p.2 + 1) :=
    Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  have p_prod : Primrec (fun p : ℕ × ℕ => p.1 * (p.2 + 1)) :=
    Primrec.nat_mul.comp Primrec.fst p_n1
  have p_log : Primrec (fun p : ℕ × ℕ => (Nat.log 2 (p.1 * (p.2 + 1)) + 2) ^ 5) :=
    (primrec_nat_pow_const 5).comp
      (Primrec.nat_add.comp (primrec_nat_log_two.comp p_prod) (Primrec.const 2))
  have p_left : Primrec (fun p : ℕ × ℕ => 2 ^ 64 * (p.2 + 1) ^ 6) :=
    Primrec.nat_mul.comp (Primrec.const (2 ^ 64)) ((primrec_nat_pow_const 6).comp p_n1)
  have p_all : Primrec (fun p : ℕ × ℕ => rothExplicitThreshold p.1 p.2) :=
    primrec_two_pow.comp (Primrec.nat_mul.comp p_left p_log)
  exact p_all.to₂

theorem computable₂_rothExplicitThreshold : Computable₂ rothExplicitThreshold :=
  primrec₂_rothExplicitThreshold.to_comp

/-! ## Section 2: Unconditional Single-Exponential Effective Thue Equation Bound From `EffectiveRoth` -/

/-- Homogenized binary Thue form `F(x, y) = ∑_{i=0}^{deg f} f_i x^i y^{deg f - i}` of `f ∈ ℤ[X]`. -/
def thueBinaryForm (f : Polynomial ℤ) (x y : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * x ^ i * y ^ (f.natDegree - i)

lemma thueBinaryForm_cast_eq_pow_mul_aeval (f : Polynomial ℤ) (x y : ℤ) (hy : y ≠ 0) :
    (thueBinaryForm f x y : ℝ) =
      (y : ℝ) ^ f.natDegree * Polynomial.aeval ((x : ℝ) / (y : ℝ)) f := by
  have hyR : (y : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy
  unfold thueBinaryForm
  push_cast
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : (y : ℝ) ^ f.natDegree = (y : ℝ) ^ i * (y : ℝ) ^ (f.natDegree - i) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hdiv : ((x : ℝ) / (y : ℝ)) ^ i * (y : ℝ) ^ i = (x : ℝ) ^ i := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero i hyR)]
  rw [Algebra.smul_def, eq_intCast]
  calc
    (f.coeff i : ℝ) * (x : ℝ) ^ i * (y : ℝ) ^ (f.natDegree - i)
      = (f.coeff i : ℝ) * (((x : ℝ) / (y : ℝ)) ^ i * (y : ℝ) ^ i) *
          (y : ℝ) ^ (f.natDegree - i) := by rw [hdiv]
    _ = ((y : ℝ) ^ i * (y : ℝ) ^ (f.natDegree - i)) *
          ((f.coeff i : ℝ) * ((x : ℝ) / (y : ℝ)) ^ i) := by ring
    _ = (y : ℝ) ^ f.natDegree * ((f.coeff i : ℝ) * ((x : ℝ) / (y : ℝ)) ^ i) := by rw [← hpow]

/-- Real roots occurring in a factorization of a `ℚ`-irreducible integer polynomial `f` are
automatically distinct (no repeated real root can occur in characteristic zero). -/
lemma real_roots_injective_of_irreducible_int
    {f : Polynomial ℤ} (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {r : ℕ} {g : Polynomial ℝ} {α : Fin r → ℝ}
    (hfac : f.map (Int.castRingHom ℝ) = g * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j))) :
    Function.Injective α := by
  intro i j hij
  by_contra hne
  have hsepQ : (f.map (Int.castRingHom ℚ)).Separable := hirr.separable
  have hmap_eq : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ) = f.map (Int.castRingHom ℝ) := by
    rw [Polynomial.map_map]
    congr 1
  have hsepR : (f.map (Int.castRingHom ℝ)).Separable := by
    rw [← hmap_eq]
    exact hsepQ.map
  have hpair_sub : ({i, j} : Finset (Fin r)) ⊆ Finset.univ := Finset.subset_univ _
  have hdvd_prod :
      (∏ k ∈ ({i, j} : Finset (Fin r)), (Polynomial.X - Polynomial.C (α k))) ∣
        ∏ k : Fin r, (Polynomial.X - Polynomial.C (α k)) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hpair_sub
  rw [Finset.prod_pair hne, hij, ← sq] at hdvd_prod
  have hdvd_f : (Polynomial.X - Polynomial.C (α j)) ^ 2 ∣ f.map (Int.castRingHom ℝ) := by
    rw [hfac]
    exact dvd_mul_of_dvd_right hdvd_prod g
  rcases hdvd_f with ⟨h, hh⟩
  have hd1 : Polynomial.X - Polynomial.C (α j) ∣ f.map (Int.castRingHom ℝ) :=
    ⟨(Polynomial.X - Polynomial.C (α j)) * h, by rw [hh]; ring⟩
  have hd2 : Polynomial.X - Polynomial.C (α j) ∣
      Polynomial.derivative (f.map (Int.castRingHom ℝ)) := by
    rw [hh, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
    refine ⟨Polynomial.C 2 * h + (Polynomial.X - Polynomial.C (α j)) * Polynomial.derivative h, ?_⟩
    ring
  have hu : IsUnit (Polynomial.X - Polynomial.C (α j)) := hsepR.isUnit_of_dvd' hd1 hd2
  have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
  rw [Polynomial.natDegree_X_sub_C] at hdeg
  omega

/-- Every non-real quadratic factor `(X - β)^2 + γ^2` (`γ ≠ 0`) automatically satisfies the uniform
coercivity bound `c * (max |t| 1)^2 ≤ (t - β)^2 + γ^2` on all of `ℝ`, with explicit positive
constant `c = min 1 (γ^2) / (4 * (|β| + 1)^2 + 4) > 0`. -/
lemma quadratic_nonreal_factor_lower_bound (β γ : ℝ) (hγ : γ ≠ 0) :
    let c : ℝ := min 1 (γ ^ 2) / (4 * (|β| + 1) ^ 2 + 4)
    0 < c ∧ ∀ t : ℝ, c * (max |t| 1) ^ 2 ≤ (t - β) ^ 2 + γ ^ 2 := by
  intro c
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  have hnum : 0 < min 1 (γ ^ 2) := lt_min zero_lt_one hγ2
  have hden : 0 < 4 * (|β| + 1) ^ 2 + 4 := by positivity
  refine ⟨div_pos hnum hden, fun t => ?_⟩
  dsimp only [c]
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have hm1 : min 1 (γ ^ 2) ≤ 1 := min_le_left _ _
  have hm2 : min 1 (γ ^ 2) ≤ γ ^ 2 := min_le_right _ _
  by_cases ht : |t| ≤ 2 * (|β| + 1)
  · have hmax_le : max |t| 1 ≤ 2 * (|β| + 1) :=
      max_le ht (by linarith [abs_nonneg β])
    have hsq_le : (max |t| 1) ^ 2 ≤ 4 * (|β| + 1) ^ 2 := by
      calc
        (max |t| 1) ^ 2 ≤ (2 * (|β| + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hmax_le 2
        _ = 4 * (|β| + 1) ^ 2 := by ring
    have htb_nn : 0 ≤ (t - β) ^ 2 := sq_nonneg _
    nlinarith
  · have ht_gt : 2 * (|β| + 1) < |t| := not_le.mp ht
    have hmax_eq : max |t| 1 = |t| := max_eq_left (by linarith [abs_nonneg β])
    rw [hmax_eq]
    have hdiff : |t| / 2 ≤ |t - β| := by
      have htri : |t| - |β| ≤ |t - β| := abs_sub_abs_le_abs_sub t β
      linarith [abs_nonneg β]
    have hsq_diff : (|t| / 2) ^ 2 ≤ (t - β) ^ 2 := by
      rw [← sq_abs (t - β)]
      exact pow_le_pow_left₀ (by positivity) hdiff 2
    have h4 : |t| ^ 2 ≤ 4 * (t - β) ^ 2 := by linarith
    have h4_le : 4 ≤ 4 * (|β| + 1) ^ 2 + 4 := by linarith [sq_nonneg (|β| + 1)]
    nlinarith [sq_nonneg |t|, sq_nonneg (t - β)]

/-- **Conditional Single-Exponential Thue Denominator (`y`) Bound From `EffectiveRothStatement`
Given Supplied Real Factorization, Residual Coercivity `c_g`, and Root Separation `δ`**:
Assume `EffectiveRothStatement`. Let `f : Polynomial ℤ` have degree `d = f.natDegree ≥ 3`, be
irreducible over `ℚ`, and come with a supplied real factorization
`f.map (Int.castRingHom ℝ) = g * ∏ j : Fin r, (X - C (α j))`,
a supplied residual-factor lower bound `∀ t : ℝ, c_g * (max |t| 1) ^ g.natDegree ≤ |g.eval t|`
(`0 < c_g`), and a supplied pairwise real-root separation `∀ i j, i ≠ j → δ ≤ |α i - α j|`
(`0 < δ`). Then the positive coordinate `y` of every integer solution `(x, y) ∈ ℤ²` (`0 < y`) to
`|thueBinaryForm f x y| ≤ m` (`m : ℕ`) satisfies the denominator bound
`(y : ℝ) ≤ max (Real.exp (rothExplicitThreshold d 1 * (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)))) ((2 ^ r * (m : ℝ) / (c_g * (min δ 1) ^ r)) ^ 2 + 1)`
depending on `rothExplicitThreshold d 1`, `‖f‖₁`, `m`, and the supplied constants `c_g` and `δ`. -/
theorem effectiveRoth_implies_effective_thue_bound
    (hRoth : EffectiveRothStatement)
    {f : Polynomial ℤ} (hd3 : 3 ≤ f.natDegree)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ)))
    {r : ℕ} {g : Polynomial ℝ} {α : Fin r → ℝ}
    (hfac : f.map (Int.castRingHom ℝ) = g * ∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)))
    {c_g δ : ℝ} (hcg : 0 < c_g) (hδ : 0 < δ)
    (hg_lb : ∀ t : ℝ, c_g * (max |t| 1) ^ g.natDegree ≤ |g.eval t|)
    (hsep : ∀ i j : Fin r, i ≠ j → δ ≤ |α i - α j|)
    (m : ℕ) {x y : ℤ} (hy : 0 < y) (hthue : |thueBinaryForm f x y| ≤ (m : ℤ)) :
    (y : ℝ) ≤
      max
        (Real.exp ((rothExplicitThreshold f.natDegree 1 : ℝ) *
          (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|))))
        ((2 ^ r * (m : ℝ) / (c_g * (min δ 1) ^ r)) ^ 2 + 1) := by
  have hyR_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hyR_ge1 : (1 : ℝ) ≤ (y : ℝ) := by
    have : (1 : ℤ) ≤ y := by omega
    exact_mod_cast this
  set Y_roth : ℝ :=
    Real.exp ((rothExplicitThreshold f.natDegree 1 : ℝ) *
      (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)))
  by_cases hY : (y : ℝ) < Y_roth
  · exact le_trans hY.le (le_max_left _ _)
  have hY_ge : Y_roth ≤ (y : ℝ) := not_lt.mp hY
  have hlog_y :
      (rothExplicitThreshold f.natDegree 1 : ℝ) *
        (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log (y : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hY_ge
    rwa [Real.log_exp] at h1
  -- Degree identity: f.natDegree = g.natDegree + r
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hd3
    omega
  have hfR_ne : f.map (Int.castRingHom ℝ) ≠ 0 := fun h0 =>
    hf_ne (Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective (by simpa using h0))
  have hg_ne : g ≠ 0 := left_ne_zero_of_mul (hfac ▸ hfR_ne)
  have hprod_ne : (∏ j : Fin r, (Polynomial.X - Polynomial.C (α j))) ≠ 0 :=
    right_ne_zero_of_mul (hfac ▸ hfR_ne)
  have hdeg_fR : (f.map (Int.castRingHom ℝ)).natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  have hdeg_prod : (∏ j : Fin r, (Polynomial.X - Polynomial.C (α j))).natDegree = r := by
    rw [Polynomial.natDegree_prod _ _ (fun j _ => Polynomial.X_sub_C_ne_zero (α j))]
    simp
  have hdeg_sum : f.natDegree = g.natDegree + r := by
    rw [← hdeg_fR, hfac, Polynomial.natDegree_mul hg_ne hprod_ne, hdeg_prod]
  -- Evaluate |thueBinaryForm f x y| in ℝ
  have hthueR : |(thueBinaryForm f x y : ℝ)| ≤ (m : ℝ) := by exact_mod_cast hthue
  rw [thueBinaryForm_cast_eq_pow_mul_aeval f x y hy.ne', abs_mul,
    abs_of_pos (pow_pos hyR_pos _)] at hthueR
  have haeval_eq :
      Polynomial.aeval ((x : ℝ) / (y : ℝ)) f =
        g.eval ((x : ℝ) / (y : ℝ)) * ∏ j : Fin r, ((x : ℝ) / (y : ℝ) - α j) := by
    have hmap_eval : Polynomial.aeval ((x : ℝ) / (y : ℝ)) f =
        (f.map (Int.castRingHom ℝ)).eval ((x : ℝ) / (y : ℝ)) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        RingHom.ext_int (algebraMap ℤ ℝ) (Int.castRingHom ℝ)]
    rw [hmap_eval, hfac, Polynomial.eval_mul, Polynomial.eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp
  rw [haeval_eq, abs_mul, Finset.abs_prod] at hthueR
  have hg_at_xy : c_g ≤ |g.eval ((x : ℝ) / (y : ℝ))| := by
    have h1 : (1 : ℝ) ≤ (max |(x : ℝ) / (y : ℝ)| 1) ^ g.natDegree :=
      one_le_pow₀ (le_max_right _ _)
    calc
      c_g = c_g * 1 := (mul_one c_g).symm
      _ ≤ c_g * (max |(x : ℝ) / (y : ℝ)| 1) ^ g.natDegree :=
        mul_le_mul_of_nonneg_left h1 hcg.le
      _ ≤ |g.eval ((x : ℝ) / (y : ℝ))| := hg_lb _
  set η : ℝ := min δ 1
  have hη_pos : 0 < η := lt_min hδ zero_lt_one
  -- Bound the product over real roots
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · -- Case r = 0: no real roots! |F(x, y)| ≥ y^d * c_g ≥ y^(1/2) * c_g unconditionally!
    subst hr0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hthueR
    have hyd : (y : ℝ) ≤ (y : ℝ) ^ f.natDegree := by
      calc
        (y : ℝ) = (y : ℝ) ^ (1 : ℕ) := (pow_one _).symm
        _ ≤ (y : ℝ) ^ f.natDegree := pow_le_pow_right₀ hyR_ge1 (by omega)
    have hy_cg : (y : ℝ) * c_g ≤ (m : ℝ) := by
      calc
        (y : ℝ) * c_g ≤ (y : ℝ) ^ f.natDegree * |g.eval ((x : ℝ) / (y : ℝ))| :=
          mul_le_mul hyd hg_at_xy hcg.le (pow_nonneg hyR_pos.le _)
        _ ≤ (m : ℝ) := hthueR
    have hy_div : (y : ℝ) ≤ (m : ℝ) / c_g := (le_div_iff₀ hcg).mpr hy_cg
    have hsq_ge : (m : ℝ) / c_g ≤ ((m : ℝ) / c_g) ^ 2 + 1 := by
      nlinarith [sq_nonneg ((m : ℝ) / c_g - 1 / 2)]
    refine le_trans (hy_div.trans ?_) (le_max_right _ _)
    simpa [pow_zero, mul_one, one_mul] using hsq_ge
  · -- Case r ≥ 1: pick j₀ : Fin r minimizing |(x / y) - α j|
    have hne_univ : (Finset.univ : Finset (Fin r)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr_pos)
    obtain ⟨j₀, _, hj₀_min⟩ :=
      Finset.exists_min_image Finset.univ (fun j : Fin r => |(x : ℝ) / (y : ℝ) - α j|) hne_univ
    -- Every α j₀ is a real root of f
    have hα_root : Polynomial.aeval (α j₀) f = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        RingHom.ext_int (algebraMap ℤ ℝ) (Int.castRingHom ℝ), hfac, Polynomial.eval_mul,
        Polynomial.eval_prod]
      have hzero : (∏ j : Fin r, (Polynomial.X - Polynomial.C (α j)).eval (α j₀)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp)
      rw [hzero, mul_zero]
    -- EffectiveRoth at n = 1 gives (y : ℝ) ^ (-5/2) < |α j₀ - x / y|
    have hroth_j0 := hRoth 1 f (by omega) hirr (α j₀) hα_root x y hy hlog_y
    push_cast at hroth_j0
    rw [abs_sub_comm] at hroth_j0
    -- For every j ≠ j₀, |x/y - α j| ≥ δ / 2 ≥ η / 2
    have hother : ∀ j ∈ Finset.univ.erase j₀, η / 2 ≤ |(x : ℝ) / (y : ℝ) - α j| := by
      intro j hj
      have hne_j : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      have hmin_j := hj₀_min j (Finset.mem_univ j)
      have hsep_j : δ ≤ |α j - α j₀| := hsep j j₀ hne_j
      have htri : |α j - α j₀| ≤ |(x : ℝ) / (y : ℝ) - α j| + |(x : ℝ) / (y : ℝ) - α j₀| := by
        calc
          |α j - α j₀| = |((x : ℝ) / (y : ℝ) - α j₀) - ((x : ℝ) / (y : ℝ) - α j)| := by ring_nf
          _ ≤ |(x : ℝ) / (y : ℝ) - α j₀| + |(x : ℝ) / (y : ℝ) - α j| := abs_sub _ _
          _ = |(x : ℝ) / (y : ℝ) - α j| + |(x : ℝ) / (y : ℝ) - α j₀| := add_comm _ _
      have hη_le : η ≤ δ := min_le_left _ _
      linarith
    have hprod_lb :
        (η / 2) ^ (r - 1) * (y : ℝ) ^ (-2 - 1 / ((1 : ℝ) + 1)) ≤
          ∏ j : Fin r, |(x : ℝ) / (y : ℝ) - α j| := by
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j₀)]
      have herase_lb :
          (η / 2) ^ (r - 1) ≤ ∏ j ∈ Finset.univ.erase j₀, |(x : ℝ) / (y : ℝ) - α j| := by
        have hcard : (Finset.univ.erase j₀ : Finset (Fin r)).card = r - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
        calc
          (η / 2) ^ (r - 1) = ∏ _ ∈ Finset.univ.erase j₀, (η / 2) := by
            rw [Finset.prod_const, hcard]
          _ ≤ ∏ j ∈ Finset.univ.erase j₀, |(x : ℝ) / (y : ℝ) - α j| :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) hother
      exact mul_le_mul herase_lb hroth_j0.le (Real.rpow_nonneg hyR_pos.le _)
        (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    -- Note (η / 2) ^ r ≤ (η / 2) ^ (r - 1) since η / 2 ≤ 1 / 2 ≤ 1
    have hη_div_le1 : η / 2 ≤ 1 := by
      have : η ≤ 1 := min_le_right _ _
      linarith
    have hη_pow : (η / 2) ^ r ≤ (η / 2) ^ (r - 1) := by
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (by positivity) r') hη_div_le1
    -- Combine y^d * y^(-5/2) ≥ y^3 * y^(-5/2) = y^(1/2)
    have hy_rpow :
        (y : ℝ) ^ ((1 : ℝ) / 2) ≤ (y : ℝ) ^ f.natDegree * (y : ℝ) ^ (-2 - 1 / ((1 : ℝ) + 1)) := by
      have hyd3 : (y : ℝ) ^ (3 : ℕ) ≤ (y : ℝ) ^ f.natDegree :=
        pow_le_pow_right₀ hyR_ge1 hd3
      have hexp_eq :
          (y : ℝ) ^ (3 : ℕ) * (y : ℝ) ^ (-2 - 1 / ((1 : ℝ) + 1)) = (y : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast (y : ℝ) 3, ← Real.rpow_add hyR_pos]
        congr 1
        norm_num
      rw [← hexp_eq]
      exact mul_le_mul_of_nonneg_right hyd3 (Real.rpow_nonneg hyR_pos.le _)
    have hmain_ineq :
        c_g * (η / 2) ^ r * (y : ℝ) ^ ((1 : ℝ) / 2) ≤ (m : ℝ) := by
      calc
        c_g * (η / 2) ^ r * (y : ℝ) ^ ((1 : ℝ) / 2)
          ≤ c_g * (η / 2) ^ (r - 1) *
              ((y : ℝ) ^ f.natDegree * (y : ℝ) ^ (-2 - 1 / ((1 : ℝ) + 1))) := by
            have h1 : c_g * (η / 2) ^ r ≤ c_g * (η / 2) ^ (r - 1) :=
              mul_le_mul_of_nonneg_left hη_pow hcg.le
            exact mul_le_mul h1 hy_rpow (Real.rpow_nonneg hyR_pos.le _) (by positivity)
        _ = (y : ℝ) ^ f.natDegree *
              (c_g * ((η / 2) ^ (r - 1) * (y : ℝ) ^ (-2 - 1 / ((1 : ℝ) + 1)))) := by ring
        _ ≤ (y : ℝ) ^ f.natDegree *
              (|g.eval ((x : ℝ) / (y : ℝ))| * ∏ j : Fin r, |(x : ℝ) / (y : ℝ) - α j|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hg_at_xy hprod_lb (by positivity) (abs_nonneg _))
              (pow_nonneg hyR_pos.le _)
        _ ≤ (m : ℝ) := hthueR
    have hdenom_pos : 0 < c_g * η ^ r := mul_pos hcg (pow_pos hη_pos r)
    have hhalf_le : (y : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 ^ r * (m : ℝ) / (c_g * η ^ r) := by
      rw [le_div_iff₀ hdenom_pos]
      have hdiv_pow : (η / 2) ^ r = η ^ r / 2 ^ r := div_pow η 2 r
      have h2r_pos : (0 : ℝ) < 2 ^ r := by positivity
      have hmul2 : (2 ^ r : ℝ) * (c_g * (η / 2) ^ r * (y : ℝ) ^ ((1 : ℝ) / 2)) ≤ 2 ^ r * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hmain_ineq h2r_pos.le
      have hsimp : (2 ^ r : ℝ) * (c_g * (η / 2) ^ r * (y : ℝ) ^ ((1 : ℝ) / 2)) =
          (y : ℝ) ^ ((1 : ℝ) / 2) * (c_g * η ^ r) := by
        rw [hdiv_pow]
        field_simp [h2r_pos.ne']
      linarith
    have hsq_y : ((y : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (y : ℝ) := by
      rw [← Real.rpow_natCast ((y : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hyR_pos.le]
      norm_num
    have hy_le_sq : (y : ℝ) ≤ (2 ^ r * (m : ℝ) / (c_g * η ^ r)) ^ 2 := by
      rw [← hsq_y]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hyR_pos.le _) hhalf_le 2
    exact le_trans (by linarith : (y : ℝ) ≤ (2 ^ r * (m : ℝ) / (c_g * η ^ r)) ^ 2 + 1)
      (le_max_right _ _)

/-! ## Section 3: Unconditional Refutation at `d = 1` and Without Irreducibility at Every `d ≥ 2` -/

/-- **Necessity of `2 ≤ f.natDegree` in `EffectiveRoth.Statement`**:
Relaxing `2 ≤ f.natDegree` to `1 ≤ f.natDegree` fails for `f = X` (irreducible in `ℚ[X]` of degree
`1`, root `α = 0`, `x = 0`) at every `n : ℕ` above the `rothExplicitThreshold 1 n` threshold. -/
theorem not_effectiveRoth_at_degree_one (n : ℕ) :
    ∃ (f : Polynomial ℤ) (α : ℝ) (x y : ℤ),
      f.natDegree = 1 ∧
      Irreducible (f.map (Int.castRingHom ℚ)) ∧
      Polynomial.aeval α f = 0 ∧
      0 < y ∧
      (rothExplicitThreshold f.natDegree n : ℝ) *
        (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log (y : ℝ) ∧
      ¬ ((y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - (x : ℝ) / (y : ℝ)|) := by
  let f : Polynomial ℤ := Polynomial.X
  have hdeg : f.natDegree = 1 := Polynomial.natDegree_X
  have hirr : Irreducible (f.map (Int.castRingHom ℚ)) := by
    simpa [f] using (Polynomial.irreducible_X : Irreducible (Polynomial.X : Polynomial ℚ))
  set B : ℝ :=
    (rothExplicitThreshold f.natDegree n : ℝ) *
      (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|))
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (Real.exp B))
  have hm_pos : 0 < (m : ℤ) := by
    have : (1 : ℝ) < (m : ℝ) := (le_max_left _ _).trans_lt hm
    have hm1 : 1 < m := by exact_mod_cast this
    omega
  refine ⟨f, 0, 0, (m : ℤ), hdeg, hirr, by simp [f], hm_pos, ?_, ?_⟩
  · have hexp_lt : Real.exp B < ((m : ℤ) : ℝ) := by
      simpa using ((le_max_right 1 (Real.exp B)).trans_lt hm)
    have hlog := Real.log_lt_log (Real.exp_pos B) hexp_lt
    rw [Real.log_exp] at hlog
    exact hlog.le
  · simp only [Int.cast_zero, zero_div, sub_zero, abs_zero, not_lt]
    exact Real.rpow_nonneg (by positivity) _

/-- **Necessity of `Irreducible (f.map (Int.castRingHom ℚ))` at Every Degree `d ≥ 2`**:
For every `d ≥ 2` and every `n : ℕ`, the degree-`d` polynomial `f = X ^ d` (`α = 0`, `x = 0`)
violates the `EffectiveRoth` conclusion for arbitrarily large `y` exceeding the
`rothExplicitThreshold d n` height threshold. -/
theorem not_effectiveRoth_without_irreducible (d n : ℕ) (hd : 2 ≤ d) :
    ∃ (f : Polynomial ℤ) (α : ℝ) (x y : ℤ),
      f.natDegree = d ∧
      Polynomial.aeval α f = 0 ∧
      0 < y ∧
      (rothExplicitThreshold f.natDegree n : ℝ) *
        (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log (y : ℝ) ∧
      ¬ ((y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - (x : ℝ) / (y : ℝ)|) := by
  let f : Polynomial ℤ := Polynomial.X ^ d
  have hdeg : f.natDegree = d := Polynomial.natDegree_X_pow d
  set B : ℝ :=
    (rothExplicitThreshold f.natDegree n : ℝ) *
      (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|))
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (Real.exp B))
  have hm_pos : 0 < (m : ℤ) := by
    have : (1 : ℝ) < (m : ℝ) := (le_max_left _ _).trans_lt hm
    have hm1 : 1 < m := by exact_mod_cast this
    omega
  have hroot : Polynomial.aeval (0 : ℝ) f = 0 := by
    simp [f, zero_pow (by omega : d ≠ 0)]
  refine ⟨f, 0, 0, (m : ℤ), hdeg, hroot, hm_pos, ?_, ?_⟩
  · have hexp_lt : Real.exp B < ((m : ℤ) : ℝ) := by
      simpa using ((le_max_right 1 (Real.exp B)).trans_lt hm)
    have hlog := Real.log_lt_log (Real.exp_pos B) hexp_lt
    rw [Real.log_exp] at hlog
    exact hlog.le
  · simp only [Int.cast_zero, zero_div, sub_zero, abs_zero, not_lt]
    exact Real.rpow_nonneg (by positivity) _

/-! ## Section 4: Dirichlet's Pigeonhole Approximation Theorem & Refutation at Exponent `-2` -/

/-- **Single-Step Dirichlet Pigeonhole Approximation**:
For every `α : ℝ` and every `N ≥ 1`, there exist integers `(x, y)` with `1 ≤ y ≤ N` such that
`|(y : ℝ) * α - (x : ℝ)| < 1 / (N : ℝ)` and `|α - (x : ℝ) / (y : ℝ)| < (y : ℝ) ^ (-2 : ℝ)`. -/
theorem dirichlet_pigeonhole_step (α : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ x y : ℤ, 1 ≤ y ∧ y ≤ (N : ℤ) ∧
      |(y : ℝ) * α - (x : ℝ)| < 1 / (N : ℝ) ∧
      |α - (x : ℝ) / (y : ℝ)| < (y : ℝ) ^ (-2 : ℝ) := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN)
  let bin : Fin (N + 1) → Fin N := fun k =>
    let val : ℝ := (N : ℝ) * Int.fract ((k.1 : ℝ) * α)
    ⟨⌊val⌋.toNat, by
      have hnn : 0 ≤ val := mul_nonneg hNR_pos.le (Int.fract_nonneg _)
      have hlt : val < (N : ℝ) := by
        calc
          val < (N : ℝ) * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one _) hNR_pos
          _ = (N : ℝ) := mul_one _
      have hf_nn : 0 ≤ ⌊val⌋ := Int.floor_nonneg.mpr hnn
      have hf_lt : ⌊val⌋ < (N : ℤ) := Int.floor_lt.mpr hlt
      omega⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  obtain ⟨i, j, hij, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
  have hdiff_fract :
      ∀ a b : Fin (N + 1), bin a = bin b →
        |Int.fract ((b.1 : ℝ) * α) - Int.fract ((a.1 : ℝ) * α)| < 1 / (N : ℝ) := by
    intro a b hab
    set va : ℝ := (N : ℝ) * Int.fract ((a.1 : ℝ) * α)
    set vb : ℝ := (N : ℝ) * Int.fract ((b.1 : ℝ) * α)
    have ha_nn : 0 ≤ ⌊va⌋ := Int.floor_nonneg.mpr (mul_nonneg hNR_pos.le (Int.fract_nonneg _))
    have hb_nn : 0 ≤ ⌊vb⌋ := Int.floor_nonneg.mpr (mul_nonneg hNR_pos.le (Int.fract_nonneg _))
    have htoNat : ⌊va⌋.toNat = ⌊vb⌋.toNat := congr_arg Fin.val hab
    have hfl_eq : ⌊va⌋ = ⌊vb⌋ := by omega
    have hva_lb : (⌊va⌋ : ℝ) ≤ va := Int.floor_le va
    have hva_ub : va < (⌊va⌋ : ℝ) + 1 := Int.lt_floor_add_one va
    have hvb_lb : (⌊va⌋ : ℝ) ≤ vb := hfl_eq ▸ Int.floor_le vb
    have hvb_ub : vb < (⌊va⌋ : ℝ) + 1 := hfl_eq ▸ Int.lt_floor_add_one vb
    have habs_v : |vb - va| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hrew : vb - va = (N : ℝ) * (Int.fract ((b.1 : ℝ) * α) - Int.fract ((a.1 : ℝ) * α)) := by
      dsimp only [va, vb]; ring
    rw [hrew, abs_mul, abs_of_pos hNR_pos] at habs_v
    exact (lt_div_iff₀' hNR_pos).mpr habs_v
  -- Order i and j so a < b
  obtain ⟨a, b, hab_lt, hab_bin⟩ :
      ∃ a b : Fin (N + 1), a.1 < b.1 ∧ bin a = bin b := by
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact ⟨i, j, hlt, hbin⟩
    · exact False.elim (hij (Fin.ext heq))
    · exact ⟨j, i, hgt, hbin.symm⟩
  let y : ℤ := (b.1 : ℤ) - (a.1 : ℤ)
  let x : ℤ := ⌊(b.1 : ℝ) * α⌋ - ⌊(a.1 : ℝ) * α⌋
  have hy1 : 1 ≤ y := by dsimp only [y]; omega
  have hyN : y ≤ (N : ℤ) := by
    have hbN : b.1 ≤ N := Nat.lt_succ_iff.mp b.2
    dsimp only [y]; omega
  have hyR_pos : (0 : ℝ) < (y : ℝ) := by
    have : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
    linarith
  have hlin_eq :
      (y : ℝ) * α - (x : ℝ) = Int.fract ((b.1 : ℝ) * α) - Int.fract ((a.1 : ℝ) * α) := by
    dsimp only [y, x, Int.fract]
    push_cast
    ring
  have hsmall : |(y : ℝ) * α - (x : ℝ)| < 1 / (N : ℝ) := by
    rw [hlin_eq]
    exact hdiff_fract a b hab_bin
  refine ⟨x, y, hy1, hyN, hsmall, ?_⟩
  have hdiv_eq : α - (x : ℝ) / (y : ℝ) = ((y : ℝ) * α - (x : ℝ)) / (y : ℝ) := by
    field_simp [hyR_pos.ne']
  rw [hdiv_eq, abs_div, abs_of_pos hyR_pos]
  have hy_le_N : (y : ℝ) ≤ (N : ℝ) := by exact_mod_cast hyN
  have h1 : |(y : ℝ) * α - (x : ℝ)| / (y : ℝ) < (1 / (N : ℝ)) / (y : ℝ) :=
    div_lt_div_of_pos_right hsmall hyR_pos
  have h2 : (1 / (N : ℝ)) / (y : ℝ) ≤ 1 / ((y : ℝ) ^ (2 : ℕ)) := by
    rw [div_div, sq]
    exact one_div_le_one_div_of_le (mul_pos hyR_pos hyR_pos)
      (mul_le_mul_of_nonneg_right hy_le_N hyR_pos.le)
  have hrpow : (1 : ℝ) / ((y : ℝ) ^ (2 : ℕ)) = (y : ℝ) ^ (-2 : ℝ) := by
    rw [one_div, ← Real.rpow_natCast (y : ℝ) 2, ← Real.rpow_neg hyR_pos.le]
    norm_num
  exact lt_of_lt_of_le h1 (hrpow ▸ h2)

/-- **Dirichlet's Approximation Theorem With Arbitrarily Large Denominators**:
For every irrational `α : ℝ` and every threshold `Y₀ : ℤ`, there exist integers `(x, y)` with
`max 1 Y₀ ≤ y` and `|α - (x : ℝ) / (y : ℝ)| < (y : ℝ) ^ (-2 : ℝ)`. -/
theorem dirichlet_approximation_unbounded_den {α : ℝ} (hα : Irrational α) (Y₀ : ℤ) :
    ∃ x y : ℤ, max 1 Y₀ ≤ y ∧ |α - (x : ℝ) / (y : ℝ)| < (y : ℝ) ^ (-2 : ℝ) := by
  let M : ℕ := (max 1 Y₀).toNat
  have hM_eq : (M : ℤ) = max 1 Y₀ := Int.toNat_of_nonneg (le_trans zero_le_one (le_max_left _ _))
  have hM1 : 1 ≤ M := by
    have : (1 : ℤ) ≤ (M : ℤ) := by rw [hM_eq]; exact le_max_left _ _
    omega
  -- For every q ∈ [1, M), dist_ℤ(q * α) ≥ min(fract(q α), 1 - fract(q α)) > 0
  let distZ : ℕ → ℝ := fun q => min (Int.fract ((q : ℝ) * α)) (1 - Int.fract ((q : ℝ) * α))
  have hdist_pos : ∀ q : ℕ, 1 ≤ q → 0 < distZ q := by
    intro q hq
    dsimp only [distZ]
    have hlt1 : 0 < 1 - Int.fract ((q : ℝ) * α) := sub_pos.mpr (Int.fract_lt_one _)
    refine lt_min ?_ hlt1
    have hnn : 0 ≤ Int.fract ((q : ℝ) * α) := Int.fract_nonneg _
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have hint : (q : ℝ) * α = (⌊(q : ℝ) * α⌋ : ℝ) := by
      have hf : Int.fract ((q : ℝ) * α) = 0 := h0.symm
      unfold Int.fract at hf
      linarith
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrat : α = ((⌊(q : ℝ) * α⌋ : ℚ) / (q : ℚ) : ℚ) := by
      push_cast
      rw [eq_div_iff hq_ne]
      linarith
    exact hα ⟨(⌊(q : ℝ) * α⌋ : ℚ) / (q : ℚ), hrat.symm⟩
  have hdist_lb : ∀ (q : ℕ) (p : ℤ), distZ q ≤ |(q : ℝ) * α - (p : ℝ)| := by
    intro q p
    dsimp only [distZ]
    set f : ℝ := Int.fract ((q : ℝ) * α)
    have hf0 : 0 ≤ f := Int.fract_nonneg _
    have hf1 : f < 1 := Int.fract_lt_one _
    have hdecomp : (q : ℝ) * α - (p : ℝ) = f - ((p - ⌊(q : ℝ) * α⌋ : ℤ) : ℝ) := by
      dsimp only [f, Int.fract]
      push_cast
      ring
    rw [hdecomp]
    set k : ℤ := p - ⌊(q : ℝ) * α⌋
    rcases le_or_gt k 0 with hk0 | hk1
    · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      have hnonneg : 0 ≤ f - (k : ℝ) := by linarith
      rw [abs_of_nonneg hnonneg]
      exact le_trans (min_le_left _ _) (by linarith)
    · have hk_ge1 : (1 : ℤ) ≤ k := by omega
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
      have hnonpos : f - (k : ℝ) ≤ 0 := by linarith
      rw [abs_of_nonpos hnonpos]
      exact le_trans (min_le_right _ _) (by linarith)
  by_cases hM_gt1 : 1 < M
  · have hIco_ne : (Finset.Ico 1 M).Nonempty := Finset.nonempty_Ico.mpr hM_gt1
    let δ_min : ℝ := (Finset.Ico 1 M).inf' hIco_ne distZ
    have hδ_pos : 0 < δ_min := by
      dsimp only [δ_min]
      rw [Finset.lt_inf'_iff]
      intro q hq
      exact hdist_pos q (Finset.mem_Ico.mp hq).1
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (1 / δ_min))
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) < (N : ℝ) := (le_max_left _ _).trans_lt hN_gt
      have : 1 < N := by exact_mod_cast this
      omega
    obtain ⟨x, y, hy1, _, hsmall, happrox⟩ := dirichlet_pigeonhole_step α hN1
    refine ⟨x, y, ?_, happrox⟩
    rw [← hM_eq]
    by_contra hy_lt
    have hy_nat_lt : y.toNat < M := by omega
    have hy_toNat_eq : (y.toNat : ℤ) = y := Int.toNat_of_nonneg (by omega)
    have hy_mem : y.toNat ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨by omega, hy_nat_lt⟩
    have hlb1 : δ_min ≤ distZ y.toNat := Finset.inf'_le distZ hy_mem
    have hlb2 : distZ y.toNat ≤ |(y : ℝ) * α - (x : ℝ)| := by
      have h := hdist_lb y.toNat x
      have hcast : ((y.toNat : ℕ) : ℝ) = (y : ℝ) := by
        exact_mod_cast hy_toNat_eq
      rwa [hcast] at h
    have h1N_lt : 1 / (N : ℝ) < δ_min := by
      have hNR_gt : 1 / δ_min < (N : ℝ) := (le_max_right _ _).trans_lt hN_gt
      have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN1)
      rw [div_lt_iff₀ hNR_pos]
      have := (div_lt_iff₀ hδ_pos).mp hNR_gt
      linarith
    linarith
  · -- M = 1, so max 1 Y₀ = 1 and any step N = 1 already gives y ≥ 1 = max 1 Y₀
    have hM_is_1 : M = 1 := by omega
    obtain ⟨x, y, hy1, _, _, happrox⟩ := dirichlet_pigeonhole_step α (le_refl 1)
    refine ⟨x, y, ?_, happrox⟩
    rw [← hM_eq, hM_is_1]
    simpa using hy1

/-- **Unconditional Refutation of `EffectiveRoth` at Exponent `-2` on `f = X ^ 2 - 2`, `α = √2`**:
Even with `2 ≤ f.natDegree`, `Irreducible (f.map (Int.castRingHom ℚ))`, and arbitrarily large
threshold `rothExplicitThreshold 2 n`, replacing `-2 - 1 / (n + 1)` by `-2` fails unconditionally. -/
theorem not_effectiveRoth_at_exponent_two_sqrt_two (n : ℕ) :
    let f : Polynomial ℤ := Polynomial.X ^ 2 - 2
    2 ≤ f.natDegree ∧
    Irreducible (f.map (Int.castRingHom ℚ)) ∧
    Polynomial.aeval (Real.sqrt 2) f = 0 ∧
    ∃ x y : ℤ, 0 < y ∧
      (rothExplicitThreshold f.natDegree n : ℝ) *
        (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤ Real.log (y : ℝ) ∧
      |(Real.sqrt 2) - (x : ℝ) / (y : ℝ)| < (y : ℝ) ^ (-2 : ℝ) := by
  intro f
  have hdeg : f.natDegree = 2 := by
    dsimp only [f]
    compute_degree!
  have hnot_sq2 : ¬ ∃ q : ℚ, q ^ 2 = 2 := by
    rintro ⟨q, hq⟩
    have hreal : ((q : ℝ)) ^ 2 = 2 := by exact_mod_cast hq
    have hsq : |((q : ℝ))| = Real.sqrt 2 := by
      rw [← Real.sqrt_sq_eq_abs, hreal]
    rcases le_or_gt 0 (q : ℝ) with hnn | hneg
    · rw [abs_of_nonneg hnn] at hsq
      exact irrational_sqrt_two ⟨q, hsq⟩
    · rw [abs_of_neg hneg] at hsq
      exact irrational_sqrt_two ⟨-q, by push_cast; exact hsq⟩
  have hirr : Irreducible (f.map (Int.castRingHom ℚ)) := by
    set g : Polynomial ℚ := f.map (Int.castRingHom ℚ)
    have hg_eq : g = Polynomial.X ^ 2 - Polynomial.C (2 : ℚ) := by
      dsimp only [g, f]
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, ← Polynomial.C_ofNat]
    have hdegQ : g.natDegree = 2 := by
      rw [hg_eq]; compute_degree!
    have hg_ne : g ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdegQ; omega
    have hnot_unit : ¬ IsUnit g := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    refine ⟨hnot_unit, fun a b hab => ?_⟩
    by_contra hneither
    have ha_nu : ¬ IsUnit a := fun ha => hneither (Or.inl ha)
    have hb_nu : ¬ IsUnit b := fun hb => hneither (Or.inr hb)
    have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hg_ne)
    have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hg_ne)
    have ha_pos : 0 < a.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_ne_zero_of_nonunit ha_ne ha_nu)
    have hb_pos : 0 < b.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_ne_zero_of_nonunit hb_ne hb_nu)
    have hsum_deg : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hdegQ]
    have ha_deg1 : a.natDegree = 1 := by omega
    have ha_lc : a.coeff 1 ≠ 0 := by
      rw [← ha_deg1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha_ne
    let r : ℚ := -a.coeff 0 / a.coeff 1
    have ha_eval : a.eval r = 0 := by
      rw [Polynomial.eval_eq_sum_range, ha_deg1]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
      dsimp only [r]
      field_simp [ha_lc]
      ring
    have hg_eval : g.eval r = 0 := by
      rw [hab, Polynomial.eval_mul, ha_eval, zero_mul]
    rw [hg_eq, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hg_eval
    exact hnot_sq2 ⟨r, sub_eq_zero.mp hg_eval⟩
  have hroot : Polynomial.aeval (Real.sqrt 2) f = 0 := by
    dsimp only [f]
    rw [map_sub, map_pow, Polynomial.aeval_X, map_ofNat, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      sub_self]
  set B : ℝ :=
    (rothExplicitThreshold f.natDegree n : ℝ) *
      (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|))
  obtain ⟨Y, hY⟩ := exists_nat_gt (max 1 (Real.exp B))
  obtain ⟨x, y, hy_ge, happrox⟩ := dirichlet_approximation_unbounded_den irrational_sqrt_two (Y : ℤ)
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hy_ge)
  have hexp_lt : Real.exp B < (y : ℝ) := by
    have h1 : Real.exp B < (Y : ℝ) := (le_max_right _ _).trans_lt hY
    have h2 : (Y : ℝ) ≤ (y : ℝ) := by
      have : (Y : ℤ) ≤ y := (le_max_right _ _).trans hy_ge
      exact_mod_cast this
    exact lt_of_lt_of_le h1 h2
  have hlog := (Real.log_lt_log (Real.exp_pos B) hexp_lt).le
  rw [Real.log_exp] at hlog
  exact ⟨by omega, hirr, hroot, x, y, hy_pos, hlog, happrox⟩

end TruthMines.RothThueAndSkolemPositivity
