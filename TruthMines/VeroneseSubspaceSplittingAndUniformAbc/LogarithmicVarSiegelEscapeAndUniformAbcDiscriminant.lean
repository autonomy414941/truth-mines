import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import TruthMines.NumberFieldSubexponentialAbc.MinkowskiShellAndGenerators
import TruthMines.VeroneseSubspaceSplittingAndUniformAbc.VeroneseRationalRootHeightAndBaseFieldAttainment

/-!
# Logarithmic-Variable `ℚ`-Siegel Auxiliary Escape and Sharp Discriminant Weight in Uniform `abc`

This module resolves the two complementary structural phenomena connecting `EffectiveRoth.lean`,
`EffectiveSubspace.lean`, and `AbcInequalityFields.lean` beyond single-point Veronese reductions:

1. **Logarithmic-Variable (`m ≥ (4 / (3 ε²)) log (2 d)`) `ℚ`-Siegel Auxiliary Index Escape
   (`symmetric_exp_le_exp_4_div_3_sq`, `card_subHalfSimplex_le_exp`,
   `exists_logarithmic_var_int_auxiliary_jet_vanishing`)**:
   Whereas `VeroneseSubspaceSplittingObstruction.lean` proved that every single-point Veronese
   reduction to `EffectiveSubspaceStatement` reaching exponent `2 + ε` forces
   `[SplittingField(minpoly ℚ α) : ℚ] ∣ [K : ℚ]` (up to `d!`), evaluating a multi-point integer
   auxiliary polynomial `c : (Fin m → Fin D) → ℤ` directly over `ℚ` (`[ℚ : ℚ] = 1`, zero splitting
   field) concentrates index weight near `m (D - 1) / 2`. We prove without calculus that
   `(exp z + exp (-z)) / 2 ≤ exp ((4 / 3) z²)` for `|z| ≤ 1`, deduce
   `#(subHalfSimplex m D ε) ≤ D^m * exp (-(3 / 4) ε² m)` for `0 ≤ ε ≤ 3 / 4`, and prove via
   explicit integer box pigeonhole over `ℤ` that as soon as `(4 / (3 ε²)) log (2 d) ≤ m`
   (`m = O(ε⁻² log d)`, logarithmic in `d = deg f`), there exists a nonzero integer polynomial
   `c : (Fin m → Fin D) → ℤ` vanishing on all Hasse derivatives `multiHasseEval c α I = 0` for
   `I ∈ subHalfSimplex m D ε` with explicit coefficient bound
   `|c J| ≤ 2 * D^m * (2 * ‖f‖₁)^(m * D)` (`log ‖c‖_∞` purely logarithmic in `d`, matching the
   polylogarithmic-in-`d` scaling `(log₂(d(n + 1)) + 2)^5` of `rothExplicitThreshold`).

2. **All-Degree Discriminant-Weight `1` Sharpness, Degree-Uniform `EffectiveSubspace`-to-Weak-`abc`
   Bridge, and `ℙ¹` Three-Fiber Riemann–Hurwitz Slope Barrier
   (`irreducible_dyadic2UnitDiscriminantPoly`, `not_degree_uniform_abc_without_full_discriminant_weight`,
   `effectiveSubspace_implies_degree_uniform_linear_weak_abc`,
   `polynomial_p1_3fiber_riemann_hurwitz_barrier`)**:
   - Proves over `ℚ` that for every degree `d ≥ 2` and every `k` with `2^k ≥ d + 1`, the monic
     polynomial `P_{d, k}(X) = X (X - 2^k)^{d - 1} - 1` is irreducible, and its root field
     `F_{d, k}` (`[F_{d, k} : ℚ] = d`) carries the two-unit element `z_{d, k} = θ / 2^k` satisfying
     simultaneously `logarithmicRadical z_{d, k} ≤ log 2`, `k log 2 ≤ absoluteLogHeight z_{d, k}`,
     and `log |discr(F_{d, k})| / d ≤ log ((d + 1)(2^k + 1))`. Consequently, for **every** `d ≥ 2`,
     **every** radical multiplier `C_rad : ℝ`, **every** discriminant weight `κ_disc < 1` (in
     particular `κ_disc = 0`), and **every** additive constant `C_add : ℝ`, the degree-uniform
     bound `absoluteLogHeight x ≤ C_rad * logarithmicRadical x + κ_disc * (log |discr F| / d) + C_add`
     fails on `(F_{d, k}, z_{d, k})` (certifying `inf κ_disc = 1` in `AlpogeSharpAbcInequalityAt d ε C`
     and refuting `AlpogeSharpAbcInequalityAt d ε C` for all `d ≥ 2` and `ε < 0`).
   - Proves conditionally on `EffectiveSubspaceStatement` the class-number-free, regulator-free
     degree-uniform linear weak `abc` inequality across all number fields `F` of degree `d ≥ 1`,
     and proves the characteristic-zero polynomial three-fiber Riemann–Hurwitz bound
     `deg B + 1 ≤ #(roots(B) ∪ roots(B - 1))` showing why no polynomial self-map `x ↦ B(x)` of `ℙ¹`
     can self-improve a weak-`abc` slope `κ ≥ 2`.
-/

set_option autoImplicit false

namespace TruthMines.VeroneseSubspaceSplittingAndUniformAbc

open scoped Classical Finset BigOperators NumberField Matrix Polynomial
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.MultiCenterPadeDeterminantBarriers

/-! ## Section 1: Logarithmic-Variable `ℚ`-Siegel Auxiliary Polynomial Concentration & Escape -/

/-- Sub-half-index simplex `{I : Fin m → Fin D | ∑_r I_r ≤ m (D - 1) / 2 - ε m D}`. -/
noncomputable def subHalfSimplex (m D : ℕ) (ε : ℝ) : Finset (Fin m → Fin D) :=
  Finset.univ.filter fun I : Fin m → Fin D =>
    (∑ r : Fin m, ((I r : ℕ) : ℝ)) ≤
      (m : ℝ) * ((D : ℝ) - 1) / 2 - ε * (m : ℝ) * (D : ℝ)

/-- Multivariate Hasse derivative evaluation of an integer coefficient array
`c : (Fin m → Fin D) → ℤ` at the diagonal point `(α, ..., α) ∈ ℝ^m`. -/
noncomputable def multiHasseEval {m D : ℕ} (c : (Fin m → Fin D) → ℤ) (α : ℝ)
    (I : Fin m → Fin D) : ℝ :=
  ∑ J : Fin m → Fin D,
    (c J : ℝ) *
      (∏ r : Fin m, (Nat.choose (J r : ℕ) (I r : ℕ) : ℝ)) *
      α ^ (∑ r : Fin m, ((J r : ℕ) - (I r : ℕ)))

/-- Calculus-free symmetric exponential concentration inequality: for every `z ∈ [-1, 1]`,
`(exp z + exp (-z)) / 2 ≤ exp ((4 / 3) * z ^ 2)`. -/
theorem symmetric_exp_le_exp_4_div_3_sq {z : ℝ} (hz : |z| ≤ 1) :
    (Real.exp z + Real.exp (-z)) / 2 ≤ Real.exp ((4 / 3) * z ^ 2) := by
  have hz_le : -1 ≤ z ∧ z ≤ 1 := abs_le.mp hz
  have hz2_le1 : z ^ 2 ≤ 1 := by nlinarith
  have h1_sub : 0 < 1 - z / 2 := by linarith
  have h1_add : 0 < 1 + z / 2 := by linarith
  have hexp_pos_z : Real.exp z ≤ 1 / (1 - z / 2) ^ 2 := by
    have h1 : 1 - z / 2 ≤ Real.exp (-z / 2) := by
      have h := Real.add_one_le_exp (-z / 2)
      linarith
    have hmul : (1 - z / 2) * Real.exp (z / 2) ≤ 1 := by
      calc
        (1 - z / 2) * Real.exp (z / 2)
          ≤ Real.exp (-z / 2) * Real.exp (z / 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by
            rw [← Real.exp_add]
            have h0 : -z / 2 + z / 2 = 0 := by ring
            rw [h0, Real.exp_zero]
    have hhalf : Real.exp (z / 2) ≤ 1 / (1 - z / 2) :=
      (le_div_iff₀' h1_sub).mpr hmul
    have hsq := pow_le_pow_left₀ (Real.exp_pos _).le hhalf 2
    have hexp_sq : (Real.exp (z / 2)) ^ 2 = Real.exp z := by
      rw [← Real.exp_nat_mul]; ring_nf
    rwa [hexp_sq, one_div, inv_pow, ← one_div] at hsq
  have hexp_neg_z : Real.exp (-z) ≤ 1 / (1 + z / 2) ^ 2 := by
    have h1 : 1 + z / 2 ≤ Real.exp (z / 2) := by
      have h := Real.add_one_le_exp (z / 2)
      linarith
    have hmul : (1 + z / 2) * Real.exp (-z / 2) ≤ 1 := by
      calc
        (1 + z / 2) * Real.exp (-z / 2)
          ≤ Real.exp (z / 2) * Real.exp (-z / 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 1 := by
            rw [← Real.exp_add]
            have h0 : z / 2 + -z / 2 = 0 := by ring
            rw [h0, Real.exp_zero]
    have hhalf : Real.exp (-z / 2) ≤ 1 / (1 + z / 2) :=
      (le_div_iff₀' h1_add).mpr hmul
    have hsq := pow_le_pow_left₀ (Real.exp_pos _).le hhalf 2
    have hexp_sq : (Real.exp (-z / 2)) ^ 2 = Real.exp (-z) := by
      rw [← Real.exp_nat_mul]; ring_nf
    rwa [hexp_sq, one_div, inv_pow, ← one_div] at hsq
  have hrat :
      (1 / (1 - z / 2) ^ 2 + 1 / (1 + z / 2) ^ 2) / 2 ≤ 1 + (4 / 3) * z ^ 2 := by
    have hden_pos : 0 < (1 - z / 2) ^ 2 * (1 + z / 2) ^ 2 := by positivity
    have hcomb :
        (1 / (1 - z / 2) ^ 2 + 1 / (1 + z / 2) ^ 2) / 2 =
          (1 + z ^ 2 / 4) / ((1 - z / 2) ^ 2 * (1 + z / 2) ^ 2) := by
      rw [eq_div_iff hden_pos.ne']
      have h1 :
          (1 / (1 - z / 2) ^ 2) * ((1 - z / 2) ^ 2 * (1 + z / 2) ^ 2) = (1 + z / 2) ^ 2 := by
        rw [← mul_assoc, one_div_mul_cancel (pow_ne_zero 2 h1_sub.ne'), one_mul]
      have h2 :
          (1 / (1 + z / 2) ^ 2) * ((1 - z / 2) ^ 2 * (1 + z / 2) ^ 2) = (1 - z / 2) ^ 2 := by
        rw [mul_comm ((1 - z / 2) ^ 2), ← mul_assoc,
          one_div_mul_cancel (pow_ne_zero 2 h1_add.ne'), one_mul]
      calc
        (1 / (1 - z / 2) ^ 2 + 1 / (1 + z / 2) ^ 2) / 2 *
            ((1 - z / 2) ^ 2 * (1 + z / 2) ^ 2)
          = ((1 / (1 - z / 2) ^ 2) * ((1 - z / 2) ^ 2 * (1 + z / 2) ^ 2) +
              (1 / (1 + z / 2) ^ 2) * ((1 - z / 2) ^ 2 * (1 + z / 2) ^ 2)) / 2 := by ring
        _ = ((1 + z / 2) ^ 2 + (1 - z / 2) ^ 2) / 2 := by rw [h1, h2]
        _ = 1 + z ^ 2 / 4 := by ring
    rw [hcomb, div_le_iff₀ hden_pos]
    have hdiff :
        (1 + (4 / 3) * z ^ 2) * ((1 - z / 2) ^ 2 * (1 + z / 2) ^ 2) - (1 + z ^ 2 / 4) =
          (z ^ 2 / 48) * (21 * (1 - z ^ 2) + 4 * (1 - z ^ 2) ^ 2 + 3) := by
      ring
    have hnn : 0 ≤ (z ^ 2 / 48) * (21 * (1 - z ^ 2) + 4 * (1 - z ^ 2) ^ 2 + 3) := by
      have : 0 ≤ 1 - z ^ 2 := by linarith
      positivity
    linarith
  have h1_le_exp : 1 + (4 / 3) * z ^ 2 ≤ Real.exp ((4 / 3) * z ^ 2) := by
    have h := Real.add_one_le_exp ((4 / 3) * z ^ 2)
    linarith
  linarith

private lemma sum_prod_fin_fun_eq_pow {D : ℕ} (m : ℕ) (g : Fin D → ℝ) :
    (∑ I : Fin m → Fin D, ∏ r : Fin m, g (I r)) = (∑ j : Fin D, g j) ^ m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ', ← ih]
    -- Split Fin (m + 1) → Fin D via Fin.consEquiv
    let e : (Fin D × (Fin m → Fin D)) ≃ (Fin (m + 1) → Fin D) :=
      Fin.consEquiv (fun _ => Fin D)
    rw [← Equiv.sum_comp e]
    dsimp only [e]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Fin.prod_univ_succ]
    simp

/-- **Exponential Sub-Half-Simplex Cardinality Bound**:
For every `m : ℕ`, `D ≥ 1`, and `0 ≤ ε ≤ 3 / 4`,
`((subHalfSimplex m D ε).card : ℝ) ≤ D^m * exp (-(3 / 4) * ε^2 * m)`. -/
theorem card_subHalfSimplex_le_exp (m : ℕ) {D : ℕ} (hD : 1 ≤ D)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 3 / 4) :
    ((subHalfSimplex m D ε).card : ℝ) ≤
      (D : ℝ) ^ m * Real.exp (-(3 / 4) * ε ^ 2 * (m : ℝ)) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hD)
  set t : ℝ := (3 / 4) * ε
  have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
  have ht_le1 : t ≤ 1 := by dsimp only [t]; linarith
  let z (j : ℕ) : ℝ := t * ((2 * (j : ℝ) - ((D : ℝ) - 1)) / (D : ℝ))
  -- 1D moment bound: ∑_{j < D} exp (-z j) ≤ D * exp ((4 / 3) * t ^ 2)
  have h1D :
      (∑ j : Fin D, Real.exp (-z (j : ℕ))) ≤ (D : ℝ) * Real.exp ((4 / 3) * t ^ 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => Real.exp (-z j))]
    have hrefl :
        ∑ j ∈ Finset.range D, Real.exp (-z j) =
          ∑ j ∈ Finset.range D, Real.exp (z j) := by
      conv_lhs => rw [← Finset.sum_range_reflect (fun j => Real.exp (-z j)) D]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < D := Finset.mem_range.mp hj
      have hcast : ((D - 1 - j : ℕ) : ℝ) = (D : ℝ) - 1 - (j : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hD]
        push_cast; rfl
      congr 1
      dsimp only [z]
      rw [hcast]
      ring
    have havg :
        ∑ j ∈ Finset.range D, Real.exp (-z j) =
          ∑ j ∈ Finset.range D, (Real.exp (z j) + Real.exp (-z j)) / 2 := by
      have h2 :
          2 * ∑ j ∈ Finset.range D, Real.exp (-z j) =
            ∑ j ∈ Finset.range D, (Real.exp (z j) + Real.exp (-z j)) := by
        rw [Finset.sum_add_distrib, ← hrefl]
        ring
      rw [← Finset.sum_div]
      linarith
    rw [havg]
    calc
      ∑ j ∈ Finset.range D, (Real.exp (z j) + Real.exp (-z j)) / 2
        ≤ ∑ _j ∈ Finset.range D, Real.exp ((4 / 3) * t ^ 2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_lt : j < D := Finset.mem_range.mp hj
          have hj_le : (j : ℝ) ≤ (D : ℝ) - 1 := by
            have : j ≤ D - 1 := by omega
            have hc : (j : ℝ) ≤ ((D - 1 : ℕ) : ℝ) := by exact_mod_cast this
            rwa [Nat.cast_sub hD, Nat.cast_one] at hc
          have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          have habs_num : |2 * (j : ℝ) - ((D : ℝ) - 1)| ≤ (D : ℝ) := by
            rw [abs_le]
            constructor <;> linarith
          have habs_div : |(2 * (j : ℝ) - ((D : ℝ) - 1)) / (D : ℝ)| ≤ 1 := by
            rw [abs_div, abs_of_pos hD_pos, div_le_one hD_pos]
            exact habs_num
          have habs_z : |z j| ≤ t := by
            dsimp only [z]
            rw [abs_mul, abs_of_nonneg ht_nn]
            exact mul_le_of_le_one_right ht_nn habs_div
          refine (symmetric_exp_le_exp_4_div_3_sq (habs_z.trans ht_le1)).trans ?_
          apply Real.exp_le_exp.mpr
          have hsq : (z j) ^ 2 ≤ t ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg ht_nn])
          linarith
      _ = (D : ℝ) * Real.exp ((4 / 3) * t ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- m-fold tensor power bound
  have hmD :
      (∑ I : Fin m → Fin D, Real.exp (-∑ r : Fin m, z (I r : ℕ))) ≤
        (D : ℝ) ^ m * Real.exp ((3 / 4) * ε ^ 2 * (m : ℝ)) := by
    have hprod_exp :
        (∑ I : Fin m → Fin D, Real.exp (-∑ r : Fin m, z (I r : ℕ))) =
          (∑ j : Fin D, Real.exp (-z (j : ℕ))) ^ m := by
      rw [← sum_prod_fin_fun_eq_pow m (fun j : Fin D => Real.exp (-z (j : ℕ)))]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    rw [hprod_exp]
    have hnn_sum : 0 ≤ ∑ j : Fin D, Real.exp (-z (j : ℕ)) :=
      Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    calc
      (∑ j : Fin D, Real.exp (-z (j : ℕ))) ^ m
        ≤ ((D : ℝ) * Real.exp ((4 / 3) * t ^ 2)) ^ m := pow_le_pow_left₀ hnn_sum h1D m
      _ = (D : ℝ) ^ m * Real.exp ((3 / 4) * ε ^ 2 * (m : ℝ)) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          dsimp only [t]
          ring
  -- Markov lower bound on subHalfSimplex m D ε
  have hmarkov :
      ((subHalfSimplex m D ε).card : ℝ) * Real.exp ((3 / 2) * ε ^ 2 * (m : ℝ)) ≤
        ∑ I : Fin m → Fin D, Real.exp (-∑ r : Fin m, z (I r : ℕ)) := by
    have hsub :
        ∑ I ∈ subHalfSimplex m D ε, Real.exp (-∑ r : Fin m, z (I r : ℕ)) ≤
          ∑ I : Fin m → Fin D, Real.exp (-∑ r : Fin m, z (I r : ℕ)) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
    refine le_trans ?_ hsub
    calc
      ((subHalfSimplex m D ε).card : ℝ) * Real.exp ((3 / 2) * ε ^ 2 * (m : ℝ))
        = ∑ _I ∈ subHalfSimplex m D ε, Real.exp ((3 / 2) * ε ^ 2 * (m : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ I ∈ subHalfSimplex m D ε, Real.exp (-∑ r : Fin m, z (I r : ℕ)) := by
          refine Finset.sum_le_sum fun I hI => ?_
          apply Real.exp_le_exp.mpr
          have hI_le :
              (∑ r : Fin m, ((I r : ℕ) : ℝ)) ≤
                (m : ℝ) * ((D : ℝ) - 1) / 2 - ε * (m : ℝ) * (D : ℝ) :=
            (Finset.mem_filter.mp hI).2
          have hsum_z :
              ∑ r : Fin m, z (I r : ℕ) =
                (t / (D : ℝ)) *
                  (2 * (∑ r : Fin m, ((I r : ℕ) : ℝ)) - (m : ℝ) * ((D : ℝ) - 1)) := by
            dsimp only [z]
            simp_rw [mul_div_assoc', ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib,
              ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            ring
          rw [hsum_z]
          have hlin1 :
              2 * (∑ r : Fin m, ((I r : ℕ) : ℝ)) - (m : ℝ) * ((D : ℝ) - 1) ≤
                -2 * ε * (m : ℝ) * (D : ℝ) := by
            linarith
          have htD_nn : 0 ≤ t / (D : ℝ) := div_nonneg ht_nn hD_pos.le
          have hmul := mul_le_mul_of_nonneg_left hlin1 htD_nn
          have hsimp :
              (t / (D : ℝ)) * (-2 * ε * (m : ℝ) * (D : ℝ)) = -(3 / 2) * ε ^ 2 * (m : ℝ) := by
            dsimp only [t]
            field_simp [hD_pos.ne']
            ring
          rw [hsimp] at hmul
          linarith
  have hexp_pos : 0 < Real.exp ((3 / 2) * ε ^ 2 * (m : ℝ)) := Real.exp_pos _
  rw [← le_div_iff₀ hexp_pos] at hmarkov
  refine hmarkov.trans (le_trans (div_le_div_of_nonneg_right hmD hexp_pos.le) (le_of_eq ?_))
  rw [mul_div_assoc, ← Real.exp_sub]
  congr 2
  ring

/-- `L¹` norm `∑_{i ∈ f.support} |f.coeff i|` of an integer polynomial `f ∈ ℤ[X]`. -/
def polyIntL1Norm (f : ℤ[X]) : ℕ :=
  ∑ i ∈ f.support, (f.coeff i).natAbs

lemma polyIntL1Norm_pos_of_ne_zero {f : ℤ[X]} (hf : f ≠ 0) : 1 ≤ polyIntL1Norm f := by
  have hlead : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  have hmem : f.natDegree ∈ f.support := Polynomial.mem_support_iff.mpr hlead
  have hpos : 1 ≤ (f.coeff f.natDegree).natAbs :=
    Nat.succ_le_of_lt (Int.natAbs_pos.mpr hlead)
  exact hpos.trans
    (Finset.single_le_sum (f := fun i => (f.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hmem)

/-- Power-basis reduction over `ℤ`: for any nonzero `f ∈ ℤ[X]` of degree `d ≥ 1` with real root
`α ∈ ℝ`, every `k : ℕ` admits an integer coordinate tuple `u : Fin d → ℤ` such that
`(f.leadingCoeff)^k * α^k = ∑_{s < d} u_s * α^s` and `∑_{s < d} |u_s| ≤ (polyIntL1Norm f)^k`. -/
lemma exists_int_linear_comb_pow_root {f : ℤ[X]} (hd : 1 ≤ f.natDegree) (hf : f ≠ 0)
    {α : ℝ} (hα : Polynomial.aeval α f = 0) (k : ℕ) :
    ∃ u : Fin f.natDegree → ℤ,
      (f.leadingCoeff : ℝ) ^ k * α ^ k =
        ∑ s : Fin f.natDegree, (u s : ℝ) * α ^ (s : ℕ) ∧
      (∑ s : Fin f.natDegree, (u s).natAbs) ≤ (polyIntL1Norm f) ^ k := by
  set d : ℕ := f.natDegree
  set a_d : ℤ := f.leadingCoeff
  set L1 : ℕ := polyIntL1Norm f
  have hlead_mem : d ∈ f.support :=
    Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf)
  have hlow_add_lead :
      (∑ s : Fin d, (f.coeff (s : ℕ)).natAbs) + a_d.natAbs = L1 := by
    dsimp only [L1, polyIntL1Norm, a_d, Polynomial.leadingCoeff]
    rw [Fin.sum_univ_eq_sum_range (fun i => (f.coeff i).natAbs), ← Finset.sum_range_succ]
    have hsub : f.support ⊆ Finset.range (d + 1) := by
      intro i hi
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
    exact (Finset.sum_subset hsub fun i _ hnot => by
      rw [Polynomial.notMem_support_iff.mp hnot]; rfl).symm
  have had_le_L1 : a_d.natAbs ≤ L1 := by omega
  have hlow_le_L1 : (∑ s : Fin d, (f.coeff (s : ℕ)).natAbs) ≤ L1 := by omega
  have ha_d_pow_d :
      (a_d : ℝ) * α ^ d = -∑ s : Fin d, (f.coeff (s : ℕ) : ℝ) * α ^ (s : ℕ) := by
    have heval : ∑ i ∈ Finset.range (d + 1), (f.coeff i : ℝ) * α ^ i = 0 := by
      rw [← hα, Polynomial.aeval_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Algebra.smul_def]
    rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range (fun i => (f.coeff i : ℝ) * α ^ i)] at heval
    dsimp only [a_d, Polynomial.leadingCoeff]
    linarith
  induction k with
  | zero =>
    let u₀ : Fin d → ℤ := fun s => if (s : ℕ) = 0 then 1 else 0
    refine ⟨u₀, ?_, ?_⟩
    · simp only [pow_zero, one_mul]
      rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
      · simp [u₀]
      · intro s _ hne
        have hs0 : (s : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
        simp [u₀, hs0]
      · intro hnot
        exact absurd (Finset.mem_univ (⟨0, hd⟩ : Fin d)) hnot
    · simp only [pow_zero]
      rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
      · simp [u₀]
      · intro s _ hne
        have hs0 : (s : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
        simp [u₀, hs0]
      · intro hnot
        exact absurd (Finset.mem_univ (⟨0, hd⟩ : Fin d)) hnot
  | succ k ih =>
    rcases ih with ⟨u, hu_eq, hu_sum⟩
    let s_top : Fin d := ⟨d - 1, by omega⟩
    let u' : Fin d → ℤ := fun t =>
      (if ht : 1 ≤ (t : ℕ) then a_d * u ⟨(t : ℕ) - 1, by omega⟩ else 0) -
        u s_top * f.coeff (t : ℕ)
    refine ⟨u', ?_, ?_⟩
    · -- Algebraic identity: a_d^(k + 1) * α^(k + 1) = ∑_{t < d} u'_t * α^t
      have hmul :
          (a_d : ℝ) ^ (k + 1) * α ^ (k + 1) =
            (a_d : ℝ) * α * ∑ s : Fin d, (u s : ℝ) * α ^ (s : ℕ) := by
        calc
          (a_d : ℝ) ^ (k + 1) * α ^ (k + 1)
            = ((a_d : ℝ) * α) * ((a_d : ℝ) ^ k * α ^ k) := by rw [pow_succ', pow_succ']; ring
          _ = (a_d : ℝ) * α * ∑ s : Fin d, (u s : ℝ) * α ^ (s : ℕ) := by rw [hu_eq]
      rw [hmul, Finset.mul_sum]
      -- Split s ∈ Fin d into s = s_top and s ∈ Finset.univ.erase s_top
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s_top)]
      have htop_term :
          (a_d : ℝ) * α * ((u s_top : ℝ) * α ^ (s_top : ℕ)) =
            ∑ t : Fin d, (-(u s_top * f.coeff (t : ℕ) : ℤ) : ℝ) * α ^ (t : ℕ) := by
        have hpow_top : α * α ^ (s_top : ℕ) = α ^ d := by
          dsimp only [s_top]
          rw [← pow_succ', Nat.sub_add_cancel hd]
        calc
          (a_d : ℝ) * α * ((u s_top : ℝ) * α ^ (s_top : ℕ))
            = (u s_top : ℝ) * ((a_d : ℝ) * (α * α ^ (s_top : ℕ))) := by ring
          _ = (u s_top : ℝ) * ((a_d : ℝ) * α ^ d) := by rw [hpow_top]
          _ = (u s_top : ℝ) * (-∑ t : Fin d, (f.coeff (t : ℕ) : ℝ) * α ^ (t : ℕ)) := by
              rw [ha_d_pow_d]
          _ = ∑ t : Fin d, (-(u s_top * f.coeff (t : ℕ) : ℤ) : ℝ) * α ^ (t : ℕ) := by
              rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun t _ => ?_
              push_cast; ring
      have hshift_sum :
          (∑ s ∈ Finset.univ.erase s_top, (a_d : ℝ) * α * ((u s : ℝ) * α ^ (s : ℕ))) =
            ∑ t : Fin d,
              ((if ht : 1 ≤ (t : ℕ) then a_d * u ⟨(t : ℕ) - 1, by omega⟩ else 0 : ℤ) : ℝ) *
                α ^ (t : ℕ) := by
        -- Reindex t = s + 1 on Finset.univ.erase ⟨0, hd⟩
        let t0 : Fin d := ⟨0, hd⟩
        rw [← Finset.add_sum_erase Finset.univ
          (fun t : Fin d =>
            ((if ht : 1 ≤ (t : ℕ) then a_d * u ⟨(t : ℕ) - 1, by omega⟩ else 0 : ℤ) : ℝ) *
              α ^ (t : ℕ))
          (Finset.mem_univ t0)]
        have ht0_zero :
            ((if ht : 1 ≤ (t0 : ℕ) then a_d * u ⟨(t0 : ℕ) - 1, by omega⟩ else 0 : ℤ) : ℝ) *
              α ^ (t0 : ℕ) = 0 := by
          simp [t0]
        rw [ht0_zero, zero_add]
        refine Finset.sum_bij
          (fun (s : Fin d) (hs : s ∈ Finset.univ.erase s_top) =>
            (⟨(s : ℕ) + 1, by
              have hne : s ≠ s_top := Finset.ne_of_mem_erase hs
              have hval_ne : (s : ℕ) ≠ d - 1 := fun h => hne (Fin.ext h)
              omega⟩ : Fin d))
          ?_ ?_ ?_ ?_
        · intro s hs
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro hEq
          have h0 := congr_arg Fin.val hEq
          dsimp [t0] at h0
          omega
        · intro s₁ _ s₂ _ hEq
          have hv := congr_arg Fin.val hEq
          dsimp at hv
          exact Fin.ext (by omega)
        · intro t ht
          have ht_ne : t ≠ t0 := Finset.ne_of_mem_erase ht
          have ht_pos : 1 ≤ (t : ℕ) := by
            have : (t : ℕ) ≠ 0 := fun h => ht_ne (Fin.ext h)
            omega
          let s : Fin d := ⟨(t : ℕ) - 1, by omega⟩
          have hs_mem : s ∈ Finset.univ.erase s_top := by
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro hEq
            have hv := congr_arg Fin.val hEq
            dsimp [s, s_top] at hv
            omega
          refine ⟨s, hs_mem, Fin.ext (by dsimp [s]; omega)⟩
        · intro s _
          dsimp only
          have h1 : 1 ≤ (s : ℕ) + 1 := by omega
          rw [dite_eq_left_of_eq_true (eq_true h1)]
          have hfin : (⟨(s : ℕ) + 1 - 1, by omega⟩ : Fin d) = s := Fin.ext (by dsimp)
          rw [hfin]
          push_cast
          rw [pow_succ]
          ring
      rw [htop_term, hshift_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [u']
      push_cast
      ring
    · -- ℓ¹ norm bound: ∑_{t < d} |u'_t| ≤ L1 ^ (k + 1)
      have hpt :
          ∀ t : Fin d,
            (u' t).natAbs ≤
              (if ht : 1 ≤ (t : ℕ) then a_d.natAbs * (u ⟨(t : ℕ) - 1, by omega⟩).natAbs else 0) +
                (u s_top).natAbs * (f.coeff (t : ℕ)).natAbs := by
        intro t
        dsimp only [u']
        rw [sub_eq_add_neg]
        refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ?_)
        · split_ifs with ht
          · rw [Int.natAbs_mul]
          · rfl
        · rw [Int.natAbs_neg, Int.natAbs_mul]
      calc
        ∑ t : Fin d, (u' t).natAbs
          ≤ (∑ t : Fin d,
              if ht : 1 ≤ (t : ℕ) then a_d.natAbs * (u ⟨(t : ℕ) - 1, by omega⟩).natAbs else 0) +
            (∑ t : Fin d, (u s_top).natAbs * (f.coeff (t : ℕ)).natAbs) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun t _ => hpt t
        _ ≤ L1 * (∑ s ∈ Finset.univ.erase s_top, (u s).natAbs) +
              (u s_top).natAbs * L1 := by
            refine Nat.add_le_add ?_ ?_
            · -- First sum equals a_d.natAbs * ∑_{s ≠ s_top} |u_s| ≤ L1 * ∑_{s ≠ s_top} |u_s|
              let t0 : Fin d := ⟨0, hd⟩
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t0)]
              have ht0_zero :
                  (if ht : 1 ≤ (t0 : ℕ) then a_d.natAbs * (u ⟨(t0 : ℕ) - 1, by omega⟩).natAbs
                   else 0) = 0 := by simp [t0]
              rw [ht0_zero, zero_add]
              have hbij :
                  (∑ x ∈ Finset.univ.erase t0,
                    if ht : 1 ≤ (x : ℕ) then a_d.natAbs * (u ⟨(x : ℕ) - 1, by omega⟩).natAbs
                    else 0) =
                  a_d.natAbs * ∑ s ∈ Finset.univ.erase s_top, (u s).natAbs := by
                rw [Finset.mul_sum]
                symm
                refine Finset.sum_bij
                  (fun (s : Fin d) (hs : s ∈ Finset.univ.erase s_top) =>
                    (⟨(s : ℕ) + 1, by
                      have hne : s ≠ s_top := Finset.ne_of_mem_erase hs
                      have hval_ne : (s : ℕ) ≠ d - 1 := fun h => hne (Fin.ext h)
                      omega⟩ : Fin d))
                  (fun s _ => Finset.mem_erase.mpr
                    ⟨fun hEq => by have h0 := congr_arg Fin.val hEq; dsimp [t0] at h0; omega,
                     Finset.mem_univ _⟩)
                  (fun s₁ _ s₂ _ hEq => by
                    have hv := congr_arg Fin.val hEq; dsimp at hv; exact Fin.ext (by omega))
                  (fun t ht => by
                    have ht_ne : t ≠ t0 := Finset.ne_of_mem_erase ht
                    have ht_pos : 1 ≤ (t : ℕ) := by
                      have : (t : ℕ) ≠ 0 := fun h => ht_ne (Fin.ext h)
                      omega
                    refine ⟨⟨(t : ℕ) - 1, by omega⟩,
                      Finset.mem_erase.mpr
                        ⟨fun hEq => by
                          have hv := congr_arg Fin.val hEq; dsimp [s_top] at hv; omega,
                         Finset.mem_univ _⟩,
                      Fin.ext (by dsimp; omega)⟩)
                  (fun s _ => by
                    dsimp only
                    have hs1 : 1 ≤ (s : ℕ) + 1 := by omega
                    rw [dite_eq_left_of_eq_true (eq_true hs1)]
                    congr 2)
              rw [hbij]
              exact Nat.mul_le_mul_right _ had_le_L1
            · rw [← Finset.mul_sum]
              exact Nat.mul_le_mul_left _ hlow_le_L1
        _ = L1 * ∑ s : Fin d, (u s).natAbs := by
            have htot := Finset.add_sum_erase Finset.univ (fun s : Fin d => (u s).natAbs)
              (Finset.mem_univ s_top)
            nlinarith
        _ ≤ L1 ^ (k + 1) := by
            rw [pow_succ']
            exact Nat.mul_le_mul_left L1 hu_sum

/-- **Logarithmic-Variable (`m ≥ (4 / (3 ε²)) log (2 d)`) `ℚ`-Siegel Auxiliary Index-Escape Theorem**:
Let `f ∈ ℤ[X]` be any nonzero polynomial of degree `d = f.natDegree ≥ 2` with real root `α ∈ ℝ`,
and let `D ≥ 1`, `0 < ε ≤ 3 / 4`, and `m : ℕ` satisfy `(4 / (3 * ε ^ 2)) * Real.log (2 * d) ≤ m`
(only `O(ε⁻² log d)` variables over `ℚ`, avoiding any Galois splitting-field extension!).
Then there exists a nonzero `m`-variable integer coefficient array `c : (Fin m → Fin D) → ℤ`
(`c ≠ 0`) such that:
1. `(c J).natAbs ≤ 2 * D ^ m * (2 * polyIntL1Norm f) ^ (m * D)` for all `J : Fin m → Fin D`, and
2. `multiHasseEval c α I = 0` for all `I ∈ subHalfSimplex m D ε`
   (`∑_r I_r ≤ m * (D - 1) / 2 - ε * m * D`). -/
theorem exists_logarithmic_var_int_auxiliary_jet_vanishing
    (f : ℤ[X]) (hd : 2 ≤ f.natDegree) (hf : f ≠ 0)
    (α : ℝ) (hα : Polynomial.aeval α f = 0)
    {D m : ℕ} (hD : 1 ≤ D) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 3 / 4)
    (hm_log : (4 / (3 * ε ^ 2)) * Real.log (2 * (f.natDegree : ℝ)) ≤ (m : ℝ)) :
    ∃ c : (Fin m → Fin D) → ℤ,
      c ≠ 0 ∧
      (∀ J : Fin m → Fin D,
        (c J).natAbs ≤ 2 * D ^ m * (2 * polyIntL1Norm f) ^ (m * D)) ∧
      (∀ I ∈ subHalfSimplex m D ε, multiHasseEval c α I = 0) := by
  set d : ℕ := f.natDegree
  have hd1 : 1 ≤ d := by omega
  set a_d : ℤ := f.leadingCoeff
  have had_ne : a_d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  set L1 : ℕ := polyIntL1Norm f
  have hL1_pos : 1 ≤ L1 := polyIntL1Norm_pos_of_ne_zero hf
  -- Step 1: Dimension redundancy 2 * d * #(subHalfSimplex m D ε) ≤ D ^ m
  have h2M_le_N : 2 * d * (subHalfSimplex m D ε).card ≤ D ^ m := by
    have hcard_exp := card_subHalfSimplex_le_exp m hD hε_pos.le hε_le
    have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hlog_le : Real.log (2 * (d : ℝ)) ≤ (3 / 4) * ε ^ 2 * (m : ℝ) := by
      have hε2_pos : 0 < 3 * ε ^ 2 := by positivity
      have h1 : (4 * Real.log (2 * (d : ℝ))) / (3 * ε ^ 2) ≤ (m : ℝ) := by
        simpa [div_mul_eq_mul_div] using hm_log
      have h2 := (div_le_iff₀ hε2_pos).mp h1
      linarith
    have h2d_exp_le1 : 2 * (d : ℝ) * Real.exp (-(3 / 4) * ε ^ 2 * (m : ℝ)) ≤ 1 := by
      have hexp_le :
          Real.exp (-(3 / 4) * ε ^ 2 * (m : ℝ)) ≤ Real.exp (-Real.log (2 * (d : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log h2d_pos] at hexp_le
      calc
        2 * (d : ℝ) * Real.exp (-(3 / 4) * ε ^ 2 * (m : ℝ))
          ≤ 2 * (d : ℝ) * (2 * (d : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left hexp_le h2d_pos.le
        _ = 1 := mul_inv_cancel₀ h2d_pos.ne'
    have hreal :
        (2 * d * (subHalfSimplex m D ε).card : ℝ) ≤ ((D ^ m : ℕ) : ℝ) := by
      push_cast
      calc
        2 * (d : ℝ) * ((subHalfSimplex m D ε).card : ℝ)
          ≤ 2 * (d : ℝ) * ((D : ℝ) ^ m * Real.exp (-(3 / 4) * ε ^ 2 * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hcard_exp h2d_pos.le
        _ = (D : ℝ) ^ m * (2 * (d : ℝ) * Real.exp (-(3 / 4) * ε ^ 2 * (m : ℝ))) := by ring
        _ ≤ (D : ℝ) ^ m * 1 :=
            mul_le_mul_of_nonneg_left h2d_exp_le1 (by positivity)
        _ = (D : ℝ) ^ m := mul_one _
    exact_mod_cast hreal
  -- Step 2: Choose integer power-reduction vectors u_vec k : Fin d → ℤ for all k : ℕ
  let u_vec (k : ℕ) : Fin d → ℤ :=
    Classical.choose (exists_int_linear_comb_pow_root hd1 hf hα k)
  have hu_eq : ∀ k : ℕ,
      (a_d : ℝ) ^ k * α ^ k = ∑ s : Fin d, (u_vec k s : ℝ) * α ^ (s : ℕ) :=
    fun k => (Classical.choose_spec (exists_int_linear_comb_pow_root hd1 hf hα k)).1
  have hu_le : ∀ (k : ℕ) (s : Fin d), (u_vec k s).natAbs ≤ L1 ^ k := by
    intro k s
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans
      (Classical.choose_spec (exists_int_linear_comb_pow_root hd1 hf hα k)).2
  have had_le_L1 : a_d.natAbs ≤ L1 := by
    dsimp only [a_d, L1, polyIntL1Norm, Polynomial.leadingCoeff]
    exact Finset.single_le_sum (f := fun i => (f.coeff i).natAbs)
      (fun _ _ => Nat.zero_le _) (Polynomial.mem_support_iff.mpr had_ne)
  -- Step 3: Integer linear forms L_int (I, s) (c) and box bound W0
  let W0 : ℕ := D ^ m * (2 * L1) ^ (m * D)
  have hW0_pos : 1 ≤ W0 := by
    dsimp only [W0]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  let B : ℕ := 2 * W0
  let intCoeff (I J : Fin m → Fin D) (s : Fin d) : ℤ :=
    let k := ∑ r : Fin m, ((J r : ℕ) - (I r : ℕ))
    (∏ r : Fin m, (Nat.choose (J r : ℕ) (I r : ℕ) : ℤ)) *
      a_d ^ (m * D - k) * u_vec k s
  have hintCoeff_abs :
      ∀ (I J : Fin m → Fin D) (s : Fin d),
        (intCoeff I J s).natAbs ≤ (2 * L1) ^ (m * D) := by
    intro I J s
    dsimp only [intCoeff]
    set k : ℕ := ∑ r : Fin m, ((J r : ℕ) - (I r : ℕ))
    have hk_le : k ≤ m * D := by
      calc
        k ≤ ∑ _r : Fin m, D := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hJr : (J r : ℕ) < D := (J r).isLt
          omega
        _ = m * D := by simp
    have hchoose_le :
        (∏ r : Fin m, (Nat.choose (J r : ℕ) (I r : ℕ) : ℤ)).natAbs ≤ 2 ^ (m * D) := by
      have hcast :
          (∏ r : Fin m, (Nat.choose (J r : ℕ) (I r : ℕ) : ℤ)).natAbs =
            ∏ r : Fin m, Nat.choose (J r : ℕ) (I r : ℕ) := by
        have h1 :
            (∏ r : Fin m, (Nat.choose (J r : ℕ) (I r : ℕ) : ℤ)) =
              ((∏ r : Fin m, Nat.choose (J r : ℕ) (I r : ℕ) : ℕ) : ℤ) := by
          push_cast; rfl
        rw [h1, Int.natAbs_natCast]
      rw [hcast]
      calc
        ∏ r : Fin m, Nat.choose (J r : ℕ) (I r : ℕ)
          ≤ ∏ r : Fin m, 2 ^ (J r : ℕ) :=
            Finset.prod_le_prod fun r _ => Nat.choose_le_two_pow (J r : ℕ) (I r : ℕ)
        _ ≤ ∏ _r : Fin m, 2 ^ D :=
            Finset.prod_le_prod fun r _ =>
              Nat.pow_le_pow_right (by decide) (J r).isLt.le
        _ = 2 ^ (m * D) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
    calc
      (∏ r : Fin m, (Nat.choose (J r : ℕ) (I r : ℕ) : ℤ)).natAbs *
          a_d.natAbs ^ (m * D - k) * (u_vec k s).natAbs
        ≤ 2 ^ (m * D) * L1 ^ (m * D - k) * L1 ^ k := by
          refine Nat.mul_le_mul
            (Nat.mul_le_mul hchoose_le (Nat.pow_le_pow_left had_le_L1 _))
            (hu_le k s)
      _ = 2 ^ (m * D) * L1 ^ (m * D) := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk_le]
      _ = (2 * L1) ^ (m * D) := (Nat.mul_pow 2 L1 (m * D)).symm
  let L_box (c_box : (Fin m → Fin D) → Fin (B + 1))
      (p : ↥(subHalfSimplex m D ε) × Fin d) : ℤ :=
    ∑ J : Fin m → Fin D, ((c_box J : ℕ) : ℤ) * intCoeff p.1.1 J p.2
  have hL_box_abs :
      ∀ (c_box : (Fin m → Fin D) → Fin (B + 1))
        (p : ↥(subHalfSimplex m D ε) × Fin d),
        (L_box c_box p).natAbs ≤ B * W0 := by
    intro c_box p
    dsimp only [L_box]
    have hsum_abs :
        (∑ J : Fin m → Fin D, ((c_box J : ℕ) : ℤ) * intCoeff p.1.1 J p.2).natAbs ≤
          ∑ J : Fin m → Fin D, (((c_box J : ℕ) : ℤ) * intCoeff p.1.1 J p.2).natAbs := by
      -- Standard triangle inequality on Finset.sum Int.natAbs
      let s_univ : Finset (Fin m → Fin D) := Finset.univ
      change Int.natAbs (∑ J ∈ s_univ, ((c_box J : ℕ) : ℤ) * intCoeff p.1.1 J p.2) ≤
        ∑ J ∈ s_univ, Int.natAbs (((c_box J : ℕ) : ℤ) * intCoeff p.1.1 J p.2)
      induction s_univ using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
    refine hsum_abs.trans ?_
    calc
      ∑ J : Fin m → Fin D, (((c_box J : ℕ) : ℤ) * intCoeff p.1.1 J p.2).natAbs
        ≤ ∑ _J : Fin m → Fin D, B * (2 * L1) ^ (m * D) := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          have hcJ : (c_box J : ℕ) ≤ B := Nat.lt_succ_iff.mp (c_box J).isLt
          exact Nat.mul_le_mul hcJ (hintCoeff_abs p.1.1 J p.2)
      _ = B * W0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
          dsimp only [W0]
          ring
  -- Encode [-B * W0, B * W0] injectively into Fin (2 * (B * W0) + 1)
  let Φ (c_box : (Fin m → Fin D) → Fin (B + 1)) :
      (↥(subHalfSimplex m D ε) × Fin d) → Fin (2 * (B * W0) + 1) :=
    fun p =>
      ⟨Int.toNat (L_box c_box p + (B * W0 : ℕ)), by
        have habs : |(L_box c_box p : ℤ)| ≤ ((B * W0 : ℕ) : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hL_box_abs c_box p
        have hbounds := abs_le.mp habs
        omega⟩
  -- Compare cardinalities: (2 * (B * W0) + 1) ^ M_eq < (B + 1) ^ (D ^ m)
  set M_eq : ℕ := (subHalfSimplex m D ε).card * d
  have hcard_lt :
      Fintype.card ((↥(subHalfSimplex m D ε) × Fin d) → Fin (2 * (B * W0) + 1)) <
        Fintype.card ((Fin m → Fin D) → Fin (B + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    have hbase_lt : 2 * (B * W0) + 1 < (B + 1) ^ 2 := by
      dsimp only [B]
      nlinarith
    have h2M_le : 2 * M_eq ≤ D ^ m := by
      dsimp only [M_eq]
      nlinarith
    rcases Nat.eq_zero_or_pos M_eq with hM0 | hM_pos
    · change (2 * (B * W0) + 1) ^ M_eq < (B + 1) ^ (D ^ m)
      rw [hM0, pow_zero]
      have hDm_pos : 1 ≤ D ^ m := Nat.pow_pos (by omega)
      have hB_ge2 : 2 < B + 1 := by dsimp only [B]; omega
      exact lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        ((Nat.pow_le_pow_left (by omega) 1).trans
          (Nat.pow_le_pow_right (by omega) hDm_pos))
    · change (2 * (B * W0) + 1) ^ M_eq < (B + 1) ^ (D ^ m)
      calc
        (2 * (B * W0) + 1) ^ M_eq
          < ((B + 1) ^ 2) ^ M_eq := Nat.pow_lt_pow_left hbase_lt hM_pos.ne'
        _ = (B + 1) ^ (2 * M_eq) := (pow_mul (B + 1) 2 M_eq).symm
        _ ≤ (B + 1) ^ (D ^ m) := Nat.pow_le_pow_right (by dsimp [B]; omega) h2M_le
  obtain ⟨c₁, c₂, hc_ne, hΦ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard_lt
  let c : (Fin m → Fin D) → ℤ := fun J => ((c₁ J : ℕ) : ℤ) - ((c₂ J : ℕ) : ℤ)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro hc0
    apply hc_ne
    ext J
    have hJ := congr_fun hc0 J
    simp only [c, Pi.zero_apply] at hJ
    omega
  · intro J
    dsimp only [c]
    have h1 : (c₁ J : ℕ) ≤ B := Nat.lt_succ_iff.mp (c₁ J).isLt
    have h2 : (c₂ J : ℕ) ≤ B := Nat.lt_succ_iff.mp (c₂ J).isLt
    have habs : (((c₁ J : ℕ) : ℤ) - ((c₂ J : ℕ) : ℤ)).natAbs ≤ B := by omega
    dsimp only [B, W0] at habs
    calc
      (((c₁ J : ℕ) : ℤ) - ((c₂ J : ℕ) : ℤ)).natAbs
        ≤ 2 * (D ^ m * (2 * L1) ^ (m * D)) := habs
      _ = 2 * D ^ m * (2 * L1) ^ (m * D) := by ring
  · intro I hI
    -- Show L_box c₁ (⟨I, hI⟩, s) = L_box c₂ (⟨I, hI⟩, s) for every s : Fin d
    have hL_eq : ∀ s : Fin d,
        ∑ J : Fin m → Fin D, (c J) * intCoeff I J s = 0 := by
      intro s
      have hp := congr_fun hΦ_eq (⟨I, hI⟩, s)
      have hv := congr_arg Fin.val hp
      dsimp only [Φ] at hv
      have h1_nn : 0 ≤ L_box c₁ (⟨I, hI⟩, s) + ((B * W0 : ℕ) : ℤ) := by
        have habs : |L_box c₁ (⟨I, hI⟩, s)| ≤ ((B * W0 : ℕ) : ℤ) := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hL_box_abs c₁ _
        linarith [(abs_le.mp habs).1]
      have h2_nn : 0 ≤ L_box c₂ (⟨I, hI⟩, s) + ((B * W0 : ℕ) : ℤ) := by
        have habs : |L_box c₂ (⟨I, hI⟩, s)| ≤ ((B * W0 : ℕ) : ℤ) := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hL_box_abs c₂ _
        linarith [(abs_le.mp habs).1]
      have heq_int : L_box c₁ (⟨I, hI⟩, s) = L_box c₂ (⟨I, hI⟩, s) := by
        have hto :
            ((Int.toNat (L_box c₁ (⟨I, hI⟩, s) + ((B * W0 : ℕ) : ℤ)) : ℕ) : ℤ) =
              ((Int.toNat (L_box c₂ (⟨I, hI⟩, s) + ((B * W0 : ℕ) : ℤ)) : ℕ) : ℤ) := by
          exact_mod_cast hv
        rw [Int.toNat_of_nonneg h1_nn, Int.toNat_of_nonneg h2_nn] at hto
        linarith
      dsimp only [L_box, c] at heq_int ⊢
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, heq_int, sub_self]
    -- Multiply by α^s and sum over s : Fin d to deduce (a_d : ℝ)^(m * D) * multiHasseEval c α I = 0
    have hscaled : (a_d : ℝ) ^ (m * D) * multiHasseEval c α I = 0 := by
      unfold multiHasseEval
      rw [Finset.mul_sum]
      calc
        ∑ J : Fin m → Fin D,
            (a_d : ℝ) ^ (m * D) *
              ((c J : ℝ) * (∏ r : Fin m, (Nat.choose (J r : ℕ) (I r : ℕ) : ℝ)) *
                α ^ (∑ r : Fin m, ((J r : ℕ) - (I r : ℕ))))
          = ∑ J : Fin m → Fin D, ∑ s : Fin d,
              ((c J * intCoeff I J s : ℤ) : ℝ) * α ^ (s : ℕ) := by
            refine Finset.sum_congr rfl fun J _ => ?_
            set k : ℕ := ∑ r : Fin m, ((J r : ℕ) - (I r : ℕ))
            have hk_le : k ≤ m * D := by
              calc
                k ≤ ∑ _r : Fin m, D :=
                  Finset.sum_le_sum fun r _ => by have := (J r).isLt; omega
                _ = m * D := by simp
            have had_split :
                (a_d : ℝ) ^ (m * D) = (a_d : ℝ) ^ (m * D - k) * (a_d : ℝ) ^ k := by
              rw [← pow_add, Nat.sub_add_cancel hk_le]
            calc
              (a_d : ℝ) ^ (m * D) *
                  ((c J : ℝ) * (∏ r : Fin m, (Nat.choose (J r : ℕ) (I r : ℕ) : ℝ)) * α ^ k)
                = (c J : ℝ) * (∏ r : Fin m, (Nat.choose (J r : ℕ) (I r : ℕ) : ℝ)) *
                    (a_d : ℝ) ^ (m * D - k) * ((a_d : ℝ) ^ k * α ^ k) := by
                  rw [had_split]; ring
              _ = (c J : ℝ) * (∏ r : Fin m, (Nat.choose (J r : ℕ) (I r : ℕ) : ℝ)) *
                    (a_d : ℝ) ^ (m * D - k) *
                    ∑ s : Fin d, (u_vec k s : ℝ) * α ^ (s : ℕ) := by
                  rw [hu_eq k]
              _ = ∑ s : Fin d, ((c J * intCoeff I J s : ℤ) : ℝ) * α ^ (s : ℕ) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun s _ => ?_
                  dsimp only [intCoeff]
                  push_cast
                  ring
        _ = ∑ s : Fin d,
              ((∑ J : Fin m → Fin D, c J * intCoeff I J s : ℤ) : ℝ) * α ^ (s : ℕ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            push_cast
            rw [Finset.sum_mul]
        _ = 0 := by
            refine Finset.sum_eq_zero fun s _ => ?_
            rw [hL_eq s]
            simp
    have had_pow_ne : (a_d : ℝ) ^ (m * D) ≠ 0 :=
      pow_ne_zero _ (Int.cast_ne_zero.mpr had_ne)
    exact (mul_eq_zero.mp hscaled).resolve_left had_pow_ne

/-! ## Section 2: Sharp Discriminant Weight `1` in Uniform `abc` & Three-Fiber Riemann–Hurwitz -/

/-- Verbatim `SharpInequalityAt` from Alpöge's `AbcInequalityFields.lean` (2026-12-07):
the `(1 + ε)` degree-uniform number-field `abc` inequality across all number fields `F` of degree
`[F : ℚ] = d`. -/
def AlpogeSharpAbcInequalityAt (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ x : F, x ≠ 0 → x ≠ 1 →
      absoluteLogHeight x ≤
        (1 + ε) * (logarithmicRadical x + Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) + C

/-- Monic two-unit polynomial `P_{d, k}(X) = X (X - 2^k)^{d - 1} - 1 ∈ ℤ[X]` whose root `θ` makes
both `θ` and `θ - 2^k` units in `𝓞 F` while keeping `|discr(F)| ≤ ((d + 1)(2^k + 1))^d`. -/
noncomputable def dyadic2UnitDiscriminantPoly (d k : ℕ) : ℤ[X] :=
  Polynomial.X * (Polynomial.X - Polynomial.C ((2 ^ k : ℕ) : ℤ)) ^ (d - 1) - 1

lemma monic_and_natDegree_dyadic2UnitDiscriminantPoly {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    (dyadic2UnitDiscriminantPoly d k).Monic ∧ (dyadic2UnitDiscriminantPoly d k).natDegree = d := by
  set A : ℤ := ((2 ^ k : ℕ) : ℤ)
  set Q : ℤ[X] := Polynomial.X * (Polynomial.X - Polynomial.C A) ^ (d - 1)
  have hQ_monic : Q.Monic :=
    Polynomial.monic_X.mul ((Polynomial.monic_X_sub_C A).pow (d - 1))
  have hQ_deg : Q.natDegree = d := by
    rw [Polynomial.monic_X.natDegree_mul ((Polynomial.monic_X_sub_C A).pow (d - 1)),
      Polynomial.natDegree_X, (Polynomial.monic_X_sub_C A).natDegree_pow,
      Polynomial.natDegree_X_sub_C, mul_one]
    omega
  have h1_lt : (1 : ℤ[X]).degree < Q.degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hQ_deg]
    exact_mod_cast (show 0 < d by omega)
  have h1_nat_lt : (1 : ℤ[X]).natDegree < Q.natDegree := by
    rw [Polynomial.natDegree_one, hQ_deg]
    omega
  refine ⟨hQ_monic.sub_of_left h1_lt, ?_⟩
  change (Q - 1).natDegree = d
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1_nat_lt, hQ_deg]

private lemma exists_mem_multiset_norm_le_one {M : Multiset ℂ} (hM : M ≠ 0)
    (hprod : ‖M.prod‖ ≤ 1) :
    ∃ ζ ∈ M, ‖ζ‖ ≤ 1 := by
  by_contra hnot
  push Not at hnot
  have hgt1 : 1 < ‖M.prod‖ := by
    clear hprod
    revert hM hnot
    induction M using Multiset.induction_on with
    | empty =>
      intro hM; exact absurd rfl hM
    | @cons a s ih =>
      intro _ hall
      have ha : 1 < ‖a‖ := hall a (Multiset.mem_cons_self a s)
      rw [Multiset.prod_cons, norm_mul]
      by_cases hs : s = 0
      · subst hs; simpa using ha
      · have hs_gt1 : 1 < ‖s.prod‖ :=
          ih hs (fun z hz => hall z (Multiset.mem_cons_of_mem hz))
        nlinarith
  linarith

/-- **All-Degree Irreducibility of `dyadic2UnitDiscriminantPoly d k`**:
For every degree `d ≥ 2` and every `k : ℕ` satisfying `d + 1 ≤ 2 ^ k`, the monic polynomial
`P_{d, k}(X) = X (X - 2^k)^{d - 1} - 1` is irreducible over `ℚ`. -/
theorem irreducible_dyadic2UnitDiscriminantPoly {d k : ℕ} (hd : 2 ≤ d) (hk : d + 1 ≤ 2 ^ k) :
    Irreducible ((dyadic2UnitDiscriminantPoly d k).map (Int.castRingHom ℚ)) := by
  obtain ⟨hmonic, hdeg⟩ := monic_and_natDegree_dyadic2UnitDiscriminantPoly hd k
  rw [← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmonic.isPrimitive]
  set A : ℕ := 2 ^ k
  have hA_ge3 : 3 ≤ A := by omega
  set P : ℤ[X] := dyadic2UnitDiscriminantPoly d k
  have hP_ne : P ≠ 0 := hmonic.ne_zero
  have hP_not_unit : ¬ IsUnit P := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hP_not_unit, ?_⟩
  intro G H hGH
  by_contra hnot_or
  push Not at hnot_or
  rcases hnot_or with ⟨hG_nu, hH_nu⟩
  have hG_ne : G ≠ 0 := by intro h0; apply hP_ne; rw [hGH, h0, zero_mul]
  have hH_ne : H ≠ 0 := by intro h0; apply hP_ne; rw [hGH, h0, mul_zero]
  have hlead_mul : G.leadingCoeff * H.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hGH, hmonic.leadingCoeff]
  have hG_lead_abs : G.leadingCoeff.natAbs = 1 := by
    have hmul_abs := congr_arg Int.natAbs hlead_mul
    rw [Int.natAbs_mul] at hmul_abs
    exact Nat.eq_one_of_mul_eq_one_right hmul_abs
  have hH_lead_abs : H.leadingCoeff.natAbs = 1 := by
    have hmul_abs := congr_arg Int.natAbs hlead_mul
    rw [Int.natAbs_mul] at hmul_abs
    exact Nat.eq_one_of_mul_eq_one_left hmul_abs
  have hdeg_pos_of_nu :
      ∀ {Q : ℤ[X]}, Q ≠ 0 → ¬ IsUnit Q → Q.leadingCoeff.natAbs = 1 → 1 ≤ Q.natDegree := by
    intro Q _ hQ_nu hQ_abs
    by_contra hlt
    have h0 : Q.natDegree = 0 := by omega
    have hQC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc_abs : (Q.coeff 0).natAbs = 1 := by
      simpa [Polynomial.leadingCoeff, h0] using hQ_abs
    have hc_unit : IsUnit (Q.coeff 0) := Int.isUnit_iff_natAbs_eq.mpr hc_abs
    exact hQ_nu (hQC ▸ hc_unit.map Polynomial.C)
  have hG_deg_pos : 1 ≤ G.natDegree := hdeg_pos_of_nu hG_ne hG_nu hG_lead_abs
  have hH_deg_pos : 1 ≤ H.natDegree := hdeg_pos_of_nu hH_ne hH_nu hH_lead_abs
  -- Constant-term product G(0) * H(0) = P(0) = -1
  have hP0 : P.coeff 0 = -1 := by
    dsimp only [P, dyadic2UnitDiscriminantPoly]
    rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.mul_coeff_zero,
      Polynomial.coeff_X_zero, zero_mul, zero_sub]
  have hGH0 : G.coeff 0 * H.coeff 0 = -1 := by
    rw [← Polynomial.mul_coeff_zero, ← hGH, hP0]
  have hG0_abs : (G.coeff 0).natAbs = 1 := by
    have hm := congr_arg Int.natAbs hGH0
    rw [Int.natAbs_mul] at hm
    exact Nat.eq_one_of_mul_eq_one_right hm
  have hH0_abs : (H.coeff 0).natAbs = 1 := by
    have hm := congr_arg Int.natAbs hGH0
    rw [Int.natAbs_mul] at hm
    exact Nat.eq_one_of_mul_eq_one_left hm
  -- Extract a complex root of norm ≤ 1 from each factor G and H
  have hexists_small_root :
      ∀ {Q : ℤ[X]}, 1 ≤ Q.natDegree → Q.leadingCoeff.natAbs = 1 → (Q.coeff 0).natAbs = 1 →
        ∃ ζ ∈ (Q.map (Int.castRingHom ℂ)).roots, ‖ζ‖ ≤ 1 := by
    intro Q hQ_deg hQ_lead hQ_c0
    set Q_C : ℂ[X] := Q.map (Int.castRingHom ℂ)
    have hQC_deg : Q_C.natDegree = Q.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q
    have hQC_sp : Q_C.Splits := IsAlgClosed.splits Q_C
    have hroots_card : Q_C.roots.card = Q.natDegree := by
      rw [← hQC_sp.natDegree_eq_card_roots, hQC_deg]
    have hroots_ne : Q_C.roots ≠ 0 := by
      intro h0
      rw [h0, Multiset.card_zero] at hroots_card
      omega
    have hprod_eq := hQC_sp.coeff_zero_eq_leadingCoeff_mul_prod_roots
    have hc0_norm : ‖Q_C.coeff 0‖ = 1 := by
      dsimp only [Q_C]
      rw [Polynomial.coeff_map]
      change ‖(Q.coeff 0 : ℂ)‖ = 1
      rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, hQ_c0]
      norm_num
    have hlead_norm : ‖Q_C.leadingCoeff‖ = 1 := by
      have hlc : Q_C.leadingCoeff = (Q.leadingCoeff : ℂ) := by
        dsimp only [Q_C, Polynomial.leadingCoeff]
        rw [hQC_deg, Polynomial.coeff_map]
        rfl
      rw [hlc, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, hQ_lead]
      norm_num
    have hprod_norm : ‖Q_C.roots.prod‖ ≤ 1 := by
      have hn := congr_arg (‖·‖) hprod_eq
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hc0_norm,
        hlead_norm] at hn
      linarith
    exact exists_mem_multiset_norm_le_one hroots_ne hprod_norm
  obtain ⟨ζ₁, hζ₁_mem, hζ₁_le1⟩ := hexists_small_root hG_deg_pos hG_lead_abs hG0_abs
  obtain ⟨ζ₂, hζ₂_mem, hζ₂_le1⟩ := hexists_small_root hH_deg_pos hH_lead_abs hH0_abs
  set P_C : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPC_ne : P_C ≠ 0 := (hmonic.map (Int.castRingHom ℂ)).ne_zero
  have hPC_eq : P_C = Polynomial.X * (Polynomial.X - Polynomial.C (A : ℂ)) ^ (d - 1) - 1 := by
    dsimp only [P_C, P, dyadic2UnitDiscriminantPoly]
    rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 3
  have hroots_add : P_C.roots = (G.map (Int.castRingHom ℂ)).roots + (H.map (Int.castRingHom ℂ)).roots := by
    have hmap_mul : P_C = G.map (Int.castRingHom ℂ) * H.map (Int.castRingHom ℂ) := by
      dsimp only [P_C]
      rw [hGH, Polynomial.map_mul]
    rw [hmap_mul]
    exact Polynomial.roots_mul (hmap_mul ▸ hPC_ne)
  by_cases hEq : ζ₁ = ζ₂
  · -- Double root in ‖ζ₁‖ ≤ 1 contradicts P_C.derivative.eval ζ₁ ≠ 0
    subst hEq
    have hcount2 : 2 ≤ P_C.rootMultiplicity ζ₁ := by
      rw [← Polynomial.count_roots, hroots_add, Multiset.count_add]
      have h1 : 1 ≤ Multiset.count ζ₁ (G.map (Int.castRingHom ℂ)).roots :=
        Multiset.one_le_count_iff_mem.mpr hζ₁_mem
      have h2 : 1 ≤ Multiset.count ζ₁ (H.map (Int.castRingHom ℂ)).roots :=
        Multiset.one_le_count_iff_mem.mpr hζ₂_mem
      omega
    have hdvd2 : (Polynomial.X - Polynomial.C ζ₁) ^ 2 ∣ P_C :=
      (pow_dvd_pow _ hcount2).trans (Polynomial.pow_rootMultiplicity_dvd P_C ζ₁)
    have hderiv0 : P_C.derivative.eval ζ₁ = 0 := by
      rcases hdvd2 with ⟨R, hR⟩
      rw [hR, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
      simp
    have hderiv_val :
        P_C.derivative.eval ζ₁ =
          (ζ₁ - (A : ℂ)) ^ (d - 2) * ((d : ℂ) * ζ₁ - (A : ℂ)) := by
      rw [hPC_eq, Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
        Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
        Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, mul_one]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hd_sub : d - 1 = (d - 2) + 1 := by omega
      conv_lhs =>
        arg 1
        rw [hd_sub, pow_succ]
      have hd11 : d - 1 - 1 = d - 2 := by omega
      have hd_cast : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hd11, hd_cast]
      ring
    rw [hderiv_val] at hderiv0
    have hsubA_ne : ζ₁ - (A : ℂ) ≠ 0 := by
      intro h0
      have hnormA : ‖(A : ℂ)‖ = ‖ζ₁‖ := by
        have : ζ₁ = (A : ℂ) := sub_eq_zero.mp h0
        rw [this]
      rw [Complex.norm_natCast] at hnormA
      have : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge3
      linarith
    have hdζ_ne : (d : ℂ) * ζ₁ - (A : ℂ) ≠ 0 := by
      intro h0
      have hEqd : (A : ℂ) = (d : ℂ) * ζ₁ := (sub_eq_zero.mp h0).symm
      have hnormA := congr_arg (‖·‖) hEqd
      rw [Complex.norm_natCast, norm_mul, Complex.norm_natCast] at hnormA
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hdζ_le : (d : ℝ) * ‖ζ₁‖ ≤ (d : ℝ) := mul_le_of_le_one_right hd_nn hζ₁_le1
      have hAd : (d : ℝ) + 1 ≤ (A : ℝ) := by exact_mod_cast hk
      linarith
    exact mul_ne_zero (pow_ne_zero _ hsubA_ne) hdζ_ne hderiv0
  · -- Distinct roots ζ₁ ≠ ζ₂ in ‖ζ‖ ≤ 1 contradict geometric-difference contraction
    have hζ₁_root : P_C.eval ζ₁ = 0 := by
      have hmem : ζ₁ ∈ P_C.roots := by
        rw [hroots_add]; exact Multiset.mem_add.mpr (Or.inl hζ₁_mem)
      exact (Polynomial.mem_roots hPC_ne).mp hmem
    have hζ₂_root : P_C.eval ζ₂ = 0 := by
      have hmem : ζ₂ ∈ P_C.roots := by
        rw [hroots_add]; exact Multiset.mem_add.mpr (Or.inr hζ₂_mem)
      exact (Polynomial.mem_roots hPC_ne).mp hmem
    have heq₁ : ζ₁ * (ζ₁ - (A : ℂ)) ^ (d - 1) = 1 := by
      rw [hPC_eq] at hζ₁_root
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hζ₁_root
      exact sub_eq_zero.mp hζ₁_root
    have heq₂ : ζ₂ * (ζ₂ - (A : ℂ)) ^ (d - 1) = 1 := by
      rw [hPC_eq] at hζ₂_root
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hζ₂_root
      exact sub_eq_zero.mp hζ₂_root
    have hA_real : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge3
    have hlow₁ : (A : ℝ) - 1 ≤ ‖ζ₁ - (A : ℂ)‖ := by
      have htri : ‖(A : ℂ)‖ ≤ ‖ζ₁ - (A : ℂ)‖ + ‖ζ₁‖ := by
        have : (A : ℂ) = -(ζ₁ - (A : ℂ)) + ζ₁ := by ring
        conv_lhs => rw [this]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      rw [Complex.norm_natCast] at htri
      linarith
    have hlow₂ : (A : ℝ) - 1 ≤ ‖ζ₂ - (A : ℂ)‖ := by
      have htri : ‖(A : ℂ)‖ ≤ ‖ζ₂ - (A : ℂ)‖ + ‖ζ₂‖ := by
        have : (A : ℂ) = -(ζ₂ - (A : ℂ)) + ζ₂ := by ring
        conv_lhs => rw [this]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      rw [Complex.norm_natCast] at htri
      linarith
    have hup₁ : ‖ζ₁ - (A : ℂ)‖ ≤ (A : ℝ) + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_natCast]; linarith
    have hup₂ : ‖ζ₂ - (A : ℂ)‖ ≤ (A : ℝ) + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_natCast]; linarith
    have hζ₂_small : ‖ζ₂‖ * ((A : ℝ) - 1) ^ (d - 1) ≤ 1 := by
      have hn := congr_arg (‖·‖) heq₂
      rw [norm_mul, norm_pow, norm_one] at hn
      calc
        ‖ζ₂‖ * ((A : ℝ) - 1) ^ (d - 1)
          ≤ ‖ζ₂‖ * ‖ζ₂ - (A : ℂ)‖ ^ (d - 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith) hlow₂ _) (norm_nonneg _)
        _ = 1 := hn
    -- Algebraic difference identity:
    -- (ζ₁ - ζ₂) * (ζ₁ - A)^(d - 1) = -ζ₂ * (ζ₁ - ζ₂) * ∑_{j < d - 1} (ζ₁ - A)^j * (ζ₂ - A)^(d - 2 - j)
    have hgeom :
        (ζ₁ - (A : ℂ)) ^ (d - 1) - (ζ₂ - (A : ℂ)) ^ (d - 1) =
          (ζ₁ - ζ₂) *
            ∑ j ∈ Finset.range (d - 1),
              (ζ₁ - (A : ℂ)) ^ j * (ζ₂ - (A : ℂ)) ^ (d - 1 - 1 - j) := by
      have h := geom_sum₂_mul (ζ₁ - (A : ℂ)) (ζ₂ - (A : ℂ)) (d - 1)
      have hsub : (ζ₁ - (A : ℂ)) - (ζ₂ - (A : ℂ)) = ζ₁ - ζ₂ := by ring
      rw [hsub, mul_comm] at h
      exact h.symm
    have hdiff_id :
        (ζ₁ - (A : ℂ)) ^ (d - 1) =
          -ζ₂ * ∑ j ∈ Finset.range (d - 1),
            (ζ₁ - (A : ℂ)) ^ j * (ζ₂ - (A : ℂ)) ^ (d - 1 - 1 - j) := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hEq)
      have h0 : ζ₁ * (ζ₁ - (A : ℂ)) ^ (d - 1) - ζ₂ * (ζ₂ - (A : ℂ)) ^ (d - 1) = 0 := by
        rw [heq₁, heq₂, sub_self]
      calc
        (ζ₁ - ζ₂) * (ζ₁ - (A : ℂ)) ^ (d - 1)
          = (ζ₁ * (ζ₁ - (A : ℂ)) ^ (d - 1) - ζ₂ * (ζ₂ - (A : ℂ)) ^ (d - 1)) -
              ζ₂ * ((ζ₁ - (A : ℂ)) ^ (d - 1) - (ζ₂ - (A : ℂ)) ^ (d - 1)) := by ring
        _ = -ζ₂ * ((ζ₁ - (A : ℂ)) ^ (d - 1) - (ζ₂ - (A : ℂ)) ^ (d - 1)) := by
            rw [h0]; ring
        _ = (ζ₁ - ζ₂) * (-ζ₂ * ∑ j ∈ Finset.range (d - 1),
              (ζ₁ - (A : ℂ)) ^ j * (ζ₂ - (A : ℂ)) ^ (d - 1 - 1 - j)) := by
            rw [hgeom]; ring
    have hsum_norm :
        ‖∑ j ∈ Finset.range (d - 1),
          (ζ₁ - (A : ℂ)) ^ j * (ζ₂ - (A : ℂ)) ^ (d - 1 - 1 - j)‖ ≤
          ((d - 1 : ℕ) : ℝ) * ((A : ℝ) + 1) ^ (d - 2) := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ j ∈ Finset.range (d - 1),
            ‖(ζ₁ - (A : ℂ)) ^ j * (ζ₂ - (A : ℂ)) ^ (d - 1 - 1 - j)‖
          ≤ ∑ _j ∈ Finset.range (d - 1), ((A : ℝ) + 1) ^ (d - 2) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_lt : j < d - 1 := Finset.mem_range.mp hj
            rw [norm_mul, norm_pow, norm_pow]
            calc
              ‖ζ₁ - (A : ℂ)‖ ^ j * ‖ζ₂ - (A : ℂ)‖ ^ (d - 1 - 1 - j)
                ≤ ((A : ℝ) + 1) ^ j * ((A : ℝ) + 1) ^ (d - 1 - 1 - j) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hup₁ _)
                    (pow_le_pow_left₀ (norm_nonneg _) hup₂ _)
                    (by positivity) (by positivity)
              _ = ((A : ℝ) + 1) ^ (d - 2) := by
                  rw [← pow_add]
                  congr 1
                  omega
        _ = ((d - 1 : ℕ) : ℝ) * ((A : ℝ) + 1) ^ (d - 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hlhs_le :
        ((A : ℝ) - 1) ^ (2 * (d - 1)) ≤
          ((d - 1 : ℕ) : ℝ) * ((A : ℝ) + 1) ^ (d - 2) := by
      have hn := congr_arg (‖·‖) hdiff_id
      rw [norm_pow, norm_mul, norm_neg] at hn
      have h1 : ((A : ℝ) - 1) ^ (d - 1) ≤ ‖ζ₂‖ * (((d - 1 : ℕ) : ℝ) * ((A : ℝ) + 1) ^ (d - 2)) := by
        calc
          ((A : ℝ) - 1) ^ (d - 1) ≤ ‖ζ₁ - (A : ℂ)‖ ^ (d - 1) :=
            pow_le_pow_left₀ (by linarith) hlow₁ _
          _ = ‖ζ₂‖ * ‖∑ j ∈ Finset.range (d - 1),
                (ζ₁ - (A : ℂ)) ^ j * (ζ₂ - (A : ℂ)) ^ (d - 1 - 1 - j)‖ := hn
          _ ≤ ‖ζ₂‖ * (((d - 1 : ℕ) : ℝ) * ((A : ℝ) + 1) ^ (d - 2)) :=
            mul_le_mul_of_nonneg_left hsum_norm (norm_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith : 0 ≤ (A : ℝ) - 1) (d - 1))
      calc
        ((A : ℝ) - 1) ^ (2 * (d - 1))
          = ((A : ℝ) - 1) ^ (d - 1) * ((A : ℝ) - 1) ^ (d - 1) := by rw [two_mul, pow_add]
        _ ≤ ((A : ℝ) - 1) ^ (d - 1) *
              (‖ζ₂‖ * (((d - 1 : ℕ) : ℝ) * ((A : ℝ) + 1) ^ (d - 2))) := hmul
        _ = (‖ζ₂‖ * ((A : ℝ) - 1) ^ (d - 1)) *
              (((d - 1 : ℕ) : ℝ) * ((A : ℝ) + 1) ^ (d - 2)) := by ring
        _ ≤ 1 * (((d - 1 : ℕ) : ℝ) * ((A : ℝ) + 1) ^ (d - 2)) :=
            mul_le_mul_of_nonneg_right hζ₂_small (by positivity)
        _ = ((d - 1 : ℕ) : ℝ) * ((A : ℝ) + 1) ^ (d - 2) := one_mul _
    -- Contradict hlhs_le using A + 1 ≤ (A - 1)^2 and d - 1 < A - 1
    have hA_sq : (A : ℝ) + 1 ≤ ((A : ℝ) - 1) ^ 2 := by nlinarith
    have hd_lt_A : ((d - 1 : ℕ) : ℝ) < (A : ℝ) - 1 := by
      have : d + 1 ≤ A := hk
      have hnat : d - 1 < A - 1 := by omega
      have hc : ((d - 1 : ℕ) : ℝ) < ((A - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hA_sub : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rwa [hA_sub] at hc
    have hrhs_lt :
        ((d - 1 : ℕ) : ℝ) * ((A : ℝ) + 1) ^ (d - 2) < ((A : ℝ) - 1) ^ (2 * (d - 1)) := by
      have hpow_pos : 0 < ((A : ℝ) + 1) ^ (d - 2) := by positivity
      calc
        ((d - 1 : ℕ) : ℝ) * ((A : ℝ) + 1) ^ (d - 2)
          < ((A : ℝ) - 1) * ((A : ℝ) + 1) ^ (d - 2) :=
            mul_lt_mul_of_pos_right hd_lt_A hpow_pos
        _ ≤ ((A : ℝ) - 1) * (((A : ℝ) - 1) ^ 2) ^ (d - 2) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hA_sq (d - 2))
              (by linarith)
        _ = ((A : ℝ) - 1) ^ (2 * (d - 2) + 1) := by
            rw [← pow_mul, ← pow_succ']
        _ ≤ ((A : ℝ) - 1) ^ (2 * (d - 1)) :=
            pow_le_pow_right₀ (by linarith) (by omega)
    linarith

/-- Every `FinitePlace v` of `K` satisfies `v (α : K) ≤ 1` for algebraic integers `α ∈ 𝓞 K`, and
`v x < 1` (`x ≠ 0`) implies `(Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ (v x)⁻¹`. -/
private lemma finitePlace_ringOfIntegers_le_one_and_absNorm_le_inv
    {K : Type} [Field K] [NumberField K] (v : NumberField.FinitePlace K) :
    (∀ α : 𝓞 K, v (α : K) ≤ 1) ∧
      (∀ {x : K}, x ≠ 0 → v x < 1 →
        (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ (v x)⁻¹) := by
  have hN_gt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
  have hN_pos : (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by linarith
  have hv_eq :
      ∀ {x : K} (hx : x ≠ 0),
        v x = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
          (WithZero.log (v.maximalIdeal.valuation K x)) := by
    intro x hx
    conv_lhs => rw [← NumberField.FinitePlace.mk_maximalIdeal v]
    rw [NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding,
      NumberField.HeightOneSpectrum.adicAbv_def,
      WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).mpr hx)]
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · intro α
    by_cases hα0 : (α : K) = 0
    · rw [hα0]; simp
    · rw [hv_eq hα0]
      have hval_le1 : v.maximalIdeal.valuation K (α : K) ≤ 1 :=
        v.maximalIdeal.valuation_le_one α
      have hlog_le0 : WithZero.log (v.maximalIdeal.valuation K (α : K)) ≤ 0 := by
        have hne : v.maximalIdeal.valuation K (α : K) ≠ 0 :=
          (Valuation.ne_zero_iff _).mpr hα0
        rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_le_exp] at hval_le1
        exact hval_le1
      exact zpow_le_one_of_nonpos₀ hN_gt1.le hlog_le0
  · intro x hx hv_lt1
    rw [hv_eq hx] at hv_lt1 ⊢
    have hlog_lt0 : WithZero.log (v.maximalIdeal.valuation K x) < 0 := by
      by_contra hge
      push Not at hge
      have : (1 : ℝ) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
          (WithZero.log (v.maximalIdeal.valuation K x)) :=
        one_le_zpow₀ hN_gt1.le hge
      linarith
    have hlog_le_neg1 : WithZero.log (v.maximalIdeal.valuation K x) ≤ -1 := by omega
    have hzpow_le :
        (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
          (WithZero.log (v.maximalIdeal.valuation K x)) ≤
          (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-1 : ℤ) :=
      zpow_le_zpow_right₀ hN_gt1.le hlog_le_neg1
    have hzpow_pos :
        0 < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
          (WithZero.log (v.maximalIdeal.valuation K x)) :=
      zpow_pos hN_pos _
    rw [zpow_neg_one] at hzpow_le
    exact (le_inv_comm₀ hN_pos hzpow_pos).mpr hzpow_le

/-- **All-Degree Two-Unit Discriminant Witness Theorem**:
For every degree `d ≥ 2` and every `k : ℕ` with `d + 1 ≤ 2 ^ k`, there exist an algebraic number
field `F : Type` (`[Field F] [NumberField F]`) of degree `Module.finrank ℚ F = d` and an element
`x ∈ F \ {0, 1}` satisfying simultaneously:
1. `logarithmicRadical x ≤ Real.log 2`,
2. `(k : ℝ) * Real.log 2 ≤ absoluteLogHeight x`, and
3. `Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) ≤ Real.log (((d : ℝ) + 1) * ((2 : ℝ) ^ k + 1))`. -/
theorem exists_dyadic2Unit_discriminant_abc_witness {d k : ℕ} (hd : 2 ≤ d) (hk : d + 1 ≤ 2 ^ k) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (x : F),
      Module.finrank ℚ F = d ∧
      x ≠ 0 ∧ x ≠ 1 ∧
      logarithmicRadical x ≤ Real.log 2 ∧
      (k : ℝ) * Real.log 2 ≤ absoluteLogHeight x ∧
      Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) ≤
        Real.log (((d : ℝ) + 1) * ((2 : ℝ) ^ k + 1)) := by
  set P : ℤ[X] := dyadic2UnitDiscriminantPoly d k
  obtain ⟨hP_monic, hP_deg⟩ := monic_and_natDegree_dyadic2UnitDiscriminantPoly hd k
  have hP_irr : Irreducible (P.map (Int.castRingHom ℚ)) :=
    irreducible_dyadic2UnitDiscriminantPoly hd hk
  set f_Q : ℚ[X] := P.map (Int.castRingHom ℚ)
  have hf_Q_monic : f_Q.Monic := hP_monic.map (Int.castRingHom ℚ)
  have hf_Q_deg : f_Q.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP_deg]
  have : Fact (Irreducible f_Q) := ⟨hP_irr⟩
  let F : Type := AdjoinRoot f_Q
  let pb := AdjoinRoot.powerBasis hP_irr.ne_zero
  have : FiniteDimensional ℚ F := pb.finite
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  have : NumberField F :=
    { to_charZero := inferInstance
      to_finiteDimensional := inferInstance }
  have hfinrank : Module.finrank ℚ F = d := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hf_Q_deg]
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := by
    have : 0 < d := by omega
    exact_mod_cast this
  set A : ℕ := 2 ^ k
  have hA_pos : 0 < A := Nat.pow_pos (by decide)
  have hAF_ne : (A : F) ≠ 0 := Nat.cast_ne_zero.mpr hA_pos.ne'
  set θ : F := AdjoinRoot.root f_Q
  have hθ_eval_Z : Polynomial.eval₂ (algebraMap ℤ F) θ P = 0 := by
    have hcomp : (AdjoinRoot.of f_Q).comp (Int.castRingHom ℚ) = algebraMap ℤ F := by
      ext z; simp
    rw [← hcomp, ← Polynomial.eval₂_map]
    exact AdjoinRoot.eval₂_root f_Q
  have hθ_aeval_fQ : Polynomial.aeval θ f_Q = 0 := by
    have halg_of : algebraMap ℚ F = AdjoinRoot.of f_Q := by ext r; simp
    dsimp only [θ]
    rw [Polynomial.aeval_def, halg_of, AdjoinRoot.eval₂_root]
  -- Fundamental two-unit equation: θ * (θ - A)^(d - 1) = 1 in F
  have hθ_unit_eq : θ * (θ - (A : F)) ^ (d - 1) = 1 := by
    have hroot : Polynomial.eval₂ (algebraMap ℤ F) θ
        (Polynomial.X * (Polynomial.X - Polynomial.C ((2 ^ k : ℕ) : ℤ)) ^ (d - 1) - 1) = 0 :=
      hθ_eval_Z
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_C, eq_intCast, Int.cast_natCast] at hroot
    exact sub_eq_zero.mp hroot
  have hθ_ne : θ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hθ_unit_eq; exact zero_ne_one hθ_unit_eq
  have hθA_ne : θ - (A : F) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega), mul_zero] at hθ_unit_eq
    exact zero_ne_one hθ_unit_eq
  -- Integrality of θ and θ - A in 𝓞 F
  have hθ_int : IsIntegral ℤ θ := ⟨P, hP_monic, hθ_eval_Z⟩
  let θ_O : 𝓞 F := ⟨θ, hθ_int⟩
  let θA_O : 𝓞 F := θ_O - (A : 𝓞 F)
  have hθA_coe : (θA_O : F) = θ - (A : F) := by
    dsimp only [θA_O, θ_O]
    push_cast; rfl
  -- At every finite place v of F, v θ = 1 and v (θ - A) = 1
  have hv_units : ∀ v : NumberField.FinitePlace F, v θ = 1 ∧ v (θ - (A : F)) = 1 := by
    intro v
    have hle_θ : v θ ≤ 1 := (finitePlace_ringOfIntegers_le_one_and_absNorm_le_inv v).1 θ_O
    have hle_θA : v (θ - (A : F)) ≤ 1 := by
      rw [← hθA_coe]
      exact (finitePlace_ringOfIntegers_le_one_and_absNorm_le_inv v).1 θA_O
    have hprod1 : v θ * (v (θ - (A : F))) ^ (d - 1) = 1 := by
      rw [← map_pow, ← map_mul, hθ_unit_eq, map_one]
    have hpow_le1 : (v (θ - (A : F))) ^ (d - 1) ≤ 1 :=
      pow_le_one₀ (apply_nonneg v _) hle_θA
    have hvθ_pos : 0 < v θ := v.val.pos hθ_ne
    have hpow_pos : 0 < (v (θ - (A : F))) ^ (d - 1) := pow_pos (v.val.pos hθA_ne) _
    have hvθ_eq1 : v θ = 1 := by
      apply le_antisymm hle_θ
      have : 1 = v θ * (v (θ - (A : F))) ^ (d - 1) := hprod1.symm
      nlinarith
    have hpow_eq1 : (v (θ - (A : F))) ^ (d - 1) = 1 := by
      rw [hvθ_eq1, one_mul] at hprod1; exact hprod1
    have hvθA_eq1 : v (θ - (A : F)) = 1 := by
      apply le_antisymm hle_θA
      by_contra hlt
      push Not at hlt
      have hpow_lt : (v (θ - (A : F))) ^ (d - 1) < 1 ^ (d - 1) :=
        pow_lt_pow_left₀ hlt (apply_nonneg v _) (by omega)
      rw [one_pow] at hpow_lt
      linarith
    exact ⟨hvθ_eq1, hvθA_eq1⟩
  -- Define x = θ / 2^k ∈ F \ {0, 1}
  set x : F := θ / (A : F)
  have hx0 : x ≠ 0 := div_ne_zero hθ_ne hAF_ne
  have hx1 : x ≠ 1 := by
    intro h1
    have : θ = (A : F) := (div_eq_one_iff_eq hAF_ne).mp h1
    exact hθA_ne (sub_eq_zero.mpr this)
  -- Product formula on (2 : F): ∏ᶠ v, (v (2 : F))⁻¹ = 2 ^ d
  have h2F_ne : (2 : F) ≠ 0 := by norm_num
  have hprod_two : (∏ᶠ v : NumberField.FinitePlace F, v (2 : F)) = ((2 : ℝ) ^ d)⁻¹ := by
    have hp := NumberField.prod_abs_eq_one h2F_ne
    have hinf2 : (∏ w : NumberField.InfinitePlace F, w (2 : F) ^ w.mult) = (2 : ℝ) ^ d := by
      have hw2 : ∀ w : NumberField.InfinitePlace F, w (2 : F) = 2 := by
        intro w
        rw [← NumberField.InfinitePlace.norm_embedding_eq w (2 : F), map_ofNat, Complex.norm_two]
      simp_rw [hw2]
      rw [Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq, hfinrank]
    rw [hinf2] at hp
    exact eq_inv_of_mul_eq_one_right hp
  have hv2_le1 : ∀ v : NumberField.FinitePlace F, v (2 : F) ≤ 1 := by
    intro v
    have h := (finitePlace_ringOfIntegers_le_one_and_absNorm_le_inv v).1 (2 : 𝓞 F)
    push_cast at h
    exact h
  -- Estimate 1: logarithmicRadical x ≤ Real.log 2
  have hrad_le : logarithmicRadical x ≤ Real.log 2 := by
    have hrad_sum := finrank_mul_logarithmicRadical_eq hx0 hx1
    rw [hfinrank] at hrad_sum
    -- Every v ∈ abcFinSupport x hx0 hx1 satisfies v (2 : F) < 1, hence absNorm v ≤ (v 2)⁻¹
    have hv_in_supp :
        ∀ v ∈ abcFinSupport x hx0 hx1,
          (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ (v (2 : F))⁻¹ := by
      intro v hv
      have hmem := (mem_abcFinSupport_iff hx0 hx1 v).mp hv
      have hvx : v x = (v (2 : F))⁻¹ ^ k := by
        dsimp only [x, A]
        rw [map_div₀, (hv_units v).1, Nat.cast_pow, Nat.cast_ofNat, map_pow, one_div, inv_pow]
      have hv1x : v (1 - x) = (v (2 : F))⁻¹ ^ k := by
        have h1x_eq : 1 - x = -((θ - (A : F)) / (A : F)) := by
          dsimp only [x]
          rw [sub_div, div_self hAF_ne]
          ring
        rw [h1x_eq, map_neg_eq_map, map_div₀, (hv_units v).2]
        dsimp only [A]
        rw [Nat.cast_pow, Nat.cast_ofNat, map_pow, one_div, inv_pow]
      have hv2_ne1 : v (2 : F) ≠ 1 := by
        intro h1
        rcases hmem with hne | hne
        · apply hne; rw [hvx, h1, inv_one, one_pow]
        · apply hne; rw [hv1x, h1, inv_one, one_pow]
      have hv2_lt1 : v (2 : F) < 1 := lt_of_le_of_ne (hv2_le1 v) hv2_ne1
      exact (finitePlace_ringOfIntegers_le_one_and_absNorm_le_inv v).2 h2F_ne hv2_lt1
    have hprod_norm_le :
        (∏ v ∈ abcFinSupport x hx0 hx1, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
          (2 : ℝ) ^ d := by
      have h1 :
          (∏ v ∈ abcFinSupport x hx0 hx1, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
            ∏ v ∈ abcFinSupport x hx0 hx1, (v (2 : F))⁻¹ := by
        refine Finset.prod_le_prod₀ (fun v _ => by positivity) (fun v hv => hv_in_supp v hv)
      refine h1.trans ?_
      -- Compare finite product over abcFinSupport with finprod over all FinitePlace F
      have hsupp2 : (fun v : NumberField.FinitePlace F => (v (2 : F))⁻¹).HasFiniteMulSupport := by
        refine Set.Finite.subset (NumberField.FinitePlace.hasFiniteMulSupport h2F_ne) fun v hv => ?_
        rw [Function.mem_mulSupport] at hv ⊢
        intro h1; apply hv; rw [h1, inv_one]
      let S_all : Finset (NumberField.FinitePlace F) :=
        abcFinSupport x hx0 hx1 ∪ hsupp2.toFinset
      have hsub1 : abcFinSupport x hx0 hx1 ⊆ S_all := Finset.subset_union_left
      have hprod_S :
          (∏ v ∈ abcFinSupport x hx0 hx1, (v (2 : F))⁻¹) ≤ ∏ v ∈ S_all, (v (2 : F))⁻¹ := by
        refine Finset.prod_le_prod_of_subset_of_one_le₀ hsub1
          (fun v _ => inv_nonneg.mpr (apply_nonneg v _)) ?_
        intro v _ _
        exact (one_le_inv₀ (show 0 < v (2 : F) from v.val.pos h2F_ne)).mpr (hv2_le1 v)
      have hS_eq_finprod :
          (∏ v ∈ S_all, (v (2 : F))⁻¹) = ∏ᶠ v : NumberField.FinitePlace F, (v (2 : F))⁻¹ := by
        symm
        refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
        exact Finset.mem_union_right _ (hsupp2.mem_toFinset.mpr hv)
      have hfinprod_inv :
          (∏ᶠ v : NumberField.FinitePlace F, (v (2 : F))⁻¹) = (2 : ℝ) ^ d := by
        have hmul_fin :
            (∏ᶠ v : NumberField.FinitePlace F, v (2 : F)) *
              (∏ᶠ v : NumberField.FinitePlace F, (v (2 : F))⁻¹) = 1 := by
          rw [← finprod_mul_distrib (NumberField.FinitePlace.hasFiniteMulSupport h2F_ne) hsupp2]
          convert finprod_one with v
          exact mul_inv_cancel₀ (show 0 < v (2 : F) from v.val.pos h2F_ne).ne'
        rw [hprod_two] at hmul_fin
        have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
        linarith [(inv_mul_eq_one₀ h2d_ne).mp hmul_fin |>.symm]
      rw [hS_eq_finprod, hfinprod_inv] at hprod_S
      exact hprod_S
    have hnorm_pos :
        ∀ v ∈ abcFinSupport x hx0 hx1,
          (0 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      intro v _
      have hgt1 : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
      linarith
    have hlog_prod :=
      Real.log_le_log (Finset.prod_pos hnorm_pos) hprod_norm_le
    rw [Real.log_prod (fun v hv => (hnorm_pos v hv).ne'), Real.log_pow, ← hrad_sum] at hlog_prod
    exact (mul_le_mul_iff_right₀ hd_pos_real).mp hlog_prod
  -- Estimate 2: (k : ℝ) * Real.log 2 ≤ absoluteLogHeight x
  have hht_ge : (k : ℝ) * Real.log 2 ≤ absoluteLogHeight x := by
    have hmul_ht : ((2 : ℝ) ^ d) ^ k ≤ Height.mulHeight₁ x := by
      rw [NumberField.mulHeight₁_eq x]
      have hinf_ge1 : (1 : ℝ) ≤ ∏ w : NumberField.InfinitePlace F, max (w x) 1 ^ w.mult := by
        calc
          (1 : ℝ) = ∏ _w : NumberField.InfinitePlace F, (1 : ℝ) := by simp
          _ ≤ ∏ w : NumberField.InfinitePlace F, max (w x) 1 ^ w.mult :=
              Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun _ _ =>
                one_le_pow₀ (le_max_right _ _)
      have hfin_eq :
          (∏ᶠ v : NumberField.FinitePlace F, max (v x) 1) = ((2 : ℝ) ^ d) ^ k := by
        have hvx_eq :
            ∀ v : NumberField.FinitePlace F, max (v x) 1 = ((v (2 : F))⁻¹) ^ k := by
          intro v
          have hvx_val : v x = ((v (2 : F))⁻¹) ^ k := by
            dsimp only [x, A]
            rw [map_div₀, (hv_units v).1, Nat.cast_pow, Nat.cast_ofNat, map_pow, one_div, inv_pow]
          rw [hvx_val]
          exact max_eq_left
            (one_le_pow₀ ((one_le_inv₀ (show 0 < v (2 : F) from v.val.pos h2F_ne)).mpr (hv2_le1 v)))
        simp_rw [hvx_eq]
        have hsupp_inv : (fun v : NumberField.FinitePlace F => (v (2 : F))⁻¹).HasFiniteMulSupport := by
          refine Set.Finite.subset (NumberField.FinitePlace.hasFiniteMulSupport h2F_ne) fun v hv => ?_
          rw [Function.mem_mulSupport] at hv ⊢
          intro h1; apply hv; rw [h1, inv_one]
        have hpow_finprod :
            ∀ m : ℕ,
              (∏ᶠ v : NumberField.FinitePlace F, ((v (2 : F))⁻¹) ^ m) =
                (∏ᶠ v : NumberField.FinitePlace F, (v (2 : F))⁻¹) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            simp_rw [pow_succ]
            have hsupp_m :
                (fun v : NumberField.FinitePlace F => ((v (2 : F))⁻¹) ^ m).HasFiniteMulSupport := by
              refine Set.Finite.subset hsupp_inv fun v hv => ?_
              rw [Function.mem_mulSupport] at hv ⊢
              intro h1; apply hv; rw [h1, one_pow]
            rw [finprod_mul_distrib hsupp_m hsupp_inv, ih, ← pow_succ]
        rw [hpow_finprod k]
        congr 1
        have hmul_fin :
            (∏ᶠ v : NumberField.FinitePlace F, v (2 : F)) *
              (∏ᶠ v : NumberField.FinitePlace F, (v (2 : F))⁻¹) = 1 := by
          rw [← finprod_mul_distrib (NumberField.FinitePlace.hasFiniteMulSupport h2F_ne) hsupp_inv]
          convert finprod_one with v
          exact mul_inv_cancel₀ (show 0 < v (2 : F) from v.val.pos h2F_ne).ne'
        rw [hprod_two] at hmul_fin
        have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
        linarith [(inv_mul_eq_one₀ h2d_ne).mp hmul_fin |>.symm]
      rw [hfin_eq]
      nlinarith [show (0 : ℝ) < ((2 : ℝ) ^ d) ^ k by positivity]
    have hlog_ht := Real.log_le_log (by positivity) hmul_ht
    rw [← Height.logHeight₁_eq_log_mulHeight₁, Real.log_pow, Real.log_pow] at hlog_ht
    unfold absoluteLogHeight
    rw [hfinrank, le_div_iff₀ hd_pos_real]
    linarith
  -- Estimate 3: Real.log |(NumberField.discr F : ℝ)| / d ≤ Real.log ((d + 1) * (2 ^ k + 1))
  have hdisc_le :
      Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) ≤
        Real.log (((d : ℝ) + 1) * ((2 : ℝ) ^ k + 1)) := by
    -- 3a: |NumberField.discr F| ≤ |Algebra.discr ℚ pb.basis|
    let v_O : Fin pb.dim → 𝓞 F := fun i => θ_O ^ (i : ℕ)
    have hv_O_coe : ∀ i : Fin pb.dim, (v_O i : F) = pb.basis i := by
      intro i
      rw [pb.basis_eq_pow]
      dsimp only [v_O, θ_O]
      push_cast
      rfl
    have hdiscr_Z_cast : ((Algebra.discr ℤ v_O : ℤ) : ℚ) = Algebra.discr ℚ pb.basis := by
      have htr_loc : ∀ a : 𝓞 F, ((Algebra.trace ℤ (𝓞 F) a : ℤ) : ℚ) = Algebra.trace ℚ F (a : F) :=
        fun a => (Algebra.trace_localization ℤ (nonZeroDivisors ℤ) (Rₘ := ℚ) (Sₘ := F) a).symm
      rw [Algebra.discr_def, Algebra.discr_def]
      rw [← eq_intCast (Int.castRingHom ℚ), RingHom.map_det]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
        Algebra.traceForm_apply, eq_intCast, htr_loc]
      have hv_mul : ((v_O i * v_O j : 𝓞 F) : F) = pb.basis i * pb.basis j := by
        rw [pb.basis_eq_pow, pb.basis_eq_pow]
        dsimp only [v_O, θ_O]
        push_cast
        rfl
      rw [hv_mul]
    have hrank_Z : Module.finrank ℤ (𝓞 F) = pb.dim := by
      rw [NumberField.RingOfIntegers.rank F, pb.finrank]
    let b_Z : Module.Basis (Fin pb.dim) ℤ (𝓞 F) := Module.finBasisOfFinrankEq ℤ (𝓞 F) hrank_Z
    let M_tr : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := fun i j => b_Z.repr (v_O i) j
    have hmulVec : (M_tr.map ⇑(algebraMap ℤ (𝓞 F))).mulVec ⇑b_Z = v_O := by
      funext i
      rw [Matrix.mulVec, dotProduct]
      conv_rhs => rw [← b_Z.sum_repr (v_O i)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.map_apply, Algebra.smul_def]
    have hdiscr_mulVec : Algebra.discr ℤ v_O = M_tr.det ^ 2 * NumberField.discr F := by
      rw [← hmulVec, Algebra.discr_of_matrix_mulVec, NumberField.discr_eq_discr F b_Z]
    have hdiscr_Q_ne : Algebra.discr ℚ pb.basis ≠ 0 :=
      Algebra.discr_not_zero_of_basis ℚ pb.basis
    have hMdet_ne : M_tr.det ≠ 0 := by
      intro h0
      apply hdiscr_Q_ne
      rw [← hdiscr_Z_cast, hdiscr_mulVec, h0, zero_pow (by decide), zero_mul, Int.cast_zero]
    have hdisc_F_le_pb : |(NumberField.discr F : ℝ)| ≤ |(Algebra.discr ℚ pb.basis : ℝ)| := by
      have hsq_ge1 : (1 : ℤ) ≤ M_tr.det ^ 2 := by
        have h1 : (1 : ℤ) ≤ |M_tr.det| := Int.one_le_abs hMdet_ne
        nlinarith [sq_abs M_tr.det]
      have habs_int : |NumberField.discr F| ≤ |Algebra.discr ℤ v_O| := by
        rw [hdiscr_mulVec, abs_mul, abs_of_nonneg (sq_nonneg M_tr.det)]
        nlinarith [abs_nonneg (NumberField.discr F)]
      have hcast_eq : (Algebra.discr ℚ pb.basis : ℝ) = ((Algebra.discr ℤ v_O : ℤ) : ℝ) := by
        rw [← hdiscr_Z_cast]; push_cast; rfl
      rw [hcast_eq]
      exact_mod_cast habs_int
    -- 3b: Algebra.discr_powerBasis_eq_norm & |Algebra.norm ℚ (θ - A)| = 1
    have hmin_gen : minpoly ℚ pb.gen = f_Q := by
      symm
      have hpb_gen : pb.gen = θ := AdjoinRoot.powerBasis_gen hP_irr.ne_zero
      rw [hpb_gen]
      exact minpoly.eq_of_irreducible_of_monic hP_irr hθ_aeval_fQ hf_Q_monic
    have hdiscr_norm_eq :
        |(Algebra.discr ℚ pb.basis : ℝ)| =
          |(Algebra.norm ℚ (Polynomial.aeval θ f_Q.derivative) : ℝ)| := by
      have hpb_gen : pb.gen = θ := AdjoinRoot.powerBasis_gen hP_irr.ne_zero
      have hdfQ_min : f_Q.derivative = (minpoly ℚ pb.gen).derivative := by
        rw [hmin_gen]
      have hdiscr_eq :
          Algebra.discr ℚ pb.basis =
            (-1) ^ (Module.finrank ℚ (AdjoinRoot f_Q) * (Module.finrank ℚ (AdjoinRoot f_Q) - 1) / 2) *
              Algebra.norm ℚ (Polynomial.aeval θ f_Q.derivative) := by
        rw [hdfQ_min, ← hpb_gen]
        convert Algebra.discr_powerBasis_eq_norm ℚ pb <;> exact Subsingleton.elim _ _
      rw [hdiscr_eq]
      push_cast
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hderiv_eval_θ :
        Polynomial.aeval θ f_Q.derivative =
          (θ - (A : F)) ^ (d - 2) * ((d : F) * θ - (A : F)) := by
      have hfQ_eq : f_Q = Polynomial.X * (Polynomial.X - Polynomial.C (A : ℚ)) ^ (d - 1) - 1 := by
        dsimp only [f_Q, P, dyadic2UnitDiscriminantPoly, A]
        rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_X,
          Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          eq_intCast, Int.cast_natCast]
      have hdfQ :
          f_Q.derivative =
            (Polynomial.X - Polynomial.C (A : ℚ)) ^ (d - 1) +
              Polynomial.X *
                (Polynomial.C ((d - 1 : ℕ) : ℚ) *
                  (Polynomial.X - Polynomial.C (A : ℚ)) ^ (d - 2)) := by
        rw [hfQ_eq, Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
          Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
          Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, mul_one]
        have hsub2 : d - 1 - 1 = d - 2 := by omega
        rw [hsub2]
      rw [hdfQ, map_add, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        map_mul, Polynomial.aeval_C, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      have halg_A : (algebraMap ℚ F) (A : ℚ) = (A : F) := map_natCast (algebraMap ℚ F) A
      have halg_d1 : (algebraMap ℚ F) ((d - 1 : ℕ) : ℚ) = (d : F) - 1 := by
        rw [map_natCast, Nat.cast_sub (by omega), Nat.cast_one]
      rw [halg_A, halg_d1]
      have hd_sub : d - 1 = (d - 2) + 1 := by omega
      conv_lhs => arg 1; rw [hd_sub, pow_succ]
      ring
    have hnorm_θA_abs : |(Algebra.norm ℚ (θ - (A : F)) : ℝ)| = 1 := by
      have hunit_Z : θ_O * θA_O ^ (d - 1) = 1 := by
        apply FaithfulSMul.algebraMap_injective (𝓞 F) F
        dsimp only [θA_O]
        rw [map_mul, map_pow, map_sub, map_natCast, map_one]
        exact hθ_unit_eq
      have hnm_Z := congr_arg (Algebra.norm ℤ) hunit_Z
      rw [map_mul, map_pow, map_one] at hnm_Z
      have habs_Z : (Algebra.norm ℤ θA_O).natAbs = 1 := by
        have hm := congr_arg Int.natAbs hnm_Z
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_one] at hm
        have hpow1 : ((Algebra.norm ℤ θA_O).natAbs) ^ (d - 1) = 1 :=
          Nat.eq_one_of_mul_eq_one_left hm
        by_contra hne1
        rcases Nat.eq_zero_or_pos (Algebra.norm ℤ θA_O).natAbs with h0 | hpos
        · rw [h0, zero_pow (by omega)] at hpow1; exact zero_ne_one hpow1
        · have hge2 : 2 ≤ (Algebra.norm ℤ θA_O).natAbs := by omega
          have : 2 ≤ ((Algebra.norm ℤ θA_O).natAbs) ^ (d - 1) :=
            le_trans hge2 (Nat.le_self_pow (by omega) _)
          omega
      have hnm_loc : Algebra.norm ℚ (θ - (A : F)) = (Algebra.norm ℤ θA_O : ℚ) := by
        rw [← hθA_coe]
        simpa using Algebra.norm_localization ℤ (nonZeroDivisors ℤ) (Rₘ := ℚ) (Sₘ := F) θA_O
      rw [hnm_loc]
      push_cast
      rw [← Int.cast_abs, ← Int.natCast_natAbs, habs_Z]
      norm_num
    -- 3c: Bound |Algebra.norm ℚ (d * θ - A)| ≤ ((d + 1) * (A + 1)) ^ d via embeddings F →ₐ[ℚ] ℂ
    have hnorm_dθA_le :
        |(Algebra.norm ℚ ((d : F) * θ - (A : F)) : ℝ)| ≤
          (((d : ℝ) + 1) * ((A : ℝ) + 1)) ^ d := by
      have hemb_prod :
          (algebraMap ℚ ℂ) (Algebra.norm ℚ ((d : F) * θ - (A : F))) =
            ∏ σ : F →ₐ[ℚ] ℂ, σ ((d : F) * θ - (A : F)) :=
        Algebra.norm_eq_prod_embeddings ℚ ℂ ((d : F) * θ - (A : F))
      have hnorm_C := congr_arg (‖·‖) hemb_prod
      have hlhs_C :
          ‖(algebraMap ℚ ℂ) (Algebra.norm ℚ ((d : F) * θ - (A : F)))‖ =
            |(Algebra.norm ℚ ((d : F) * θ - (A : F)) : ℝ)| := by
        rw [eq_ratCast, Complex.norm_ratCast]
      rw [hlhs_C, norm_prod] at hnorm_C
      rw [hnorm_C]
      have hσ_bound :
          ∀ σ : F →ₐ[ℚ] ℂ, ‖σ ((d : F) * θ - (A : F))‖ ≤ ((d : ℝ) + 1) * ((A : ℝ) + 1) := by
        intro σ
        have hσθ_le : ‖σ θ‖ ≤ (A : ℝ) + 1 := by
          by_contra hgt
          push Not at hgt
          have hσ_unit := congr_arg σ hθ_unit_eq
          rw [map_mul, map_pow, map_sub, map_natCast, map_one] at hσ_unit
          have hn1 := congr_arg (‖·‖) hσ_unit
          rw [norm_mul, norm_pow, norm_one] at hn1
          have hsub_gt1 : 1 < ‖σ θ - (A : ℂ)‖ := by
            have htri : ‖σ θ‖ ≤ ‖σ θ - (A : ℂ)‖ + ‖(A : ℂ)‖ := by
              have : σ θ = (σ θ - (A : ℂ)) + (A : ℂ) := by ring
              conv_lhs => rw [this]
              exact norm_add_le _ _
            rw [Complex.norm_natCast] at htri
            linarith
          have hpow_gt1 : 1 ≤ ‖σ θ - (A : ℂ)‖ ^ (d - 1) := one_le_pow₀ hsub_gt1.le
          have hA_nn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
          nlinarith
        rw [map_sub, map_mul, map_natCast, map_natCast]
        calc
          ‖(d : ℂ) * σ θ - (A : ℂ)‖
            ≤ ‖(d : ℂ) * σ θ‖ + ‖(A : ℂ)‖ := norm_sub_le _ _
          _ = (d : ℝ) * ‖σ θ‖ + (A : ℝ) := by
              rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
          _ ≤ (d : ℝ) * ((A : ℝ) + 1) + (A : ℝ) := by
              have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
              nlinarith
          _ ≤ ((d : ℝ) + 1) * ((A : ℝ) + 1) := by linarith
      have hcard_emb : Fintype.card (F →ₐ[ℚ] ℂ) = d := by
        rw [AlgHom.card ℚ F ℂ, hfinrank]
      calc
        ∏ σ : F →ₐ[ℚ] ℂ, ‖σ ((d : F) * θ - (A : F))‖
          ≤ ∏ _σ : F →ₐ[ℚ] ℂ, (((d : ℝ) + 1) * ((A : ℝ) + 1)) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => hσ_bound σ)
        _ = (((d : ℝ) + 1) * ((A : ℝ) + 1)) ^ d := by
            rw [Finset.prod_const, Finset.card_univ, hcard_emb]
    have hdisc_F_bound :
        |(NumberField.discr F : ℝ)| ≤ (((d : ℝ) + 1) * ((2 : ℝ) ^ k + 1)) ^ d := by
      refine hdisc_F_le_pb.trans ?_
      rw [hdiscr_norm_eq, hderiv_eval_θ, map_mul, map_pow]
      push_cast
      rw [abs_mul, abs_pow, hnorm_θA_abs, one_pow, one_mul]
      simpa [A] using hnorm_dθA_le
    have hdisc_pos : (0 : ℝ) < |(NumberField.discr F : ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
    have hlog_d := Real.log_le_log hdisc_pos hdisc_F_bound
    rw [Real.log_pow] at hlog_d
    rwa [div_le_iff₀ hd_pos_real, mul_comm]
  exact ⟨AdjoinRoot f_Q, inferInstance, ‹NumberField F›, x, hfinrank, hx0, hx1, hrad_le,
    hht_ge, hdisc_le⟩

/-- **Sharpness of Full Discriminant Weight `1` in Degree-Uniform Number-Field `abc` Across All
Degrees `d ≥ 2`**:
For **every** field degree `d ≥ 2`, **every** radical multiplier `C_rad : ℝ` (arbitrarily large),
**every** normalized discriminant weight `κ_disc < 1` (in particular `κ_disc = 0`), and **every**
additive constant `C_add : ℝ`, there exist an algebraic number field `F : Type` of degree
`[F : ℚ] = d` and `x ∈ F \ {0, 1}` violating
`absoluteLogHeight x ≤ C_rad * logarithmicRadical x + κ_disc * (log |discr F| / d) + C_add`. -/
theorem not_degree_uniform_abc_without_full_discriminant_weight
    {d : ℕ} (hd : 2 ≤ d) (C_rad κ_disc C_add : ℝ) (hκ : κ_disc < 1) :
    ¬ (∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
        ∀ x : F, x ≠ 0 → x ≠ 1 →
          absoluteLogHeight x ≤
            C_rad * logarithmicRadical x +
              κ_disc * (Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) + C_add) := by
  intro hall
  set κ₀ : ℝ := max κ_disc 0
  have hκ₀_nn : 0 ≤ κ₀ := le_max_right _ _
  have hκ₀_lt1 : κ₀ < 1 := max_lt hκ zero_lt_one
  have hgap_pos : 0 < (1 - κ₀) * Real.log 2 :=
    mul_pos (by linarith) (Real.log_pos (by norm_num))
  set B_const : ℝ :=
    max C_rad 0 * Real.log 2 + κ₀ * Real.log (2 * ((d : ℝ) + 1)) + max C_add 0 + 1
  -- Pick k ≥ d + 1 such that B_const < (1 - κ₀) * log 2 * k
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (B_const / ((1 - κ₀) * Real.log 2))
  let k : ℕ := max (d + 1) k₁
  have hk_pow : d + 1 ≤ 2 ^ k := by
    have h1 : d + 1 ≤ k := le_max_left _ _
    exact h1.trans Nat.lt_two_pow_self.le
  obtain ⟨F, hField, hNF, x, hfinrank, hx0, hx1, hrad_le, hht_ge, hdisc_le⟩ :=
    exists_dyadic2Unit_discriminant_abc_witness hd hk_pow
  let : Field F := hField
  have : NumberField F := hNF
  have hspec := hall F hfinrank x hx0 hx1
  have hrad_nn : 0 ≤ logarithmicRadical x := logarithmicRadical_nonneg x
  have hdisc_nn : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / (d : ℝ) := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| :=
      Int.one_le_abs (NumberField.discr_ne_zero F)
    have h1R : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by exact_mod_cast h1
    exact div_nonneg (Real.log_nonneg h1R) (Nat.cast_nonneg d)
  have hterm1 : C_rad * logarithmicRadical x ≤ max C_rad 0 * Real.log 2 := by
    calc
      C_rad * logarithmicRadical x
        ≤ max C_rad 0 * logarithmicRadical x :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hrad_nn
      _ ≤ max C_rad 0 * Real.log 2 :=
          mul_le_mul_of_nonneg_left hrad_le (le_max_right _ _)
  have hdisc_simple :
      Real.log (((d : ℝ) + 1) * ((2 : ℝ) ^ k + 1)) ≤
        (k : ℝ) * Real.log 2 + Real.log (2 * ((d : ℝ) + 1)) := by
    have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hprod_le :
        ((d : ℝ) + 1) * ((2 : ℝ) ^ k + 1) ≤ (2 : ℝ) ^ k * (2 * ((d : ℝ) + 1)) := by
      have : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
      nlinarith
    have hlog := Real.log_le_log (by positivity) hprod_le
    refine hlog.trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hterm2 :
      κ_disc * (Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) ≤
        κ₀ * ((k : ℝ) * Real.log 2 + Real.log (2 * ((d : ℝ) + 1))) := by
    calc
      κ_disc * (Real.log |(NumberField.discr F : ℝ)| / (d : ℝ))
        ≤ κ₀ * (Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hdisc_nn
      _ ≤ κ₀ * ((k : ℝ) * Real.log 2 + Real.log (2 * ((d : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (hdisc_le.trans hdisc_simple) hκ₀_nn
  have hk_large : B_const < (1 - κ₀) * Real.log 2 * (k : ℝ) := by
    have hk1_le : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right (d + 1) k₁
    have h1 : B_const < (1 - κ₀) * Real.log 2 * (k₁ : ℝ) := by
      rwa [div_lt_iff₀' hgap_pos] at hk₁
    exact h1.trans_le (mul_le_mul_of_nonneg_left hk1_le hgap_pos.le)
  have hCadd_le : C_add ≤ max C_add 0 := le_max_left _ _
  linarith

/-- Corollary: Alpöge's `AlpogeSharpAbcInequalityAt d ε C` (`AbcInequalityFields.lean`) is
unconditionally false for every `d ≥ 2`, `ε < 0`, and `C : ℝ`. -/
theorem not_alpogeSharpAbcInequalityAt_of_neg_eps
    {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : ε < 0) (C : ℝ) :
    ¬ AlpogeSharpAbcInequalityAt d ε C := by
  intro habc
  apply not_degree_uniform_abc_without_full_discriminant_weight hd (1 + ε) (1 + ε) C (by linarith)
  intro F _ _ hfin x hx0 hx1
  have h := habc F hfin x hx0 hx1
  linarith

/-- **Class-Number-Free & Regulator-Free Degree-Uniform Linear Weak `abc` From
`EffectiveSubspaceStatement`**:
Assuming `EffectiveSubspaceStatement`, for **every** degree `d ≥ 1`, **every** number field `F` of
degree `[F : ℚ] = d` (with constants depending solely on `d`, independent of class number `h_F` and
regulator `R_F`), and **every** `x ∈ F \ {0, 1}`,
`absoluteLogHeight x ≤ (d * singleBound 2 3 d 0) * (logarithmicRadical x + log |discr F| / d) + singleBound 2 3 d 0`. -/
theorem effectiveSubspace_implies_degree_uniform_linear_weak_abc
    (hSub : EffectiveSubspaceStatement) {d : ℕ} (hd : 1 ≤ d) :
    ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
      ∀ x : F, x ≠ 0 → x ≠ 1 →
        absoluteLogHeight x ≤
          ((d : ℝ) * (singleBound 2 3 d 0 : ℝ)) *
            (logarithmicRadical x + Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) +
          (singleBound 2 3 d 0 : ℝ) := by
  intro F _ _ hfinrank x hx0 hx1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  -- Identify affineHeight ![x, 1] with absoluteLogHeight x
  let vec_x : Fin 2 → F := ![x, 1]
  have hvec_ne : vec_x ≠ 0 := by
    intro h0; have := congr_fun h0 1; simp [vec_x] at this
  have haff_eq : affineHeight vec_x = absoluteLogHeight x := by
    unfold affineHeight absoluteLogHeight
    congr 1
    rw [Height.logHeight₁_eq_log_mulHeight₁]
    congr 1
    rw [NumberField.mulHeight₁_eq x]
    unfold relativeLogHeight
    congr 1
    · refine Finset.prod_congr rfl fun w _ => ?_
      congr 1
      unfold infiniteNorm
      apply le_antisymm
      · refine ciSup_le fun i => ?_
        fin_cases i
        · exact le_max_left _ _
        · simp [vec_x]
      · exact max_le (Finite.le_ciSup_of_le 0 (by simp [vec_x]))
          (Finite.le_ciSup_of_le 1 (by simp [vec_x]))
    · congr 1
      ext v
      unfold finiteNorm
      apply le_antisymm
      · refine ciSup_le fun i => ?_
        fin_cases i
        · exact le_max_left _ _
        · simp [vec_x]
      · exact max_le (Finite.le_ciSup_of_le 0 (by simp [vec_x]))
          (Finite.le_ciSup_of_le 1 (by simp [vec_x]))
  let L : Fin 3 → Fin 2 → F := ![![1, 0], ![0, 1], ![1, -1]]
  have hlist_zero : listHeight L = 0 := by
    unfold listHeight
    have hform0 : ∀ r : Fin 3, formHeight (L r) = 0 := by
      intro r
      unfold formHeight affineHeight
      have hrel1 : relativeLogHeight (Fin.cons 1 (L r) : Fin 3 → F) = 1 := by
        unfold relativeLogHeight
        have hinf1 : ∀ w : NumberField.InfinitePlace F,
            infiniteNorm w (Fin.cons 1 (L r) : Fin 3 → F) = 1 := by
          intro w
          unfold infiniteNorm
          have hw_neg1 : w (-1) = 1 := (w.1.map_neg (1 : F)).trans (map_one w)
          apply le_antisymm
          · refine ciSup_le fun i => ?_
            fin_cases r <;> fin_cases i <;> simp [L, hw_neg1]
          · exact Finite.le_ciSup_of_le 0 (by simp)
        have hfin1 : ∀ v : NumberField.FinitePlace F,
            finiteNorm v (Fin.cons 1 (L r) : Fin 3 → F) = 1 := by
          intro v
          unfold finiteNorm
          apply le_antisymm
          · refine ciSup_le fun i => ?_
            fin_cases r <;> fin_cases i <;> simp [L, map_neg_eq_map]
          · exact Finite.le_ciSup_of_le 0 (by simp)
        simp [hinf1, hfin1]
      rw [hrel1, Real.log_one, zero_div]
    simp [hform0]
  set T : Finset (NumberField.FinitePlace F) := abcFinSupport x hx0 hx1
  by_contra hnot
  push Not at hnot
  have hthresh :
      (singleBound 2 3 (Module.finrank ℚ F) 0 : ℝ) *
        (1 + listHeight L + Real.log |(NumberField.discr F : ℝ)| +
          ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) <
        affineHeight vec_x := by
    rw [haff_eq, hlist_zero, add_zero, hfinrank]
    have hrad_sum := finrank_mul_logarithmicRadical_eq hx0 hx1
    rw [hfinrank] at hrad_sum
    rw [← hrad_sum]
    have hrewrite :
        (singleBound 2 3 d 0 : ℝ) *
            (1 + Real.log |(NumberField.discr F : ℝ)| + (d : ℝ) * logarithmicRadical x) =
          ((d : ℝ) * (singleBound 2 3 d 0 : ℝ)) *
            (logarithmicRadical x + Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) +
          (singleBound 2 3 d 0 : ℝ) := by
      calc
        (singleBound 2 3 d 0 : ℝ) *
            (1 + Real.log |(NumberField.discr F : ℝ)| + (d : ℝ) * logarithmicRadical x)
          = (singleBound 2 3 d 0 : ℝ) *
              (1 + (d : ℝ) * (Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) +
                (d : ℝ) * logarithmicRadical x) := by
              rw [mul_div_cancel₀ _ hd_pos.ne']
        _ = ((d : ℝ) * (singleBound 2 3 d 0 : ℝ)) *
              (logarithmicRadical x + Real.log |(NumberField.discr F : ℝ)| / (d : ℝ)) +
            (singleBound 2 3 d 0 : ℝ) := by ring
    linarith
  -- Exact 3-power product identity:
  -- at any place φ (infinite or finite), choosing ![0, 2] (forms x, x - 1) when φ x ≤ 1 and
  -- ![1, 2] (forms 1, x - 1) when 1 < φ x satisfies
  -- (∏ i : Fin 2, φ (L (frame i) ⬝ᵥ ![x, 1]) / max (φ x) 1) * (max (φ x) 1) ^ 3 = φ x * φ (x - 1)!
  let frameOf (φ : F → ℝ) : Fin 2 → Fin 3 :=
    if φ x ≤ 1 then ![0, 2] else ![1, 2]
  let fI : NumberField.InfinitePlace F → Fin 2 → Fin 3 := fun w => frameOf (fun a => w a)
  let fF : NumberField.FinitePlace F → Fin 2 → Fin 3 := fun v => frameOf (fun a => v a)
  have hlin_frame : ∀ φ : F → ℝ, LinearIndependent F (fun i : Fin 2 => L (frameOf φ i)) := by
    intro φ
    dsimp only [frameOf]
    split_ifs with hφx
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congr_fun hg 0
      have h1 := congr_fun hg 1
      simp [Fin.sum_univ_two, L] at h0 h1
      fin_cases i
      · change g 0 = 0; linear_combination h0 - h1
      · exact h1
    · rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congr_fun hg 0
      have h1 := congr_fun hg 1
      simp [Fin.sum_univ_two, L] at h0 h1
      fin_cases i
      · change g 0 = 0; linear_combination h1 + h0
      · exact h0
  have hframes : Frames L T fI fF :=
    ⟨fun w => hlin_frame (fun a => w a), fun v _ => hlin_frame (fun a => v a)⟩
  have hlocal_cube :
      ∀ (φ : F → ℝ), φ 1 = 1 → (∀ a : F, 0 ≤ φ a) →
        (∏ i : Fin 2, φ (L (frameOf φ i) ⬝ᵥ vec_x) / max (φ x) 1) * (max (φ x) 1) ^ 3 =
          φ x * φ (x - 1) := by
    intro φ hφ1 _
    rw [Fin.prod_univ_two]
    dsimp only [frameOf]
    have hdot0 : L 0 ⬝ᵥ vec_x = x := by simp [L, vec_x, dotProduct, Fin.sum_univ_two]
    have hdot1 : L 1 ⬝ᵥ vec_x = 1 := by simp [L, vec_x, dotProduct, Fin.sum_univ_two]
    have hdot2 : L 2 ⬝ᵥ vec_x = x - 1 := by
      simp [L, vec_x, dotProduct, Fin.sum_univ_two]; ring
    split_ifs with hle1
    · have hmax : max (φ x) 1 = 1 := max_eq_right hle1
      simp [hdot0, hdot2, hmax]
    · push Not at hle1
      have hmax : max (φ x) 1 = φ x := max_eq_left hle1.le
      have hφx_ne : φ x ≠ 0 := by linarith
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hdot1, hdot2, hφ1, hmax]
      field_simp [hφx_ne]
  have hout_x : ∀ v : NumberField.FinitePlace F, v ∉ T → v x = 1 := by
    intro v hv
    by_contra hne
    exact hv ((mem_abcFinSupport_iff hx0 hx1 v).mpr (Or.inl hne))
  have hout_x1 : ∀ v : NumberField.FinitePlace F, v ∉ T → v (x - 1) = 1 := by
    intro v hv
    by_contra hne
    have h1x : v (1 - x) ≠ 1 := by
      rwa [show 1 - x = -(x - 1) by ring, map_neg_eq_map]
    exact hv ((mem_abcFinSupport_iff hx0 hx1 v).mpr (Or.inr h1x))
  have hfin_x : (∏ᶠ v : NumberField.FinitePlace F, v x) = ∏ v ∈ T, v x := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [Function.mem_mulSupport] at hv
    by_contra hnot_mem
    exact hv (hout_x v hnot_mem)
  have hfin_x1 : (∏ᶠ v : NumberField.FinitePlace F, v (x - 1)) = ∏ v ∈ T, v (x - 1) := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [Function.mem_mulSupport] at hv
    by_contra hnot_mem
    exact hv (hout_x1 v hnot_mem)
  have hinf_norm_eq : ∀ w : NumberField.InfinitePlace F, infiniteNorm w vec_x = max (w x) 1 := by
    intro w
    unfold infiniteNorm
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i
      · exact le_max_left _ _
      · simp [vec_x]
    · exact max_le (Finite.le_ciSup_of_le 0 (by simp [vec_x]))
        (Finite.le_ciSup_of_le 1 (by simp [vec_x]))
  have hfin_norm_eq : ∀ v : NumberField.FinitePlace F, finiteNorm v vec_x = max (v x) 1 := by
    intro v
    unfold finiteNorm
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      fin_cases i
      · exact le_max_left _ _
      · simp [vec_x]
    · exact max_le (Finite.le_ciSup_of_le 0 (by simp [vec_x]))
        (Finite.le_ciSup_of_le 1 (by simp [vec_x]))
  have hrel_T :
      relativeLogHeight vec_x =
        (∏ w : NumberField.InfinitePlace F, (max (w x) 1) ^ w.mult) * ∏ v ∈ T, max (v x) 1 := by
    unfold relativeLogHeight
    simp_rw [hinf_norm_eq, hfin_norm_eq]
    congr 1
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    rw [Function.mem_mulSupport] at hv
    by_contra hnot_mem
    apply hv
    rw [hout_x v hnot_mem, max_self]
  have hmul_cube :
      leftHandSide L T fI fF vec_x * (relativeLogHeight vec_x) ^ 3 = 1 := by
    unfold leftHandSide
    rw [hrel_T, mul_pow]
    have harch :
        (∏ w : NumberField.InfinitePlace F,
          ∏ i : Fin 2, (w (L (fI w i) ⬝ᵥ vec_x) / infiniteNorm w vec_x) ^ w.mult) *
          (∏ w : NumberField.InfinitePlace F, (max (w x) 1) ^ w.mult) ^ 3 =
        (∏ w : NumberField.InfinitePlace F, w x ^ w.mult) *
          (∏ w : NumberField.InfinitePlace F, w (x - 1) ^ w.mult) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ => ?_
      have hloc := hlocal_cube (fun a => w a) (map_one w) (fun a => apply_nonneg w a)
      rw [Fin.prod_univ_two] at hloc
      rw [hinf_norm_eq w, Fin.prod_univ_two]
      rw [← mul_pow, pow_right_comm (max (w x) 1) w.mult 3, ← mul_pow, hloc, mul_pow]
    have hnonarch :
        (∏ v ∈ T, ∏ i : Fin 2, v (L (fF v i) ⬝ᵥ vec_x) / finiteNorm v vec_x) *
          (∏ v ∈ T, max (v x) 1) ^ 3 =
        (∏ v ∈ T, v x) * (∏ v ∈ T, v (x - 1)) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [hfin_norm_eq v]
      exact hlocal_cube (fun a => v a) (map_one v) (fun a => apply_nonneg v a)
    rw [mul_mul_mul_comm, harch, hnonarch, ← hfin_x, ← hfin_x1, mul_mul_mul_comm,
      NumberField.prod_abs_eq_one hx0, NumberField.prod_abs_eq_one (sub_ne_zero.mpr hx1), mul_one]
  have hrel_pos : 0 < relativeLogHeight vec_x :=
    lt_of_lt_of_le zero_lt_one (relativeLogHeight_ge_one_of_ne_zero hvec_ne)
  have hlhs_eq :
      leftHandSide L T fI fF vec_x =
        Real.exp (-((2 : ℝ) + 1 / ((0 : ℕ) + 1 : ℝ)) *
          (Module.finrank ℚ F : ℝ) * affineHeight vec_x) := by
    have hfinF_pos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := by
      rw [hfinrank]; exact hd_pos
    have hlog_rel :
        (Module.finrank ℚ F : ℝ) * affineHeight vec_x = Real.log (relativeLogHeight vec_x) := by
      unfold affineHeight
      exact mul_div_cancel₀ _ hfinF_pos.ne'
    have hexp3 :
        Real.exp (3 * (Module.finrank ℚ F : ℝ) * affineHeight vec_x) =
          (relativeLogHeight vec_x) ^ 3 := by
      have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [mul_assoc, hlog_rel, h3, ← Real.log_pow (relativeLogHeight vec_x) 3,
        Real.exp_log (pow_pos hrel_pos 3)]
    have hneg :
        -((2 : ℝ) + 1 / ((0 : ℕ) + 1 : ℝ)) * (Module.finrank ℚ F : ℝ) * affineHeight vec_x =
          -(3 * (Module.finrank ℚ F : ℝ) * affineHeight vec_x) := by
      push_cast; ring
    rw [hneg, Real.exp_neg, hexp3]
    exact eq_inv_of_mul_eq_one_left hmul_cube
  obtain ⟨y, hy_ne, hy_dot, hy_ht⟩ :=
    hSub 2 3 0 F L T fI fF (by decide) hframes vec_x hvec_ne hlhs_eq.le hthresh
  -- From y 0 * x + y 1 = 0 and y ≠ 0, y 0 ≠ 0 and vec_x = (-y 0)⁻¹ • ![y 1, -y 0],
  -- so affineHeight vec_x = affineHeight y ≤ 144 < singleBound 2 3 d 0 ≤ affineHeight vec_x!
  have hy0_ne : y 0 ≠ 0 := by
    intro hy0
    have hy1 : y 1 = 0 := by
      simp [vec_x, dotProduct, Fin.sum_univ_two, hy0] at hy_dot
      exact hy_dot
    apply hy_ne
    ext i; fin_cases i <;> assumption
  have hy1_eq : y 1 = -(y 0 * x) := by
    have hd0 : y 0 * x + y 1 = 0 := by
      simpa [vec_x, dotProduct, Fin.sum_univ_two] using hy_dot
    linear_combination hd0
  have hrel_y : relativeLogHeight y = relativeLogHeight vec_x := by
    have hinf_y : ∀ w : NumberField.InfinitePlace F,
        infiniteNorm w y = w (y 0) * infiniteNorm w vec_x := by
      intro w
      rw [hinf_norm_eq w]
      unfold infiniteNorm
      have hw1 : w (y 1) = w (y 0) * w x := by
        rw [hy1_eq]
        exact (w.1.map_neg (y 0 * x)).trans (map_mul w (y 0) x)
      apply le_antisymm
      · refine ciSup_le fun i => ?_
        fin_cases i
        · dsimp
          calc
            w (y 0) = w (y 0) * 1 := (mul_one _).symm
            _ ≤ w (y 0) * max (w x) 1 :=
                mul_le_mul_of_nonneg_left (le_max_right _ _) (apply_nonneg w _)
        · dsimp
          rw [hw1]
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) (apply_nonneg w _)
      · rw [mul_max_of_nonneg _ _ (apply_nonneg w _), mul_one]
        exact max_le
          (Finite.le_ciSup_of_le 1 (by rw [hw1]))
          (Finite.le_ciSup_of_le 0 le_rfl)
    have hfin_y : ∀ v : NumberField.FinitePlace F,
        finiteNorm v y = v (y 0) * finiteNorm v vec_x := by
      intro v
      rw [hfin_norm_eq v]
      unfold finiteNorm
      have hv1 : v (y 1) = v (y 0) * v x := by
        rw [hy1_eq, map_neg_eq_map, map_mul]
      apply le_antisymm
      · refine ciSup_le fun i => ?_
        fin_cases i
        · dsimp
          calc
            v (y 0) = v (y 0) * 1 := (mul_one _).symm
            _ ≤ v (y 0) * max (v x) 1 :=
                mul_le_mul_of_nonneg_left (le_max_right _ _) (apply_nonneg v _)
        · dsimp
          rw [hv1]
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) (apply_nonneg v _)
      · rw [mul_max_of_nonneg _ _ (apply_nonneg v _), mul_one]
        exact max_le
          (Finite.le_ciSup_of_le 1 (by rw [hv1]))
          (Finite.le_ciSup_of_le 0 le_rfl)
    unfold relativeLogHeight
    simp_rw [hinf_y, hfin_y, mul_pow]
    rw [Finset.prod_mul_distrib]
    have hsupp_y0 : (fun v : NumberField.FinitePlace F => v (y 0)).HasFiniteMulSupport :=
      NumberField.FinitePlace.hasFiniteMulSupport hy0_ne
    have hsupp_vx : (fun v : NumberField.FinitePlace F => finiteNorm v vec_x).HasFiniteMulSupport := by
      simp_rw [hfin_norm_eq]
      refine Set.Finite.subset (NumberField.FinitePlace.hasFiniteMulSupport hx0) fun v hv => ?_
      rw [Function.mem_mulSupport] at hv ⊢
      intro h1; apply hv; rw [h1, max_self]
    rw [finprod_mul_distrib hsupp_y0 hsupp_vx]
    have hpf := NumberField.prod_abs_eq_one hy0_ne
    calc
      ((∏ w : NumberField.InfinitePlace F, w (y 0) ^ w.mult) *
          ∏ w : NumberField.InfinitePlace F, infiniteNorm w vec_x ^ w.mult) *
        ((∏ᶠ v : NumberField.FinitePlace F, v (y 0)) *
          ∏ᶠ v : NumberField.FinitePlace F, finiteNorm v vec_x)
        = ((∏ w : NumberField.InfinitePlace F, w (y 0) ^ w.mult) *
            ∏ᶠ v : NumberField.FinitePlace F, v (y 0)) *
          ((∏ w : NumberField.InfinitePlace F, infiniteNorm w vec_x ^ w.mult) *
            ∏ᶠ v : NumberField.FinitePlace F, finiteNorm v vec_x) := by ring
      _ = 1 * ((∏ w : NumberField.InfinitePlace F, infiniteNorm w vec_x ^ w.mult) *
            ∏ᶠ v : NumberField.FinitePlace F, finiteNorm v vec_x) := by rw [hpf]
      _ = _ := one_mul _
  have haff_y : affineHeight y = affineHeight vec_x := by
    unfold affineHeight; rw [hrel_y]
  rw [haff_y, hlist_zero, add_zero] at hy_ht
  -- Compare 4^2 * 3^2 * 1 = 144 < singleBound 2 3 d 0 ≤ singleBound * (...) < affineHeight vec_x
  have hsb_gt_144 : (144 : ℝ) < (singleBound 2 3 d 0 : ℝ) := by
    have hnat : 144 < singleBound 2 3 d 0 := by
      unfold singleBound
      refine lt_of_lt_of_le (by decide : 144 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) ?_)
      have h1 : 8 ≤ (16 * (2 + 3 + 1)) ^ (3 * 2 + 70) := by
        have h96 : 8 ≤ (16 * (2 + 3 + 1)) ^ 1 := by decide
        exact h96.trans (Nat.pow_le_pow_right (by decide) (by decide))
      have h2 : 1 ≤ (d + 1) ^ 7 * (0 + 1) ^ 6 * (Nat.log 2 ((d + 1) * (0 + 1)) + 1) ^ 7 :=
        Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (by decide)) (Nat.pow_pos (by omega))
      exact le_trans h1 (Nat.le_mul_of_pos_right _ h2)
    exact_mod_cast hnat
  have hdisc_nn : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr F| :=
      Int.one_le_abs (NumberField.discr_ne_zero F)
    exact Real.log_nonneg (by exact_mod_cast h1)
  have hsumT_nn : 0 ≤ ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    refine Finset.sum_nonneg fun v _ => Real.log_nonneg ?_
    have : (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)
    linarith
  rw [hfinrank, hlist_zero, add_zero] at hthresh
  have h1_le_fac :
      1 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    linarith
  have hsb_le :
      (singleBound 2 3 d 0 : ℝ) ≤
        (singleBound 2 3 d 0 : ℝ) *
          (1 + Real.log |(NumberField.discr F : ℝ)| +
            ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) h1_le_fac
  have h144 : (4 : ℝ) ^ (2 : ℕ) * (((2 : ℕ) : ℝ) + 1) ^ 2 * 1 = 144 := by norm_num
  rw [h144] at hy_ht
  linarith

/-- **Characteristic-Zero Polynomial Three-Fiber Riemann–Hurwitz Obstruction**:
Over any algebraically closed field `L` of characteristic zero (`[Field L] [CharZero L] [IsAlgClosed L]`),
every non-constant polynomial `B ∈ L[X]` (`1 ≤ B.natDegree`) satisfies
`B.natDegree + 1 ≤ (B.roots.toFinset ∪ (B - 1).roots.toFinset).card`.
In particular, if `B` introduces no new finite critical fibers outside `{0, 1}`
(`B.roots.toFinset ∪ (B - 1).roots.toFinset ⊆ {0, 1}`), then `B.natDegree = 1` (preventing any
polynomial self-map `x ↦ B(x)` of `ℙ¹` of degree `D ≥ 2` from amplifying height without introducing
at least `D - 1 ≥ 1` distinct radical factors outside `{0, 1}`). -/
theorem polynomial_p1_3fiber_riemann_hurwitz_barrier
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L] {B : Polynomial L} (hB : 1 ≤ B.natDegree) :
    B.natDegree + 1 ≤ (B.roots.toFinset ∪ (B - 1).roots.toFinset).card ∧
      (B.roots.toFinset ∪ (B - 1).roots.toFinset ⊆ ({0, 1} : Finset L) →
        B.natDegree = 1) := by
  have hB_ne : B ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hB; omega
  have hB1_deg : (B - 1).natDegree = B.natDegree := by
    apply Polynomial.natDegree_sub_eq_left_of_natDegree_lt
    rw [Polynomial.natDegree_one]; exact hB
  have hB1_ne : B - 1 ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hB1_deg; omega
  -- Derivative of B is nonzero of degree B.natDegree - 1 in characteristic zero
  have hderiv_deg : B.derivative.natDegree = B.natDegree - 1 ∧ B.derivative ≠ 0 := by
    have hcoeff_top :
        B.derivative.coeff (B.natDegree - 1) =
          (B.natDegree : L) * B.leadingCoeff := by
      have hdeg_cast : ((B.natDegree - 1 : ℕ) : L) + 1 = (B.natDegree : L) := by
        exact_mod_cast Nat.sub_add_cancel hB
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hB, mul_comm, hdeg_cast]
      rfl
    have htop_ne : B.derivative.coeff (B.natDegree - 1) ≠ 0 := by
      rw [hcoeff_top]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (Polynomial.leadingCoeff_ne_zero.mpr hB_ne)
    have hderiv_ne : B.derivative ≠ 0 := by
      intro h0; apply htop_ne; rw [h0, Polynomial.coeff_zero]
    have hle : B.derivative.natDegree ≤ B.natDegree - 1 := Polynomial.natDegree_derivative_le B
    have hge : B.natDegree - 1 ≤ B.derivative.natDegree :=
      Polynomial.le_natDegree_of_ne_zero htop_ne
    exact ⟨le_antisymm hle hge, hderiv_ne⟩
  -- For any P ∈ L[X] and root r, count r P.roots - 1 ≤ count r P.derivative.roots
  have hmult_deriv :
      ∀ (P : Polynomial L) (r : L), P.derivative ≠ 0 →
        Multiset.count r P.roots - 1 ≤ Multiset.count r P.derivative.roots := by
    intro P r hPd_ne
    set k : ℕ := P.rootMultiplicity r
    have hcount_eq : Multiset.count r P.roots = k := Polynomial.count_roots P
    rw [hcount_eq, Polynomial.count_roots]
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · simp [hk0]
    · obtain ⟨Q, hPQ⟩ := Polynomial.pow_rootMultiplicity_dvd P r
      have hdvd_d : (Polynomial.X - Polynomial.C r) ^ (k - 1) ∣ P.derivative := by
        have hk_sub : k = (k - 1) + 1 := (Nat.sub_add_cancel (Nat.succ_le_of_lt hk_pos)).symm
        conv_rhs => rw [hPQ]
        rw [Polynomial.derivative_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
          sub_zero, mul_one]
        refine dvd_add ?_ ?_
        · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        · refine dvd_mul_of_dvd_left ?_ _
          exact pow_dvd_pow _ (by omega)
      exact (Polynomial.le_rootMultiplicity_iff hPd_ne).mpr hdvd_d
  -- Disjointness of Z(B) and Z(B - 1)
  have hdisj : Disjoint B.roots.toFinset (B - 1).roots.toFinset := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    have h0 : B.eval z = 0 :=
      (Polynomial.mem_roots hB_ne).mp (Multiset.mem_toFinset.mp hz0)
    have h1 : (B - 1).eval z = 0 :=
      (Polynomial.mem_roots hB1_ne).mp (Multiset.mem_toFinset.mp hz1)
    simp only [Polynomial.eval_sub, Polynomial.eval_one, h0, zero_sub, neg_eq_zero] at h1
    exact one_ne_zero h1
  -- Sum multiplicity drops across B.roots.toFinset and (B - 1).roots.toFinset
  have hsum_drop :
      ∀ (P : Polynomial L), P ≠ 0 →
        (∑ r ∈ P.roots.toFinset, (Multiset.count r P.roots - 1)) + P.roots.toFinset.card =
          P.natDegree := by
    intro P hP_ne
    have hsp : P.Splits := IsAlgClosed.splits P
    have hcard_roots : P.roots.card = P.natDegree := hsp.natDegree_eq_card_roots.symm
    rw [← hcard_roots, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    have h1 :
        ∑ x ∈ P.roots.toFinset, (Multiset.count x P.roots - 1 + 1) =
          ∑ x ∈ P.roots.toFinset, Multiset.count x P.roots := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hpos : 1 ≤ Multiset.count x P.roots :=
        Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hx)
      omega
    rw [h1]
    exact Multiset.toFinset_sum_count_eq P.roots
  have hsum0 := hsum_drop B hB_ne
  have hsum1 := hsum_drop (B - 1) hB1_ne
  rw [hB1_deg] at hsum1
  have hB1_deriv : (B - 1).derivative = B.derivative := by
    rw [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero]
  have hsum_union_le :
      (∑ r ∈ B.roots.toFinset, (Multiset.count r B.roots - 1)) +
        (∑ s ∈ (B - 1).roots.toFinset, (Multiset.count s (B - 1).roots - 1)) ≤
        B.natDegree - 1 := by
    calc
      (∑ r ∈ B.roots.toFinset, (Multiset.count r B.roots - 1)) +
          (∑ s ∈ (B - 1).roots.toFinset, (Multiset.count s (B - 1).roots - 1))
        ≤ (∑ r ∈ B.roots.toFinset, Multiset.count r B.derivative.roots) +
            (∑ s ∈ (B - 1).roots.toFinset, Multiset.count s B.derivative.roots) := by
          refine Nat.add_le_add
            (Finset.sum_le_sum fun r _ => hmult_deriv B r hderiv_deg.2)
            (Finset.sum_le_sum fun s _ => ?_)
          have h := hmult_deriv (B - 1) s (by rw [hB1_deriv]; exact hderiv_deg.2)
          rwa [hB1_deriv] at h
      _ = ∑ z ∈ B.roots.toFinset ∪ (B - 1).roots.toFinset,
            Multiset.count z B.derivative.roots :=
          (Finset.sum_union hdisj).symm
      _ ≤ ∑ z ∈ B.derivative.roots.toFinset,
            Multiset.count z B.derivative.roots := by
          refine Finset.sum_le_sum_of_ne_zero fun z _ hne => ?_
          exact Multiset.mem_toFinset.mpr (Multiset.count_ne_zero.mp hne)
      _ = B.derivative.roots.card :=
          Multiset.toFinset_sum_count_eq B.derivative.roots
      _ = B.derivative.natDegree :=
          (IsAlgClosed.splits B.derivative).natDegree_eq_card_roots.symm
      _ = B.natDegree - 1 := hderiv_deg.1
  have hcard_union :
      (B.roots.toFinset ∪ (B - 1).roots.toFinset).card =
        B.roots.toFinset.card + (B - 1).roots.toFinset.card :=
    Finset.card_union_of_disjoint hdisj
  have hbound : B.natDegree + 1 ≤ (B.roots.toFinset ∪ (B - 1).roots.toFinset).card := by
    omega
  refine ⟨hbound, fun hsub => ?_⟩
  have hcard_le2 : (B.roots.toFinset ∪ (B - 1).roots.toFinset).card ≤ 2 := by
    refine (Finset.card_le_card hsub).trans ?_
    exact Finset.card_insert_le 0 {1}
  omega

end TruthMines.VeroneseSubspaceSplittingAndUniformAbc

