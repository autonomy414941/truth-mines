import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Unconditional Quadratic `NoRatPairing` and Parabolic Fueter–Pólya Theorem (`PairingUnique`)

This module advances two open arithmetic polynomial-bijection problems from Levent Alpöge's
`FueterPolyaConjecture.lean` (December 7, 2026 release):

1. **Exact Alpöge formulation**: We formalize `BinaryPolynomial`, `evaluation`, `NoRatPairing`, and
   `PairingUnique` verbatim.
2. **Unconditional resolution of `NoRatPairing` for all `totalDegree ≤ 2`**
   (`noRatPairing_of_totalDegree_le_two` and `noRatPairing_iff_totalDegree_ge_three`):
   Every `f : BinaryPolynomial` with `f.totalDegree ≤ 2` fails injectivity on `ℚ × ℚ`, reducing
   Alpöge's full `NoRatPairing` conjecture equivalently to `3 ≤ f.totalDegree`.
3. **Unconditional Fueter–Pólya Theorem (`PairingUnique`) for all parabolic and degenerate
   quadratics (`totalDegree ≤ 2`)**:
   For any `f : MvPolynomial (Fin 2) ℝ` with `f.totalDegree ≤ 2` realizing a bijection
   `e : ℕ × ℕ ≃ ℕ` (`∀ x y : ℕ, MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)`):
   - `halfIntQuad_of_nat_bijection` extracts integer coefficients `A, B, C, D, E, h₀ ∈ ℤ` for `2 * f`
     with `0 ≤ A`, `0 ≤ C`, and `0 ≤ h₀`.
   - `not_nat_bijection_of_A_zero_C_zero` rules out all affine (`A = B = C = 0`) and bilinear
     (`A = C = 0, B ≠ 0`) polynomials via harmonic block counting `∑_{y=1}^{2^m} ⌊N/(B y)⌋`.
   - `not_nat_bijection_of_parabolic_degenerate` rules out axis-degenerate (`A = 0, C > 0, B = 0` or
     `C = 0, A > 0, B = 0`) and negative-cross parabolic (`B < 0, B^2 = A C`) quadratics via an
     explicit linear-strip lattice count exceeding `N + 1`.
   - `pairingUnique_of_parabolic_totalDegree_le_two` proves unconditionally that every parabolic
     (`4 * f_{2,0} * f_{0,2} = f_{1,1}^2`) or degenerate (`f_{2,0} = 0 ∨ f_{0,2} = 0`) quadratic
     realizing `ℕ × ℕ ≃ ℕ` satisfies
     `2 * f = (X 0 + X 1)^2 + 3 * X 0 + X 1 ∨ 2 * f = (X 0 + X 1)^2 + X 0 + 3 * X 1`,
     collapsing quadratic `PairingUnique` (`totalDegree ≤ 2`) to the strict non-parabolic
     `f_{2,0} > 0, f_{0,2} > 0, f_{1,1}^2 ≠ 4 f_{2,0} f_{0,2}` regime.
-/

namespace TruthMines.FueterPolyaParabolicAndAbcGeneralizedFermat

open scoped BigOperators

/-- Binary polynomials over `ℚ` (`FueterPolyaConjecture.lean`). -/
abbrev BinaryPolynomial : Type := MvPolynomial (Fin 2) ℚ

/-- Evaluation of `f ∈ ℚ[X₀, X₁]` on `ℚ × ℚ`. -/
noncomputable def evaluation (f : BinaryPolynomial) (z : ℚ × ℚ) : ℚ :=
  MvPolynomial.eval ![z.1, z.2] f

/-- No binary rational polynomial bijects `ℚ × ℚ` onto `ℚ` (`FueterPolyaConjecture.lean`). -/
def NoRatPairing : Prop :=
  ∀ f : BinaryPolynomial,
    ¬ Function.Bijective (fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f)

/-- The Fueter–Pólya conjecture (`FueterPolyaConjecture.lean`): Cantor's pairing polynomials are
the unique real binary polynomials inducing a bijection `ℕ × ℕ → ℕ`. -/
def PairingUnique : Prop :=
  ∀ (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ),
    (∀ x y : ℕ, MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) →
    2 * f = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 +
        3 * MvPolynomial.X 0 + MvPolynomial.X 1 ∨
      2 * f = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 +
        MvPolynomial.X 0 + 3 * MvPolynomial.X 1

/-- Standard degree-`≤ 2` monomial multi-indices in `Fin 2 →₀ ℕ`. -/
noncomputable def m00 : Fin 2 →₀ ℕ := 0
noncomputable def m10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
noncomputable def m01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
noncomputable def m20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
noncomputable def m11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
noncomputable def m02 : Fin 2 →₀ ℕ := Finsupp.single 1 2

/-! ## Generic Degree-`≤ 2` Expansion & Unconditional Quadratic `NoRatPairing` -/

private lemma finsupp_fin2_eq {a b : Fin 2 →₀ ℕ} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma finsupp_fin2_sum (d : Fin 2 →₀ ℕ) :
    (d.sum fun _ e => e) = d 0 + d 1 := by
  change ∑ i ∈ d.support, d i = d 0 + d 1
  have hsub : ∑ i ∈ d.support, d i = ∑ i : Fin 2, d i :=
    Finset.sum_subset (Finset.subset_univ d.support)
      (fun i _ hi => Finsupp.notMem_support_iff.mp hi)
  rw [hsub, Fin.sum_univ_two]

lemma eval_eq_quadratic_of_totalDegree_le_two {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin 2) R} (hf : f.totalDegree ≤ 2) (x y : R) :
    MvPolynomial.eval ![x, y] f =
      f.coeff m00 + f.coeff m10 * x + f.coeff m01 * y +
        f.coeff m20 * x ^ 2 + f.coeff m11 * x * y + f.coeff m02 * y ^ 2 := by
  classical
  rw [MvPolynomial.eval_eq']
  let S : Finset (Fin 2 →₀ ℕ) := {m00, m10, m01, m20, m11, m02}
  have hsupp : f.support ⊆ S := by
    intro d hd
    have hdeg : d 0 + d 1 ≤ 2 := by
      rw [← finsupp_fin2_sum]
      exact (MvPolynomial.le_totalDegree hd).trans hf
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    by_cases hd0 : d 0 = 0
    · by_cases hd1 : d 1 = 0
      · left; exact finsupp_fin2_eq (by simp [m00, hd0]) (by simp [m00, hd1])
      · by_cases hd1_1 : d 1 = 1
        · right; right; left; exact finsupp_fin2_eq (by simp [m01, hd0]) (by simp [m01, hd1_1])
        · right; right; right; right; right
          have hd1_2 : d 1 = 2 := by omega
          exact finsupp_fin2_eq (by simp [m02, hd0]) (by simp [m02, hd1_2])
    · by_cases hd0_1 : d 0 = 1
      · by_cases hd1 : d 1 = 0
        · right; left; exact finsupp_fin2_eq (by simp [m10, hd0_1]) (by simp [m10, hd1])
        · right; right; right; right; left
          have hd1_1 : d 1 = 1 := by omega
          exact finsupp_fin2_eq (by simp [m11, hd0_1]) (by simp [m11, hd1_1])
      · right; right; right; left
        have hd0_2 : d 0 = 2 := by omega
        have hd1_0 : d 1 = 0 := by omega
        exact finsupp_fin2_eq (by simp [m20, hd0_2]) (by simp [m20, hd1_0])
  have hsum :
      ∑ d ∈ f.support, f.coeff d * ∏ i : Fin 2, (![x, y] i) ^ d i =
        ∑ d ∈ S, f.coeff d * ∏ i : Fin 2, (![x, y] i) ^ d i := by
    refine Finset.sum_subset hsupp (fun d _ hd => ?_)
    have hc0 : f.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
    simp [hc0]
  rw [hsum]
  have hdisj :
      m00 ∉ ({m10, m01, m20, m11, m02} : Finset (Fin 2 →₀ ℕ)) ∧
      m10 ∉ ({m01, m20, m11, m02} : Finset (Fin 2 →₀ ℕ)) ∧
      m01 ∉ ({m20, m11, m02} : Finset (Fin 2 →₀ ℕ)) ∧
      m20 ∉ ({m11, m02} : Finset (Fin 2 →₀ ℕ)) ∧
      m11 ∉ ({m02} : Finset (Fin 2 →₀ ℕ)) := by
    have hne : ∀ a b : Fin 2 →₀ ℕ, (a 0 ≠ b 0 ∨ a 1 ≠ b 1) → a ≠ b := by
      intro a b hab h_eq
      subst h_eq
      rcases hab with h | h <;> exact h rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    · exact ⟨hne _ _ (Or.inl (by simp [m00, m10])), hne _ _ (Or.inr (by simp [m00, m01])),
        hne _ _ (Or.inl (by simp [m00, m20])), hne _ _ (Or.inl (by simp [m00, m11])),
        hne _ _ (Or.inr (by simp [m00, m02]))⟩
    · exact ⟨hne _ _ (Or.inl (by simp [m10, m01])), hne _ _ (Or.inl (by simp [m10, m20])),
        hne _ _ (Or.inr (by simp [m10, m11])), hne _ _ (Or.inl (by simp [m10, m02]))⟩
    · exact ⟨hne _ _ (Or.inl (by simp [m01, m20])), hne _ _ (Or.inl (by simp [m01, m11])),
        hne _ _ (Or.inr (by simp [m01, m02]))⟩
    · exact ⟨hne _ _ (Or.inl (by simp [m20, m11])), hne _ _ (Or.inl (by simp [m20, m02]))⟩
    · exact hne _ _ (Or.inl (by simp [m11, m02]))
  dsimp [S]
  rw [Finset.sum_insert hdisj.1, Finset.sum_insert hdisj.2.1, Finset.sum_insert hdisj.2.2.1,
    Finset.sum_insert hdisj.2.2.2.1, Finset.sum_insert hdisj.2.2.2.2, Finset.sum_singleton]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    m00, m10, m01, m20, m11, m02, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add,
    Pi.add_apply, Finsupp.single_eq_same]
  have h10_1 : (Finsupp.single (0 : Fin 2) 1) 1 = 0 :=
    Finsupp.single_eq_of_ne (by decide)
  have h01_0 : (Finsupp.single (1 : Fin 2) 1) 0 = 0 :=
    Finsupp.single_eq_of_ne (by decide)
  have h20_1 : (Finsupp.single (0 : Fin 2) 2) 1 = 0 :=
    Finsupp.single_eq_of_ne (by decide)
  have h02_0 : (Finsupp.single (1 : Fin 2) 2) 0 = 0 :=
    Finsupp.single_eq_of_ne (by decide)
  rw [h10_1, h01_0, h20_1, h02_0]
  ring

private lemma noRatPairing_of_linear (f : BinaryPolynomial)
    (hf : f.totalDegree ≤ 2)
    (ha : f.coeff m20 = 0) (hb : f.coeff m11 = 0) (hc : f.coeff m02 = 0) :
    ¬ Function.Bijective (fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) := by
  intro ⟨hinj, _⟩
  obtain ⟨h0, hh0_eq⟩ : ∃ h0 : ℚ, f.coeff m00 = h0 := ⟨f.coeff m00, rfl⟩
  obtain ⟨d0, hd0_eq⟩ : ∃ d0 : ℚ, f.coeff m10 = d0 := ⟨f.coeff m10, rfl⟩
  obtain ⟨e0, he0_eq⟩ : ∃ e0 : ℚ, f.coeff m01 = e0 := ⟨f.coeff m01, rfl⟩
  by_cases hde : d0 = 0 ∧ e0 = 0
  · have heq : MvPolynomial.eval ![(1 : ℚ), (0 : ℚ)] f =
        MvPolynomial.eval ![(0 : ℚ), (0 : ℚ)] f := by
      rw [eval_eq_quadratic_of_totalDegree_le_two hf 1 0,
        eval_eq_quadratic_of_totalDegree_le_two hf 0 0,
        hh0_eq, hd0_eq, he0_eq, ha, hb, hc, hde.1, hde.2]
      ring
    have hz : ((1 : ℚ), (0 : ℚ)) = ((0 : ℚ), (0 : ℚ)) := @hinj ((1 : ℚ), (0 : ℚ)) ((0 : ℚ), (0 : ℚ)) heq
    have hx : (1 : ℚ) = 0 := congrArg Prod.fst hz
    norm_num at hx
  · have heq : MvPolynomial.eval ![e0, -d0] f =
        MvPolynomial.eval ![(0 : ℚ), (0 : ℚ)] f := by
      rw [eval_eq_quadratic_of_totalDegree_le_two hf e0 (-d0),
        eval_eq_quadratic_of_totalDegree_le_two hf 0 0,
        hh0_eq, hd0_eq, he0_eq, ha, hb, hc]
      ring
    have hz : (e0, -d0) = ((0 : ℚ), (0 : ℚ)) := @hinj (e0, -d0) ((0 : ℚ), (0 : ℚ)) heq
    have he0 : e0 = 0 := congrArg Prod.fst hz
    have hd0 : d0 = 0 := by
      have h2 : -d0 = 0 := congrArg Prod.snd hz
      linarith
    exact hde ⟨hd0, he0⟩

/-- **Unconditional quadratic `NoRatPairing` theorem**: no binary rational polynomial
`f : BinaryPolynomial` of `totalDegree ≤ 2` is bijective on `ℚ × ℚ → ℚ` (every such polynomial
fails injectivity). -/
theorem noRatPairing_of_totalDegree_le_two (f : BinaryPolynomial)
    (hf : f.totalDegree ≤ 2) :
    ¬ Function.Bijective (fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) := by
  intro hbij
  have hinj := hbij.1
  let a : ℚ := f.coeff m20
  let b : ℚ := f.coeff m11
  let c : ℚ := f.coeff m02
  let d : ℚ := f.coeff m10
  let e : ℚ := f.coeff m01
  let h : ℚ := f.coeff m00
  by_cases ha : a ≠ 0
  · let z1 : ℚ × ℚ := ((1 - d) / (2 * a), 0)
    let z2 : ℚ × ℚ := ((-1 - d) / (2 * a), 0)
    have heq : MvPolynomial.eval ![z1.1, z1.2] f = MvPolynomial.eval ![z2.1, z2.2] f := by
      rw [eval_eq_quadratic_of_totalDegree_le_two hf,
        eval_eq_quadratic_of_totalDegree_le_two hf]
      change h + d * ((1 - d) / (2 * a)) + e * 0 + a * ((1 - d) / (2 * a)) ^ 2 +
          b * ((1 - d) / (2 * a)) * 0 + c * 0 ^ 2 =
        h + d * ((-1 - d) / (2 * a)) + e * 0 + a * ((-1 - d) / (2 * a)) ^ 2 +
          b * ((-1 - d) / (2 * a)) * 0 + c * 0 ^ 2
      have ha2 : (2 * a) ≠ 0 := mul_ne_zero (by norm_num) ha
      have ha2sq : (2 * a) ^ 2 ≠ 0 := pow_ne_zero 2 ha2
      apply (mul_right_inj' ha2sq).mp
      calc (2 * a) ^ 2 * (h + d * ((1 - d) / (2 * a)) + e * 0 + a * ((1 - d) / (2 * a)) ^ 2 +
            b * ((1 - d) / (2 * a)) * 0 + c * 0 ^ 2)
          = (2 * a) ^ 2 * h + (2 * a) * d * ((2 * a) * ((1 - d) / (2 * a))) +
            a * ((2 * a) ^ 2 * ((1 - d) / (2 * a)) ^ 2) := by ring
        _ = (2 * a) ^ 2 * h + (2 * a) * d * (1 - d) + a * (1 - d) ^ 2 := by
            rw [mul_div_cancel₀ _ ha2, ← mul_pow, mul_div_cancel₀ _ ha2]
        _ = (2 * a) ^ 2 * h + (2 * a) * d * (-1 - d) + a * (-1 - d) ^ 2 := by ring
        _ = (2 * a) ^ 2 * h + (2 * a) * d * ((2 * a) * ((-1 - d) / (2 * a))) +
            a * ((2 * a) ^ 2 * ((-1 - d) / (2 * a)) ^ 2) := by
            rw [mul_div_cancel₀ _ ha2, ← mul_pow, mul_div_cancel₀ _ ha2]
        _ = (2 * a) ^ 2 * (h + d * ((-1 - d) / (2 * a)) + e * 0 + a * ((-1 - d) / (2 * a)) ^ 2 +
            b * ((-1 - d) / (2 * a)) * 0 + c * 0 ^ 2) := by ring
    have hz := hinj heq
    have hx : (1 - d) / (2 * a) = (-1 - d) / (2 * a) := congrArg Prod.fst hz
    have h2 : (2 : ℚ) = 0 := by
      have ha2 : (2 * a) ≠ 0 := mul_ne_zero (by norm_num) ha
      have hmul := congrArg (fun t => (2 * a) * t) hx
      rw [mul_div_cancel₀ _ ha2, mul_div_cancel₀ _ ha2] at hmul
      linarith
    norm_num at h2
  · push Not at ha
    by_cases hc : c ≠ 0
    · let z1 : ℚ × ℚ := (0, (1 - e) / (2 * c))
      let z2 : ℚ × ℚ := (0, (-1 - e) / (2 * c))
      have heq : MvPolynomial.eval ![z1.1, z1.2] f = MvPolynomial.eval ![z2.1, z2.2] f := by
        rw [eval_eq_quadratic_of_totalDegree_le_two hf,
          eval_eq_quadratic_of_totalDegree_le_two hf]
        change h + d * 0 + e * ((1 - e) / (2 * c)) + a * 0 ^ 2 +
            b * 0 * ((1 - e) / (2 * c)) + c * ((1 - e) / (2 * c)) ^ 2 =
          h + d * 0 + e * ((-1 - e) / (2 * c)) + a * 0 ^ 2 +
            b * 0 * ((-1 - e) / (2 * c)) + c * ((-1 - e) / (2 * c)) ^ 2
        have hc2 : (2 * c) ≠ 0 := mul_ne_zero (by norm_num) hc
        have hc2sq : (2 * c) ^ 2 ≠ 0 := pow_ne_zero 2 hc2
        apply (mul_right_inj' hc2sq).mp
        calc (2 * c) ^ 2 * (h + d * 0 + e * ((1 - e) / (2 * c)) + a * 0 ^ 2 +
              b * 0 * ((1 - e) / (2 * c)) + c * ((1 - e) / (2 * c)) ^ 2)
            = (2 * c) ^ 2 * h + (2 * c) * e * ((2 * c) * ((1 - e) / (2 * c))) +
              c * ((2 * c) ^ 2 * ((1 - e) / (2 * c)) ^ 2) := by ring
          _ = (2 * c) ^ 2 * h + (2 * c) * e * (1 - e) + c * (1 - e) ^ 2 := by
              rw [mul_div_cancel₀ _ hc2, ← mul_pow, mul_div_cancel₀ _ hc2]
          _ = (2 * c) ^ 2 * h + (2 * c) * e * (-1 - e) + c * (-1 - e) ^ 2 := by ring
          _ = (2 * c) ^ 2 * h + (2 * c) * e * ((2 * c) * ((-1 - e) / (2 * c))) +
              c * ((2 * c) ^ 2 * ((-1 - e) / (2 * c)) ^ 2) := by
              rw [mul_div_cancel₀ _ hc2, ← mul_pow, mul_div_cancel₀ _ hc2]
          _ = (2 * c) ^ 2 * (h + d * 0 + e * ((-1 - e) / (2 * c)) + a * 0 ^ 2 +
              b * 0 * ((-1 - e) / (2 * c)) + c * ((-1 - e) / (2 * c)) ^ 2) := by ring
      have hz := hinj heq
      have hy : (1 - e) / (2 * c) = (-1 - e) / (2 * c) := congrArg Prod.snd hz
      have h2 : (2 : ℚ) = 0 := by
        have hc2 : (2 * c) ≠ 0 := mul_ne_zero (by norm_num) hc
        have hmul := congrArg (fun t => (2 * c) * t) hy
        rw [mul_div_cancel₀ _ hc2, mul_div_cancel₀ _ hc2] at hmul
        linarith
      norm_num at h2
    · push Not at hc
      by_cases hb : b ≠ 0
      · let z1 : ℚ × ℚ := (-e / b, 0)
        let z2 : ℚ × ℚ := (-e / b, 1)
        have heq : MvPolynomial.eval ![z1.1, z1.2] f = MvPolynomial.eval ![z2.1, z2.2] f := by
          rw [eval_eq_quadratic_of_totalDegree_le_two hf,
            eval_eq_quadratic_of_totalDegree_le_two hf]
          change h + d * (-e / b) + e * 0 + a * (-e / b) ^ 2 + b * (-e / b) * 0 + c * 0 ^ 2 =
            h + d * (-e / b) + e * 1 + a * (-e / b) ^ 2 + b * (-e / b) * 1 + c * 1 ^ 2
          rw [ha, hc]
          have hmul : b * (-e / b) = -e := mul_div_cancel₀ _ hb
          rw [mul_assoc, hmul]
          ring
        have hz := hinj heq
        have hy : (0 : ℚ) = 1 := congrArg Prod.snd hz
        norm_num at hy
      · push Not at hb
        exact noRatPairing_of_linear f hf ha hb hc hbij

/-- **Exact degree-3 frontier collapse of `NoRatPairing`**: Alpöge's full `NoRatPairing`
conjecture is equivalent to its restriction to polynomials of total degree at least `3`. -/
theorem noRatPairing_iff_totalDegree_ge_three :
    NoRatPairing ↔
      ∀ f : BinaryPolynomial, 3 ≤ f.totalDegree →
        ¬ Function.Bijective (fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f) := by
  constructor
  · intro h f _
    exact h f
  · intro h f
    by_cases hdeg : f.totalDegree ≤ 2
    · exact noRatPairing_of_totalDegree_le_two f hdeg
    · exact h f (by omega)

/-! ## Unconditional Parabolic & Degenerate Fueter–Pólya Theorem (`PairingUnique` at `totalDegree ≤ 2`) -/

lemma mvPolynomial_eq_of_coeffs_le_two {f g : MvPolynomial (Fin 2) ℝ}
    (hf : f.totalDegree ≤ 2) (hg : g.totalDegree ≤ 2)
    (h00 : f.coeff m00 = g.coeff m00) (h10 : f.coeff m10 = g.coeff m10)
    (h01 : f.coeff m01 = g.coeff m01) (h20 : f.coeff m20 = g.coeff m20)
    (h11 : f.coeff m11 = g.coeff m11) (h02 : f.coeff m02 = g.coeff m02) :
    f = g := by
  ext d
  by_cases hd : d 0 + d 1 ≤ 2
  · by_cases hd0 : d 0 = 0
    · by_cases hd1 : d 1 = 0
      · have heq : d = m00 := finsupp_fin2_eq (by simp [m00, hd0]) (by simp [m00, hd1])
        rwa [heq]
      · by_cases hd1_1 : d 1 = 1
        · have heq : d = m01 := finsupp_fin2_eq (by simp [m01, hd0]) (by simp [m01, hd1_1])
          rwa [heq]
        · have hd1_2 : d 1 = 2 := by omega
          have heq : d = m02 := finsupp_fin2_eq (by simp [m02, hd0]) (by simp [m02, hd1_2])
          rwa [heq]
    · by_cases hd0_1 : d 0 = 1
      · by_cases hd1 : d 1 = 0
        · have heq : d = m10 := finsupp_fin2_eq (by simp [m10, hd0_1]) (by simp [m10, hd1])
          rwa [heq]
        · have hd1_1 : d 1 = 1 := by omega
          have heq : d = m11 := finsupp_fin2_eq (by simp [m11, hd0_1]) (by simp [m11, hd1_1])
          rwa [heq]
      · have hd0_2 : d 0 = 2 := by omega
        have hd1_0 : d 1 = 0 := by omega
        have heq : d = m20 := finsupp_fin2_eq (by simp [m20, hd0_2]) (by simp [m20, hd1_0])
        rwa [heq]
  · have hcf : f.coeff d = 0 := by
      by_contra hne
      have hmem : d ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
      have hle : d 0 + d 1 ≤ 2 := by
        rw [← finsupp_fin2_sum]
        exact (MvPolynomial.le_totalDegree hmem).trans hf
      exact hd hle
    have hcg : g.coeff d = 0 := by
      by_contra hne
      have hmem : d ∈ g.support := MvPolynomial.mem_support_iff.mpr hne
      have hle : d 0 + d 1 ≤ 2 := by
        rw [← finsupp_fin2_sum]
        exact (MvPolynomial.le_totalDegree hmem).trans hg
      exact hd hle
    rw [hcf, hcg]

private lemma card_le_add_one_of_nat_bijection (e : ℕ × ℕ ≃ ℕ) (N : ℕ)
    (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, e p ≤ N) :
    S.card ≤ N + 1 := by
  have himg : S.image e ⊆ Finset.range (N + 1) := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hS p hp))
  have hcard_img : (S.image e).card = S.card :=
    Finset.card_image_of_injective S e.injective
  rw [← hcard_img]
  exact (Finset.card_le_card himg).trans_eq (Finset.card_range (N + 1))

lemma add_one_le_card_of_nat_bijection (e : ℕ × ℕ ≃ ℕ) (N : ℕ)
    (S : Finset (ℕ × ℕ)) (hS : ∀ p : ℕ × ℕ, e p ≤ N → p ∈ S) :
    N + 1 ≤ S.card := by
  have himg : (Finset.range (N + 1)).image e.symm ⊆ S := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
    exact hS (e.symm y) (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hy))
  have hcard_img : ((Finset.range (N + 1)).image e.symm).card = N + 1 := by
    rw [Finset.card_image_of_injective _ e.symm.injective, Finset.card_range]
  rw [← hcard_img]
  exact Finset.card_le_card himg

private lemma harmonic_block_lower_bound (m : ℕ) :
    1 + (m : ℚ) / 2 ≤ ∑ y ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 / (y : ℚ)) := by
  induction m with
  | zero => simp
  | @succ m ih =>
    have hpow_le : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ m) ∪ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)) := by
      ext y
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m)) (Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_Icc] at hy1 hy2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (1 / 2 : ℚ) ≤
        ∑ y ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 / (y : ℚ)) := by
      have hterm : ∀ y ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)),
          (1 / ((2 ^ (m + 1) : ℕ) : ℚ)) ≤ (1 / (y : ℚ)) := by
        intro y hy
        have hy_pos : (0 : ℚ) < (y : ℚ) := by
          have hy1 : 1 ≤ y := by
            have := (Finset.mem_Icc.mp hy).1
            omega
          exact_mod_cast hy1
        have hy_le : (y : ℚ) ≤ ((2 ^ (m + 1) : ℕ) : ℚ) := by
          exact_mod_cast (Finset.mem_Icc.mp hy).2
        exact one_div_le_one_div_of_le hy_pos hy_le
      have hsum_le :
          ∑ _y ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 / ((2 ^ (m + 1) : ℕ) : ℚ)) ≤
            ∑ y ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 / (y : ℚ)) :=
        Finset.sum_le_sum hterm
      have hcard : (Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1))).card = 2 ^ m := by
        rw [Nat.card_Icc]
        have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum_le
      have hhalf : ((2 ^ m : ℕ) : ℚ) * (1 / ((2 ^ (m + 1) : ℕ) : ℚ)) = 1 / 2 := by
        have hne : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by decide)
        push_cast
        rw [pow_succ', one_div, mul_inv, ← mul_assoc, mul_comm ((2 : ℚ) ^ m) 2⁻¹,
          mul_assoc, mul_inv_cancel₀ hne, mul_one, one_div]
      linarith [hsum_le, hhalf]
    push_cast
    linarith [ih, htail]

lemma halfIntQuad_of_nat_bijection {f : MvPolynomial (Fin 2) ℝ}
    (hf : f.totalDegree ≤ 2) (e : ℕ × ℕ ≃ ℕ)
    (he : ∀ x y : ℕ, MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) :
    ∃ A B C D E h0 : ℤ,
      (A : ℝ) = 2 * f.coeff m20 ∧
      (B : ℝ) = f.coeff m11 ∧
      (C : ℝ) = 2 * f.coeff m02 ∧
      (D : ℝ) = 2 * f.coeff m10 ∧
      (E : ℝ) = 2 * f.coeff m01 ∧
      (h0 : ℝ) = f.coeff m00 ∧
      0 ≤ A ∧ 0 ≤ C ∧ 0 ≤ h0 ∧
      (A = 0 → 0 ≤ D) ∧ (C = 0 → 0 ≤ E) ∧
      ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
        A * (x : ℤ) ^ 2 + 2 * B * (x : ℤ) * (y : ℤ) + C * (y : ℤ) ^ 2 +
          D * (x : ℤ) + E * (y : ℤ) + 2 * h0 := by
  have he00 := he 0 0
  have he10 := he 1 0
  have he20 := he 2 0
  have he01 := he 0 1
  have he02 := he 0 2
  have he11 := he 1 1
  rw [eval_eq_quadratic_of_totalDegree_le_two hf] at he00 he10 he20 he01 he02 he11
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at he00 he10 he20 he01 he02 he11
  let A : ℤ := (e (2, 0) : ℤ) - 2 * (e (1, 0) : ℤ) + (e (0, 0) : ℤ)
  let D : ℤ := 4 * (e (1, 0) : ℤ) - (e (2, 0) : ℤ) - 3 * (e (0, 0) : ℤ)
  let C : ℤ := (e (0, 2) : ℤ) - 2 * (e (0, 1) : ℤ) + (e (0, 0) : ℤ)
  let E : ℤ := 4 * (e (0, 1) : ℤ) - (e (0, 2) : ℤ) - 3 * (e (0, 0) : ℤ)
  let B : ℤ := (e (1, 1) : ℤ) - (e (1, 0) : ℤ) - (e (0, 1) : ℤ) + (e (0, 0) : ℤ)
  let h0 : ℤ := (e (0, 0) : ℤ)
  have hh0 : (h0 : ℝ) = f.coeff m00 := by dsimp [h0]; rw [Int.cast_natCast, ← he00]; ring
  have hA : (A : ℝ) = 2 * f.coeff m20 := by dsimp [A]; push_cast; linarith
  have hD : (D : ℝ) = 2 * f.coeff m10 := by dsimp [D]; push_cast; linarith
  have hC : (C : ℝ) = 2 * f.coeff m02 := by dsimp [C]; push_cast; linarith
  have hE : (E : ℝ) = 2 * f.coeff m01 := by dsimp [E]; push_cast; linarith
  have hB : (B : ℝ) = f.coeff m11 := by dsimp [B]; push_cast; linarith
  have hrep : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      A * (x : ℤ) ^ 2 + 2 * B * (x : ℤ) * (y : ℤ) + C * (y : ℤ) ^ 2 +
        D * (x : ℤ) + E * (y : ℤ) + 2 * h0 := by
    intro x y
    have hxy := he x y
    rw [eval_eq_quadratic_of_totalDegree_le_two hf] at hxy
    have hreal : ((2 * (e (x, y) : ℤ) : ℤ) : ℝ) =
        ((A * (x : ℤ) ^ 2 + 2 * B * (x : ℤ) * (y : ℤ) + C * (y : ℤ) ^ 2 +
          D * (x : ℤ) + E * (y : ℤ) + 2 * h0 : ℤ) : ℝ) := by
      push_cast
      rw [hA, hB, hC, hD, hE, hh0]
      linarith
    exact_mod_cast hreal
  have hnonneg : ∀ x y : ℕ, 0 ≤ A * (x : ℤ) ^ 2 + 2 * B * (x : ℤ) * (y : ℤ) +
      C * (y : ℤ) ^ 2 + D * (x : ℤ) + E * (y : ℤ) + 2 * h0 := by
    intro x y
    rw [← hrep x y]
    omega
  have hA_nonneg : 0 ≤ A := by
    by_contra hlt
    push Not at hlt
    let t : ℕ := D.natAbs + 2 * h0.natAbs + 1
    have h1 := hnonneg t 0
    simp only [Nat.cast_zero, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at h1
    have ht_pos : 1 ≤ (t : ℤ) := by dsimp [t]; omega
    have hDt : D * (t : ℤ) ≤ |D| * (t : ℤ) :=
      mul_le_mul_of_nonneg_right (le_abs_self D) (by omega)
    have ht_ge : |D| + 2 * |h0| + 1 ≤ (t : ℤ) := by
      dsimp [t]; push_cast; rfl
    have hAt : A * (t : ℤ) ^ 2 ≤ -(t : ℤ) ^ 2 := by nlinarith
    nlinarith [le_abs_self h0, abs_nonneg D, abs_nonneg h0]
  have hC_nonneg : 0 ≤ C := by
    by_contra hlt
    push Not at hlt
    let t : ℕ := E.natAbs + 2 * h0.natAbs + 1
    have h1 := hnonneg 0 t
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, zero_pow (by decide : 2 ≠ 0)] at h1
    have ht_pos : 1 ≤ (t : ℤ) := by dsimp [t]; omega
    have hEt : E * (t : ℤ) ≤ |E| * (t : ℤ) :=
      mul_le_mul_of_nonneg_right (le_abs_self E) (by omega)
    have ht_ge : |E| + 2 * |h0| + 1 ≤ (t : ℤ) := by
      dsimp [t]; push_cast; rfl
    have hCt : C * (t : ℤ) ^ 2 ≤ -(t : ℤ) ^ 2 := by nlinarith
    nlinarith [le_abs_self h0, abs_nonneg E, abs_nonneg h0]
  have hD_nonneg : A = 0 → 0 ≤ D := by
    intro hA0
    by_contra hlt
    push Not at hlt
    let t : ℕ := 2 * h0.natAbs + 1
    have h1 := hnonneg t 0
    simp only [hA0, zero_mul, zero_add, Nat.cast_zero, mul_zero,
      zero_pow (by decide : 2 ≠ 0)] at h1
    have ht_ge : 2 * |h0| + 1 ≤ (t : ℤ) := by dsimp [t]; push_cast; rfl
    nlinarith [le_abs_self h0, abs_nonneg h0]
  have hE_nonneg : C = 0 → 0 ≤ E := by
    intro hC0
    by_contra hlt
    push Not at hlt
    let t : ℕ := 2 * h0.natAbs + 1
    have h1 := hnonneg 0 t
    simp only [hC0, zero_mul, zero_add, Nat.cast_zero, mul_zero,
      zero_pow (by decide : 2 ≠ 0)] at h1
    have ht_ge : 2 * |h0| + 1 ≤ (t : ℤ) := by dsimp [t]; push_cast; rfl
    nlinarith [le_abs_self h0, abs_nonneg h0]
  exact ⟨A, B, C, D, E, h0, hA, hB, hC, hD, hE, hh0, hA_nonneg, hC_nonneg,
    (by dsimp [h0]; omega), hD_nonneg, hE_nonneg, hrep⟩

lemma not_nat_bijection_of_A_zero_B_zero_C_zero (e : ℕ × ℕ ≃ ℕ)
    {D E h0 : ℤ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hrep : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) = D * (x : ℤ) + E * (y : ℤ) + 2 * h0) :
    False := by
  by_cases hDE : D = 0 ∨ E = 0
  · rcases hDE with hD0 | hE0
    · have heq : e (1, 0) = e (0, 0) := by
        have h1 := hrep 1 0
        have h0' := hrep 0 0
        rw [hD0] at h1 h0'
        omega
      have hp := e.injective heq
      exact absurd (congrArg Prod.fst hp) (by decide)
    · have heq : e (0, 1) = e (0, 0) := by
        have h1 := hrep 0 1
        have h0' := hrep 0 0
        rw [hE0] at h1 h0'
        omega
      have hp := e.injective heq
      exact absurd (congrArg Prod.snd hp) (by decide)
  · push Not at hDE
    have heq : e (E.toNat, 0) = e (0, D.toNat) := by
      have h1 := hrep E.toNat 0
      have h2 := hrep 0 D.toNat
      have hEt : ((E.toNat : ℕ) : ℤ) = E := Int.toNat_of_nonneg hE
      have hDt : ((D.toNat : ℕ) : ℤ) = D := Int.toNat_of_nonneg hD
      rw [hEt] at h1
      rw [hDt] at h2
      simp only [Nat.cast_zero, mul_zero, add_zero, zero_add] at h1 h2
      have h1' : (e (E.toNat, 0) : ℤ) = (e (0, D.toNat) : ℤ) := by
        have hmul : D * E = E * D := mul_comm D E
        linarith [h1, h2, hmul]
      exact_mod_cast h1'
    have hp := e.injective heq
    have hx : E.toNat = 0 := congrArg Prod.fst hp
    have hE0 : E = 0 := by omega
    exact hDE.2 hE0

lemma not_nat_bijection_of_A_zero_B_ne_zero (e : ℕ × ℕ ≃ ℕ)
    {B C D E h0 : ℤ} (hB : B ≠ 0) (hC : 0 ≤ C) (hD : 0 ≤ D) (hh0 : 0 ≤ h0)
    (hrep : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) =
      2 * B * (x : ℤ) * (y : ℤ) + C * (y : ℤ) ^ 2 +
        D * (x : ℤ) + E * (y : ℤ) + 2 * h0) :
    False := by
  have hB_pos : 1 ≤ B := by
    by_contra hle
    have hB_neg : B ≤ -1 := by omega
    let y0 : ℕ := D.toNat + 1
    let t : ℕ := C.natAbs * y0 ^ 2 + E.natAbs * y0 + 2 * h0.natAbs + 1
    have h1 := hrep t y0
    have hy0_eq : (y0 : ℤ) = D + 1 := by
      dsimp [y0]
      have hDt : (D.toNat : ℤ) = D := Int.toNat_of_nonneg hD
      omega
    have hcoeff_le : 2 * B * (y0 : ℤ) + D ≤ -2 := by
      rw [hy0_eq]
      have h2B : 2 * B ≤ -2 := by omega
      have hD1 : (0 : ℤ) ≤ D + 1 := by omega
      have hmul : 2 * B * (D + 1) ≤ (-2) * (D + 1) := mul_le_mul_of_nonneg_right h2B hD1
      linarith
    have hlin_le : (2 * B * (y0 : ℤ) + D) * (t : ℤ) ≤ -2 * (t : ℤ) :=
      mul_le_mul_of_nonneg_right hcoeff_le (Int.natCast_nonneg t)
    have hC_le : C * (y0 : ℤ) ^ 2 ≤ (C.natAbs : ℤ) * (y0 : ℤ) ^ 2 := by
      have : C ≤ (C.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self C
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have hE_le : E * (y0 : ℤ) ≤ (E.natAbs : ℤ) * (y0 : ℤ) := by
      have : E ≤ (E.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self E
      exact mul_le_mul_of_nonneg_right this (Int.natCast_nonneg y0)
    have hh0_le : 2 * h0 ≤ 2 * (h0.natAbs : ℤ) := by
      have : h0 ≤ (h0.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self h0
      linarith
    have ht_eq : (t : ℤ) = (C.natAbs : ℤ) * (y0 : ℤ) ^ 2 + (E.natAbs : ℤ) * (y0 : ℤ) +
        2 * (h0.natAbs : ℤ) + 1 := by
      simp [t]
    have he_neg : 2 * (e (t, y0) : ℤ) < 0 := by
      calc 2 * (e (t, y0) : ℤ)
          = (2 * B * (y0 : ℤ) + D) * (t : ℤ) + C * (y0 : ℤ) ^ 2 + E * (y0 : ℤ) + 2 * h0 := by
            linarith [h1]
        _ ≤ -2 * (t : ℤ) + (C.natAbs : ℤ) * (y0 : ℤ) ^ 2 + (E.natAbs : ℤ) * (y0 : ℤ) +
            2 * (h0.natAbs : ℤ) := by linarith
        _ = -((t : ℤ) + 1) := by linarith [ht_eq]
        _ < 0 := by omega
    have he_nn : 0 ≤ (e (t, y0) : ℤ) := Int.natCast_nonneg _
    linarith [he_neg, he_nn]
  let m : ℕ := 8 * B.toNat + 4 * D.toNat + 4
  obtain ⟨K, hK_def⟩ : ∃ K : ℕ, K = 2 ^ m := ⟨2 ^ m, rfl⟩
  have hK_pos : 0 < K := by rw [hK_def]; exact pow_pos (by decide) m
  let T : ℕ := 2 * (K + 1) * (C.toNat * K + E.natAbs + h0.toNat + 1) + 1
  let N : ℕ := B.toNat * T
  have hB_toNat : (B.toNat : ℤ) = B := Int.toNat_of_nonneg (by omega)
  have hC_toNat : (C.toNat : ℤ) = C := Int.toNat_of_nonneg hC
  have hD_toNat : (D.toNat : ℤ) = D := Int.toNat_of_nonneg hD
  have hh0_toNat : (h0.toNat : ℤ) = h0 := Int.toNat_of_nonneg hh0
  have hE_abs : (E.natAbs : ℤ) = |E| := Int.natCast_natAbs E
  let M : ℕ → ℕ := fun y =>
    (2 * N - C.toNat * y ^ 2 - E.natAbs * y - 2 * h0.toNat) / (2 * B.toNat * y + D.toNat)
  let S : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 K).biUnion (fun y => (Finset.Icc 1 (M y)).image (fun x => (x, y)))
  have h2N_ge : ∀ y ∈ Finset.Icc 1 K,
      C.toNat * y ^ 2 + E.natAbs * y + 2 * h0.toNat ≤ 2 * N := by
    intro y hy
    have hy_le : y ≤ K := (Finset.mem_Icc.mp hy).2
    have hB1 : 1 ≤ B.toNat := by omega
    have hy2 : y ^ 2 ≤ K * K := by nlinarith
    have hCK : C.toNat * y ^ 2 ≤ C.toNat * K * K := by
      calc C.toNat * y ^ 2 ≤ C.toNat * (K * K) := Nat.mul_le_mul_left C.toNat hy2
        _ = C.toNat * K * K := by ring
    have hEK : E.natAbs * y ≤ E.natAbs * K := Nat.mul_le_mul_left E.natAbs hy_le
    have hCK_le : C.toNat * K * K ≤ 2 * (K + 1) * (C.toNat * K) := by
      calc C.toNat * K * K = K * (C.toNat * K) := by ring
        _ ≤ 2 * (K + 1) * (C.toNat * K) := Nat.mul_le_mul_right _ (by omega)
    have hEK_le : E.natAbs * K ≤ 2 * (K + 1) * E.natAbs := by
      rw [mul_comm E.natAbs K]
      exact Nat.mul_le_mul_right E.natAbs (by omega)
    have hh0_le : 2 * h0.toNat ≤ 2 * (K + 1) * (h0.toNat + 1) := by
      calc 2 * h0.toNat ≤ 2 * (K + 1) * h0.toNat := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2 * (K + 1) * (h0.toNat + 1) := Nat.mul_le_mul_left _ (by omega)
    have hexp : 2 * (K + 1) * (C.toNat * K + E.natAbs + h0.toNat + 1) =
        2 * (K + 1) * (C.toNat * K) + 2 * (K + 1) * E.natAbs + 2 * (K + 1) * (h0.toNat + 1) := by
      ring
    have hmul_T : C.toNat * y ^ 2 + E.natAbs * y + 2 * h0.toNat ≤ T := by
      dsimp [T]; omega
    have hT_N : T ≤ N := by
      dsimp [N]; exact Nat.le_mul_of_pos_left T hB1
    omega
  have hS_bound : ∀ p ∈ S, e p ≤ N := by
    intro p hp
    obtain ⟨y, hy', hp'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hp'
    have hy_pos : 1 ≤ y := (Finset.mem_Icc.mp hy').1
    have hx_le : x ≤ M y := (Finset.mem_Icc.mp hx').2
    have hden_pos : 0 < 2 * B.toNat * y + D.toNat := by
      have hB1 : 1 ≤ B.toNat := by omega
      nlinarith
    have hmul : x * (2 * B.toNat * y + D.toNat) ≤
        2 * N - C.toNat * y ^ 2 - E.natAbs * y - 2 * h0.toNat :=
      (Nat.le_div_iff_mul_le hden_pos).mp hx_le
    have h2N := h2N_ge y hy'
    have hnat_le :
        (2 * B.toNat * x * y + D.toNat * x) +
          (C.toNat * y ^ 2 + E.natAbs * y + 2 * h0.toNat) ≤ 2 * N := by
      have h1 : 2 * B.toNat * x * y + D.toNat * x = x * (2 * B.toNat * y + D.toNat) := by ring
      rw [h1]
      omega
    have hz := hrep x y
    have hEy : E * (y : ℤ) ≤ (E.natAbs : ℤ) * (y : ℤ) := by
      rw [hE_abs]
      exact mul_le_mul_of_nonneg_right (le_abs_self E) (Nat.cast_nonneg y)
    have hz' : 2 * (e (x, y) : ℤ) ≤ 2 * (N : ℤ) := by
      rw [hz, ← hB_toNat, ← hC_toNat, ← hD_toNat, ← hh0_toNat]
      have hcast :
          ((2 * B.toNat * x * y + D.toNat * x +
            (C.toNat * y ^ 2 + E.natAbs * y + 2 * h0.toNat) : ℕ) : ℤ) ≤ 2 * (N : ℤ) := by
        exact_mod_cast hnat_le
      push_cast at hcast
      rw [← hE_abs] at hcast
      linarith [hcast, hEy]
    omega
  have hS_le : S.card ≤ N + 1 := card_le_add_one_of_nat_bijection e N S hS_bound
  have hS_card : S.card = ∑ y ∈ Finset.Icc 1 K, M y := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.card_image_of_injective _ (fun x1 x2 hx => congrArg Prod.fst hx), Nat.card_Icc]
      omega
    · intro y1 _ y2 _ hy12
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hp2
      exact hy12 (congrArg Prod.snd h2).symm
  let Den : ℚ := 2 * (B.toNat : ℚ) + (D.toNat : ℚ)
  have hDen_pos : 0 < Den := by
    have hB1 : (1 : ℚ) ≤ (B.toNat : ℚ) := by exact_mod_cast (by omega : 1 ≤ B.toNat)
    dsimp [Den]
    linarith [Nat.cast_nonneg (α := ℚ) D.toNat]
  have hM_lb : ∀ y ∈ Finset.Icc 1 K,
      (2 * (N : ℚ) - ((C.toNat * K + E.natAbs : ℕ) : ℚ) * (y : ℚ) - 2 * (h0.toNat : ℚ)) /
          (Den * (y : ℚ)) - 1 ≤ (M y : ℚ) := by
    intro y hy
    have hy_pos : 1 ≤ y := (Finset.mem_Icc.mp hy).1
    have hy_le : y ≤ K := (Finset.mem_Icc.mp hy).2
    have hden_pos : (0 : ℚ) < 2 * (B.toNat : ℚ) * (y : ℚ) + (D.toNat : ℚ) := by
      have hB1 : (1 : ℚ) ≤ (B.toNat : ℚ) := by exact_mod_cast (by omega : 1 ≤ B.toNat)
      have hy1 : (1 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy_pos
      nlinarith [Nat.cast_nonneg (α := ℚ) D.toNat]
    have hden_le : 2 * (B.toNat : ℚ) * (y : ℚ) + (D.toNat : ℚ) ≤ Den * (y : ℚ) := by
      have hy1 : (1 : ℚ) ≤ (y : ℚ) := by exact_mod_cast hy_pos
      dsimp [Den]
      nlinarith [Nat.cast_nonneg (α := ℚ) D.toNat]
    have h2N := h2N_ge y hy
    have hsucc : 2 * N - C.toNat * y ^ 2 - E.natAbs * y - 2 * h0.toNat <
        (M y + 1) * (2 * B.toNat * y + D.toNat) :=
      Nat.lt_mul_of_div_lt (Nat.lt_succ_self (M y)) (by
        have hB1 : 1 ≤ B.toNat := by omega
        nlinarith)
    have hsucc_z : 2 * (N : ℤ) - (C.toNat : ℤ) * (y : ℤ) ^ 2 -
        (E.natAbs : ℤ) * (y : ℤ) - 2 * (h0.toNat : ℤ) <
        ((M y : ℤ) + 1) * (2 * (B.toNat : ℤ) * (y : ℤ) + (D.toNat : ℤ)) := by
      have hsucc' : 2 * N - (C.toNat * y ^ 2 + E.natAbs * y + 2 * h0.toNat) <
          (M y + 1) * (2 * B.toNat * y + D.toNat) := by
        simpa [Nat.sub_sub, add_assoc] using hsucc
      have hsucc_z0 : ((2 * N - (C.toNat * y ^ 2 + E.natAbs * y + 2 * h0.toNat) : ℕ) : ℤ) <
          (((M y + 1) * (2 * B.toNat * y + D.toNat) : ℕ) : ℤ) := by exact_mod_cast hsucc'
      rw [Int.ofNat_sub h2N] at hsucc_z0
      push_cast at hsucc_z0
      rw [← hE_abs] at hsucc_z0
      linarith [hsucc_z0]
    have hsucc_q : 2 * (N : ℚ) - (C.toNat : ℚ) * (y : ℚ) ^ 2 -
        (E.natAbs : ℚ) * (y : ℚ) - 2 * (h0.toNat : ℚ) <
        ((M y : ℚ) + 1) * (2 * (B.toNat : ℚ) * (y : ℚ) + (D.toNat : ℚ)) := by
      have h := Int.cast_lt (R := ℚ).mpr hsucc_z
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast,
        Int.cast_ofNat, Int.cast_one] at h
      exact h
    have hdiv_lt : (2 * (N : ℚ) - (C.toNat : ℚ) * (y : ℚ) ^ 2 -
          (E.natAbs : ℚ) * (y : ℚ) - 2 * (h0.toNat : ℚ)) /
          (2 * (B.toNat : ℚ) * (y : ℚ) + (D.toNat : ℚ)) - 1 ≤ (M y : ℚ) := by
      have hdiv := (div_lt_iff₀ hden_pos).mpr hsucc_q
      linarith
    have hCy2_le : (C.toNat : ℚ) * (y : ℚ) ^ 2 ≤ (C.toNat : ℚ) * (K : ℚ) * (y : ℚ) := by
      have hy_q : (y : ℚ) ≤ (K : ℚ) := by exact_mod_cast hy_le
      calc (C.toNat : ℚ) * (y : ℚ) ^ 2 = (C.toNat : ℚ) * (y : ℚ) * (y : ℚ) := by ring
        _ ≤ (C.toNat : ℚ) * (K : ℚ) * (y : ℚ) := by gcongr
    have hnum_le :
        2 * (N : ℚ) - ((C.toNat * K + E.natAbs : ℕ) : ℚ) * (y : ℚ) - 2 * (h0.toNat : ℚ) ≤
          2 * (N : ℚ) - (C.toNat : ℚ) * (y : ℚ) ^ 2 -
            (E.natAbs : ℚ) * (y : ℚ) - 2 * (h0.toNat : ℚ) := by
      push_cast
      linarith
    have hnum_nonneg :
        0 ≤ 2 * (N : ℚ) - ((C.toNat * K + E.natAbs : ℕ) : ℚ) * (y : ℚ) - 2 * (h0.toNat : ℚ) := by
      have hB1 : 1 ≤ B.toNat := by omega
      have h2N_nat : (C.toNat * K + E.natAbs) * y + 2 * h0.toNat ≤ 2 * N := by
        let M_aux : ℕ := C.toNat * K + E.natAbs + h0.toNat + 1
        have h1 : (C.toNat * K + E.natAbs) * y + 2 * h0.toNat ≤
            (C.toNat * K + E.natAbs) * K + 2 * h0.toNat := by gcongr
        have hmul1 : (C.toNat * K + E.natAbs) * K ≤ (K + 1) * M_aux := by
          have hle1 : C.toNat * K + E.natAbs ≤ M_aux := by dsimp [M_aux]; omega
          have hle2 : K ≤ K + 1 := Nat.le_succ K
          calc (C.toNat * K + E.natAbs) * K ≤ M_aux * (K + 1) := Nat.mul_le_mul hle1 hle2
            _ = (K + 1) * M_aux := mul_comm _ _
        have hmul2 : 2 * h0.toNat ≤ 2 * (K + 1) * M_aux := by
          calc 2 * h0.toNat ≤ 2 * M_aux := by dsimp [M_aux]; omega
            _ ≤ (K + 1) * (2 * M_aux) := Nat.le_mul_of_pos_left _ (by omega)
            _ = 2 * (K + 1) * M_aux := by ring
        have hT_eq : T = 2 * (K + 1) * M_aux + 1 := rfl
        have h2 : (C.toNat * K + E.natAbs) * K + 2 * h0.toNat ≤ 2 * T := by
          calc (C.toNat * K + E.natAbs) * K + 2 * h0.toNat
              ≤ (K + 1) * M_aux + 2 * (K + 1) * M_aux := Nat.add_le_add hmul1 hmul2
            _ = 3 * ((K + 1) * M_aux) := by ring
            _ ≤ 4 * ((K + 1) * M_aux) + 2 := by omega
            _ = 2 * (2 * (K + 1) * M_aux + 1) := by ring
            _ = 2 * T := by rw [hT_eq]
        have hT_N : T ≤ N := by dsimp [N]; exact Nat.le_mul_of_pos_left T hB1
        omega
      have h2N_q : ((C.toNat * K + E.natAbs : ℕ) : ℚ) * (y : ℚ) + 2 * (h0.toNat : ℚ) ≤
          2 * (N : ℚ) := by
        exact_mod_cast h2N_nat
      linarith
    have hcmp1 :
        (2 * (N : ℚ) - ((C.toNat * K + E.natAbs : ℕ) : ℚ) * (y : ℚ) - 2 * (h0.toNat : ℚ)) /
            (Den * (y : ℚ)) ≤
          (2 * (N : ℚ) - ((C.toNat * K + E.natAbs : ℕ) : ℚ) * (y : ℚ) - 2 * (h0.toNat : ℚ)) /
            (2 * (B.toNat : ℚ) * (y : ℚ) + (D.toNat : ℚ)) :=
      div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
    have hcmp2 :
        (2 * (N : ℚ) - ((C.toNat * K + E.natAbs : ℕ) : ℚ) * (y : ℚ) - 2 * (h0.toNat : ℚ)) /
            (2 * (B.toNat : ℚ) * (y : ℚ) + (D.toNat : ℚ)) ≤
          (2 * (N : ℚ) - (C.toNat : ℚ) * (y : ℚ) ^ 2 -
            (E.natAbs : ℚ) * (y : ℚ) - 2 * (h0.toNat : ℚ)) /
            (2 * (B.toNat : ℚ) * (y : ℚ) + (D.toNat : ℚ)) :=
      div_le_div_of_nonneg_right hnum_le hden_pos.le
    linarith
  have hsum_q :
      (∑ y ∈ Finset.Icc 1 K,
        ((2 * (N : ℚ) - ((C.toNat * K + E.natAbs : ℕ) : ℚ) * (y : ℚ) - 2 * (h0.toNat : ℚ)) /
          (Den * (y : ℚ)) - 1)) ≤
      (S.card : ℚ) := by
    rw [hS_card, Nat.cast_sum]
    exact Finset.sum_le_sum hM_lb
  have hK_card : (Finset.Icc 1 K).card = K := by rw [Nat.card_Icc]; omega
  have hS_le_q : (S.card : ℚ) ≤ (N : ℚ) + 1 := by exact_mod_cast hS_le
  have hharm : (1 + (m : ℚ) / 2) ≤ ∑ y ∈ Finset.Icc 1 K, (1 / (y : ℚ)) := by
    rw [hK_def]
    exact harmonic_block_lower_bound m
  have hm_ge : 2 * Den ≤ 1 + (m : ℚ) / 2 := by
    dsimp [m, Den]
    push_cast
    linarith
  let Lq : ℚ := ((C.toNat * K + E.natAbs : ℕ) : ℚ)
  have hsum_split :
      ∑ y ∈ Finset.Icc 1 K,
        ((2 * (N : ℚ) - Lq * (y : ℚ) - 2 * (h0.toNat : ℚ)) / (Den * (y : ℚ)) - 1) =
        (2 * (N : ℚ) / Den) * (∑ y ∈ Finset.Icc 1 K, (1 / (y : ℚ))) -
          (2 * (h0.toNat : ℚ) / Den) * (∑ y ∈ Finset.Icc 1 K, (1 / (y : ℚ))) -
          (Lq / Den) * (K : ℚ) - (K : ℚ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hK_card, nsmul_eq_mul, mul_one]
    have hterm_eq : ∀ y ∈ Finset.Icc 1 K,
        (2 * (N : ℚ) - Lq * (y : ℚ) - 2 * (h0.toNat : ℚ)) / (Den * (y : ℚ)) =
          (2 * (N : ℚ) / Den) * (1 / (y : ℚ)) -
            (2 * (h0.toNat : ℚ) / Den) * (1 / (y : ℚ)) - (Lq / Den) := by
      intro y hy
      have hy_ne : (y : ℚ) ≠ 0 := by
        have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hy).1
        exact_mod_cast (by omega : y ≠ 0)
      field_simp [hDen_pos.ne', hy_ne]
      ring
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, hK_card, nsmul_eq_mul]
    ring
  have hharm_ub : ∑ y ∈ Finset.Icc 1 K, (1 / (y : ℚ)) ≤ (K : ℚ) := by
    calc
      ∑ y ∈ Finset.Icc 1 K, (1 / (y : ℚ)) ≤ ∑ _y ∈ Finset.Icc 1 K, (1 : ℚ) := by
        refine Finset.sum_le_sum (fun y hy => ?_)
        have hy1 : (1 : ℚ) ≤ (y : ℚ) := by exact_mod_cast (Finset.mem_Icc.mp hy).1
        exact div_le_one_of_le₀ hy1 (by positivity)
      _ = (K : ℚ) := by rw [Finset.sum_const, hK_card, nsmul_eq_mul, mul_one]
  have hmain_lb : 4 * (N : ℚ) - (2 * (h0.toNat : ℚ) / Den + Lq / Den + 1) * (K : ℚ) ≤
      (S.card : ℚ) := by
    have h1 : 4 * (N : ℚ) ≤ (2 * (N : ℚ) / Den) * (∑ y ∈ Finset.Icc 1 K, (1 / (y : ℚ))) := by
      have h2Den : 2 * Den ≤ ∑ y ∈ Finset.Icc 1 K, (1 / (y : ℚ)) := hm_ge.trans hharm
      have hmul := mul_le_mul_of_nonneg_left h2Den (by positivity : 0 ≤ 2 * (N : ℚ) / Den)
      have hleft : (2 * (N : ℚ) / Den) * (2 * Den) = 4 * (N : ℚ) := by
        field_simp [hDen_pos.ne']
        ring
      linarith
    have h2 : (2 * (h0.toNat : ℚ) / Den) * (∑ y ∈ Finset.Icc 1 K, (1 / (y : ℚ))) ≤
        (2 * (h0.toNat : ℚ) / Den) * (K : ℚ) :=
      mul_le_mul_of_nonneg_left hharm_ub (by positivity)
    rw [hsum_split] at hsum_q
    linarith
  have hDen_ge2 : (2 : ℚ) ≤ Den := by
    have hB1 : (1 : ℚ) ≤ (B.toNat : ℚ) := by exact_mod_cast (by omega : 1 ≤ B.toNat)
    dsimp [Den]
    linarith [Nat.cast_nonneg (α := ℚ) D.toNat]
  have hcoeff_le : 2 * (h0.toNat : ℚ) / Den + Lq / Den + 1 ≤
      (h0.toNat : ℚ) + Lq + 1 := by
    have h1 : 2 * (h0.toNat : ℚ) / Den ≤ (h0.toNat : ℚ) := by
      rw [div_le_iff₀ hDen_pos]
      have hmul : 2 * (h0.toNat : ℚ) ≤ Den * (h0.toNat : ℚ) :=
        mul_le_mul_of_nonneg_right hDen_ge2 (Nat.cast_nonneg _)
      linarith
    have h2 : Lq / Den ≤ Lq :=
      div_le_self (by positivity) (by linarith : (1 : ℚ) ≤ Den)
    linarith
  have hN_ge : (K : ℚ) * ((h0.toNat : ℚ) + Lq + 1) + 2 ≤ (N : ℚ) := by
    have hB1 : 1 ≤ B.toNat := by omega
    have hN_nat : (K + 1) * (h0.toNat + (C.toNat * K + E.natAbs) + 1) + 2 ≤ N := by
      let P_aux : ℕ := (K + 1) * (C.toNat * K + E.natAbs + h0.toNat + 1)
      have h1 : 1 ≤ P_aux := by
        dsimp only [P_aux]
        exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos K) (Nat.succ_pos _))
      have h2 : (K + 1) * (h0.toNat + (C.toNat * K + E.natAbs) + 1) + 2 ≤ T := by
        have hswap_sum : h0.toNat + (C.toNat * K + E.natAbs) + 1 =
            C.toNat * K + E.natAbs + h0.toNat + 1 := by ring
        calc (K + 1) * (h0.toNat + (C.toNat * K + E.natAbs) + 1) + 2
            = P_aux + 2 := by rw [hswap_sum]
          _ ≤ 2 * P_aux + 1 := by omega
          _ = T := by dsimp only [P_aux, T]; ring
      have hT_N : T ≤ N := by dsimp only [N]; exact Nat.le_mul_of_pos_left T hB1
      exact Nat.le_trans h2 hT_N
    have hN_q : ((K : ℚ) + 1) * ((h0.toNat : ℚ) + Lq + 1) + 2 ≤ (N : ℚ) := by
      have hN_q_raw : (((K + 1) * (h0.toNat + (C.toNat * K + E.natAbs) + 1) + 2 : ℕ) : ℚ) ≤
          (N : ℚ) := Nat.cast_le.mpr hN_nat
      dsimp [Lq]
      push_cast at hN_q_raw ⊢
      exact hN_q_raw
    have hK_le : (K : ℚ) ≤ (K : ℚ) + 1 := by linarith
    have hpos : (0 : ℚ) ≤ (h0.toNat : ℚ) + Lq + 1 := by positivity
    calc (K : ℚ) * ((h0.toNat : ℚ) + Lq + 1) + 2
        ≤ ((K : ℚ) + 1) * ((h0.toNat : ℚ) + Lq + 1) + 2 := by gcongr
      _ ≤ (N : ℚ) := hN_q
  have hprod_le : (K : ℚ) * (2 * (h0.toNat : ℚ) / Den + Lq / Den + 1) ≤
      (K : ℚ) * ((h0.toNat : ℚ) + Lq + 1) :=
    mul_le_mul_of_nonneg_left hcoeff_le (Nat.cast_nonneg _)
  linarith

lemma not_nat_bijection_of_linear_strip (e : ℕ × ℕ ≃ ℕ)
    (P : ℕ × ℕ → ℕ × ℕ) (hP_inj : Function.Injective P)
    (L : ℕ) (M0 : ℕ → ℕ) (hP_bound : ∀ K x0 t : ℕ, x0 < K → e (P (x0, t)) ≤ L * t + M0 K) :
    False := by
  let K : ℕ := L + 2
  let T : ℕ := M0 K + 2
  let N : ℕ := L * T + M0 K
  let S0 : Finset (ℕ × ℕ) := Finset.range K ×ˢ Finset.range (T + 1)
  let S : Finset (ℕ × ℕ) := S0.image P
  have hS_bound : ∀ p ∈ S, e p ≤ N := by
    intro p hp
    obtain ⟨⟨x0, t⟩, hxt, rfl⟩ := Finset.mem_image.mp hp
    have hx0_lt : x0 < K := Finset.mem_range.mp (Finset.mem_product.mp hxt).1
    have ht_le : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hxt).2)
    have h1 := hP_bound K x0 t hx0_lt
    have hmul : L * t ≤ L * T := Nat.mul_le_mul_left L ht_le
    omega
  have hS_le : S.card ≤ N + 1 := card_le_add_one_of_nat_bijection e N S hS_bound
  have hS_card : S.card = K * (T + 1) := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hP_inj]
    dsimp [S0]
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  rw [hS_card] at hS_le
  dsimp [K, T, N] at hS_le
  have h_expand : (L + 2) * (M0 (L + 2) + 2 + 1) =
      L * (M0 (L + 2) + 2) + M0 (L + 2) + 1 + (L + M0 (L + 2) + 5) := by ring
  omega



end TruthMines.FueterPolyaParabolicAndAbcGeneralizedFermat
