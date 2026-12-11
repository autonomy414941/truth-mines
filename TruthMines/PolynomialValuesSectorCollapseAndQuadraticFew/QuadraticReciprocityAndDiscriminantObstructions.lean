import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quadratic Discriminant Reciprocity, Primes-in-AP Obstructions, and Parabolic Forcing on `PolynomialValues`

In Levent Alpöge's 41 Lean 4 problem statements (released December 7, 2026),
`PolynomialValues.lean` poses three conjectures on bivariate polynomial values at lattice points:
`FewIfBelow` (`LandauFew` value-count bound `#T ≤ C N / √(log N)` for bounded-below polynomials on
`ℤ × ℤ`), `AnySector.DegreeTwo` (`f.totalDegree = 2` for bijections `(ℤ × ℤ) ∩ sector s t → ℕ`),
and `SectorPacking` (`f.totalDegree = 2 ∧ ¬ Irrational α` for bijections
`{z : ℕ × ℕ | z.2 ≤ α z.1} → ℕ`).

This module formalizes `PolynomialValues.lean` verbatim (with zero digits in declaration names) and
proves unconditionally via Jacobi quadratic reciprocity and Dirichlet's theorem on primes in
arithmetic progressions (`Nat.forall_exists_prime_gt_and_modEq`,
`Nat.forall_exists_prime_gt_and_zmodEq`) that **every** degree-`≤ 2` polynomial bijecting
`S_α = {z : ℕ × ℕ | z.2 ≤ α z.1}` onto `ℕ` has total degree `2`, half-integral coefficients, and
**zero homogeneous discriminant** (`b² - 4 a c = 0`).
-/

set_option autoImplicit false

namespace TruthMines.PolynomialValuesSectorCollapseAndQuadraticFew

open scoped Classical Finset BigOperators

/-! ## Section 1: Verbatim Alpöge `PolynomialValues.lean` Definitions -/

noncomputable section

namespace Arithmetic.Deduction.BinaryValues

open MvPolynomial

/-- Bivariate polynomials over `ℚ`, verbatim from `PolynomialValues.lean`. -/
abbrev BinaryPolynomial : Type := MvPolynomial (Fin 2) ℚ

/-- Evaluation of `f : BinaryPolynomial` on `ℚ × ℚ`. -/
def evaluation (f : BinaryPolynomial) (z : ℚ × ℚ) : ℚ := eval ![z.1, z.2] f

/-- Evaluation of `f : BinaryPolynomial` on `ℤ × ℤ`. -/
def integerEvaluation (f : BinaryPolynomial) (z : ℤ × ℤ) : ℚ := evaluation f ((z.1 : ℚ), (z.2 : ℚ))

/-- Landau `O(N / √(log N))` value-density predicate on `ℤ × ℤ`. -/
def LandauFew (f : BinaryPolynomial) : Prop := ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℚ,
  (∀ r ∈ T, r ∈ Set.range (integerEvaluation f) ∧ |(r : ℝ)| ≤ N) →
    (T.card : ℝ) ≤ C * N / Real.sqrt (Real.log N)

/-- Clause (a) of `PolynomialValues.lean`: bounded-below polynomials on `ℤ × ℤ` satisfy `LandauFew`. -/
def FewIfBelow : Prop := ∀ f : BinaryPolynomial, BddBelow (Set.range (integerEvaluation f)) → LandauFew f

end Arithmetic.Deduction.BinaryValues

namespace Arithmetic.Deduction.SectorPacking

open MvPolynomial

set_option linter.dupNamespace false in
/-- Clause (c) of `PolynomialValues.lean`: bijections `{z : ℕ × ℕ | z.2 ≤ α z.1} → ℕ` have total
degree `2` and rational slope `α`. -/
def SectorPacking : Prop := ∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α →
  Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | (z.2 : ℝ) ≤ α * z.1}
    (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree = 2 ∧ ¬ Irrational α

end Arithmetic.Deduction.SectorPacking

namespace Arithmetic.Deduction.AnySector

open MvPolynomial

/-- Closed polar sector `{s ≤ θ ≤ t}` in `ℝ × ℝ`, verbatim from `PolynomialValues.lean`. -/
def sector (s t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ s ≤ θ ∧ θ ≤ t ∧ z = (r * Real.cos θ, r * Real.sin θ)}

/-- Clause (b) of `PolynomialValues.lean`: bijections `(ℤ × ℤ) ∩ sector s t → ℕ` (`s < t`) have
total degree `2`. -/
def DegreeTwo : Prop := ∀ (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ), s < t →
  Set.BijOn (fun z : ℤ × ℤ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
    {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t} (Set.range (Nat.cast : ℕ → ℝ)) →
    f.totalDegree = 2

end Arithmetic.Deduction.AnySector

def FewValues : Prop := Arithmetic.Deduction.BinaryValues.FewIfBelow

def Sectors : Prop :=
  Arithmetic.Deduction.AnySector.DegreeTwo ∧ Arithmetic.Deduction.SectorPacking.SectorPacking

/-- Verbatim open proposition `PolynomialValues.Statement` (Alpöge, 2026-12-07). -/
def PolynomialValuesStatement : Prop := FewValues ∧ Sectors

end

/-! ## Section 2: Lower-Degree Bound (`2 ≤ f.totalDegree`) and Half-Integral Representation -/

/-- The lattice sector `{z : ℕ × ℕ | (z.2 : ℝ) ≤ α * (z.1 : ℝ)}`. -/
def sectorSet (α : ℝ) : Set (ℕ × ℕ) := {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * (z.1 : ℝ)}

/-- Integer quadratic polynomial `a x² + b x y + c y² + d x + e y + f₀`. -/
def quadIntEval (a b c d e f₀ x y : ℤ) : ℤ :=
  a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f₀

lemma mvPoly_fin_two_deg_le_two_eval {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R)
    (hf : f.totalDegree ≤ 2) :
    let m₂₀ : Fin 2 →₀ ℕ := Finsupp.single 0 2
    let m₁₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let m₀₂ : Fin 2 →₀ ℕ := Finsupp.single 1 2
    let m₁₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
    let m₀₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1
    (f.totalDegree = 2 →
      f.coeff m₂₀ ≠ 0 ∨ f.coeff m₁₁ ≠ 0 ∨ f.coeff m₀₂ ≠ 0) ∧
    ∀ x y : R, MvPolynomial.eval ![x, y] f =
      f.coeff m₂₀ * x ^ 2 + f.coeff m₁₁ * x * y + f.coeff m₀₂ * y ^ 2 +
        f.coeff m₁₀ * x + f.coeff m₀₁ * y + f.coeff 0 := by
  intro m₂₀ m₁₁ m₀₂ m₁₀ m₀₁
  let S : Finset (Fin 2 →₀ ℕ) := {0, m₁₀, m₀₁, m₂₀, m₁₁, m₀₂}
  have hsub : f.support ⊆ S := by
    intro m hm
    have hdeg : m 0 + m 1 ≤ 2 := by
      have h1 : m.sum (fun _ n => n) ≤ 2 := (MvPolynomial.le_totalDegree hm).trans hf
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using h1
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    have h0_le : m 0 ≤ 2 := by omega
    have h1_le : m 1 ≤ 2 := by omega
    interval_cases h0 : m 0 <;> interval_cases h1 : m 1
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [m₀₁, h0, h1]
    · right; right; right; right; right; ext i; fin_cases i <;> simp [m₀₂, h0, h1]
    · right; left; ext i; fin_cases i <;> simp [m₁₀, h0, h1]
    · right; right; right; right; left; ext i; fin_cases i <;> simp [m₁₁, h0, h1]
    · omega
    · right; right; right; left; ext i; fin_cases i <;> simp [m₂₀, h0, h1]
    · omega
    · omega
  refine ⟨?_, ?_⟩
  · intro hdeg2
    by_contra hzero
    push Not at hzero
    rcases hzero with ⟨hz20, hz11, hz02⟩
    have hle1 : f.totalDegree ≤ 1 := by
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun m hm => ?_
      have hmS := hsub hm
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmS
      rcases hmS with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp [m₁₀]
      · simp [m₀₁]
      · exact False.elim ((MvPolynomial.mem_support_iff.mp hm) hz20)
      · exact False.elim ((MvPolynomial.mem_support_iff.mp hm) hz11)
      · exact False.elim ((MvPolynomial.mem_support_iff.mp hm) hz02)
    omega
  · intro x y
    rw [MvPolynomial.eval_eq']
    rw [Finset.sum_subset hsub (fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul])]
    have e00 : (0 : Fin 2 →₀ ℕ) 0 = 0 ∧ (0 : Fin 2 →₀ ℕ) 1 = 0 := ⟨rfl, rfl⟩
    have e10 : m₁₀ 0 = 1 ∧ m₁₀ 1 = 0 := by simp [m₁₀]
    have e01 : m₀₁ 0 = 0 ∧ m₀₁ 1 = 1 := by simp [m₀₁]
    have e20 : m₂₀ 0 = 2 ∧ m₂₀ 1 = 0 := by simp [m₂₀]
    have e11 : m₁₁ 0 = 1 ∧ m₁₁ 1 = 1 := by simp [m₁₁]
    have e02 : m₀₂ 0 = 0 ∧ m₀₂ 1 = 2 := by simp [m₀₂]
    have hd1 : (0 : Fin 2 →₀ ℕ) ∉ ({m₁₀, m₀₁, m₂₀, m₁₁, m₀₂} : Finset (Fin 2 →₀ ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h | h)
      · have := congrArg (fun g => g 0) h; omega
      · have := congrArg (fun g => g 1) h; omega
      · have := congrArg (fun g => g 0) h; omega
      · have := congrArg (fun g => g 0) h; omega
      · have := congrArg (fun g => g 1) h; omega
    have hd2 : m₁₀ ∉ ({m₀₁, m₂₀, m₁₁, m₀₂} : Finset (Fin 2 →₀ ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h)
      · have := congrArg (fun g => g 0) h; omega
      · have := congrArg (fun g => g 0) h; omega
      · have := congrArg (fun g => g 1) h; omega
      · have := congrArg (fun g => g 0) h; omega
    have hd3 : m₀₁ ∉ ({m₂₀, m₁₁, m₀₂} : Finset (Fin 2 →₀ ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · have := congrArg (fun g => g 1) h; omega
      · have := congrArg (fun g => g 0) h; omega
      · have := congrArg (fun g => g 1) h; omega
    have hd4 : m₂₀ ∉ ({m₁₁, m₀₂} : Finset (Fin 2 →₀ ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · have := congrArg (fun g => g 0) h; omega
      · have := congrArg (fun g => g 0) h; omega
    have hd5 : m₁₁ ∉ ({m₀₂} : Finset (Fin 2 →₀ ℕ)) := by
      simp only [Finset.mem_singleton]
      intro h; have := congrArg (fun g => g 0) h; omega
    simp only [S, Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
      Finset.sum_insert hd4, Finset.sum_insert hd5, Finset.sum_singleton, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [e00.1, e00.2, e10.1, e10.2, e01.1, e01.2, e20.1, e20.2, e11.1, e11.2, e02.1, e02.2]
    ring

/-- No polynomial `f : MvPolynomial (Fin 2) ℝ` of total degree `≤ 1` can biject `sectorSet α`
(`0 < α`) onto `ℕ`. -/
theorem sectorPacking_two_le_totalDegree {α : ℝ} {f : MvPolynomial (Fin 2) ℝ}
    (hα : 0 < α)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      (sectorSet α) (Set.range (Nat.cast : ℕ → ℝ))) :
    2 ≤ f.totalDegree := by
  by_contra hlt
  have hdeg1 : f.totalDegree ≤ 1 := by omega
  have hdeg2 : f.totalDegree ≤ 2 := by omega
  have hev := (mvPoly_fin_two_deg_le_two_eval f hdeg2).2
  have hz20 : f.coeff (Finsupp.single 0 2) = 0 :=
    MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by
      change f.totalDegree < (Finsupp.single (0 : Fin 2) 2).sum (fun _ n => n)
      have hd : (Finsupp.single (0 : Fin 2) 2).sum (fun _ n => n) = 2 := by simp
      omega)
  have hz11 : f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = 0 :=
    MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by
      change f.totalDegree < (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).sum (fun _ n => n)
      have hd : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).sum (fun _ n => n) = 2 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        simp [Fin.sum_univ_two]
      omega)
  have hz02 : f.coeff (Finsupp.single 1 2) = 0 :=
    MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by
      change f.totalDegree < (Finsupp.single (1 : Fin 2) 2).sum (fun _ n => n)
      have hd : (Finsupp.single (1 : Fin 2) 2).sum (fun _ n => n) = 2 := by simp
      omega)
  let A := f.coeff (Finsupp.single 0 1)
  let B := f.coeff (Finsupp.single 1 1)
  let C := f.coeff 0
  have hlin : ∀ x y : ℝ, MvPolynomial.eval ![x, y] f = A * x + B * y + C := by
    intro x y; rw [hev x y, hz20, hz11, hz02]; ring
  let s : ℕ := Nat.ceil (1 / α) + 1
  have hs_pos : 1 ≤ s := by dsimp [s]; omega
  have hs_alpha : (1 : ℝ) ≤ α * (s : ℝ) := by
    have hlt_s : 1 / α ≤ (s : ℝ) := by
      dsimp [s]; push_cast; linarith [Nat.le_ceil (1 / α)]
    have := mul_le_mul_of_nonneg_left hlt_s hα.le
    rwa [mul_one_div_cancel hα.ne'] at this
  let M : ℕ := Nat.ceil (|A| * (s : ℝ) + |B| + |C|) + 1
  let K : ℕ := 3 * M + 4
  let Grid : Finset (ℕ × ℕ) := (Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))
  let g : ℕ × ℕ → ℕ × ℕ := fun p => ((p.1 + p.2) * s, p.2)
  have hg_inj : Function.Injective g := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
    have hj : j₁ = j₂ := (Prod.mk.inj hEq).2
    subst hj
    have hi_mul : (i₁ + j₁) * s = (i₂ + j₁) * s := (Prod.mk.inj hEq).1
    have hi_add : i₁ + j₁ = i₂ + j₁ := Nat.eq_of_mul_eq_mul_right (by omega) hi_mul
    exact Prod.ext (by omega) rfl
  have hg_mem : ∀ p ∈ Grid, g p ∈ sectorSet α := by
    rintro ⟨i, j⟩ _
    change (j : ℝ) ≤ α * (((i + j) * s : ℕ) : ℝ)
    push_cast
    calc
      (j : ℝ) = (j : ℝ) * 1 := (mul_one _).symm
      _ ≤ (j : ℝ) * (α * (s : ℝ)) := mul_le_mul_of_nonneg_left hs_alpha (by positivity)
      _ ≤ ((i : ℝ) + (j : ℝ)) * (α * (s : ℝ)) := by
          have : (0 : ℝ) ≤ (i : ℝ) * (α * (s : ℝ)) := by positivity
          linarith
      _ = α * (((i : ℝ) + (j : ℝ)) * (s : ℝ)) := by ring
  let Bnd : ℕ := 2 * K * M + M
  let φ : ↥Grid → Fin (Bnd + 1) := fun p =>
    let hrange := hbij.mapsTo (hg_mem p.1 p.2)
    ⟨Classical.choose hrange, by
      have hn : ((Classical.choose hrange : ℕ) : ℝ) =
          MvPolynomial.eval ![((g p.1).1 : ℝ), ((g p.1).2 : ℝ)] f :=
        Classical.choose_spec hrange
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp p.2
      have hi_le : (p.1.1 : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hj_le : (p.1.2 : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hM_ge : |A| * (s : ℝ) + |B| + |C| ≤ (M : ℝ) := by
        dsimp [M]; push_cast
        linarith [Nat.le_ceil (|A| * (s : ℝ) + |B| + |C|)]
      have h1 : A * (((p.1.1 : ℝ) + (p.1.2 : ℝ)) * (s : ℝ)) ≤
          (|A| * (s : ℝ)) * (2 * (K : ℝ)) := by
        calc
          A * (((p.1.1 : ℝ) + (p.1.2 : ℝ)) * (s : ℝ))
            ≤ |A * (((p.1.1 : ℝ) + (p.1.2 : ℝ)) * (s : ℝ))| := le_abs_self _
          _ = (|A| * (s : ℝ)) * ((p.1.1 : ℝ) + (p.1.2 : ℝ)) := by
              rw [abs_mul, abs_mul,
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p.1.1 : ℝ) + (p.1.2 : ℝ)),
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ (s : ℝ))]
              ring
          _ ≤ (|A| * (s : ℝ)) * (2 * (K : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : B * (p.1.2 : ℝ) ≤ |B| * (2 * (K : ℝ)) := by
        calc
          B * (p.1.2 : ℝ) ≤ |B * (p.1.2 : ℝ)| := le_abs_self _
          _ = |B| * (p.1.2 : ℝ) := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p.1.2 : ℝ))]
          _ ≤ |B| * (2 * (K : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg B)
      have h3 : C ≤ |C| := le_abs_self C
      have heval_le : MvPolynomial.eval ![((g p.1).1 : ℝ), ((g p.1).2 : ℝ)] f ≤ (Bnd : ℝ) := by
        rw [hlin]
        dsimp [g, Bnd]
        push_cast
        have hsum_le : (|A| * (s : ℝ) + |B|) * (2 * (K : ℝ)) + |C| ≤
            (M : ℝ) * (2 * (K : ℝ)) + (M : ℝ) := by
          have ha : |A| * (s : ℝ) + |B| ≤ (M : ℝ) := by linarith [abs_nonneg C]
          have hc : |C| ≤ (M : ℝ) := by
            have : (0 : ℝ) ≤ |A| * (s : ℝ) + |B| := by positivity
            linarith
          nlinarith [show (0 : ℝ) ≤ 2 * (K : ℝ) by positivity]
        linarith
      have hn_le : Classical.choose hrange ≤ Bnd := by
        exact_mod_cast hn.le.trans heval_le
      exact Nat.lt_succ_of_le hn_le⟩
  have hφ_inj : Function.Injective φ := by
    intro p₁ p₂ hEq
    have hn_eq : (φ p₁).1 = (φ p₂).1 := congrArg Fin.val hEq
    have hv1 : ((φ p₁).1 : ℝ) = MvPolynomial.eval ![((g p₁.1).1 : ℝ), ((g p₁.1).2 : ℝ)] f :=
      Classical.choose_spec (hbij.mapsTo (hg_mem p₁.1 p₁.2))
    have hv2 : ((φ p₂).1 : ℝ) = MvPolynomial.eval ![((g p₂.1).1 : ℝ), ((g p₂.1).2 : ℝ)] f :=
      Classical.choose_spec (hbij.mapsTo (hg_mem p₂.1 p₂.2))
    have hf_eq : MvPolynomial.eval ![((g p₁.1).1 : ℝ), ((g p₁.1).2 : ℝ)] f =
        MvPolynomial.eval ![((g p₂.1).1 : ℝ), ((g p₂.1).2 : ℝ)] f := by
      rw [← hv1, ← hv2, hn_eq]
    have hg_eq : g p₁.1 = g p₂.1 :=
      hbij.injOn (hg_mem p₁.1 p₁.2) (hg_mem p₂.1 p₂.2) hf_eq
    exact Subtype.ext (hg_inj hg_eq)
  have hcard := Fintype.card_le_of_injective φ hφ_inj
  simp only [Fintype.card_coe, Finset.card_product, Finset.card_range, Fintype.card_fin,
    Grid, Bnd, K] at hcard
  nlinarith

/-- Finite differences at seven lattice points inside `sectorSet α` represent `2 * f(x, y)` for any
degree-`2` polynomial `f` taking integer values on `sectorSet α` as `quadIntEval a b c d e f₀` with
`(a, b, c) ≠ (0, 0, 0)`. -/
theorem exists_half_int_quad_of_sector_int {α : ℝ} {f : MvPolynomial (Fin 2) ℝ}
    (hα : 0 < α) (hdeg : f.totalDegree = 2)
    (hint : ∀ z ∈ sectorSet α,
      MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f ∈ Set.range (Int.cast : ℤ → ℝ)) :
    ∃ a b c d e f₀ : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      ∀ x y : ℤ, 2 * MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f =
        (quadIntEval a b c d e f₀ x y : ℝ) := by
  obtain ⟨hlead, heval⟩ := mvPoly_fin_two_deg_le_two_eval f hdeg.le
  have hnz := hlead hdeg
  let A := f.coeff (Finsupp.single 0 2)
  let B := f.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
  let C := f.coeff (Finsupp.single 1 2)
  let D := f.coeff (Finsupp.single 0 1)
  let E := f.coeff (Finsupp.single 1 1)
  let F := f.coeff 0
  let x₀ : ℕ := Nat.ceil (2 / α) + 1
  have hx₀_alpha : (2 : ℝ) ≤ α * (x₀ : ℝ) := by
    have hlt_x : 2 / α ≤ (x₀ : ℝ) := by
      dsimp [x₀]; push_cast; linarith [Nat.le_ceil (2 / α)]
    have := mul_le_mul_of_nonneg_left hlt_x hα.le
    rwa [mul_div_cancel₀ _ hα.ne'] at this
  have hm00 : ((0 : ℕ), (0 : ℕ)) ∈ sectorSet α := by
    show ((0 : ℕ) : ℝ) ≤ α * ((0 : ℕ) : ℝ); simp
  have hm10 : ((1 : ℕ), (0 : ℕ)) ∈ sectorSet α := by
    show ((0 : ℕ) : ℝ) ≤ α * ((1 : ℕ) : ℝ); simp [hα.le]
  have hm20 : ((2 : ℕ), (0 : ℕ)) ∈ sectorSet α := by
    show ((0 : ℕ) : ℝ) ≤ α * ((2 : ℕ) : ℝ); norm_num; linarith
  have hmx0 : (x₀, (0 : ℕ)) ∈ sectorSet α := by
    show ((0 : ℕ) : ℝ) ≤ α * (x₀ : ℝ); norm_num; exact mul_nonneg hα.le (Nat.cast_nonneg x₀)
  have hmx1 : (x₀, (1 : ℕ)) ∈ sectorSet α := by
    show ((1 : ℕ) : ℝ) ≤ α * (x₀ : ℝ); norm_num; linarith
  have hmx2 : (x₀, (2 : ℕ)) ∈ sectorSet α := by
    show ((2 : ℕ) : ℝ) ≤ α * (x₀ : ℝ); norm_num; exact hx₀_alpha
  have hmx10 : (x₀ + 1, (0 : ℕ)) ∈ sectorSet α := by
    show ((0 : ℕ) : ℝ) ≤ α * ((x₀ + 1 : ℕ) : ℝ)
    norm_num; exact mul_nonneg hα.le (by positivity)
  have hmx11 : (x₀ + 1, (1 : ℕ)) ∈ sectorSet α := by
    show ((1 : ℕ) : ℝ) ≤ α * ((x₀ + 1 : ℕ) : ℝ); push_cast; linarith
  obtain ⟨z00, hz00⟩ := hint _ hm00
  obtain ⟨z10, hz10⟩ := hint _ hm10
  obtain ⟨z20, hz20⟩ := hint _ hm20
  obtain ⟨zx0, hzx0⟩ := hint _ hmx0
  obtain ⟨zx1, hzx1⟩ := hint _ hmx1
  obtain ⟨zx2, hzx2⟩ := hint _ hmx2
  obtain ⟨zx10, hzx10⟩ := hint _ hmx10
  obtain ⟨zx11, hzx11⟩ := hint _ hmx11
  rw [heval] at hz00 hz10 hz20 hzx0 hzx1 hzx2 hzx10 hzx11
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hz00 hz10 hz20 hzx0
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.cast_add] at hzx1 hzx2 hzx10 hzx11
  change (z00 : ℝ) = A * 0 ^ 2 + B * 0 * 0 + C * 0 ^ 2 + D * 0 + E * 0 + F at hz00
  change (z10 : ℝ) = A * 1 ^ 2 + B * 1 * 0 + C * 0 ^ 2 + D * 1 + E * 0 + F at hz10
  change (z20 : ℝ) = A * 2 ^ 2 + B * 2 * 0 + C * 0 ^ 2 + D * 2 + E * 0 + F at hz20
  change (zx0 : ℝ) = A * (x₀ : ℝ) ^ 2 + B * (x₀ : ℝ) * 0 + C * 0 ^ 2 + D * (x₀ : ℝ) + E * 0 + F at hzx0
  change (zx1 : ℝ) = A * (x₀ : ℝ) ^ 2 + B * (x₀ : ℝ) * 1 + C * 1 ^ 2 + D * (x₀ : ℝ) + E * 1 + F at hzx1
  change (zx2 : ℝ) = A * (x₀ : ℝ) ^ 2 + B * (x₀ : ℝ) * 2 + C * 2 ^ 2 + D * (x₀ : ℝ) + E * 2 + F at hzx2
  change (zx10 : ℝ) = A * ((x₀ : ℝ) + 1) ^ 2 + B * ((x₀ : ℝ) + 1) * 0 + C * 0 ^ 2 + D * ((x₀ : ℝ) + 1) + E * 0 + F at hzx10
  change (zx11 : ℝ) = A * ((x₀ : ℝ) + 1) ^ 2 + B * ((x₀ : ℝ) + 1) * 1 + C * 1 ^ 2 + D * ((x₀ : ℝ) + 1) + E * 1 + F at hzx11
  let a : ℤ := z20 - 2 * z10 + z00
  let b : ℤ := 2 * (zx11 - zx1 - zx10 + zx0)
  let c : ℤ := zx2 - 2 * zx1 + zx0
  let d : ℤ := 4 * z10 - z20 - 3 * z00
  let e : ℤ := 2 * (zx1 - zx0) - b * (x₀ : ℤ) - c
  let f₀ : ℤ := 2 * z00
  have ha_eq : (a : ℝ) = 2 * A := by dsimp [a]; push_cast; linarith
  have hd_eq : (d : ℝ) = 2 * D := by dsimp [d]; push_cast; linarith
  have hf_eq : (f₀ : ℝ) = 2 * F := by dsimp [f₀]; push_cast; linarith
  have hc_eq : (c : ℝ) = 2 * C := by
    dsimp [c]; push_cast at hzx0 hzx1 hzx2 ⊢; linarith
  have hb_eq : (b : ℝ) = 2 * B := by
    dsimp [b]; push_cast at hzx0 hzx1 hzx10 hzx11 ⊢; linarith
  have he_eq : (e : ℝ) = 2 * E := by
    dsimp [e]; push_cast at hzx0 hzx1 ⊢
    rw [hb_eq, hc_eq]
    linarith
  refine ⟨a, b, c, d, e, f₀, ?_, fun x y => ?_⟩
  · rcases hnz with hA | hB | hC
    · left; intro h0; apply hA; have : (a : ℝ) = 0 := by exact_mod_cast h0
      linarith
    · right; left; intro h0; apply hB; have : (b : ℝ) = 0 := by exact_mod_cast h0
      linarith
    · right; right; intro h0; apply hC; have : (c : ℝ) = 0 := by exact_mod_cast h0
      linarith
  · rw [heval (x : ℝ) (y : ℝ)]
    change 2 * (A * (x : ℝ) ^ 2 + B * (x : ℝ) * (y : ℝ) + C * (y : ℝ) ^ 2 +
        D * (x : ℝ) + E * (y : ℝ) + F) =
      (quadIntEval a b c d e f₀ x y : ℝ)
    unfold quadIntEval
    push_cast
    rw [ha_eq, hb_eq, hc_eq, hd_eq, he_eq, hf_eq]
    ring

/-! ## Section 3: Non-Square Discriminant Exclusion on `ℤ × ℤ` via Jacobi Reciprocity & `PrimesInAP` -/

lemma exists_two_pow_mul_odd : ∀ n : ℕ, 0 < n → ∃ e m : ℕ, Odd m ∧ n = 2 ^ e * m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
    · have hk_pos : 0 < k := by omega
      have hk_lt : k < k + k := by omega
      obtain ⟨e, m, hm_odd, hk_eq⟩ := ih k hk_lt hk_pos
      refine ⟨e + 1, m, hm_odd, ?_⟩
      rw [pow_succ', mul_assoc, ← hk_eq, two_mul]
    · exact ⟨0, n, hodd, by simp⟩

lemma exists_odd_prime_odd_factorization_of_not_isSquare {m : ℕ}
    (hm_odd : Odd m) (hnsq : ¬ IsSquare m) :
    ∃ q ∈ m.primeFactors, Odd (m.factorization q) := by
  have hm_ne : m ≠ 0 := by rintro rfl; simp at hm_odd
  by_contra hall
  push Not at hall
  apply hnsq
  let r := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
  refine ⟨r, ?_⟩
  have hprod : r * r = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
    dsimp [r]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_add]
    have hev : Even (m.factorization p) := Nat.not_odd_iff_even.mp (hall p hp)
    obtain ⟨k, hk⟩ := hev
    rw [hk]
    congr 1; omega
  rw [hprod]
  exact Nat.prod_primeFactors_pow_factorization hm_ne

lemma nat_coprime_of_modEq {a b n : ℕ} (h : a ≡ b [MOD n]) (hb : b.Coprime n) :
    a.Coprime n := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show a % n = b % n from h,
    ← Nat.gcd_rec, Nat.gcd_comm]
  exact hb

/-- For every integer `Δ : ℤ` that is not a square in `ℤ` (`¬ IsSquare Δ`) and every `M : ℕ`,
there exists an odd prime `p > M` such that `jacobiSym Δ p = -1`. -/
theorem exists_odd_prime_gt_jacobiSym_neg_one {Δ : ℤ} (hnsq : ¬ IsSquare Δ) (M : ℕ) :
    ∃ p : ℕ, M < p ∧ p.Prime ∧ Odd p ∧ jacobiSym Δ p = -1 := by
  have hΔ_ne : Δ ≠ 0 := fun h0 => hnsq ⟨0, by rw [h0, mul_zero]⟩
  have habs_pos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ_ne
  obtain ⟨e, m₀, hm₀_odd, habs_eq⟩ := exists_two_pow_mul_odd Δ.natAbs habs_pos
  have hm₀_ne : m₀ ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hm₀_odd
  have h8m₀_ne : 8 * m₀ ≠ 0 := mul_ne_zero (by decide) hm₀_ne
  have h8_cop_m₀ : (8 : ℕ).Coprime m₀ := by
    have h2 : (2 : ℕ).Coprime m₀ := Nat.coprime_two_left.mpr hm₀_odd
    simpa using h2.pow_left 3
  by_cases hsq_m₀ : IsSquare m₀
  · obtain ⟨s₀, hs₀⟩ := hsq_m₀
    have hΔ_form : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ Δ = ε * (2 : ℤ) ^ e * (s₀ : ℤ) ^ 2 := by
      rcases Int.natAbs_eq Δ with hpos | hneg
      · refine ⟨1, Or.inl rfl, ?_⟩
        rw [hpos, habs_eq, hs₀]; push_cast; ring
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [hneg, habs_eq, hs₀]; push_cast; ring
    obtain ⟨ε, hε_cases, hΔ_eq⟩ := hΔ_form
    rcases Nat.even_or_odd e with he_even | he_odd
    · have hε_neg : ε = -1 := by
        rcases hε_cases with rfl | hneg1
        · obtain ⟨k, rfl⟩ := he_even
          exfalso; apply hnsq
          refine ⟨(2 : ℤ) ^ k * (s₀ : ℤ), ?_⟩
          rw [hΔ_eq]; ring
        · exact hneg1
      let crt := Nat.chineseRemainder h8_cop_m₀ 3 1
      let A := crt.1
      have hA8 : A ≡ 3 [MOD 8] := crt.2.1
      have hAm : A ≡ 1 [MOD m₀] := crt.2.2
      have hA_cop : A.Coprime (8 * m₀) := by
        refine Nat.Coprime.mul_right ?_ ?_
        · exact nat_coprime_of_modEq hA8 (by decide)
        · exact nat_coprime_of_modEq hAm (Nat.coprime_one_left m₀)
      obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
        Nat.forall_exists_prime_gt_and_modEq (max M 3) h8m₀_ne hA_cop
      have hp8 : p ≡ 3 [MOD 8] :=
        (hp_mod.of_dvd (dvd_mul_right 8 m₀)).trans hA8
      have hpm₀ : p ≡ 1 [MOD m₀] :=
        (hp_mod.of_dvd (dvd_mul_left m₀ 8)).trans hAm
      have hp_mod8_val : p % 8 = 3 := by simpa [Nat.ModEq] using hp8
      have hp_odd : Odd p := by
        rw [Nat.odd_iff]; omega
      have hp_cop_m₀ : p.Coprime m₀ :=
        nat_coprime_of_modEq hpm₀ (Nat.coprime_one_left m₀)
      have hs₀_gcd : ((s₀ : ℤ)).gcd p = 1 := by
        have hs₀_dvd : s₀ ∣ m₀ := ⟨s₀, hs₀⟩
        have hps₀ : s₀.Coprime p := (hp_cop_m₀.of_dvd_right hs₀_dvd).symm
        simpa [Int.gcd] using hps₀.gcd_eq_one
      refine ⟨p, (le_max_left M 3).trans_lt hp_gt, hp_prime, hp_odd, ?_⟩
      rw [hΔ_eq, hε_neg, jacobiSym.mul_left, jacobiSym.mul_left,
        jacobiSym.sq_one' hs₀_gcd, mul_one, jacobiSym.at_neg_one hp_odd,
        ZMod.χ₄_nat_mod_four, show p % 4 = 3 by omega]
      have hχ4 : ZMod.χ₄ (3 : ℕ) = -1 := by decide
      obtain ⟨k, rfl⟩ := he_even
      have h2_gcd : ((2 : ℤ)).gcd p = 1 := by
        simpa [Int.gcd] using (Nat.coprime_two_left.mpr hp_odd).gcd_eq_one
      have h2_pow : jacobiSym ((2 : ℤ) ^ (k + k)) p = 1 := by
        have hsq2 : ((2 : ℤ) ^ (k + k)) = ((2 : ℤ) ^ k) ^ 2 := by ring
        rw [hsq2, jacobiSym.pow_left, jacobiSym.pow_left, ← pow_mul]
        have h1 : (jacobiSym 2 p) ^ 2 = 1 := jacobiSym.sq_one h2_gcd
        rw [mul_comm k 2, pow_mul, h1, one_pow]
      rw [hχ4, h2_pow, mul_one]
    · let crt := Nat.chineseRemainder h8_cop_m₀ 5 1
      let A := crt.1
      have hA8 : A ≡ 5 [MOD 8] := crt.2.1
      have hAm : A ≡ 1 [MOD m₀] := crt.2.2
      have hA_cop : A.Coprime (8 * m₀) := by
        refine Nat.Coprime.mul_right ?_ ?_
        · exact nat_coprime_of_modEq hA8 (by decide)
        · exact nat_coprime_of_modEq hAm (Nat.coprime_one_left m₀)
      obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
        Nat.forall_exists_prime_gt_and_modEq (max M 3) h8m₀_ne hA_cop
      have hp8 : p ≡ 5 [MOD 8] :=
        (hp_mod.of_dvd (dvd_mul_right 8 m₀)).trans hA8
      have hpm₀ : p ≡ 1 [MOD m₀] :=
        (hp_mod.of_dvd (dvd_mul_left m₀ 8)).trans hAm
      have hp_mod8_val : p % 8 = 5 := by simpa [Nat.ModEq] using hp8
      have hp_odd : Odd p := by rw [Nat.odd_iff]; omega
      have hp_cop_m₀ : p.Coprime m₀ :=
        nat_coprime_of_modEq hpm₀ (Nat.coprime_one_left m₀)
      have hs₀_gcd : ((s₀ : ℤ)).gcd p = 1 := by
        have hs₀_dvd : s₀ ∣ m₀ := ⟨s₀, hs₀⟩
        simpa [Int.gcd] using (hp_cop_m₀.of_dvd_right hs₀_dvd).symm.gcd_eq_one
      refine ⟨p, (le_max_left M 3).trans_lt hp_gt, hp_prime, hp_odd, ?_⟩
      rw [hΔ_eq, jacobiSym.mul_left, jacobiSym.mul_left,
        jacobiSym.sq_one' hs₀_gcd, mul_one]
      have hε_val : jacobiSym ε p = 1 := by
        rcases hε_cases with rfl | rfl
        · exact jacobiSym.one_left p
        · rw [jacobiSym.at_neg_one hp_odd, ZMod.χ₄_nat_mod_four, show p % 4 = 1 by omega]
          decide
      have h2_val : jacobiSym 2 p = -1 := by
        rw [jacobiSym.at_two hp_odd, ZMod.χ₈_nat_mod_eight, hp_mod8_val]
        decide
      rw [hε_val, one_mul, jacobiSym.pow_left, h2_val, he_odd.neg_one_pow]
  · obtain ⟨q, hq_mem, hv_odd⟩ :=
      exists_odd_prime_odd_factorization_of_not_isSquare hm₀_odd hsq_m₀
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd_m₀ : q ∣ m₀ := Nat.dvd_of_mem_primeFactors hq_mem
    have hq_odd : Odd q := hm₀_odd.of_dvd_nat hq_dvd_m₀
    have hq_ne_two : q ≠ 2 := by
      rintro rfl; obtain ⟨k, hk⟩ := hq_odd; omega
    let v := m₀.factorization q
    have hqv_dvd : q ^ v ∣ m₀ := Nat.ordProj_dvd m₀ q
    let m₁ := m₀ / q ^ v
    have hm₀_split : q ^ v * m₁ = m₀ := Nat.mul_div_cancel' hqv_dvd
    have hcop_qv_m₁ : (q ^ v).Coprime m₁ :=
      (Nat.coprime_ordCompl hq_prime hm₀_ne).pow_left v
    have : Fact q.Prime := ⟨hq_prime⟩
    have hchar_ne : ringChar (ZMod q) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]; exact hq_ne_two
    obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (F := ZMod q) hchar_ne
    let r : ℕ := (u : ZMod q).val
    have hr_cop_q : r.Coprime q := ZMod.val_coe_unit_coprime u
    have hr_jac : jacobiSym (r : ℤ) q = -1 := by
      have hnsq_u : ¬ IsSquare (u : ZMod q) := quadraticChar_neg_one_iff_not_isSquare.mp hu
      rw [← ZMod.natCast_zmod_val (u : ZMod q), ← Int.cast_natCast] at hnsq_u
      exact ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr hnsq_u
    let crt₁ := Nat.chineseRemainder hcop_qv_m₁ r 1
    have hB_qv : crt₁.1 ≡ r [MOD q ^ v] := crt₁.2.1
    have hB_m₁ : crt₁.1 ≡ 1 [MOD m₁] := crt₁.2.2
    have hB_cop_m₀ : crt₁.1.Coprime m₀ := by
      rw [← hm₀_split]
      refine Nat.Coprime.mul_right ?_ ?_
      · exact nat_coprime_of_modEq hB_qv (hr_cop_q.pow_right v)
      · exact nat_coprime_of_modEq hB_m₁ (Nat.coprime_one_left m₁)
    let crt₂ := Nat.chineseRemainder h8_cop_m₀ 1 crt₁.1
    let A := crt₂.1
    have hA8 : A ≡ 1 [MOD 8] := crt₂.2.1
    have hAm₀ : A ≡ crt₁.1 [MOD m₀] := crt₂.2.2
    have hA_cop : A.Coprime (8 * m₀) := by
      refine Nat.Coprime.mul_right ?_ ?_
      · exact nat_coprime_of_modEq hA8 (Nat.coprime_one_left 8)
      · exact nat_coprime_of_modEq hAm₀ hB_cop_m₀
    obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (max M 3) h8m₀_ne hA_cop
    have hp8 : p ≡ 1 [MOD 8] :=
      (hp_mod.of_dvd (dvd_mul_right 8 m₀)).trans hA8
    have hpm₀ : p ≡ crt₁.1 [MOD m₀] :=
      (hp_mod.of_dvd (dvd_mul_left m₀ 8)).trans hAm₀
    have hp_mod8_val : p % 8 = 1 := by simpa [Nat.ModEq] using hp8
    have hp_odd : Odd p := by rw [Nat.odd_iff]; omega
    have hp_mod4_val : p % 4 = 1 := by omega
    have hv_pos : 1 ≤ v := hv_odd.pos
    have hq_dvd_qv : q ∣ q ^ v := dvd_pow_self q (by omega)
    have hp_mod_q : p ≡ r [MOD q] :=
      ((hpm₀.of_dvd ⟨m₁, hm₀_split.symm⟩).trans hB_qv).of_dvd hq_dvd_qv
    have hp_mod_m₁ : p ≡ 1 [MOD m₁] :=
      (hpm₀.of_dvd ⟨q ^ v, by rw [mul_comm]; exact hm₀_split.symm⟩).trans hB_m₁
    refine ⟨p, (le_max_left M 3).trans_lt hp_gt, hp_prime, hp_odd, ?_⟩
    have hΔ_form : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ Δ = ε * (2 : ℤ) ^ e * (m₀ : ℤ) := by
      rcases Int.natAbs_eq Δ with hpos | hneg
      · refine ⟨1, Or.inl rfl, ?_⟩; rw [hpos, habs_eq]; push_cast; ring
      · refine ⟨-1, Or.inr rfl, ?_⟩; rw [hneg, habs_eq]; push_cast; ring
    obtain ⟨ε, hε_cases, hΔ_eq⟩ := hΔ_form
    rw [hΔ_eq, jacobiSym.mul_left, jacobiSym.mul_left]
    have hε_val : jacobiSym ε p = 1 := by
      rcases hε_cases with rfl | rfl
      · exact jacobiSym.one_left p
      · rw [jacobiSym.at_neg_one hp_odd, ZMod.χ₄_nat_mod_four, hp_mod4_val]; decide
    have h2_val : jacobiSym 2 p = 1 := by
      rw [jacobiSym.at_two hp_odd, ZMod.χ₈_nat_mod_eight, hp_mod8_val]; decide
    rw [hε_val, one_mul, jacobiSym.pow_left, h2_val, one_pow, one_mul]
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hm₀_odd hp_mod4_val]
    have hqv_ne : q ^ v ≠ 0 := pow_ne_zero v hq_prime.ne_zero
    have hm₁_ne : m₁ ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hm₀_split; subst hm₀_split; simp at hm₀_odd
    rw [← hm₀_split, jacobiSym.mul_right' (p : ℤ) hqv_ne hm₁_ne, jacobiSym.pow_right]
    have hJ_q : jacobiSym (p : ℤ) q = -1 := by
      have hmod_eq : (p : ℤ) % (q : ℤ) = (r : ℤ) % (q : ℤ) := by
        exact_mod_cast hp_mod_q
      rw [jacobiSym.mod_left' hmod_eq]
      exact hr_jac
    have hJ_m₁ : jacobiSym (p : ℤ) m₁ = 1 := by
      by_cases hm₁1 : m₁ = 1
      · rw [hm₁1, jacobiSym.one_right]
      · have hmod_eq : (p : ℤ) % (m₁ : ℤ) = (1 : ℤ) % (m₁ : ℤ) := by
          exact_mod_cast hp_mod_m₁
        rw [jacobiSym.mod_left' hmod_eq, jacobiSym.one_left]
    rw [hJ_q, hv_odd.neg_one_pow, hJ_m₁, mul_one]

/-- **Non-Square Discriminant Exclusion Across All of `ℤ × ℤ`**:
Whenever `Δ = b ^ 2 - 4 * a * c` is not a square in `ℤ` (`¬ IsSquare Δ`), there exists a natural
number `n : ℕ` such that `quadIntEval a b c d e f₀ x y ≠ 2 * (n : ℤ)` for all `(x, y) ∈ ℤ × ℤ`. -/
theorem not_nat_subset_quadIntEval_of_not_isSquare_discr
    (a b c d e f₀ : ℤ) (hnsq : ¬ IsSquare (b ^ 2 - 4 * a * c)) :
    ∃ n : ℕ, ∀ x y : ℤ, quadIntEval a b c d e f₀ x y ≠ 2 * (n : ℤ) := by
  let Δ := b ^ 2 - 4 * a * c
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hnsq
    refine ⟨b, ?_⟩
    rw [ha0]; ring
  have hΔ_ne : Δ ≠ 0 := fun h0 => hnsq ⟨0, by dsimp [Δ] at h0; rw [h0, mul_zero]⟩
  let M : ℕ := 8 * a.natAbs * Δ.natAbs + 4
  obtain ⟨p, hp_gt, hp_prime, hp_odd, hJ⟩ := exists_odd_prime_gt_jacobiSym_neg_one hnsq M
  have : Fact p.Prime := ⟨hp_prime⟩
  let C₀ : ℤ := (2 * a * e - b * d) ^ 2 + Δ * (4 * a * f₀ - d ^ 2)
  let step : ℤ := 8 * a * Δ
  have hp_not_dvd_step : ¬ ((p : ℤ) ∣ step) := by
    intro hdvd
    have hstep_ne : step ≠ 0 := by
      dsimp [step]
      exact mul_ne_zero (mul_ne_zero (by decide) ha_ne) hΔ_ne
    have hpos : 0 < step.natAbs := Int.natAbs_pos.mpr hstep_ne
    have hp_dvd_nat : p ∣ step.natAbs := Int.natCast_dvd.mp hdvd
    have hp_le : p ≤ step.natAbs := Nat.le_of_dvd hpos hp_dvd_nat
    have hstep_abs : step.natAbs = 8 * a.natAbs * Δ.natAbs := by
      dsimp [step]
      rw [Int.natAbs_mul, Int.natAbs_mul]; rfl
    omega
  have hcop_p2 : IsCoprime step ((p : ℤ) ^ 2) := by
    have hcop_p : IsCoprime step (p : ℤ) :=
      (Nat.prime_iff_prime_int.mp hp_prime).coprime_iff_not_dvd.mpr hp_not_dvd_step |>.symm
    exact hcop_p.pow_right
  obtain ⟨u_inv, v_inv, hbez⟩ := hcop_p2
  -- Choose n : ℕ such that step * n ≡ C₀ - p (mod p^2)
  let target : ℤ := u_inv * (C₀ - (p : ℤ))
  let p2 : ℤ := (p : ℤ) ^ 2
  have hp2_pos : 0 < p2 := by
    dsimp [p2]; exact pow_pos (Nat.cast_pos.mpr hp_prime.pos) 2
  let n_int : ℤ := target % p2
  have hn_nonneg : 0 ≤ n_int := Int.emod_nonneg target hp2_pos.ne'
  let n : ℕ := n_int.toNat
  have hn_eq : (n : ℤ) = n_int := Int.toNat_of_nonneg hn_nonneg
  refine ⟨n, fun x y hsol => ?_⟩
  let U : ℤ := 2 * a * x + b * y + d
  let V : ℤ := Δ * y - (2 * a * e - b * d)
  have hid : V ^ 2 - Δ * U ^ 2 = C₀ - step * (n : ℤ) := by
    have hq : a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f₀ = 2 * (n : ℤ) := hsol
    dsimp [U, V, C₀, step, Δ]
    linear_combination -4 * a * Δ * hq
  have hmod_p2 : p2 ∣ (C₀ - step * (n : ℤ)) - (p : ℤ) := by
    rw [hn_eq]
    have hdiv_mod : p2 ∣ target - n_int := by
      dsimp [n_int]
      rw [Int.emod_def]
      exact ⟨target / p2, by ring⟩
    obtain ⟨q₁, hq₁⟩ := hdiv_mod
    refine ⟨v_inv * (C₀ - (p : ℤ)) + step * q₁, ?_⟩
    have h1 : step * u_inv + p2 * v_inv = 1 := by linear_combination hbez
    calc
      C₀ - step * n_int - (p : ℤ)
        = (C₀ - (p : ℤ)) * 1 - step * n_int := by ring
      _ = (C₀ - (p : ℤ)) * (step * u_inv + p2 * v_inv) - step * n_int := by rw [h1]
      _ = p2 * (v_inv * (C₀ - (p : ℤ))) + step * (target - n_int) := by
          dsimp [target]; ring
      _ = p2 * (v_inv * (C₀ - (p : ℤ)) + step * q₁) := by rw [hq₁]; ring
  have hp_dvd_rhs : (p : ℤ) ∣ C₀ - step * (n : ℤ) := by
    obtain ⟨k, hk⟩ := hmod_p2
    refine ⟨1 + (p : ℤ) * k, ?_⟩
    dsimp [p2] at hk
    linarith
  have hp_dvd_lhs : (p : ℤ) ∣ V ^ 2 - Δ * U ^ 2 := hid.symm ▸ hp_dvd_rhs
  obtain ⟨hpV, hpU⟩ := jacobiSym.prime_dvd_of_eq_neg_one hJ hp_dvd_lhs
  have hp2_dvd_lhs : p2 ∣ V ^ 2 - Δ * U ^ 2 := by
    obtain ⟨v₀, hv₀⟩ := hpV
    obtain ⟨u₀, hu₀⟩ := hpU
    refine ⟨v₀ ^ 2 - Δ * u₀ ^ 2, ?_⟩
    rw [hv₀, hu₀]
    dsimp [p2]; ring
  have hp2_dvd_rhs : p2 ∣ C₀ - step * (n : ℤ) := hid ▸ hp2_dvd_lhs
  have hp2_dvd_p : p2 ∣ (p : ℤ) := by
    have := dvd_sub hp2_dvd_rhs hmod_p2
    simpa using this
  have hnat_dvd : p ^ 2 ∣ p := by
    apply Int.natCast_dvd_natCast.mp
    simpa [p2, Nat.cast_pow] using hp2_dvd_p
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp_prime.pos hnat_dvd
  nlinarith [hp_prime.two_le]

/-! ## Section 4: Split-Hyperbolic (`b² - 4 a c = s² > 0`) Exclusion on `sectorSet α` -/

/-- Predicate asserting that the homogeneous linear form `A_x X + A_y Y` admits a nonzero integer
kernel direction `(v₁, v₂) ∈ ℕ × ℕ` (`1 ≤ v₁`) inside the closed cone `0 ≤ y ≤ α x`. -/
def HasConeKernel (α : ℝ) (Ax Ay : ℤ) : Prop :=
  ∃ v₁ v₂ : ℕ, 1 ≤ v₁ ∧ (v₂ : ℝ) ≤ α * (v₁ : ℝ) ∧ Ax * (v₁ : ℤ) + Ay * (v₂ : ℤ) = 0

lemma exists_affine_factor_of_pos_square_discr (a b c d e f₀ : ℤ)
    {s : ℕ} (hs : 1 ≤ s) (hdisc : b ^ 2 - 4 * a * c = (s : ℤ) ^ 2) :
    ∃ A₁₁ A₁₂ u₁ A₂₁ A₂₂ u₂ M₁ M₀ : ℤ,
      1 ≤ M₁ ∧ A₁₁ * A₂₂ - A₂₁ * A₁₂ ≠ 0 ∧
      ∀ x y : ℤ,
        (A₁₁ * x + A₁₂ * y + u₁) * (A₂₁ * x + A₂₂ * y + u₂) =
          M₁ * quadIntEval a b c d e f₀ x y + M₀ := by
  have hs_ne : (s : ℤ) ≠ 0 := by omega
  have hhom : ∃ p₁ q₁ p₂ q₂ K_sc : ℤ,
      K_sc ≠ 0 ∧ p₁ * q₂ - p₂ * q₁ ≠ 0 ∧
      ∀ x y : ℤ, (p₁ * x + q₁ * y) * (p₂ * x + q₂ * y) =
        K_sc * (a * x ^ 2 + b * x * y + c * y ^ 2) := by
    by_cases ha : a = 0
    · have hb_sq : b ^ 2 = (s : ℤ) ^ 2 := by rw [← hdisc, ha]; ring
      have hb_ne : b ≠ 0 := by
        intro hb0; rw [hb0] at hb_sq; norm_num at hb_sq
        exact hs_ne (sq_eq_zero_iff.mp hb_sq.symm)
      refine ⟨0, 1, b, c, 1, one_ne_zero, by simpa using neg_ne_zero.mpr hb_ne, fun x y => ?_⟩
      rw [ha]; ring
    · refine ⟨2 * a, b - (s : ℤ), 2 * a, b + (s : ℤ), 4 * a, mul_ne_zero (by decide) ha,
        ?_, fun x y => ?_⟩
      · have hdet : 2 * a * (b + (s : ℤ)) - 2 * a * (b - (s : ℤ)) = 4 * a * (s : ℤ) := by ring
        rw [hdet]
        exact mul_ne_zero (mul_ne_zero (by decide) ha) hs_ne
      · have h4ac : 4 * a * c = b ^ 2 - (s : ℤ) ^ 2 := by linarith
        calc
          (2 * a * x + (b - (s : ℤ)) * y) * (2 * a * x + (b + (s : ℤ)) * y)
            = 4 * a ^ 2 * x ^ 2 + 4 * a * b * x * y + (b ^ 2 - (s : ℤ) ^ 2) * y ^ 2 := by ring
          _ = 4 * a ^ 2 * x ^ 2 + 4 * a * b * x * y + (4 * a * c) * y ^ 2 := by rw [h4ac]
          _ = 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) := by ring
  obtain ⟨p₁, q₁, p₂, q₂, K_sc, hK_ne, hD_ne, hfac⟩ := hhom
  let D_det := p₁ * q₂ - p₂ * q₁
  let u₁₀ := K_sc * (p₁ * e - q₁ * d)
  let u₂₀ := K_sc * (d * q₂ - e * p₂)
  let M₁₀ := D_det ^ 2 * K_sc
  let M₀₀ := u₁₀ * u₂₀ - M₁₀ * f₀
  have hM₁₀_ne : M₁₀ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hD_ne) hK_ne
  have hid₀ : ∀ x y : ℤ,
      (D_det * p₁ * x + D_det * q₁ * y + u₁₀) * (D_det * p₂ * x + D_det * q₂ * y + u₂₀) =
        M₁₀ * quadIntEval a b c d e f₀ x y + M₀₀ := by
    intro x y
    have hf_xy := hfac x y
    unfold quadIntEval
    dsimp [M₁₀, M₀₀, u₁₀, u₂₀, D_det]
    linear_combination (p₁ * q₂ - p₂ * q₁) ^ 2 * hf_xy
  have hdet_scaled : (D_det * p₁) * (D_det * q₂) - (D_det * p₂) * (D_det * q₁) ≠ 0 := by
    have heq : (D_det * p₁) * (D_det * q₂) - (D_det * p₂) * (D_det * q₁) = D_det ^ 3 := by
      dsimp [D_det]; ring
    rw [heq]
    exact pow_ne_zero 3 hD_ne
  rcases lt_or_gt_of_ne hM₁₀_ne with hneg | hpos
  · refine ⟨-(D_det * p₁), -(D_det * q₁), -u₁₀, D_det * p₂, D_det * q₂, u₂₀,
      -M₁₀, -M₀₀, by omega, ?_, fun x y => ?_⟩
    · intro h0
      apply hdet_scaled
      linarith
    · have h := hid₀ x y
      linear_combination -h
  · exact ⟨D_det * p₁, D_det * q₁, u₁₀, D_det * p₂, D_det * q₂, u₂₀,
      M₁₀, M₀₀, by omega, hdet_scaled, hid₀⟩

lemma exists_sector_collision_of_hasConeKernel {α : ℝ} (hα : 0 < α)
    (A₁₁ A₁₂ u₁ A₂₁ A₂₂ u₂ : ℤ)
    (hdet : A₁₁ * A₂₂ - A₂₁ * A₁₂ ≠ 0)
    (hker : HasConeKernel α A₁₁ A₁₂) :
    ∃ z₁ z₂ : ℕ × ℕ, z₁ ∈ sectorSet α ∧ z₂ ∈ sectorSet α ∧ z₁ ≠ z₂ ∧
      (A₁₁ * (z₁.1 : ℤ) + A₁₂ * (z₁.2 : ℤ) + u₁) *
        (A₂₁ * (z₁.1 : ℤ) + A₂₂ * (z₁.2 : ℤ) + u₂) =
      (A₁₁ * (z₂.1 : ℤ) + A₁₂ * (z₂.2 : ℤ) + u₁) *
        (A₂₁ * (z₂.1 : ℤ) + A₂₂ * (z₂.2 : ℤ) + u₂) := by
  obtain ⟨v₁, v₂, hv₁_pos, hv_sec, hv_ker⟩ := hker
  let W : ℤ := A₂₁ * (v₁ : ℤ) + A₂₂ * (v₂ : ℤ)
  have hW_ne : W ≠ 0 := by
    intro hW0
    apply hdet
    have hcomb : (A₁₁ * A₂₂ - A₂₁ * A₁₂) * (v₁ : ℤ) =
        A₂₂ * (A₁₁ * (v₁ : ℤ) + A₁₂ * (v₂ : ℤ)) - A₁₂ * W := by dsimp [W]; ring
    rw [hv_ker, hW0] at hcomb
    simp only [mul_zero, sub_zero] at hcomb
    exact (mul_eq_zero.mp hcomb).resolve_right (by omega)
  have hstep : ∃ e₁ e₂ : ℕ,
      A₁₁ * (e₁ : ℤ) + A₁₂ * (e₂ : ℤ) ≠ 0 ∧
      ∀ T_max : ℕ, ∃ m₀ : ℕ, ∀ k t : ℕ, t ≤ T_max →
        ((m₀ + k) * v₁ + t * e₁, (m₀ + k) * v₂ + t * e₂) ∈ sectorSet α := by
    by_cases hA11 : A₁₁ ≠ 0
    · refine ⟨1, 0, by simpa using hA11, fun _ => ⟨0, fun k t _ => ?_⟩⟩
      change (((0 + k) * v₂ + t * 0 : ℕ) : ℝ) ≤ α * (((0 + k) * v₁ + t * 1 : ℕ) : ℝ)
      push_cast
      have hk_sec : (k : ℝ) * (v₂ : ℝ) ≤ (k : ℝ) * (α * (v₁ : ℝ)) :=
        mul_le_mul_of_nonneg_left hv_sec (by positivity)
      have ht_nn : (0 : ℝ) ≤ α * (t : ℝ) := by positivity
      linarith
    · push Not at hA11
      have hA12 : A₁₂ ≠ 0 := by
        intro hA12_0; apply hdet; rw [hA11, hA12_0]; ring
      have hv₂_zero : v₂ = 0 := by
        rw [hA11, zero_mul, zero_add] at hv_ker
        have : (v₂ : ℤ) = 0 := (mul_eq_zero.mp hv_ker).resolve_left hA12
        omega
      refine ⟨0, 1, by simpa [hA11] using hA12, fun T_max => ?_⟩
      let m₀ : ℕ := Nat.ceil ((T_max : ℝ) / α) + 1
      refine ⟨m₀, fun k t ht => ?_⟩
      change (((m₀ + k) * v₂ + t * 1 : ℕ) : ℝ) ≤ α * (((m₀ + k) * v₁ + t * 0 : ℕ) : ℝ)
      rw [hv₂_zero]
      push_cast
      have hm₀_ge : (T_max : ℝ) ≤ α * (m₀ : ℝ) := by
        have hlt : (T_max : ℝ) / α ≤ (m₀ : ℝ) := by
          dsimp [m₀]; push_cast; linarith [Nat.le_ceil ((T_max : ℝ) / α)]
        have := mul_le_mul_of_nonneg_left hlt hα.le
        rwa [mul_div_cancel₀ _ hα.ne'] at this
      have hv₁_r : (1 : ℝ) ≤ (v₁ : ℝ) := by exact_mod_cast hv₁_pos
      have ht_r : (t : ℝ) ≤ (T_max : ℝ) := by exact_mod_cast ht
      have hmk_ge : (m₀ : ℝ) ≤ ((m₀ : ℝ) + (k : ℝ)) * (v₁ : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (m₀ : ℝ) + (k : ℝ) by positivity,
          show (0 : ℝ) ≤ (k : ℝ) by positivity]
      calc
        ((m₀ : ℝ) + (k : ℝ)) * (0 : ℝ) + (t : ℝ) * 1 = (t : ℝ) := by ring
        _ ≤ (T_max : ℝ) := ht_r
        _ ≤ α * (m₀ : ℝ) := hm₀_ge
        _ ≤ α * (((m₀ : ℝ) + (k : ℝ)) * (v₁ : ℝ) + (t : ℝ) * 0) := by
            rw [mul_zero, add_zero]
            exact mul_le_mul_of_nonneg_left hmk_ge hα.le
  obtain ⟨e₁, e₂, hE₁_ne, hex_m₀⟩ := hstep
  let E₁ : ℤ := A₁₁ * (e₁ : ℤ) + A₁₂ * (e₂ : ℤ)
  let t₁ : ℕ := u₁.natAbs + 1
  let c_base : ℤ := (t₁ : ℤ) * E₁ + u₁
  have hc_same_sign : 0 < c_base * E₁ ∧ c_base ≠ 0 := by
    have hu_abs : -(u₁.natAbs : ℤ) ≤ u₁ ∧ u₁ ≤ (u₁.natAbs : ℤ) := by
      have := abs_le.mp (le_rfl : |u₁| ≤ |u₁|)
      rwa [Int.abs_eq_natAbs] at this
    rcases lt_or_gt_of_ne hE₁_ne with hneg | hpos
    · have hc_neg : c_base ≤ -1 := by
        dsimp [c_base, t₁]; nlinarith
      exact ⟨by nlinarith, by omega⟩
    · have hc_pos : 1 ≤ c_base := by
        dsimp [c_base, t₁]; nlinarith
      exact ⟨by nlinarith, by omega⟩
  let step_t : ℕ := 2 * c_base.natAbs * W.natAbs
  have hstep_t_pos : 2 ≤ step_t := by
    have hc1 : 1 ≤ c_base.natAbs := Int.natAbs_pos.mpr hc_same_sign.2
    have hW1 : 1 ≤ W.natAbs := Int.natAbs_pos.mpr hW_ne
    dsimp [step_t]; nlinarith
  let t₂ : ℕ := t₁ + step_t
  obtain ⟨m₀, hm₀_sec⟩ := hex_m₀ t₂
  let z : ℕ → ℕ → ℕ × ℕ := fun k t => ((m₀ + k) * v₁ + t * e₁, (m₀ + k) * v₂ + t * e₂)
  have hU₁_z : ∀ k t : ℕ,
      A₁₁ * ((z k t).1 : ℤ) + A₁₂ * ((z k t).2 : ℤ) + u₁ = (t : ℤ) * E₁ + u₁ := by
    intro k t
    change A₁₁ * (((m₀ + k) * v₁ + t * e₁ : ℕ) : ℤ) +
      A₁₂ * (((m₀ + k) * v₂ + t * e₂ : ℕ) : ℤ) + u₁ = (t : ℤ) * (A₁₁ * (e₁ : ℤ) + A₁₂ * (e₂ : ℤ)) + u₁
    push_cast
    linear_combination ((m₀ : ℤ) + (k : ℤ)) * hv_ker
  have hc_abs_E : ((c_base.natAbs : ℤ)) * E₁ = c_base * (E₁.natAbs : ℤ) := by
    rcases Int.natAbs_eq c_base with hc | hc <;> rcases Int.natAbs_eq E₁ with hE | hE
    · conv_lhs => rw [← hc]
      conv_rhs => rw [← hE]
    · exfalso
      have : c_base * E₁ ≤ 0 := by
        rw [hc, hE]; nlinarith
      linarith [hc_same_sign.1]
    · exfalso
      have : c_base * E₁ ≤ 0 := by
        rw [hc, hE]; nlinarith
      linarith [hc_same_sign.1]
    · have hc' : (c_base.natAbs : ℤ) = -c_base := by linarith
      have hE' : (E₁.natAbs : ℤ) = -E₁ := by linarith
      rw [hc', hE']; ring
  let R : ℤ := 1 + 2 * (W.natAbs : ℤ) * (E₁.natAbs : ℤ)
  have hR_ge : 3 ≤ R := by
    have hW1 : (1 : ℤ) ≤ (W.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hW_ne
    have hE1 : (1 : ℤ) ≤ (E₁.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hE₁_ne
    dsimp [R]; nlinarith
  have hU₁_t₂ : (t₂ : ℤ) * E₁ + u₁ = c_base * R := by
    have ht₂_cast : (t₂ : ℤ) = (t₁ : ℤ) + 2 * (c_base.natAbs : ℤ) * (W.natAbs : ℤ) := by
      change ((t₁ + 2 * c_base.natAbs * W.natAbs : ℕ) : ℤ) = _
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; rfl
    rw [ht₂_cast]
    calc
      ((t₁ : ℤ) + 2 * (c_base.natAbs : ℤ) * (W.natAbs : ℤ)) * E₁ + u₁
        = c_base + 2 * (W.natAbs : ℤ) * ((c_base.natAbs : ℤ) * E₁) := by
            dsimp [c_base]; ring
      _ = c_base + 2 * (W.natAbs : ℤ) * (c_base * (E₁.natAbs : ℤ)) := by rw [hc_abs_E]
      _ = c_base * R := by dsimp [R]; ring
  let B₁ : ℤ := A₂₁ * ((z 0 t₁).1 : ℤ) + A₂₂ * ((z 0 t₁).2 : ℤ) + u₂
  let B₂ : ℤ := A₂₁ * ((z 0 t₂).1 : ℤ) + A₂₂ * ((z 0 t₂).2 : ℤ) + u₂
  have hU₂_t₁ : ∀ k : ℕ,
      A₂₁ * ((z k t₁).1 : ℤ) + A₂₂ * ((z k t₁).2 : ℤ) + u₂ = B₁ + (k : ℤ) * W := by
    intro k
    change A₂₁ * (((m₀ + k) * v₁ + t₁ * e₁ : ℕ) : ℤ) +
        A₂₂ * (((m₀ + k) * v₂ + t₁ * e₂ : ℕ) : ℤ) + u₂ =
      (A₂₁ * (((m₀ + 0) * v₁ + t₁ * e₁ : ℕ) : ℤ) +
        A₂₂ * (((m₀ + 0) * v₂ + t₁ * e₂ : ℕ) : ℤ) + u₂) +
      (k : ℤ) * (A₂₁ * (v₁ : ℤ) + A₂₂ * (v₂ : ℤ))
    push_cast; ring
  have hU₂_t₂ : ∀ k : ℕ,
      A₂₁ * ((z k t₂).1 : ℤ) + A₂₂ * ((z k t₂).2 : ℤ) + u₂ = B₂ + (k : ℤ) * W := by
    intro k
    change A₂₁ * (((m₀ + k) * v₁ + t₂ * e₁ : ℕ) : ℤ) +
        A₂₂ * (((m₀ + k) * v₂ + t₂ * e₂ : ℕ) : ℤ) + u₂ =
      (A₂₁ * (((m₀ + 0) * v₁ + t₂ * e₁ : ℕ) : ℤ) +
        A₂₂ * (((m₀ + 0) * v₂ + t₂ * e₂ : ℕ) : ℤ) + u₂) +
      (k : ℤ) * (A₂₁ * (v₁ : ℤ) + A₂₂ * (v₂ : ℤ))
    push_cast; ring
  have hW_dvd_Wabs : W ∣ (W.natAbs : ℤ) := by
    rcases Int.natAbs_eq W with hW | hW
    · exact ⟨1, by linarith⟩
    · exact ⟨-1, by linarith⟩
  have hW_dvd_diff : W ∣ R * B₂ - B₁ := by
    have hR1 : W ∣ R - 1 := by
      obtain ⟨w₀, hw₀⟩ := hW_dvd_Wabs
      refine ⟨2 * w₀ * (E₁.natAbs : ℤ), ?_⟩
      dsimp [R]; rw [hw₀]; ring
    have hB_diff : W ∣ B₂ - B₁ := by
      obtain ⟨w₀, hw₀⟩ := hW_dvd_Wabs
      refine ⟨2 * (c_base.natAbs : ℤ) * w₀ * (A₂₁ * (e₁ : ℤ) + A₂₂ * (e₂ : ℤ)), ?_⟩
      have hstep_cast : (t₂ : ℤ) = (t₁ : ℤ) + 2 * (c_base.natAbs : ℤ) * (W.natAbs : ℤ) := by
        change ((t₁ + 2 * c_base.natAbs * W.natAbs : ℕ) : ℤ) = _
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; rfl
      have hB₂_val : B₂ = A₂₁ * ((m₀ : ℤ) * (v₁ : ℤ) + (t₂ : ℤ) * (e₁ : ℤ)) +
          A₂₂ * ((m₀ : ℤ) * (v₂ : ℤ) + (t₂ : ℤ) * (e₂ : ℤ)) + u₂ := by
        change A₂₁ * (((m₀ + 0) * v₁ + t₂ * e₁ : ℕ) : ℤ) +
          A₂₂ * (((m₀ + 0) * v₂ + t₂ * e₂ : ℕ) : ℤ) + u₂ = _
        push_cast; ring
      have hB₁_val : B₁ = A₂₁ * ((m₀ : ℤ) * (v₁ : ℤ) + (t₁ : ℤ) * (e₁ : ℤ)) +
          A₂₂ * ((m₀ : ℤ) * (v₂ : ℤ) + (t₁ : ℤ) * (e₂ : ℤ)) + u₂ := by
        change A₂₁ * (((m₀ + 0) * v₁ + t₁ * e₁ : ℕ) : ℤ) +
          A₂₂ * (((m₀ + 0) * v₂ + t₁ * e₂ : ℕ) : ℤ) + u₂ = _
        push_cast; ring
      rw [hB₂_val, hB₁_val, hstep_cast, hw₀]; ring
    have hsplit : R * B₂ - B₁ = (R - 1) * B₂ + (B₂ - B₁) := by ring
    rw [hsplit]
    exact dvd_add (hR1.mul_right B₂) hB_diff
  obtain ⟨q₀, hq₀⟩ := hW_dvd_diff
  let k₂ : ℕ := q₀.natAbs + 1
  let k₁_int : ℤ := q₀ + R * (k₂ : ℤ)
  have hk₁_nonneg : 0 ≤ k₁_int := by
    have hq_ge : -(q₀.natAbs : ℤ) ≤ q₀ := by
      have := (abs_le.mp (le_rfl : |q₀| ≤ |q₀|)).1
      rwa [Int.abs_eq_natAbs] at this
    have hk₂_cast : (k₂ : ℤ) = (q₀.natAbs : ℤ) + 1 := by
      change ((q₀.natAbs + 1 : ℕ) : ℤ) = _
      rw [Nat.cast_add, Nat.cast_one]
    change 0 ≤ q₀ + R * (k₂ : ℤ)
    rw [hk₂_cast]
    nlinarith [show (0 : ℤ) ≤ (q₀.natAbs : ℤ) by positivity]
  let k₁ : ℕ := k₁_int.toNat
  have hk₁_eq : (k₁ : ℤ) = k₁_int := Int.toNat_of_nonneg hk₁_nonneg
  refine ⟨z k₁ t₁, z k₂ t₂, hm₀_sec k₁ t₁ (by dsimp [t₂]; omega), hm₀_sec k₂ t₂ le_rfl, ?_, ?_⟩
  · intro hEq
    have hU_eq : A₁₁ * ((z k₁ t₁).1 : ℤ) + A₁₂ * ((z k₁ t₁).2 : ℤ) + u₁ =
        A₁₁ * ((z k₂ t₂).1 : ℤ) + A₁₂ * ((z k₂ t₂).2 : ℤ) + u₁ := by rw [hEq]
    rw [hU₁_z k₁ t₁, hU₁_z k₂ t₂, hU₁_t₂] at hU_eq
    change c_base = c_base * R at hU_eq
    have hR1 : R = 1 := mul_left_cancel₀ hc_same_sign.2 (by linarith)
    omega
  · rw [hU₁_z k₁ t₁, hU₁_z k₂ t₂, hU₁_t₂, hU₂_t₁ k₁, hU₂_t₂ k₂]
    change c_base * (B₁ + (k₁ : ℤ) * W) = (c_base * R) * (B₂ + (k₂ : ℤ) * W)
    rw [hk₁_eq]
    dsimp [k₁_int]
    have hB₁_eq : B₁ = R * B₂ - W * q₀ := by linarith
    rw [hB₁_eq]
    ring

lemma linear_cone_lower_bound_of_not_hasConeKernel {α : ℝ} (hα : 0 < α)
    {Ax Ay : ℤ} (hnot : ¬ HasConeKernel α Ax Ay) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ sectorSet α, δ * (z.1 : ℝ) ≤ |((Ax * (z.1 : ℤ) + Ay * (z.2 : ℤ) : ℤ) : ℝ)| := by
  have hAx_ne : Ax ≠ 0 := by
    intro h0
    apply hnot
    exact ⟨1, 0, le_rfl, by simp [hα.le], by rw [h0]; simp⟩
  by_cases hsame : 0 ≤ Ax * Ay
  · refine ⟨1, zero_lt_one, fun z _ => ?_⟩
    have hAx1 : (1 : ℤ) ≤ |Ax| := Int.one_le_abs hAx_ne
    have habs_add : |Ax * (z.1 : ℤ) + Ay * (z.2 : ℤ)| = |Ax| * (z.1 : ℤ) + |Ay| * (z.2 : ℤ) := by
      rcases lt_or_gt_of_ne hAx_ne with hAx_neg | hAx_pos
      · have hAy_nonpos : Ay ≤ 0 := by nlinarith
        have h1 : Ax * (z.1 : ℤ) + Ay * (z.2 : ℤ) ≤ 0 := by nlinarith
        rw [abs_of_nonpos h1, abs_of_neg hAx_neg, abs_of_nonpos hAy_nonpos]
        ring
      · have hAy_nonneg : 0 ≤ Ay := by nlinarith
        have h1 : 0 ≤ Ax * (z.1 : ℤ) + Ay * (z.2 : ℤ) := by nlinarith
        rw [abs_of_nonneg h1, abs_of_pos hAx_pos, abs_of_nonneg hAy_nonneg]
    have hint_ge : (z.1 : ℤ) ≤ |Ax * (z.1 : ℤ) + Ay * (z.2 : ℤ)| := by
      rw [habs_add]
      nlinarith [abs_nonneg Ay]
    rw [one_mul, ← Int.cast_abs]
    exact_mod_cast hint_ge
  · push Not at hsame
    have hAy_ne : Ay ≠ 0 := by intro h0; rw [h0, mul_zero] at hsame; exact lt_irrefl 0 hsame
    have hgap : α * ((Ay.natAbs : ℕ) : ℝ) < ((Ax.natAbs : ℕ) : ℝ) := by
      by_contra hle
      push Not at hle
      apply hnot
      refine ⟨Ay.natAbs, Ax.natAbs, Int.natAbs_pos.mpr hAy_ne, hle, ?_⟩
      rcases lt_or_gt_of_ne hAx_ne with hAx_neg | hAx_pos
      · have hAy_pos : 0 < Ay := by nlinarith
        have h1 : (Ax.natAbs : ℤ) = -Ax := by
          rw [← Int.abs_eq_natAbs, abs_of_neg hAx_neg]
        have h2 : (Ay.natAbs : ℤ) = Ay := by
          rw [← Int.abs_eq_natAbs, abs_of_pos hAy_pos]
        rw [h1, h2]; ring
      · have hAy_neg : Ay < 0 := by nlinarith
        have h1 : (Ax.natAbs : ℤ) = Ax := by
          rw [← Int.abs_eq_natAbs, abs_of_pos hAx_pos]
        have h2 : (Ay.natAbs : ℤ) = -Ay := by
          rw [← Int.abs_eq_natAbs, abs_of_neg hAy_neg]
        rw [h1, h2]; ring
    refine ⟨((Ax.natAbs : ℕ) : ℝ) - α * ((Ay.natAbs : ℕ) : ℝ), by linarith, fun z hz => ?_⟩
    have hz_sec : (z.2 : ℝ) ≤ α * (z.1 : ℝ) := hz
    have htri : ((Ax.natAbs : ℕ) : ℝ) * (z.1 : ℝ) - ((Ay.natAbs : ℕ) : ℝ) * (z.2 : ℝ) ≤
        |((Ax * (z.1 : ℤ) + Ay * (z.2 : ℤ) : ℤ) : ℝ)| := by
      have habs_ax : |(Ax : ℝ) * (z.1 : ℝ)| = ((Ax.natAbs : ℕ) : ℝ) * (z.1 : ℝ) := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (z.1 : ℝ)),
          ← Int.cast_abs, Int.abs_eq_natAbs]
        simp
      have habs_ay : |(-Ay : ℝ) * (z.2 : ℝ)| = ((Ay.natAbs : ℕ) : ℝ) * (z.2 : ℝ) := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (z.2 : ℝ)),
          ← Int.cast_abs, Int.abs_eq_natAbs]
        simp
      have hsub := abs_sub_abs_le_abs_sub ((Ax : ℝ) * (z.1 : ℝ)) ((-Ay : ℝ) * (z.2 : ℝ))
      rw [habs_ax, habs_ay] at hsub
      have hrw : (Ax : ℝ) * (z.1 : ℝ) - (-Ay : ℝ) * (z.2 : ℝ) =
          ((Ax * (z.1 : ℤ) + Ay * (z.2 : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rwa [hrw] at hsub
    have hmul_ay : ((Ay.natAbs : ℕ) : ℝ) * (z.2 : ℝ) ≤
        ((Ay.natAbs : ℕ) : ℝ) * (α * (z.1 : ℝ)) :=
      mul_le_mul_of_nonneg_left hz_sec (by positivity)
    linarith

/-- **General Split-Hyperbolic Exclusion on `sectorSet α`**:
No degree-`2` polynomial `f` with `2 * f(x, y) = quadIntEval a b c d e f₀ x y` and positive square
discriminant `b ^ 2 - 4 * a * c = (s : ℤ) ^ 2` (`1 ≤ s`) can biject `sectorSet α` (`0 < α`) onto
`ℕ`. -/
theorem not_bijOn_sector_of_pos_square_discr {α : ℝ} (hα : 0 < α)
    {f : MvPolynomial (Fin 2) ℝ} (a b c d e f₀ : ℤ) {s : ℕ} (hs : 1 ≤ s)
    (hdisc : b ^ 2 - 4 * a * c = (s : ℤ) ^ 2)
    (hfeval : ∀ x y : ℤ, 2 * MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f =
      (quadIntEval a b c d e f₀ x y : ℝ)) :
    ¬ Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      (sectorSet α) (Set.range (Nat.cast : ℕ → ℝ)) := by
  intro hbij
  obtain ⟨A₁₁, A₁₂, u₁, A₂₁, A₂₂, u₂, M₁, M₀, hM₁_pos, hdet, hfac⟩ :=
    exists_affine_factor_of_pos_square_discr a b c d e f₀ hs hdisc
  by_cases hker1 : HasConeKernel α A₁₁ A₁₂
  · obtain ⟨z₁, z₂, hz₁, hz₂, hne, hprod_eq⟩ :=
      exists_sector_collision_of_hasConeKernel hα A₁₁ A₁₂ u₁ A₂₁ A₂₂ u₂ hdet hker1
    have hq_eq : quadIntEval a b c d e f₀ (z₁.1 : ℤ) (z₁.2 : ℤ) =
        quadIntEval a b c d e f₀ (z₂.1 : ℤ) (z₂.2 : ℤ) := by
      have h1 := hfac (z₁.1 : ℤ) (z₁.2 : ℤ)
      have h2 := hfac (z₂.1 : ℤ) (z₂.2 : ℤ)
      have hM : M₁ * quadIntEval a b c d e f₀ (z₁.1 : ℤ) (z₁.2 : ℤ) =
          M₁ * quadIntEval a b c d e f₀ (z₂.1 : ℤ) (z₂.2 : ℤ) := by linarith
      exact mul_left_cancel₀ (by omega) hM
    have hf_eq : MvPolynomial.eval ![(z₁.1 : ℝ), (z₁.2 : ℝ)] f =
        MvPolynomial.eval ![(z₂.1 : ℝ), (z₂.2 : ℝ)] f := by
      have hr1 := hfeval (z₁.1 : ℤ) (z₁.2 : ℤ)
      have hr2 := hfeval (z₂.1 : ℤ) (z₂.2 : ℤ)
      simp only [Int.cast_natCast] at hr1 hr2
      have : (quadIntEval a b c d e f₀ (z₁.1 : ℤ) (z₁.2 : ℤ) : ℝ) =
          (quadIntEval a b c d e f₀ (z₂.1 : ℤ) (z₂.2 : ℤ) : ℝ) := by exact_mod_cast hq_eq
      linarith
    exact hne (hbij.injOn hz₁ hz₂ hf_eq)
  · by_cases hker2 : HasConeKernel α A₂₁ A₂₂
    · have hdet_swap : A₂₁ * A₁₂ - A₁₁ * A₂₂ ≠ 0 := by intro h0; apply hdet; linarith
      obtain ⟨z₁, z₂, hz₁, hz₂, hne, hprod_eq⟩ :=
        exists_sector_collision_of_hasConeKernel hα A₂₁ A₂₂ u₂ A₁₁ A₁₂ u₁ hdet_swap hker2
      have hq_eq : quadIntEval a b c d e f₀ (z₁.1 : ℤ) (z₁.2 : ℤ) =
          quadIntEval a b c d e f₀ (z₂.1 : ℤ) (z₂.2 : ℤ) := by
        have h1 := hfac (z₁.1 : ℤ) (z₁.2 : ℤ)
        have h2 := hfac (z₂.1 : ℤ) (z₂.2 : ℤ)
        rw [mul_comm (A₁₁ * _ + _ + u₁)] at h1 h2
        have hM : M₁ * quadIntEval a b c d e f₀ (z₁.1 : ℤ) (z₁.2 : ℤ) =
            M₁ * quadIntEval a b c d e f₀ (z₂.1 : ℤ) (z₂.2 : ℤ) := by linarith
        exact mul_left_cancel₀ (by omega) hM
      have hf_eq : MvPolynomial.eval ![(z₁.1 : ℝ), (z₁.2 : ℝ)] f =
          MvPolynomial.eval ![(z₂.1 : ℝ), (z₂.2 : ℝ)] f := by
        have hr1 := hfeval (z₁.1 : ℤ) (z₁.2 : ℤ)
        have hr2 := hfeval (z₂.1 : ℤ) (z₂.2 : ℤ)
        simp only [Int.cast_natCast] at hr1 hr2
        have : (quadIntEval a b c d e f₀ (z₁.1 : ℤ) (z₁.2 : ℤ) : ℝ) =
            (quadIntEval a b c d e f₀ (z₂.1 : ℤ) (z₂.2 : ℤ) : ℝ) := by exact_mod_cast hq_eq
        linarith
      exact hne (hbij.injOn hz₁ hz₂ hf_eq)
    · obtain ⟨δ₁, hδ₁_pos, hlow₁⟩ := linear_cone_lower_bound_of_not_hasConeKernel hα hker1
      obtain ⟨δ₂, hδ₂_pos, hlow₂⟩ := linear_cone_lower_bound_of_not_hasConeKernel hα hker2
      let step_n : ℕ := (2 * M₁).natAbs
      have hstep_pos : 1 ≤ step_n := by dsimp [step_n]; omega
      let g : ℕ := Nat.gcd step_n M₀.natAbs
      have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ hstep_pos
      let q_mod : ℕ := step_n / g
      have hq_mod_pos : 1 ≤ q_mod := Nat.div_pos (Nat.le_of_dvd hstep_pos (Nat.gcd_dvd_left _ _)) hg_pos
      have hstep_split : (2 * M₁ : ℤ) = (g : ℤ) * (q_mod : ℤ) := by
        have hnat : g * q_mod = step_n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        have hpos2M : 0 < 2 * M₁ := by omega
        have habs2M : ((step_n : ℕ) : ℤ) = 2 * M₁ := by
          dsimp [step_n]; rw [← Int.abs_eq_natAbs, abs_of_pos hpos2M]
        rw [← habs2M, ← hnat]; push_cast; rfl
      have hg_dvd_M₀ : (g : ℤ) ∣ M₀ := by
        have hd : g ∣ M₀.natAbs := Nat.gcd_dvd_right _ _
        exact Int.natCast_dvd.mpr hd
      let a_res : ℤ := M₀ / (g : ℤ)
      have hM₀_split : M₀ = (g : ℤ) * a_res :=
        (Int.mul_ediv_cancel' hg_dvd_M₀).symm
      have hcop_aq : IsCoprime a_res (q_mod : ℤ) := by
        have hnat_cop : q_mod.Coprime a_res.natAbs := by
          have ha_abs : g * a_res.natAbs = M₀.natAbs := by
            have := congrArg Int.natAbs hM₀_split
            rw [Int.natAbs_mul, Int.natAbs_natCast] at this
            exact this.symm
          have h1 := Nat.coprime_div_gcd_div_gcd hg_pos (m := step_n) (n := M₀.natAbs)
          have ha_div : M₀.natAbs / g = a_res.natAbs := by
            rw [← ha_abs, Nat.mul_div_cancel_left _ hg_pos]
          rwa [ha_div] at h1
        exact Int.isCoprime_iff_gcd_eq_one.mpr (by
          rw [Int.gcd_comm]
          simpa [Int.gcd] using hnat_cop.gcd_eq_one)
      -- Bound |z.1| whenever |U₁(z)| ≤ g or |U₂(z)| ≤ g for z ∈ sectorSet α
      obtain ⟨X_cap, hX_cap⟩ : ∃ n : ℕ, n =
        max (Nat.ceil (((g : ℝ) + (u₁.natAbs : ℝ)) / δ₁))
            (Nat.ceil (((g : ℝ) + (u₂.natAbs : ℝ)) / δ₂)) + 1 := ⟨_, rfl⟩
      obtain ⟨Y_cap, hY_cap⟩ : ∃ n : ℕ, n = Nat.ceil (α * (X_cap : ℝ)) + 1 := ⟨_, rfl⟩
      obtain ⟨Coeff_cap, hCoeff_cap⟩ : ∃ n : ℕ, n =
        A₁₁.natAbs * X_cap + A₁₂.natAbs * Y_cap + u₁.natAbs + 1 := ⟨_, rfl⟩
      obtain ⟨Coeff_cap₂, hCoeff_cap₂⟩ : ∃ n : ℕ, n =
        A₂₁.natAbs * X_cap + A₂₂.natAbs * Y_cap + u₂.natAbs + 1 := ⟨_, rfl⟩
      obtain ⟨P_max, hP_max⟩ : ∃ n : ℕ, n =
        Coeff_cap * Coeff_cap₂ + a_res.natAbs + q_mod + g + 5 := ⟨_, rfl⟩
      have hq_mod_ne : q_mod ≠ 0 := Nat.pos_iff_ne_zero.mp hq_mod_pos
      obtain ⟨p, hp_gt, hp_prime, hp_zmod⟩ :=
        Nat.forall_exists_prime_gt_and_zmodEq P_max hq_mod_ne hcop_aq
      have hmod_div : (q_mod : ℤ) ∣ (p : ℤ) - a_res :=
        Int.ModEq.dvd hp_zmod.symm
      obtain ⟨n_int, hn_int⟩ := hmod_div
      have hn_pos : 0 ≤ n_int := by
        have ha_lt_p : a_res.natAbs < p := by
          have : a_res.natAbs < P_max := by rw [hP_max]; omega
          exact this.trans hp_gt
        have ha_lt_pz : (a_res.natAbs : ℤ) < (p : ℤ) := by exact_mod_cast ha_lt_p
        have ha_le : a_res ≤ (a_res.natAbs : ℤ) := by
          have := (abs_le.mp (le_rfl : |a_res| ≤ |a_res|)).2
          rwa [Int.abs_eq_natAbs] at this
        have hpa_pos : 0 < (p : ℤ) - a_res := by linarith
        rw [hn_int] at hpa_pos
        have hq_pos_z : (0 : ℤ) < (q_mod : ℤ) := by exact_mod_cast hq_mod_pos
        nlinarith
      let n : ℕ := n_int.toNat
      have hn_cast : (n : ℤ) = n_int := Int.toNat_of_nonneg hn_pos
      have hp_eq : (p : ℤ) = (q_mod : ℤ) * (n : ℤ) + a_res := by
        rw [hn_cast]; linarith
      obtain ⟨z, hz_sec, hfz⟩ := hbij.surjOn (Set.mem_range_self n)
      have h2f_z : quadIntEval a b c d e f₀ (z.1 : ℤ) (z.2 : ℤ) = 2 * (n : ℤ) := by
        have hr := hfeval (z.1 : ℤ) (z.2 : ℤ)
        simp only [Int.cast_natCast] at hr
        dsimp only at hfz
        rw [hfz] at hr
        exact_mod_cast hr.symm
      let V₁ : ℤ := A₁₁ * (z.1 : ℤ) + A₁₂ * (z.2 : ℤ) + u₁
      let V₂ : ℤ := A₂₁ * (z.1 : ℤ) + A₂₂ * (z.2 : ℤ) + u₂
      have hV_prod : V₁ * V₂ = (g : ℤ) * (p : ℤ) := by
        dsimp [V₁, V₂]
        rw [hfac, h2f_z]
        calc
          M₁ * (2 * (n : ℤ)) + M₀ = (2 * M₁) * (n : ℤ) + M₀ := by ring
          _ = (g : ℤ) * (q_mod : ℤ) * (n : ℤ) + (g : ℤ) * a_res := by
              rw [hstep_split, hM₀_split]
          _ = (g : ℤ) * ((q_mod : ℤ) * (n : ℤ) + a_res) := by ring
          _ = (g : ℤ) * (p : ℤ) := by rw [← hp_eq]
      have hV_abs_prod : V₁.natAbs * V₂.natAbs = g * p := by
        have := congrArg Int.natAbs hV_prod
        rwa [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
      have hp_dvd_prod : p ∣ V₁.natAbs * V₂.natAbs := ⟨g, by rw [hV_abs_prod, mul_comm]⟩
      have hsmall_V : V₁.natAbs ≤ g ∨ V₂.natAbs ≤ g := by
        rcases hp_prime.dvd_mul.mp hp_dvd_prod with hd1 | hd2
        · right
          obtain ⟨k, hk⟩ := hd1
          have hk_pos : 0 < k := by
            by_contra hk0
            have hk_eq0 : k = 0 := by omega
            rw [hk_eq0, mul_zero] at hk
            rw [hk, zero_mul] at hV_abs_prod
            have : 0 < g * p := Nat.mul_pos hg_pos hp_prime.pos
            omega
          have hgk : k * V₂.natAbs = g := by
            have : p * (k * V₂.natAbs) = p * g := by
              calc
                p * (k * V₂.natAbs) = (p * k) * V₂.natAbs := (mul_assoc _ _ _).symm
                _ = V₁.natAbs * V₂.natAbs := by rw [← hk]
                _ = g * p := hV_abs_prod
                _ = p * g := mul_comm _ _
            exact Nat.eq_of_mul_eq_mul_left hp_prime.pos this
          rw [← hgk]
          exact Nat.le_mul_of_pos_left _ hk_pos
        · left
          obtain ⟨k, hk⟩ := hd2
          have hk_pos : 0 < k := by
            by_contra hk0
            have hk_eq0 : k = 0 := by omega
            rw [hk_eq0, mul_zero] at hk
            rw [hk, mul_zero] at hV_abs_prod
            have : 0 < g * p := Nat.mul_pos hg_pos hp_prime.pos
            omega
          have hgk : V₁.natAbs * k = g := by
            have : p * (V₁.natAbs * k) = p * g := by
              calc
                p * (V₁.natAbs * k) = V₁.natAbs * (p * k) := by ring
                _ = V₁.natAbs * V₂.natAbs := by rw [← hk]
                _ = g * p := hV_abs_prod
                _ = p * g := mul_comm _ _
            exact Nat.eq_of_mul_eq_mul_left hp_prime.pos this
          rw [← hgk]
          exact Nat.le_mul_of_pos_right _ hk_pos
      have hz1_le : z.1 ≤ X_cap := by
        rcases hsmall_V with hV1 | hV2
        · have hlow := hlow₁ z hz_sec
          have hlin_le : |((A₁₁ * (z.1 : ℤ) + A₁₂ * (z.2 : ℤ) : ℤ) : ℝ)| ≤
              (g : ℝ) + (u₁.natAbs : ℝ) := by
            have h1 : |((A₁₁ * (z.1 : ℤ) + A₁₂ * (z.2 : ℤ) : ℤ) : ℝ)| =
                |(V₁ : ℝ) - (u₁ : ℝ)| := by dsimp [V₁]; push_cast; ring_nf
            rw [h1]
            have hV1_r : |(V₁ : ℝ)| ≤ (g : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hV1
            have hu1_r : |(u₁ : ℝ)| = (u₁.natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
            linarith [abs_sub (V₁ : ℝ) (u₁ : ℝ)]
          have hx_r : (z.1 : ℝ) ≤ ((g : ℝ) + (u₁.natAbs : ℝ)) / δ₁ := by
            rw [le_div_iff₀ hδ₁_pos, mul_comm]
            exact hlow.trans hlin_le
          have hx_ceil : z.1 ≤ Nat.ceil (((g : ℝ) + (u₁.natAbs : ℝ)) / δ₁) := by
            exact_mod_cast hx_r.trans (Nat.le_ceil _)
          rw [hX_cap]
          exact hx_ceil.trans ((le_max_left _ _).trans (Nat.le_succ _))
        · have hlow := hlow₂ z hz_sec
          have hlin_le : |((A₂₁ * (z.1 : ℤ) + A₂₂ * (z.2 : ℤ) : ℤ) : ℝ)| ≤
              (g : ℝ) + (u₂.natAbs : ℝ) := by
            have h1 : |((A₂₁ * (z.1 : ℤ) + A₂₂ * (z.2 : ℤ) : ℤ) : ℝ)| =
                |(V₂ : ℝ) - (u₂ : ℝ)| := by dsimp [V₂]; push_cast; ring_nf
            rw [h1]
            have hV2_r : |(V₂ : ℝ)| ≤ (g : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hV2
            have hu2_r : |(u₂ : ℝ)| = (u₂.natAbs : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
            linarith [abs_sub (V₂ : ℝ) (u₂ : ℝ)]
          have hx_r : (z.1 : ℝ) ≤ ((g : ℝ) + (u₂.natAbs : ℝ)) / δ₂ := by
            rw [le_div_iff₀ hδ₂_pos, mul_comm]
            exact hlow.trans hlin_le
          have hx_ceil : z.1 ≤ Nat.ceil (((g : ℝ) + (u₂.natAbs : ℝ)) / δ₂) := by
            exact_mod_cast hx_r.trans (Nat.le_ceil _)
          rw [hX_cap]
          exact hx_ceil.trans ((le_max_right _ _).trans (Nat.le_succ _))
      have hz2_le : z.2 ≤ Y_cap := by
        have hz_r : (z.2 : ℝ) ≤ α * (X_cap : ℝ) :=
          hz_sec.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hz1_le) hα.le)
        have hy_ceil : z.2 ≤ Nat.ceil (α * (X_cap : ℝ)) := by
          exact_mod_cast hz_r.trans (Nat.le_ceil _)
        rw [hY_cap]
        exact hy_ceil.trans (Nat.le_succ _)
      have hV1_le : V₁.natAbs ≤ Coeff_cap := by
        have h1 : V₁.natAbs ≤ (A₁₁ * (z.1 : ℤ) + A₁₂ * (z.2 : ℤ)).natAbs + u₁.natAbs :=
          Int.natAbs_add_le _ _
        have h2 : (A₁₁ * (z.1 : ℤ) + A₁₂ * (z.2 : ℤ)).natAbs ≤
            A₁₁.natAbs * z.1 + A₁₂.natAbs * z.2 := by
          simpa [Int.natAbs_mul] using Int.natAbs_add_le (A₁₁ * (z.1 : ℤ)) (A₁₂ * (z.2 : ℤ))
        have h3 : A₁₁.natAbs * z.1 ≤ A₁₁.natAbs * X_cap := Nat.mul_le_mul_left _ hz1_le
        have h4 : A₁₂.natAbs * z.2 ≤ A₁₂.natAbs * Y_cap := Nat.mul_le_mul_left _ hz2_le
        rw [hCoeff_cap]; omega
      have hV2_le : V₂.natAbs ≤ Coeff_cap₂ := by
        have h1 : V₂.natAbs ≤ (A₂₁ * (z.1 : ℤ) + A₂₂ * (z.2 : ℤ)).natAbs + u₂.natAbs :=
          Int.natAbs_add_le _ _
        have h2 : (A₂₁ * (z.1 : ℤ) + A₂₂ * (z.2 : ℤ)).natAbs ≤
            A₂₁.natAbs * z.1 + A₂₂.natAbs * z.2 := by
          simpa [Int.natAbs_mul] using Int.natAbs_add_le (A₂₁ * (z.1 : ℤ)) (A₂₂ * (z.2 : ℤ))
        have h3 : A₂₁.natAbs * z.1 ≤ A₂₁.natAbs * X_cap := Nat.mul_le_mul_left _ hz1_le
        have h4 : A₂₂.natAbs * z.2 ≤ A₂₂.natAbs * Y_cap := Nat.mul_le_mul_left _ hz2_le
        rw [hCoeff_cap₂]; omega
      have hprod_le : g * p ≤ Coeff_cap * Coeff_cap₂ := by
        rw [← hV_abs_prod]
        exact Nat.mul_le_mul hV1_le hV2_le
      have hp_lt_gp : p ≤ g * p := Nat.le_mul_of_pos_left p hg_pos
      rw [hP_max] at hp_gt
      omega

/-- **Parabolic Discriminant Forcing on `sectorSet α`**:
Whenever `0 < α` and `2 * f(x, y) = quadIntEval a b c d e f₀ x y` on `ℤ × ℤ` for a polynomial
`f` bijecting `sectorSet α` onto `ℕ`, the homogeneous discriminant vanishes:
`b ^ 2 - 4 * a * c = 0`. -/
theorem sector_quad_discr_eq_zero {α : ℝ} (hα : 0 < α)
    {f : MvPolynomial (Fin 2) ℝ} (a b c d e f₀ : ℤ)
    (hfeval : ∀ x y : ℤ, 2 * MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f =
      (quadIntEval a b c d e f₀ x y : ℝ))
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      (sectorSet α) (Set.range (Nat.cast : ℕ → ℝ))) :
    b ^ 2 - 4 * a * c = 0 := by
  by_cases hsq : IsSquare (b ^ 2 - 4 * a * c)
  · obtain ⟨r, hr⟩ := hsq
    by_cases hr0 : r = 0
    · rw [hr, hr0, mul_zero]
    · have hs_pos : 1 ≤ r.natAbs := Int.natAbs_pos.mpr hr0
      have hdisc_sq : b ^ 2 - 4 * a * c = (r.natAbs : ℤ) ^ 2 := by
        rcases Int.natAbs_eq r with hpos | hneg
        · conv_lhs => rw [hr, hpos]
          ring
        · conv_lhs => rw [hr, hneg]
          ring
      exact False.elim
        (not_bijOn_sector_of_pos_square_discr hα a b c d e f₀ hs_pos hdisc_sq hfeval hbij)
  · obtain ⟨n, hn_miss⟩ := not_nat_subset_quadIntEval_of_not_isSquare_discr a b c d e f₀ hsq
    obtain ⟨z, _, hfz⟩ := hbij.surjOn (Set.mem_range_self n)
    have h2f : quadIntEval a b c d e f₀ (z.1 : ℤ) (z.2 : ℤ) = 2 * (n : ℤ) := by
      have hr := hfeval (z.1 : ℤ) (z.2 : ℤ)
      simp only [Int.cast_natCast] at hr
      dsimp only at hfz
      rw [hfz] at hr
      exact_mod_cast hr.symm
    exact False.elim (hn_miss (z.1 : ℤ) (z.2 : ℤ) h2f)

end TruthMines.PolynomialValuesSectorCollapseAndQuadraticFew
