import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Half-Integrality, Lew–Rosenberg Rational Sector Families, Split-Hyperbolic Barriers, and Univariate-Composition `LandauFew` Bounds for `PolynomialValues.lean`

Reconstructs the verbatim definitions and target propositions of Levent Alpöge's
`PolynomialValues.lean` (December 7, 2026 release of 41 Lean 4 statements) and proves four
unconditional structural results extending `TruthMines.RothThueAndSkolemPositivity`:

1. **Half-Integrality & Rationality of Degree-`≤ 2` Sector Polynomials
   (`sector_quadratic_two_mul_coeffs_int`, `sector_quadratic_coeffs_rat`)**:
   - For every slope `0 < α` and every `f : MvPolynomial (Fin 2) ℝ` with `f.totalDegree ≤ 2`
     taking integer values on `{z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1}` (in particular under the
     `SectorPacking` bijection hypothesis), every monomial coefficient `f.coeff m` satisfies
     `∃ k : ℤ, 2 * f.coeff m = (k : ℝ)` and hence lies in `Set.range (Rat.cast : ℚ → ℝ)`.

2. **Lew–Rosenberg Infinite Non-Integer Non-Reciprocal Rational Slope Family
   (`sectorPacking_lewRosenberg_family`, `not_int_and_not_inv_nat_of_two_le`)**:
   - For every `u ≥ 1`, the explicit degree-2 polynomial
     `lewRosenbergPoly u = (1 / 2) * (u X₀ - X₁) * (u X₀ - X₁ - 1) + X₀` bijects the rational
     sector `{z : ℕ × ℕ | (z.2 : ℝ) ≤ (u ^ 2 / (u + 1) : ℝ) * z.1}` onto
     `Set.range (Nat.cast : ℕ → ℝ)`. For all `u ≥ 2`, the slope `u ^ 2 / (u + 1)` (`4/3, 9/4,
     16/5, ...`) is neither an integer nor the reciprocal of a natural number, demonstrating that
     admissible `SectorPacking` slopes extend strictly beyond `ℕ ∪ {1 / m}`.

3. **Split-Hyperbolic Non-Injectivity Obstruction on Arbitrary Positive Sectors
   (`not_injOn_sector_of_split_hyperbolic`)**:
   - For every `0 < α`, `1 ≤ u`, `a ≠ 0`, and `c : ℝ`, the degree-2 polynomial
     `a * X₀ * (u * X₀ + X₁) + c` (positive on the entire first quadrant when `a > 0, c ≥ 0`)
     admits infinitely many distinct lattice collisions inside `{z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1}`
     and hence never satisfies `Set.InjOn` on any positive sector.

4. **Unconditional `LandauFew` (`FewIfBelow`) for Degree-`≥ 2` Univariate Compositions
   (`landauFew_of_aeval_degree_ge_two`, `fewIfBelow_of_aeval_degree_ge_two`)**:
   - For every binary integer polynomial `h : MvPolynomial (Fin 2) ℤ` and every univariate
     rational polynomial `P : Polynomial ℚ` with `2 ≤ P.natDegree`, the composed binary polynomial
     `Polynomial.aeval (MvPolynomial.map (Int.castRingHom ℚ) h) P` unconditionally satisfies
     `LandauFew` with an explicit `O(√N) ≤ C * N / √(log N)` value-count bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.SumProductAndPolynomialSectorCollapses

open MvPolynomial

noncomputable section

/-! ## Verbatim definitions from `PolynomialValues.lean` -/

/-- `PolynomialValues.Arithmetic.Deduction.BinaryValues.BinaryPolynomial` (verbatim). -/
abbrev BinaryPolynomial : Type := MvPolynomial (Fin 2) ℚ

/-- `PolynomialValues.Arithmetic.Deduction.BinaryValues.evaluation` (verbatim). -/
def evaluation (f : BinaryPolynomial) (z : ℚ × ℚ) : ℚ := eval ![z.1, z.2] f

/-- `PolynomialValues.Arithmetic.Deduction.BinaryValues.integerEvaluation` (verbatim). -/
def integerEvaluation (f : BinaryPolynomial) (z : ℤ × ℤ) : ℚ :=
  evaluation f ((z.1 : ℚ), (z.2 : ℚ))

/-- `PolynomialValues.Arithmetic.Deduction.BinaryValues.LandauFew` (verbatim). -/
def LandauFew (f : BinaryPolynomial) : Prop :=
  ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℚ,
    (∀ r ∈ T, r ∈ Set.range (integerEvaluation f) ∧ |(r : ℝ)| ≤ N) →
      (T.card : ℝ) ≤ C * N / Real.sqrt (Real.log N)

/-- `PolynomialValues.Arithmetic.Deduction.BinaryValues.FewIfBelow` (verbatim). -/
def FewIfBelow : Prop :=
  ∀ f : BinaryPolynomial, BddBelow (Set.range (integerEvaluation f)) → LandauFew f

/-- `PolynomialValues.Arithmetic.Deduction.SectorPacking.SectorPacking` (verbatim). -/
def SectorPacking : Prop :=
  ∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α →
    Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)) →
        f.totalDegree = 2 ∧ ¬ Irrational α

/-- `PolynomialValues.Arithmetic.Deduction.AnySector.sector` (verbatim). -/
def sector (s t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ s ≤ θ ∧ θ ≤ t ∧ z = (r * Real.cos θ, r * Real.sin θ)}

/-- `PolynomialValues.Arithmetic.Deduction.AnySector.DegreeTwo` (verbatim). -/
def DegreeTwo : Prop :=
  ∀ (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ), s < t →
    Set.BijOn (fun z : ℤ × ℤ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t}
      (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree = 2

/-- `PolynomialValues.FewValues` (verbatim). -/
def FewValues : Prop := FewIfBelow

/-- `PolynomialValues.Sectors` (verbatim). -/
def Sectors : Prop := DegreeTwo ∧ SectorPacking

/-- `PolynomialValues.Statement` (verbatim). -/
def PolynomialValuesStatement : Prop := FewValues ∧ Sectors

/-! ## Section 1: Half-integrality and rationality of degree-`≤ 2` sector polynomials -/

/-- The six monomial multi-indices on `Fin 2` of total degree at most `2`. -/
def mon00 : Fin 2 →₀ ℕ := 0
def mon10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
def mon01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
def mon20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
def mon11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
def mon02 : Fin 2 →₀ ℕ := Finsupp.single 1 2

private lemma finsupp_fin2_eq {m₁ m₂ : Fin 2 →₀ ℕ} (h0 : m₁ 0 = m₂ 0) (h1 : m₁ 1 = m₂ 1) :
    m₁ = m₂ := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma finsupp_fin2_deg_le_two_cases (m : Fin 2 →₀ ℕ) (hdeg : m 0 + m 1 ≤ 2) :
    m = mon00 ∨ m = mon10 ∨ m = mon01 ∨ m = mon20 ∨ m = mon11 ∨ m = mon02 := by
  have h0 : m 0 ≤ 2 := by omega
  have h1 : m 1 ≤ 2 := by omega
  rcases (by omega : m 0 = 0 ∨ m 0 = 1 ∨ m 0 = 2) with hm0 | hm0 | hm0
  · rcases (by omega : m 1 = 0 ∨ m 1 = 1 ∨ m 1 = 2) with hm1 | hm1 | hm1
    · left; exact finsupp_fin2_eq (by simp [mon00, hm0]) (by simp [mon00, hm1])
    · right; right; left; exact finsupp_fin2_eq (by simp [mon01, hm0]) (by simp [mon01, hm1])
    · right; right; right; right; right
      exact finsupp_fin2_eq (by simp [mon02, hm0]) (by simp [mon02, hm1])
  · rcases (by omega : m 1 = 0 ∨ m 1 = 1) with hm1 | hm1
    · right; left; exact finsupp_fin2_eq (by simp [mon10, hm0]) (by simp [mon10, hm1])
    · right; right; right; right; left
      exact finsupp_fin2_eq (by simp [mon11, hm0]) (by simp [mon11, hm1])
  · have hm1 : m 1 = 0 := by omega
    right; right; right; left
    exact finsupp_fin2_eq (by simp [mon20, hm0]) (by simp [mon20, hm1])

private lemma finsupp_sum_fin2 (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

lemma eval_quadratic_fin2 (f : MvPolynomial (Fin 2) ℝ) (hdeg : f.totalDegree ≤ 2) (x y : ℝ) :
    eval ![x, y] f =
      f.coeff mon20 * x ^ 2 + f.coeff mon11 * x * y + f.coeff mon02 * y ^ 2 +
        f.coeff mon10 * x + f.coeff mon01 * y + f.coeff mon00 := by
  classical
  let B : Finset (Fin 2 →₀ ℕ) := {mon00, mon10, mon01, mon20, mon11, mon02}
  have hsub : f.support ⊆ B := by
    intro m hm
    have hle : m 0 + m 1 ≤ 2 := by
      rw [← finsupp_sum_fin2 m]
      exact (MvPolynomial.le_totalDegree hm).trans hdeg
    rcases finsupp_fin2_deg_le_two_cases m hle with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [B]
  rw [MvPolynomial.eval_eq']
  have hsum : (∑ m ∈ f.support, f.coeff m * ∏ i : Fin 2, ![x, y] i ^ m i) =
      ∑ m ∈ B, f.coeff m * ∏ i : Fin 2, ![x, y] i ^ m i := by
    refine Finset.sum_subset hsub ?_
    intro m _ hm
    rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
  rw [hsum]
  have hne00 : mon00 ∉ ({mon10, mon01, mon20, mon11, mon02} : Finset (Fin 2 →₀ ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h
    · have := congr_arg (fun m : Fin 2 →₀ ℕ => m 0) h; simp [mon00, mon10] at this
    · have := congr_arg (fun m : Fin 2 →₀ ℕ => m 1) h; simp [mon00, mon01] at this
    · have := congr_arg (fun m : Fin 2 →₀ ℕ => m 0) h; simp [mon00, mon20] at this
    · have := congr_arg (fun m : Fin 2 →₀ ℕ => m 0) h; simp [mon00, mon11] at this
    · have := congr_arg (fun m : Fin 2 →₀ ℕ => m 1) h; simp [mon00, mon02] at this
  have hne10 : mon10 ∉ ({mon01, mon20, mon11, mon02} : Finset (Fin 2 →₀ ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
    · have := congr_arg (fun m : Fin 2 →₀ ℕ => m 0) h; simp [mon10, mon01] at this
    · have := congr_arg (fun m : Fin 2 →₀ ℕ => m 0) h; simp [mon10, mon20] at this
    · have := congr_arg (fun m : Fin 2 →₀ ℕ => m 1) h; simp [mon10, mon11] at this
    · have := congr_arg (fun m : Fin 2 →₀ ℕ => m 0) h; simp [mon10, mon02] at this
  have hne01 : mon01 ∉ ({mon20, mon11, mon02} : Finset (Fin 2 →₀ ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> intro h
    · have := congr_arg (fun m : Fin 2 →₀ ℕ => m 1) h; simp [mon01, mon20] at this
    · have := congr_arg (fun m : Fin 2 →₀ ℕ => m 0) h; simp [mon01, mon11] at this
    · have := congr_arg (fun m : Fin 2 →₀ ℕ => m 1) h; simp [mon01, mon02] at this
  have hne20 : mon20 ∉ ({mon11, mon02} : Finset (Fin 2 →₀ ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩ <;> intro h
    · have := congr_arg (fun m : Fin 2 →₀ ℕ => m 0) h; simp [mon20, mon11] at this
    · have := congr_arg (fun m : Fin 2 →₀ ℕ => m 0) h; simp [mon20, mon02] at this
  have hne11 : mon11 ∉ ({mon02} : Finset (Fin 2 →₀ ℕ)) := by
    simp only [Finset.mem_singleton]
    intro h
    have := congr_arg (fun m : Fin 2 →₀ ℕ => m 0) h
    simp [mon11, mon02] at this
  dsimp [B]
  rw [Finset.sum_insert hne00, Finset.sum_insert hne10, Finset.sum_insert hne01,
    Finset.sum_insert hne20, Finset.sum_insert hne11, Finset.sum_singleton]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mon00, mon10, mon01, mon20, mon11, mon02, Finsupp.coe_zero, Pi.zero_apply,
    Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
  have h10_1 : (Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = 0 :=
    Finsupp.single_eq_of_ne (by decide)
  have h01_0 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = 0 :=
    Finsupp.single_eq_of_ne (by decide)
  have h20_1 : (Finsupp.single (0 : Fin 2) (2 : ℕ)) 1 = 0 :=
    Finsupp.single_eq_of_ne (by decide)
  have h02_0 : (Finsupp.single (1 : Fin 2) (2 : ℕ)) 0 = 0 :=
    Finsupp.single_eq_of_ne (by decide)
  rw [h10_1, h01_0, h20_1, h02_0]
  ring

/-- **Half-Integrality of Degree-`≤ 2` Sector-Integer Polynomials**:
If `0 < α`, `f : MvPolynomial (Fin 2) ℝ` has `f.totalDegree ≤ 2`, and `eval ![z.1, z.2] f` is an
integer for every `z : ℕ × ℕ` with `(z.2 : ℝ) ≤ α * z.1`, then `2 * f.coeff m` is an integer for
every multi-index `m : Fin 2 →₀ ℕ` (with `f.coeff mon00` and `f.coeff mon11` themselves integers). -/
theorem sector_quadratic_two_mul_coeffs_int {α : ℝ} (hα : 0 < α)
    {f : MvPolynomial (Fin 2) ℝ} (hdeg : f.totalDegree ≤ 2)
    (hint : ∀ z : ℕ × ℕ, (z.2 : ℝ) ≤ α * z.1 →
      ∃ k : ℤ, eval ![(z.1 : ℝ), (z.2 : ℝ)] f = (k : ℝ)) :
    (∀ m : Fin 2 →₀ ℕ, ∃ k : ℤ, 2 * f.coeff m = (k : ℝ)) ∧
      (∃ k₀ : ℤ, f.coeff mon00 = (k₀ : ℝ)) ∧
      (∃ k₁₁ : ℤ, f.coeff mon11 = (k₁₁ : ℝ)) := by
  rcases hint (0, 0) (by simp) with ⟨v00, hv00⟩
  rcases hint (1, 0) (by simp; positivity) with ⟨v10, hv10⟩
  rcases hint (2, 0) (by simp; positivity) with ⟨v20, hv20⟩
  let x₀ : ℕ := Nat.ceil (2 / α) + 1
  have hx₀_ge : (2 : ℝ) ≤ α * (x₀ : ℝ) := by
    have hceil : 2 / α ≤ (Nat.ceil (2 / α) : ℝ) := Nat.le_ceil (2 / α)
    have hlt : 2 / α ≤ (x₀ : ℝ) := by
      dsimp [x₀]
      push_cast
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlt (le_of_lt hα)
    have hcancel : α * (2 / α) = 2 := mul_div_cancel₀ 2 (ne_of_gt hα)
    linarith
  have hx₀_succ_ge : (1 : ℝ) ≤ α * ((x₀ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  rcases hint (x₀, 0) (by simp; positivity) with ⟨wx0, hwx0⟩
  rcases hint (x₀, 1) (by simpa using (by linarith : (1 : ℝ) ≤ α * (x₀ : ℝ))) with ⟨wx1, hwx1⟩
  rcases hint (x₀, 2) (by simpa using hx₀_ge) with ⟨wx2, hwx2⟩
  rcases hint (x₀ + 1, 0) (by simp; positivity) with ⟨ws0, hws0⟩
  rcases hint (x₀ + 1, 1) (by simpa using hx₀_succ_ge) with ⟨ws1, hws1⟩
  rw [eval_quadratic_fin2 f hdeg] at hv00 hv10 hv20 hwx0 hwx1 hwx2 hws0 hws1
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hv00 hv10 hv20 hwx0 hwx1 hwx2
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_add] at hws0 hws1
  have hg : f.coeff mon00 = (v00 : ℝ) := by linarith
  have h2a : 2 * f.coeff mon20 = ((v20 - 2 * v10 + v00 : ℤ) : ℝ) := by
    push_cast; linarith
  have h2d : 2 * f.coeff mon10 = ((2 * (v10 - v00) - (v20 - 2 * v10 + v00) : ℤ) : ℝ) := by
    push_cast; linarith
  have h2c : 2 * f.coeff mon02 = ((wx2 - 2 * wx1 + wx0 : ℤ) : ℝ) := by
    push_cast; linarith
  have hb : f.coeff mon11 = (((ws1 - ws0) - (wx1 - wx0) : ℤ) : ℝ) := by
    push_cast; linarith
  let bInt : ℤ := (ws1 - ws0) - (wx1 - wx0)
  let cInt : ℤ := wx2 - 2 * wx1 + wx0
  let eInt : ℤ := 2 * (wx1 - wx0) - 2 * bInt * (x₀ : ℤ) - cInt
  have h2e : 2 * f.coeff mon01 = (eInt : ℝ) := by
    dsimp [eInt, bInt, cInt]
    push_cast
    nlinarith
  refine ⟨?_, ⟨v00, hg⟩, ⟨(ws1 - ws0) - (wx1 - wx0), hb⟩⟩
  intro m
  by_cases hm_deg : m 0 + m 1 ≤ 2
  · rcases finsupp_fin2_deg_le_two_cases m hm_deg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2 * v00, by push_cast; linarith⟩
    · exact ⟨_, h2d⟩
    · exact ⟨eInt, h2e⟩
    · exact ⟨_, h2a⟩
    · exact ⟨2 * ((ws1 - ws0) - (wx1 - wx0)), by push_cast; linarith⟩
    · exact ⟨_, h2c⟩
  · have hnot : m ∉ f.support := by
      intro hmem
      have hle : m 0 + m 1 ≤ 2 := by
        rw [← finsupp_sum_fin2 m]
        exact (MvPolynomial.le_totalDegree hmem).trans hdeg
      exact hm_deg hle
    exact ⟨0, by simp [MvPolynomial.notMem_support_iff.mp hnot]⟩

/-- Every degree-`≤ 2` polynomial bijecting `{z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1}` (`0 < α`) onto
`Set.range (Nat.cast : ℕ → ℝ)` has all rational coefficients. -/
theorem sector_quadratic_coeffs_rat {α : ℝ} (hα : 0 < α)
    {f : MvPolynomial (Fin 2) ℝ} (hdeg : f.totalDegree ≤ 2)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ))) :
    ∀ m : Fin 2 →₀ ℕ, ∃ q : ℚ, f.coeff m = (q : ℝ) := by
  have hint : ∀ z : ℕ × ℕ, (z.2 : ℝ) ≤ α * z.1 →
      ∃ k : ℤ, eval ![(z.1 : ℝ), (z.2 : ℝ)] f = (k : ℝ) := by
    intro z hz
    rcases hbij.mapsTo hz with ⟨n, hn⟩
    exact ⟨(n : ℤ), by simpa using hn.symm⟩
  have h2 := (sector_quadratic_two_mul_coeffs_int hα hdeg hint).1
  intro m
  rcases h2 m with ⟨k, hk⟩
  refine ⟨(k : ℚ) / 2, ?_⟩
  push_cast
  linarith

/-! ## Section 2: Lew–Rosenberg rational sector family `α = u ^ 2 / (u + 1)` (`u ≥ 1`) -/

/-- Explicit Lew–Rosenberg quadratic polynomial `(1/2)(u X₀ - X₁)(u X₀ - X₁ - 1) + X₀`
realizing `SectorPacking` on the rational sector of slope `α = u ^ 2 / (u + 1)`. -/
def lewRosenbergPoly (u : ℕ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (1 / 2 : ℝ) *
    ((MvPolynomial.C (u : ℝ) * MvPolynomial.X 0 - MvPolynomial.X 1) *
      (MvPolynomial.C (u : ℝ) * MvPolynomial.X 0 - MvPolynomial.X 1 - 1)) +
    MvPolynomial.X 0

lemma lewRosenbergPoly_totalDegree (u : ℕ) : (lewRosenbergPoly u).totalDegree = 2 := by
  have hlin1 : (MvPolynomial.C (u : ℝ) * MvPolynomial.X (0 : Fin 2) -
      MvPolynomial.X (1 : Fin 2)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · simp
  have hlin2 : (MvPolynomial.C (u : ℝ) * MvPolynomial.X (0 : Fin 2) -
      MvPolynomial.X (1 : Fin 2) - 1).totalDegree ≤ 1 := by
    change (MvPolynomial.C (u : ℝ) * MvPolynomial.X (0 : Fin 2) -
      MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (1 : ℝ)).totalDegree ≤ 1
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hlin1 ?_)
    rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le 1
  have hle : (lewRosenbergPoly u).totalDegree ≤ 2 := by
    dsimp [lewRosenbergPoly]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hlin1 hlin2)
  have hnot_le_one : ¬ (lewRosenbergPoly u).totalDegree ≤ 1 := by
    intro hle1
    have h0 := eval_quadratic_fin2 (lewRosenbergPoly u) hle 0 0
    have h1 := eval_quadratic_fin2 (lewRosenbergPoly u) hle 0 1
    have h2 := eval_quadratic_fin2 (lewRosenbergPoly u) hle 0 2
    have hm02_zero : (lewRosenbergPoly u).coeff mon02 = 0 := by
      by_contra hne
      have hmem : mon02 ∈ (lewRosenbergPoly u).support := MvPolynomial.mem_support_iff.mpr hne
      have hdeg02 : 2 ≤ (lewRosenbergPoly u).totalDegree := by
        have := MvPolynomial.le_totalDegree hmem
        simpa [mon02] using this
      omega
    rw [hm02_zero] at h0 h1 h2
    have he0 : eval ![0, 0] (lewRosenbergPoly u) = 0 := by simp [lewRosenbergPoly]
    have he1 : eval ![0, 1] (lewRosenbergPoly u) = 1 := by
      simp [lewRosenbergPoly]
      norm_num
    have he2 : eval ![0, 2] (lewRosenbergPoly u) = 3 := by
      simp [lewRosenbergPoly]
      norm_num
    linarith
  omega

/-- Exact natural-number evaluation of `lewRosenbergPoly u` on `{z : ℕ × ℕ | (u + 1) * z.2 ≤ u^2 * z.1}`. -/
def lewRosenbergNat (u x y : ℕ) : ℕ :=
  let w := u * x - y
  w * (w - 1) / 2 + x

private lemma even_mul_pred (w : ℕ) : 2 ∣ w * (w - 1) := by
  rcases w with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma tri_succ_eq (w : ℕ) : w * (w - 1) / 2 + w = (w + 1) * w / 2 := by
  rcases even_mul_pred w with ⟨k, hk⟩
  have h2 : (w + 1) * w = 2 * (k + w) := by
    rcases w with _ | m
    · simp at hk ⊢; omega
    · simp only [Nat.add_sub_cancel] at hk
      nlinarith
  rw [hk, h2, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_div_right _ (by decide : 0 < 2)]

private lemma lewRosenberg_sector_iff {u x y : ℕ} (_hu : 1 ≤ u) :
    ((y : ℝ) ≤ ((u : ℝ) ^ 2 / ((u : ℝ) + 1)) * (x : ℝ)) ↔
      (u + 1) * y ≤ u ^ 2 * x := by
  have hu1_pos : (0 : ℝ) < (u : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hu1_pos, mul_comm (y : ℝ)]
  exact_mod_cast Iff.rfl

private lemma lewRosenbergNat_cast_eq {u x y : ℕ} (hsec : (u + 1) * y ≤ u ^ 2 * x) :
    ((lewRosenbergNat u x y : ℕ) : ℝ) = eval ![(x : ℝ), (y : ℝ)] (lewRosenbergPoly u) := by
  have hy_le : y ≤ u * x := by nlinarith
  set w : ℕ := u * x - y
  have hw_cast : (w : ℝ) = (u : ℝ) * (x : ℝ) - (y : ℝ) := by
    dsimp [w]
    rw [Nat.cast_sub hy_le, Nat.cast_mul]
  rcases even_mul_pred w with ⟨k, hk⟩
  have hdiv : ((w * (w - 1) / 2 : ℕ) : ℝ) = (w : ℝ) * ((w : ℝ) - 1) / 2 := by
    rw [hk, Nat.mul_div_right _ (by decide : 0 < 2)]
    rcases w with _ | m
    · simp at hk ⊢
      exact hk
    · simp only [Nat.add_sub_cancel] at hk
      have hcast : (((m + 1) * m : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by exact_mod_cast hk
      push_cast at hcast ⊢
      linarith
  dsimp [lewRosenbergNat, lewRosenbergPoly]
  rw [Nat.cast_add, show u * x - y = w from rfl, hdiv, hw_cast]
  simp only [map_add, map_mul, map_sub, map_one, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private def xMinLR (u w : ℕ) : ℕ :=
  match w with
  | 0 => 0
  | m + 1 => m / u + 1

private def xMaxLR (u w : ℕ) : ℕ := w + w / u

private lemma xMinLR_le_xMaxLR {u : ℕ} (_hu : 1 ≤ u) (w : ℕ) : xMinLR u w ≤ xMaxLR u w := by
  rcases w with _ | m
  · simp [xMinLR, xMaxLR]
  · simp only [xMinLR, xMaxLR]
    have hle : m / u ≤ (m + 1) / u := Nat.div_le_div_right (Nat.le_succ m)
    omega

private lemma fiber_bounds_iff {u w x : ℕ} (hu : 1 ≤ u) :
    (w ≤ u * x ∧ u * x ≤ (u + 1) * w) ↔ (xMinLR u w ≤ x ∧ x ≤ xMaxLR u w) := by
  constructor
  · rintro ⟨hL, hR⟩
    refine ⟨?_, ?_⟩
    · rcases w with _ | m
      · simp [xMinLR]
      · simp only [xMinLR]
        have hdiv : m < u * x := by omega
        have hq : m / u < x := by
          rw [Nat.div_lt_iff_lt_mul (by omega : 0 < u), Nat.mul_comm]
          exact hdiv
        omega
    · simp only [xMaxLR]
      have h1 : u * x ≤ u * w + w := by
        have : (u + 1) * w = u * w + w := by ring
        omega
      have hdiv_eq : w = u * (w / u) + w % u := (Nat.div_add_mod w u).symm
      have hmod : w % u < u := Nat.mod_lt w (by omega)
      have hlt : u * x < u * (w + w / u + 1) := by
        calc
          u * x ≤ u * w + w := h1
          _ = u * w + (u * (w / u) + w % u) := by rw [← hdiv_eq]
          _ < u * w + (u * (w / u) + u) := by omega
          _ = u * (w + w / u + 1) := by ring
      have hlt_x : x < w + w / u + 1 := (Nat.mul_lt_mul_left (by omega : 0 < u)).mp hlt
      omega
  · rintro ⟨hL, hR⟩
    refine ⟨?_, ?_⟩
    · rcases w with _ | m
      · simp
      · simp only [xMinLR] at hL
        have hm_div : m = u * (m / u) + m % u := (Nat.div_add_mod m u).symm
        have hm_mod : m % u < u := Nat.mod_lt m (by omega)
        have hmul : u * (m / u + 1) ≤ u * x := Nat.mul_le_mul_left u hL
        nlinarith
    · simp only [xMaxLR] at hR
      have hmul : u * x ≤ u * (w + w / u) := Nat.mul_le_mul_left u hR
      have hrhs : u * (w + w / u) ≤ (u + 1) * w := by
        have hle_w : u * (w / u) ≤ w := Nat.mul_div_le w u
        nlinarith
      exact hmul.trans hrhs

private def fiberBase (u w : ℕ) : ℕ := w * (w - 1) / 2 + xMinLR u w
private def fiberTop (u w : ℕ) : ℕ := w * (w - 1) / 2 + xMaxLR u w

private lemma fiberTop_succ_eq_next_fiberBase (u w : ℕ) :
    fiberTop u w + 1 = fiberBase u (w + 1) := by
  dsimp [fiberTop, fiberBase, xMaxLR, xMinLR]
  have htri := tri_succ_eq w
  omega

private lemma fiberBase_strictMono {u : ℕ} (hu : 1 ≤ u) : StrictMono (fiberBase u) := by
  refine strictMono_nat_of_lt_succ ?_
  intro w
  have hle : fiberBase u w ≤ fiberTop u w :=
    Nat.add_le_add_left (xMinLR_le_xMaxLR hu w) _
  have hstep := fiberTop_succ_eq_next_fiberBase u w
  omega

private lemma exists_fiber_covering {u : ℕ} (hu : 1 ≤ u) (n : ℕ) :
    ∃ w : ℕ, fiberBase u w ≤ n ∧ n ≤ fiberTop u w := by
  induction n with
  | zero =>
    exact ⟨0, by simp [fiberBase, xMinLR], by simp [fiberTop, xMaxLR]⟩
  | succ n ih =>
    rcases ih with ⟨w, hL, hR⟩
    by_cases hlt : n < fiberTop u w
    · exact ⟨w, by omega, by omega⟩
    · have hEq : n = fiberTop u w := by omega
      refine ⟨w + 1, ?_, ?_⟩
      · rw [hEq, fiberTop_succ_eq_next_fiberBase]
      · rw [hEq, fiberTop_succ_eq_next_fiberBase]
        exact Nat.add_le_add_left (xMinLR_le_xMaxLR hu (w + 1)) _

/-- **Constructive Realization of `SectorPacking` on the Infinite Rational Family
`α = u ^ 2 / (u + 1)` (`u ≥ 1`)**:
For every `u ≥ 1`, `lewRosenbergPoly u` has total degree `2` and bijects
`{z : ℕ × ℕ | (z.2 : ℝ) ≤ (u ^ 2 / (u + 1) : ℝ) * z.1}` onto `Set.range (Nat.cast : ℕ → ℝ)`. -/
theorem sectorPacking_lewRosenberg_family {u : ℕ} (hu : 1 ≤ u) :
    0 < ((u : ℝ) ^ 2 / ((u : ℝ) + 1)) ∧
    Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] (lewRosenbergPoly u))
      {z | (z.2 : ℝ) ≤ ((u : ℝ) ^ 2 / ((u : ℝ) + 1)) * z.1}
      (Set.range (Nat.cast : ℕ → ℝ)) ∧
    (lewRosenbergPoly u).totalDegree = 2 ∧
    ¬ Irrational ((u : ℝ) ^ 2 / ((u : ℝ) + 1)) := by
  have hα_pos : 0 < ((u : ℝ) ^ 2 / ((u : ℝ) + 1)) := by
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
    positivity
  have hnot_irr : ¬ Irrational ((u : ℝ) ^ 2 / ((u : ℝ) + 1)) := by
    intro hirr
    refine hirr ⟨(u : ℚ) ^ 2 / ((u : ℚ) + 1), ?_⟩
    push_cast
    rfl
  refine ⟨hα_pos, ⟨?_, ?_, ?_⟩, lewRosenbergPoly_totalDegree u, hnot_irr⟩
  · intro z hz
    have hnat : (u + 1) * z.2 ≤ u ^ 2 * z.1 := (lewRosenberg_sector_iff hu).mp hz
    exact ⟨lewRosenbergNat u z.1 z.2, lewRosenbergNat_cast_eq hnat⟩
  · intro z₁ hz₁ z₂ hz₂ hEq
    dsimp only at hEq
    have hsec₁ : (u + 1) * z₁.2 ≤ u ^ 2 * z₁.1 := (lewRosenberg_sector_iff hu).mp hz₁
    have hsec₂ : (u + 1) * z₂.2 ≤ u ^ 2 * z₂.1 := (lewRosenberg_sector_iff hu).mp hz₂
    rw [← lewRosenbergNat_cast_eq hsec₁, ← lewRosenbergNat_cast_eq hsec₂] at hEq
    have hNatEq : lewRosenbergNat u z₁.1 z₁.2 = lewRosenbergNat u z₂.1 z₂.2 := by
      exact_mod_cast hEq
    have hy₁_le : z₁.2 ≤ u * z₁.1 := by nlinarith
    have hy₂_le : z₂.2 ≤ u * z₂.1 := by nlinarith
    set w₁ : ℕ := u * z₁.1 - z₁.2
    set w₂ : ℕ := u * z₂.1 - z₂.2
    have hw₁_add : w₁ + z₁.2 = u * z₁.1 := Nat.sub_add_cancel hy₁_le
    have hw₂_add : w₂ + z₂.2 = u * z₂.1 := Nat.sub_add_cancel hy₂_le
    have hfb₁ : xMinLR u w₁ ≤ z₁.1 ∧ z₁.1 ≤ xMaxLR u w₁ :=
      (fiber_bounds_iff hu).mp ⟨by omega, by nlinarith⟩
    have hfb₂ : xMinLR u w₂ ≤ z₂.1 ∧ z₂.1 ≤ xMaxLR u w₂ :=
      (fiber_bounds_iff hu).mp ⟨by omega, by nlinarith⟩
    have hval₁_L : fiberBase u w₁ ≤ lewRosenbergNat u z₁.1 z₁.2 :=
      Nat.add_le_add_left hfb₁.1 _
    have hval₁_R : lewRosenbergNat u z₁.1 z₁.2 ≤ fiberTop u w₁ :=
      Nat.add_le_add_left hfb₁.2 _
    have hval₂_L : fiberBase u w₂ ≤ lewRosenbergNat u z₂.1 z₂.2 :=
      Nat.add_le_add_left hfb₂.1 _
    have hval₂_R : lewRosenbergNat u z₂.1 z₂.2 ≤ fiberTop u w₂ :=
      Nat.add_le_add_left hfb₂.2 _
    have hw_eq : w₁ = w₂ := by
      rcases lt_trichotomy w₁ w₂ with hlt | hEqW | hgt
      · have hle_succ : w₁ + 1 ≤ w₂ := hlt
        have hbase_le : fiberBase u (w₁ + 1) ≤ fiberBase u w₂ :=
          (fiberBase_strictMono hu).monotone hle_succ
        have htop := fiberTop_succ_eq_next_fiberBase u w₁
        omega
      · exact hEqW
      · have hle_succ : w₂ + 1 ≤ w₁ := hgt
        have hbase_le : fiberBase u (w₂ + 1) ≤ fiberBase u w₁ :=
          (fiberBase_strictMono hu).monotone hle_succ
        have htop := fiberTop_succ_eq_next_fiberBase u w₂
        omega
    have hx_eq : z₁.1 = z₂.1 := by
      dsimp [lewRosenbergNat] at hNatEq
      change w₁ * (w₁ - 1) / 2 + z₁.1 = w₂ * (w₂ - 1) / 2 + z₂.1 at hNatEq
      rw [hw_eq] at hNatEq
      omega
    have hy_eq : z₁.2 = z₂.2 := by
      rw [hw_eq, hx_eq] at hw₁_add
      omega
    exact Prod.ext hx_eq hy_eq
  · rintro _ ⟨n, rfl⟩
    rcases exists_fiber_covering hu n with ⟨w, hL, hR⟩
    let x : ℕ := n - w * (w - 1) / 2
    have hbase_le : w * (w - 1) / 2 ≤ fiberBase u w := Nat.le_add_right _ _
    have hx_add : w * (w - 1) / 2 + x = n := Nat.add_sub_of_le (hbase_le.trans hL)
    have hx_min : xMinLR u w ≤ x := by
      dsimp [fiberBase] at hL
      omega
    have hx_max : x ≤ xMaxLR u w := by
      dsimp [fiberTop] at hR
      omega
    have hux : w ≤ u * x ∧ u * x ≤ (u + 1) * w := (fiber_bounds_iff hu).mpr ⟨hx_min, hx_max⟩
    let y : ℕ := u * x - w
    have hy_add : y + w = u * x := Nat.sub_add_cancel hux.1
    have hsec : (u + 1) * y ≤ u ^ 2 * x := by nlinarith
    refine ⟨(x, y), (lewRosenberg_sector_iff hu).mpr hsec, ?_⟩
    dsimp only
    rw [← lewRosenbergNat_cast_eq hsec]
    have hw_recover : u * x - y = w := by omega
    have hval : lewRosenbergNat u x y = n := by
      dsimp [lewRosenbergNat]
      rw [hw_recover, hx_add]
    rw [hval]

/-- For every `2 ≤ u`, the rational slope `(u : ℝ) ^ 2 / ((u : ℝ) + 1)` (`4/3, 9/4, 16/5, ...`) is
neither an integer nor the reciprocal `1 / (m : ℝ)` of any natural number `m : ℕ`. -/
theorem not_int_and_not_inv_nat_of_two_le {u : ℕ} (hu : 2 ≤ u) :
    (∀ k : ℤ, ((u : ℝ) ^ 2 / ((u : ℝ) + 1)) ≠ (k : ℝ)) ∧
    (∀ m : ℕ, ((u : ℝ) ^ 2 / ((u : ℝ) + 1)) ≠ 1 / (m : ℝ)) := by
  have hu_real : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hden_pos : (0 : ℝ) < (u : ℝ) + 1 := by linarith
  constructor
  · intro k hk
    have hL : ((u : ℤ) - 1 : ℝ) < (u : ℝ) ^ 2 / ((u : ℝ) + 1) := by
      rw [lt_div_iff₀ hden_pos]
      push_cast
      nlinarith
    have hR : (u : ℝ) ^ 2 / ((u : ℝ) + 1) < ((u : ℤ) : ℝ) := by
      rw [div_lt_iff₀ hden_pos]
      push_cast
      nlinarith
    rw [hk] at hL hR
    have hkL : (u : ℤ) - 1 < k := by exact_mod_cast hL
    have hkR : k < (u : ℤ) := by exact_mod_cast hR
    omega
  · intro m hm
    have hgt1 : (1 : ℝ) < (u : ℝ) ^ 2 / ((u : ℝ) + 1) := by
      rw [one_lt_div hden_pos]
      nlinarith
    have hle1 : 1 / (m : ℝ) ≤ 1 := by
      rcases m with _ | m'
      · simp
      · refine div_le_one_of_le₀ ?_ (by positivity)
        have : (1 : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m'
        exact this
    linarith

/-! ## Section 3: Split-hyperbolic non-injectivity barrier on arbitrary positive sectors -/

/-- Split hyperbolic quadratic `a * X₀ * (u * X₀ + X₁) + c`. -/
def splitHyperbolicPoly (u : ℕ) (a c : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C a * MvPolynomial.X 0 *
    (MvPolynomial.C (u : ℝ) * MvPolynomial.X 0 + MvPolynomial.X 1) +
    MvPolynomial.C c

/-- **Split-Hyperbolic Non-Injectivity Obstruction**:
For every positive slope `0 < α`, `1 ≤ u`, `a ≠ 0`, and `c : ℝ`, `splitHyperbolicPoly u a c`
admits arbitrarily large distinct collisions `(x₁, y₁) ≠ (x₂, y₂)` inside
`{z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1}` and hence fails `Set.InjOn` on the sector. -/
theorem not_injOn_sector_of_split_hyperbolic {α : ℝ} (hα : 0 < α)
    {u : ℕ} (_hu : 1 ≤ u) {a : ℝ} (_ha : a ≠ 0) (c : ℝ) :
    (∀ M : ℕ, ∃ z₁ z₂ : ℕ × ℕ,
      M ≤ z₁.1 ∧ M ≤ z₂.1 ∧
      (z₁.2 : ℝ) ≤ α * z₁.1 ∧ (z₂.2 : ℝ) ≤ α * z₂.1 ∧
      z₁ ≠ z₂ ∧
      eval ![(z₁.1 : ℝ), (z₁.2 : ℝ)] (splitHyperbolicPoly u a c) =
        eval ![(z₂.1 : ℝ), (z₂.2 : ℝ)] (splitHyperbolicPoly u a c)) ∧
    ¬ Set.InjOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ), (z.2 : ℝ)] (splitHyperbolicPoly u a c))
      {z | (z.2 : ℝ) ≤ α * z.1} := by
  have hColl : ∀ M : ℕ, ∃ z₁ z₂ : ℕ × ℕ,
      M ≤ z₁.1 ∧ M ≤ z₂.1 ∧
      (z₁.2 : ℝ) ≤ α * z₁.1 ∧ (z₂.2 : ℝ) ≤ α * z₂.1 ∧
      z₁ ≠ z₂ ∧
      eval ![(z₁.1 : ℝ), (z₁.2 : ℝ)] (splitHyperbolicPoly u a c) =
        eval ![(z₂.1 : ℝ), (z₂.2 : ℝ)] (splitHyperbolicPoly u a c) := by
    intro M
    let k : ℕ := max (max M 1) (Nat.ceil (2 / α))
    have hk_ge_M : M ≤ k := (le_max_left M 1).trans (le_max_left _ _)
    have hk_pos : 1 ≤ k := (le_max_right M 1).trans (le_max_left _ _)
    have h2_le_αk : (2 : ℝ) ≤ α * (k : ℝ) := by
      have hceil : 2 / α ≤ (Nat.ceil (2 / α) : ℝ) := Nat.le_ceil (2 / α)
      have hk_ceil : (Nat.ceil (2 / α) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (le_max_right (max M 1) (Nat.ceil (2 / α)))
      have hmul := mul_le_mul_of_nonneg_left (hceil.trans hk_ceil) (le_of_lt hα)
      have hcancel : α * (2 / α) = 2 := mul_div_cancel₀ 2 (ne_of_gt hα)
      linarith
    let z₁ : ℕ × ℕ := (k * (u * k + 1), 2 * (u * k + 1))
    let z₂ : ℕ × ℕ := (k * (u * k + 2), 1)
    have hz₁_M : M ≤ z₁.1 := by
      have hpos1 : 1 ≤ u * k + 1 := Nat.succ_pos _
      exact hk_ge_M.trans (Nat.le_mul_of_pos_right k hpos1)
    have hz₂_M : M ≤ z₂.1 := by
      have hpos2 : 1 ≤ u * k + 2 := Nat.succ_pos _
      exact hk_ge_M.trans (Nat.le_mul_of_pos_right k hpos2)
    have hz₁_sec : (z₁.2 : ℝ) ≤ α * (z₁.1 : ℝ) := by
      dsimp [z₁]
      push_cast
      have huk1_pos : (0 : ℝ) ≤ (u : ℝ) * (k : ℝ) + 1 := by positivity
      have hmul := mul_le_mul_of_nonneg_right h2_le_αk huk1_pos
      linarith
    have hz₂_sec : (z₂.2 : ℝ) ≤ α * (z₂.1 : ℝ) := by
      dsimp [z₂]
      push_cast
      have huk_nonneg : (0 : ℝ) ≤ (u : ℝ) * (k : ℝ) := by positivity
      have huk2_ge : (1 : ℝ) ≤ (u : ℝ) * (k : ℝ) + 2 := by linarith
      have hmul : α * (k : ℝ) * 1 ≤ α * (k : ℝ) * ((u : ℝ) * (k : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left huk2_ge (by positivity)
      linarith
    have hne : z₁ ≠ z₂ := by
      intro hEq
      have hxEq : k * (u * k + 1) = k * (u * k + 2) := congr_arg Prod.fst hEq
      have : k = 0 := by nlinarith
      omega
    have heval : eval ![(z₁.1 : ℝ), (z₁.2 : ℝ)] (splitHyperbolicPoly u a c) =
        eval ![(z₂.1 : ℝ), (z₂.2 : ℝ)] (splitHyperbolicPoly u a c) := by
      dsimp [z₁, z₂, splitHyperbolicPoly]
      simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      ring
    exact ⟨z₁, z₂, hz₁_M, hz₂_M, hz₁_sec, hz₂_sec, hne, heval⟩
  refine ⟨hColl, ?_⟩
  intro hinj
  rcases hColl 1 with ⟨z₁, z₂, -, -, hz₁, hz₂, hne, heval⟩
  exact hne (hinj hz₁ hz₂ heval)

/-! ## Section 4: Unconditional `LandauFew` for univariate-polynomial compositions of degree `≥ 2` -/

private lemma poly_eval_rat_cast_real (P : Polynomial ℚ) (m : ℤ) :
    ((P.eval (m : ℚ) : ℚ) : ℝ) =
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℝ) * (m : ℝ) ^ i := by
  rw [Polynomial.eval_eq_sum_range]
  push_cast
  rfl

private lemma sqrt_le_div_sqrt_log {N : ℝ} (hN : 2 ≤ N) :
    Real.sqrt N ≤ N / Real.sqrt (Real.log N) := by
  have hN_pos : 0 < N := by linarith
  have hlog_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hsqrt_log_pos : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.mpr hlog_pos
  rw [le_div_iff₀ hsqrt_log_pos]
  have hlog_le : Real.log N ≤ N := (Real.log_le_sub_one_of_pos hN_pos).trans (by linarith)
  calc
    Real.sqrt N * Real.sqrt (Real.log N) ≤ Real.sqrt N * Real.sqrt N :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_le) (Real.sqrt_nonneg N)
    _ = N := Real.mul_self_sqrt (le_of_lt hN_pos)

/-- **Unconditional `LandauFew` for Degree-`≥ 2` Univariate Compositions**:
For every binary integer polynomial `h : MvPolynomial (Fin 2) ℤ` and every univariate rational
polynomial `P : Polynomial ℚ` with `2 ≤ P.natDegree`, the composed binary polynomial
`Polynomial.aeval (MvPolynomial.map (Int.castRingHom ℚ) h) P` unconditionally satisfies
`LandauFew` (with `#T ≤ C * √N ≤ C * N / √(log N)` for all `N ≥ 2`). -/
theorem landauFew_of_aeval_degree_ge_two (h : MvPolynomial (Fin 2) ℤ)
    (P : Polynomial ℚ) (hP : 2 ≤ P.natDegree) :
    LandauFew (Polynomial.aeval (MvPolynomial.map (Int.castRingHom ℚ) h) P) := by
  set d : ℕ := P.natDegree
  have hP_ne : P ≠ 0 := by
    intro h0
    have : d = 0 := by simp [d, h0]
    omega
  set cd : ℝ := |(P.leadingCoeff : ℝ)|
  have hcd_pos : 0 < cd := abs_pos.mpr (by exact_mod_cast Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
  set Slow : ℝ := ∑ i ∈ Finset.range d, |(P.coeff i : ℝ)|
  have hSlow_nonneg : 0 ≤ Slow := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set M₀ : ℝ := max 1 (2 * Slow / cd)
  have hM₀_ge_one : 1 ≤ M₀ := le_max_left _ _
  set K : ℝ := M₀ + Real.sqrt (2 / cd)
  have hK_pos : 0 < K := by
    have : 0 ≤ Real.sqrt (2 / cd) := Real.sqrt_nonneg _
    linarith
  refine ⟨2 * K + 1, ?_⟩
  intro N hN T hT
  have hsqrtN_ge_one : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hLower : ∀ m : ℤ, M₀ < |(m : ℝ)| →
      (cd / 2) * (m : ℝ) ^ 2 ≤ |((P.eval (m : ℚ) : ℚ) : ℝ)| := by
    intro m hm
    have hm_ge_one : 1 ≤ |(m : ℝ)| := hM₀_ge_one.trans (le_of_lt hm)
    have hsplit : ((P.eval (m : ℚ) : ℚ) : ℝ) =
        (P.coeff d : ℝ) * (m : ℝ) ^ d + ∑ i ∈ Finset.range d, (P.coeff i : ℝ) * (m : ℝ) ^ i := by
      rw [poly_eval_rat_cast_real, Finset.sum_range_succ, add_comm]
    have htail : |∑ i ∈ Finset.range d, (P.coeff i : ℝ) * (m : ℝ) ^ i| ≤
        Slow * |(m : ℝ)| ^ (d - 1) := by
      calc
        |∑ i ∈ Finset.range d, (P.coeff i : ℝ) * (m : ℝ) ^ i| ≤
            ∑ i ∈ Finset.range d, |(P.coeff i : ℝ) * (m : ℝ) ^ i| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range d, |(P.coeff i : ℝ)| * |(m : ℝ)| ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_pow]
        _ ≤ ∑ i ∈ Finset.range d, |(P.coeff i : ℝ)| * |(m : ℝ)| ^ (d - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_le : i ≤ d - 1 := by
            have := Finset.mem_range.mp hi
            omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm_ge_one hi_le) (abs_nonneg _)
        _ = Slow * |(m : ℝ)| ^ (d - 1) := by rw [← Finset.sum_mul]
    have hSlow_le : Slow ≤ (cd / 2) * |(m : ℝ)| := by
      have hdiv_lt : 2 * Slow / cd < |(m : ℝ)| := lt_of_le_of_lt (le_max_right _ _) hm
      have hmul := (div_lt_iff₀ hcd_pos).mp hdiv_lt
      linarith
    have htail_le_half : Slow * |(m : ℝ)| ^ (d - 1) ≤ (cd / 2) * |(m : ℝ)| ^ d := by
      have hd_eq : 1 + (d - 1) = d := by omega
      calc
        Slow * |(m : ℝ)| ^ (d - 1) ≤ ((cd / 2) * |(m : ℝ)|) * |(m : ℝ)| ^ (d - 1) :=
          mul_le_mul_of_nonneg_right hSlow_le (by positivity)
        _ = (cd / 2) * (|(m : ℝ)| ^ 1 * |(m : ℝ)| ^ (d - 1)) := by ring
        _ = (cd / 2) * |(m : ℝ)| ^ d := by rw [← pow_add, hd_eq]
    have hlead : |(P.coeff d : ℝ) * (m : ℝ) ^ d| = cd * |(m : ℝ)| ^ d := by
      rw [abs_mul, abs_pow]
      rfl
    have hrev : |(P.coeff d : ℝ) * (m : ℝ) ^ d| -
        |∑ i ∈ Finset.range d, (P.coeff i : ℝ) * (m : ℝ) ^ i| ≤
        |((P.eval (m : ℚ) : ℚ) : ℝ)| := by
      rw [hsplit]
      have htri := abs_add_le
        ((P.coeff d : ℝ) * (m : ℝ) ^ d + ∑ i ∈ Finset.range d, (P.coeff i : ℝ) * (m : ℝ) ^ i)
        (-(∑ i ∈ Finset.range d, (P.coeff i : ℝ) * (m : ℝ) ^ i))
      simp only [add_neg_cancel_right, abs_neg] at htri
      linarith
    have hdeg_pow : (m : ℝ) ^ 2 ≤ |(m : ℝ)| ^ d := by
      rw [← sq_abs]
      exact pow_le_pow_right₀ hm_ge_one hP
    have hmain : (cd / 2) * |(m : ℝ)| ^ d ≤ |((P.eval (m : ℚ) : ℚ) : ℝ)| := by
      rw [hlead] at hrev
      linarith
    exact (mul_le_mul_of_nonneg_left hdeg_pow (by positivity)).trans hmain
  have hBoundM : ∀ m : ℤ, |((P.eval (m : ℚ) : ℚ) : ℝ)| ≤ N →
      |(m : ℝ)| ≤ K * Real.sqrt N := by
    intro m hmN
    by_cases hle : |(m : ℝ)| ≤ M₀
    · calc
        |(m : ℝ)| ≤ M₀ * 1 := by linarith
        _ ≤ M₀ * Real.sqrt N := mul_le_mul_of_nonneg_left hsqrtN_ge_one (by positivity)
        _ ≤ K * Real.sqrt N := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg N)
          dsimp [K]
          have : 0 ≤ Real.sqrt (2 / cd) := Real.sqrt_nonneg _
          linarith
    · push Not at hle
      have hsq : (cd / 2) * (m : ℝ) ^ 2 ≤ N := (hLower m hle).trans hmN
      have hsq2 : |(m : ℝ)| ^ 2 ≤ (2 / cd) * N := by
        rw [sq_abs]
        have hpos2 : 0 < cd / 2 := by positivity
        have h1 : (m : ℝ) ^ 2 ≤ N / (cd / 2) := (le_div_iff₀ hpos2).mpr (by linarith)
        have h2 : N / (cd / 2) = (2 / cd) * N := by field_simp
        linarith
      have habs_le : |(m : ℝ)| ≤ Real.sqrt ((2 / cd) * N) := by
        rw [← Real.sqrt_sq (abs_nonneg (m : ℝ))]
        exact Real.sqrt_le_sqrt hsq2
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 / cd)] at habs_le
      calc
        |(m : ℝ)| ≤ Real.sqrt (2 / cd) * Real.sqrt N := habs_le
        _ ≤ K * Real.sqrt N := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg N)
          dsimp [K]
          linarith
  let BN : ℕ := Nat.floor (K * Real.sqrt N)
  let I : Finset ℤ := Finset.Icc (-(BN : ℤ)) (BN : ℤ)
  have hSub : T ⊆ I.image (fun m : ℤ => P.eval (m : ℚ)) := by
    intro r hr
    rcases hT r hr with ⟨⟨z, rfl⟩, hrN⟩
    let m : ℤ := MvPolynomial.eval ![z.1, z.2] h
    have heval_eq : integerEvaluation
        (Polynomial.aeval (MvPolynomial.map (Int.castRingHom ℚ) h) P) z = P.eval (m : ℚ) := by
      dsimp [integerEvaluation, evaluation, m]
      have hmap : MvPolynomial.eval ![(z.1 : ℚ), (z.2 : ℚ)]
          (MvPolynomial.map (Int.castRingHom ℚ) h) =
          ((MvPolynomial.eval ![z.1, z.2] h : ℤ) : ℚ) := by
        refine MvPolynomial.induction_on
          (motive := fun q : MvPolynomial (Fin 2) ℤ =>
            MvPolynomial.eval ![(z.1 : ℚ), (z.2 : ℚ)] (MvPolynomial.map (Int.castRingHom ℚ) q) =
              ((MvPolynomial.eval ![z.1, z.2] q : ℤ) : ℚ)) h ?_ ?_ ?_
        · intro a
          simp
        · intro p₁ p₂ h₁ h₂
          simp [h₁, h₂]
        · intro p i hp
          simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, hp, Int.cast_mul]
          congr 1
          fin_cases i <;> rfl
      have hGen : ∀ Q : Polynomial ℚ,
          MvPolynomial.eval ![(z.1 : ℚ), (z.2 : ℚ)]
            (Polynomial.aeval (MvPolynomial.map (Int.castRingHom ℚ) h) Q) =
          Q.eval (MvPolynomial.eval ![(z.1 : ℚ), (z.2 : ℚ)]
            (MvPolynomial.map (Int.castRingHom ℚ) h)) := by
        intro Q
        refine Polynomial.induction_on' Q ?_ ?_
        · intro Q₁ Q₂ h₁ h₂
          rw [map_add, map_add, h₁, h₂, Polynomial.eval_add]
        · intro n q
          rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, map_pow,
            MvPolynomial.eval_C, Polynomial.eval_monomial]
      rw [hGen P, hmap]
    rw [heval_eq] at hrN ⊢
    have hm_bound : |(m : ℝ)| ≤ K * Real.sqrt N := hBoundM m hrN
    have hm_natAbs : m.natAbs ≤ BN := by
      have habs_cast : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by simp
      exact Nat.le_floor (habs_cast.trans_le hm_bound)
    have hm_mem : m ∈ I := by
      rw [Finset.mem_Icc]
      have h1 : (m.natAbs : ℤ) ≤ (BN : ℤ) := by exact_mod_cast hm_natAbs
      have h2 : |m| ≤ (BN : ℤ) := by simpa [Int.natCast_natAbs] using h1
      exact abs_le.mp h2
    exact Finset.mem_image.mpr ⟨m, hm_mem, rfl⟩
  have hCard_nat : T.card ≤ 2 * BN + 1 := by
    calc
      T.card ≤ (I.image (fun m : ℤ => P.eval (m : ℚ))).card := Finset.card_le_card hSub
      _ ≤ I.card := Finset.card_image_le
      _ = 2 * BN + 1 := by
        dsimp [I]
        rw [Int.card_Icc]
        omega
  have hBN_le : (BN : ℝ) ≤ K * Real.sqrt N := Nat.floor_le (by positivity)
  have hCard_sqrt : (T.card : ℝ) ≤ (2 * K + 1) * Real.sqrt N := by
    have h1 : (T.card : ℝ) ≤ 2 * (BN : ℝ) + 1 := by exact_mod_cast hCard_nat
    linarith
  calc
    (T.card : ℝ) ≤ (2 * K + 1) * Real.sqrt N := hCard_sqrt
    _ ≤ (2 * K + 1) * (N / Real.sqrt (Real.log N)) :=
      mul_le_mul_of_nonneg_left (sqrt_le_div_sqrt_log hN) (by positivity)
    _ = (2 * K + 1) * N / Real.sqrt (Real.log N) :=
      (mul_div_assoc (2 * K + 1) N (Real.sqrt (Real.log N))).symm

/-- Immediate specialization to `FewIfBelow` on all degree-`≥ 2` univariate compositions. -/
theorem fewIfBelow_of_aeval_degree_ge_two (h : MvPolynomial (Fin 2) ℤ)
    (P : Polynomial ℚ) (hP : 2 ≤ P.natDegree)
    (_hBdd : BddBelow (Set.range (integerEvaluation
      (Polynomial.aeval (MvPolynomial.map (Int.castRingHom ℚ) h) P)))) :
    LandauFew (Polynomial.aeval (MvPolynomial.map (Int.castRingHom ℚ) h) P) :=
  landauFew_of_aeval_degree_ge_two h P hP

end

end TruthMines.SumProductAndPolynomialSectorCollapses
