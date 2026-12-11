import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.FinCases

/-!
# Unconditional Resolution of Quadratic `NoIntPairing` and Non-Elliptic `NotOntoNat`

This module advances the arithmetic polynomial-bijection frontier around Alpöge's Fueter–Pólya
problem suite (`FueterPolyaConjecture.lean`):

1. **Exact Alpöge formulation**: We formalize `BinaryPolynomial`, `evaluation`,
   `integerEvaluation`, `NotOntoNat`, `PairingUnique`, and `NoIntPairing` verbatim.
2. **Canonical half-integral quadratic extraction**: Every `f : BinaryPolynomial` with
   `f.totalDegree ≤ 2` that maps `ℤ × ℤ` into `ℤ` admits an exact representation
   `2 * integerEvaluation f (x, y) = A x^2 + 2 B x y + C y^2 + D x + E y + 2 n₀₀` with integer
   coefficients `A, B, C, D, E, n₀₀ ∈ ℤ` (`A = 2 f_{2,0}`, `B = f_{1,1}`, `C = 2 f_{0,2}`) and
   discriminant `Δ = B^2 - A C`.
3. **Unconditional resolution of `NoIntPairing` for all `totalDegree ≤ 2`**
   (`noIntPairing_of_totalDegree_le_two` and `noIntPairing_iff_totalDegree_ge_three`):
   We prove unconditionally across all five arithmetic regimes of `(A, B, C)` and `Δ = B^2 - A C`
   that no binary rational polynomial of total degree `≤ 2` bijects `ℤ × ℤ` onto `ℤ`:
   - *Affine / degenerate bilinear (`A = 0 ∧ C = 0`)*: explicit kernel shift (`B = 0`) or
     `(1 + 2 B^2)(1 + 4 B^2)` factor swap (`B ≠ 0`) violates injectivity;
   - *Elliptic (`Δ < 0`)*: double square completion bounds `16 (-Δ) A · 2 f(x, y)` from below,
     violating surjectivity onto `ℤ`;
   - *Parabolic (`Δ = 0`)*: explicit null-ray / transverse polynomial collision violates
     injectivity on `ℤ × ℤ` (explaining why Cantor-cone bijections on `ℕ × ℕ` collapse on `ℤ × ℤ`);
   - *Split hyperbolic (`Δ = r^2 > 0`)*: difference-of-squares factorization combined with a
     division-free `(1 + 16 A^2 r^2)(1 + 32 A^2 r^2)` factor swap violates injectivity;
   - *Non-square hyperbolic (`Δ > 0, ¬ IsSquare Δ`)*: Pell's theorem
     (`Pell.exists_of_not_isSquare`) combined with pigeonhole modulo `8 |A| Δ` produces a
     nontrivial principal congruence Pell automorphism fixing `f` on `ℤ × ℤ`.
   Consequently, the full open `NoIntPairing` conjecture reduces equivalently to `3 ≤ f.totalDegree`.
4. **Unconditional non-positive-definite resolution of quadratic `NotOntoNat`**
   (`notOntoNat_of_totalDegree_le_two_nonPosDef` and
   `notOntoNat_iff_posDef_quadratic_and_totalDegree_ge_three`):
   Every polynomial `f : BinaryPolynomial` of `totalDegree ≤ 2` that is not strictly positive
   definite elliptic satisfies `Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ)`.
-/

namespace TruthMines.EffectiveRothFullThueAndQuadraticNoIntPairing

open scoped BigOperators

/-- Binary polynomials over `ℚ` (`FueterPolyaConjecture.lean`). -/
abbrev BinaryPolynomial : Type := MvPolynomial (Fin 2) ℚ

/-- Evaluation of `f ∈ ℚ[X₀, X₁]` on `ℚ × ℚ`. -/
noncomputable def evaluation (f : BinaryPolynomial) (z : ℚ × ℚ) : ℚ :=
  MvPolynomial.eval ![z.1, z.2] f

/-- Evaluation of `f ∈ ℚ[X₀, X₁]` on the integer lattice `ℤ × ℤ`. -/
noncomputable def integerEvaluation (f : BinaryPolynomial) (z : ℤ × ℤ) : ℚ :=
  evaluation f ((z.1 : ℚ), (z.2 : ℚ))

/-- No binary rational polynomial maps `ℤ × ℤ` surjectively onto `ℕ` (`FueterPolyaConjecture.lean`). -/
def NotOntoNat : Prop :=
  ∀ f : BinaryPolynomial,
    Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ)

/-- The Fueter–Pólya conjecture (`FueterPolyaConjecture.lean`): Cantor's pairing polynomials are
the unique real binary polynomials inducing a bijection `ℕ × ℕ → ℕ`. -/
def PairingUnique : Prop :=
  ∀ (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ),
    (∀ x y : ℕ, MvPolynomial.eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) →
    2 * f = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 +
        3 * MvPolynomial.X 0 + MvPolynomial.X 1 ∨
      2 * f = (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2 +
        MvPolynomial.X 0 + 3 * MvPolynomial.X 1

/-- No binary rational polynomial bijects `ℤ × ℤ` onto `ℤ` (`FueterPolyaConjecture.lean`). -/
def NoIntPairing : Prop :=
  ∀ f : BinaryPolynomial,
    ¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ))

/-- Standard degree-`≤ 2` monomial multi-indices in `Fin 2 →₀ ℕ`. -/
noncomputable def m00 : Fin 2 →₀ ℕ := 0
noncomputable def m10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
noncomputable def m01 : Fin 2 →₀ ℕ := Finsupp.single 1 1
noncomputable def m20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
noncomputable def m11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
noncomputable def m02 : Fin 2 →₀ ℕ := Finsupp.single 1 2

/-! ## Canonical Evaluation & Half-Integral Representation for `totalDegree ≤ 2` -/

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

lemma evaluation_eq_quadratic_of_totalDegree_le_two {f : BinaryPolynomial}
    (hf : f.totalDegree ≤ 2) (x y : ℚ) :
    evaluation f (x, y) =
      f.coeff m00 + f.coeff m10 * x + f.coeff m01 * y +
        f.coeff m20 * x ^ 2 + f.coeff m11 * x * y + f.coeff m02 * y ^ 2 := by
  classical
  unfold evaluation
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

/-- Integer double-polynomial `g(x, y) = A x^2 + 2 B x y + C y^2 + D x + E y + 2 n₀₀`. -/
def halfIntQuad (A B C D E n00 : ℤ) (z : ℤ × ℤ) : ℤ :=
  A * z.1 ^ 2 + 2 * B * z.1 * z.2 + C * z.2 ^ 2 + D * z.1 + E * z.2 + 2 * n00

lemma exists_halfIntQuad_of_int_valued {f : BinaryPolynomial} (hf : f.totalDegree ≤ 2)
    (hint : ∀ z : ℤ × ℤ, integerEvaluation f z ∈ Set.range (Int.cast : ℤ → ℚ)) :
    ∃ A B C D E n00 : ℤ,
      (A : ℚ) = 2 * f.coeff m20 ∧
      (B : ℚ) = f.coeff m11 ∧
      (C : ℚ) = 2 * f.coeff m02 ∧
      (D : ℚ) = 2 * f.coeff m10 ∧
      (E : ℚ) = 2 * f.coeff m01 ∧
      (n00 : ℚ) = f.coeff m00 ∧
      ∀ z : ℤ × ℤ, 2 * integerEvaluation f z = (halfIntQuad A B C D E n00 z : ℚ) := by
  obtain ⟨n00, hn00⟩ := hint (0, 0)
  obtain ⟨n10, hn10⟩ := hint (1, 0)
  obtain ⟨nm10, hnm10⟩ := hint (-1, 0)
  obtain ⟨n01, hn01⟩ := hint (0, 1)
  obtain ⟨nm01, hnm01⟩ := hint (0, -1)
  obtain ⟨n11, hn11⟩ := hint (1, 1)
  unfold integerEvaluation at hn00 hn10 hnm10 hn01 hnm01 hn11
  rw [evaluation_eq_quadratic_of_totalDegree_le_two hf] at hn00 hn10 hnm10 hn01 hnm01 hn11
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg] at hn00 hn10 hnm10 hn01 hnm01 hn11
  let A : ℤ := n10 + nm10 - 2 * n00
  let B : ℤ := n11 - n10 - n01 + n00
  let C : ℤ := n01 + nm01 - 2 * n00
  let D : ℤ := n10 - nm10
  let E : ℤ := n01 - nm01
  have h00 : (n00 : ℚ) = f.coeff m00 := by linarith
  have hA : (A : ℚ) = 2 * f.coeff m20 := by
    dsimp [A]; push_cast; linarith
  have hD : (D : ℚ) = 2 * f.coeff m10 := by
    dsimp [D]; push_cast; linarith
  have hC : (C : ℚ) = 2 * f.coeff m02 := by
    dsimp [C]; push_cast; linarith
  have hE : (E : ℚ) = 2 * f.coeff m01 := by
    dsimp [E]; push_cast; linarith
  have hB : (B : ℚ) = f.coeff m11 := by
    dsimp [B]; push_cast; linarith
  refine ⟨A, B, C, D, E, n00, hA, hB, hC, hD, hE, h00, fun z => ?_⟩
  unfold integerEvaluation halfIntQuad
  rw [evaluation_eq_quadratic_of_totalDegree_le_two hf]
  push_cast
  rw [hA, hB, hC, hD, hE, h00]
  ring

/-! ## Five-Regime Arithmetic Obstructions for `NoIntPairing` at `totalDegree ≤ 2` -/

lemma halfIntQuad_swap (A B C D E n00 : ℤ) (z : ℤ × ℤ) :
    halfIntQuad A B C D E n00 (z.2, z.1) = halfIntQuad C B A E D n00 z := by
  unfold halfIntQuad
  ring

lemma four_mul_halfIntQuad_eq (A B C D E n00 : ℤ) (x y : ℤ) :
    4 * A * halfIntQuad A B C D E n00 (x, y) =
      (2 * A * x + 2 * B * y + D) ^ 2 - 4 * (B ^ 2 - A * C) * y ^ 2 +
        (4 * A * E - 4 * B * D) * y + (8 * A * n00 - D ^ 2) := by
  unfold halfIntQuad
  ring

/-- Regime 1 (`A = 0 ∧ C = 0`): affine (`B = 0`) and degenerate hyperbolic (`B ≠ 0`) integer
double-polynomials are never injective on `ℤ × ℤ`. -/
lemma not_injective_halfIntQuad_zero_zero (B D E n00 : ℤ) :
    ¬ Function.Injective (halfIntQuad 0 B 0 D E n00) := by
  intro hinj
  by_cases hB : B = 0
  · subst hB
    by_cases hDE : E = 0 ∧ D = 0
    · have heq : halfIntQuad 0 0 0 D E n00 (1, 0) = halfIntQuad 0 0 0 D E n00 (0, 0) := by
        unfold halfIntQuad
        rw [hDE.1, hDE.2]
        ring
      have h10 := hinj heq
      exact absurd (congrArg Prod.fst h10) (by decide)
    · have heq : halfIntQuad 0 0 0 D E n00 (E, -D) = halfIntQuad 0 0 0 D E n00 (0, 0) := by
        unfold halfIntQuad
        ring
      have hED := hinj heq
      have hE0 : E = 0 := congrArg Prod.fst hED
      have hD0 : D = 0 := by
        have h2 : -D = 0 := congrArg Prod.snd hED
        omega
      exact hDE ⟨hE0, hD0⟩
  · -- B ≠ 0: 2B * g(x, y) = (2Bx + E)(2By + D) - DE + 4 B n00; use (1 + 2B²)(1 + 4B²) factor swap
    let k1 : ℤ := B * (|E| + 1)
    let k2 : ℤ := B * (|D| + 1)
    let u0 : ℤ := 2 * B * k1 + E
    let v0 : ℤ := 2 * B * k2 + D
    have hu0_pos : 0 < u0 := by
      have hB2 : 1 ≤ B ^ 2 := by
        have h1 : 1 ≤ |B| := Int.one_le_abs hB
        nlinarith [sq_abs B]
      have hE_le : -|E| ≤ E := neg_abs_le E
      have hu0_eq : u0 = 2 * B ^ 2 * (|E| + 1) + E := by
        dsimp [u0, k1]
        ring
      rw [hu0_eq]
      nlinarith [abs_nonneg E]
    let x1 : ℤ := k1 + B * u0
    let y1 : ℤ := k2 + 2 * B * v0
    let x2 : ℤ := k1 + 2 * B * u0
    let y2 : ℤ := k2 + B * v0
    have hmul_eq :
        2 * B * halfIntQuad 0 B 0 D E n00 (x1, y1) =
          2 * B * halfIntQuad 0 B 0 D E n00 (x2, y2) := by
      unfold halfIntQuad
      dsimp [x1, y1, x2, y2, u0, v0]
      ring
    have hg_eq : halfIntQuad 0 B 0 D E n00 (x1, y1) = halfIntQuad 0 B 0 D E n00 (x2, y2) :=
      mul_left_cancel₀ (mul_ne_zero (by decide) hB) hmul_eq
    have hp_eq := hinj hg_eq
    have hx_eq : x1 = x2 := congrArg Prod.fst hp_eq
    have hBu0 : B * u0 = 0 := by
      dsimp [x1, x2] at hx_eq
      linarith
    exact mul_ne_zero hB hu0_pos.ne' hBu0

/-- Regime 2 (`A ≠ 0 ∧ B² - AC < 0`): elliptic quadratic polynomials are bounded on one side of
`ℤ` and cannot hit every even integer `2 n`. -/
lemma not_surjective_two_int_halfIntQuad_neg_disc {A B C D E n00 : ℤ}
    (hA : A ≠ 0) (hΔ : B ^ 2 - A * C < 0) :
    ¬ ∀ n : ℤ, ∃ z : ℤ × ℤ, halfIntQuad A B C D E n00 z = 2 * n := by
  intro hsurj
  let P : ℤ := -(B ^ 2 - A * C)
  have hP_pos : 1 ≤ P := by dsimp [P]; omega
  let Ly : ℤ := 4 * A * E - 4 * B * D
  let K0 : ℤ := 8 * A * n00 - D ^ 2
  have hbound : ∀ x y : ℤ,
      16 * P * K0 - Ly ^ 2 ≤ 64 * P * A * halfIntQuad A B C D E n00 (x, y) := by
    intro x y
    have hid : 64 * P * A * halfIntQuad A B C D E n00 (x, y) =
        16 * P * (2 * A * x + 2 * B * y + D) ^ 2 + (8 * P * y + Ly) ^ 2 +
          (16 * P * K0 - Ly ^ 2) := by
      unfold halfIntQuad
      dsimp [P, Ly, K0]
      ring
    rw [hid]
    have hsq1 : 0 ≤ 16 * P * (2 * A * x + 2 * B * y + D) ^ 2 := by
      nlinarith [sq_nonneg (2 * A * x + 2 * B * y + D)]
    have hsq2 : 0 ≤ (8 * P * y + Ly) ^ 2 := sq_nonneg _
    linarith
  let M : ℤ := |16 * P * K0 - Ly ^ 2| + 1
  let n : ℤ := -A * M
  obtain ⟨⟨x, y⟩, hxy⟩ := hsurj n
  have hle := hbound x y
  rw [hxy] at hle
  have hA2 : 1 ≤ A ^ 2 := by
    have h1 : 1 ≤ |A| := Int.one_le_abs hA
    nlinarith [sq_abs A]
  have hPA2 : 1 ≤ P * A ^ 2 := by nlinarith
  have hM_pos : 1 ≤ M := by
    dsimp [M]
    linarith [abs_nonneg (16 * P * K0 - Ly ^ 2)]
  have hneg_le : -(16 * P * K0 - Ly ^ 2) ≤ |16 * P * K0 - Ly ^ 2| := neg_le_abs _
  have hrhs : 64 * P * A * (2 * n) = -128 * (P * A ^ 2) * M := by
    dsimp [n]
    ring
  rw [hrhs] at hle
  have hprod : M ≤ (P * A ^ 2) * M := by nlinarith
  dsimp [M] at hle hprod
  linarith

/-- Regime 3 (`A ≠ 0 ∧ B² - AC = 0`): parabolic quadratic polynomials admit an explicit integer
collision `(x', y') ≠ (0, 0)` with `g(x', y') = g(0, 0)`. -/
lemma not_injective_halfIntQuad_zero_disc {A B C D E n00 : ℤ}
    (hA : A ≠ 0) (hΔ : B ^ 2 - A * C = 0) :
    ¬ Function.Injective (halfIntQuad A B C D E n00) := by
  intro hinj
  let Ly : ℤ := 4 * A * E - 4 * B * D
  have hBC : A * C = B ^ 2 := by omega
  by_cases hLy : Ly = 0
  · have h4 : 4 * A * halfIntQuad A B C D E n00 (B, -A) =
        4 * A * halfIntQuad A B C D E n00 (0, 0) := by
      rw [four_mul_halfIntQuad_eq, four_mul_halfIntQuad_eq, hΔ]
      change (2 * A * B + 2 * B * -A + D) ^ 2 - 4 * 0 * (-A) ^ 2 + Ly * (-A) +
          (8 * A * n00 - D ^ 2) =
        (2 * A * 0 + 2 * B * 0 + D) ^ 2 - 4 * 0 * 0 ^ 2 + Ly * 0 + (8 * A * n00 - D ^ 2)
      rw [hLy]
      ring
    have hg := mul_left_cancel₀ (mul_ne_zero (by decide) hA) h4
    have hp := hinj hg
    have hy : -A = 0 := congrArg Prod.snd hp
    exact hA (by omega)
  · let t : ℤ := 4 * (A * Ly + D)
    let x' : ℤ := Ly + B * t
    let y' : ℤ := -A * t
    have h4 : 4 * A * halfIntQuad A B C D E n00 (x', y') =
        4 * A * halfIntQuad A B C D E n00 (0, 0) := by
      rw [four_mul_halfIntQuad_eq, four_mul_halfIntQuad_eq, hΔ]
      change (2 * A * x' + 2 * B * y' + D) ^ 2 - 4 * 0 * y' ^ 2 + Ly * y' +
          (8 * A * n00 - D ^ 2) =
        (2 * A * 0 + 2 * B * 0 + D) ^ 2 - 4 * 0 * 0 ^ 2 + Ly * 0 + (8 * A * n00 - D ^ 2)
      dsimp [x', y', t]
      ring
    have hg := mul_left_cancel₀ (mul_ne_zero (by decide) hA) h4
    have hp := hinj hg
    have hy0 : -A * t = 0 := congrArg Prod.snd hp
    have ht0 : t = 0 := (mul_eq_zero.mp hy0).resolve_left (neg_ne_zero.mpr hA)
    have hx0 : Ly + B * t = 0 := congrArg Prod.fst hp
    rw [ht0, mul_zero, add_zero] at hx0
    exact hLy hx0

/-- Regime 4 (`A ≠ 0 ∧ 0 < B² - AC ∧ IsSquare (B² - AC)`): split hyperbolic quadratic polynomials
admit an explicit division-free factor-swap collision on `ℤ × ℤ`. -/
lemma not_injective_halfIntQuad_pos_square_disc {A B C D E n00 : ℤ}
    (hA : A ≠ 0) (hΔ_pos : 0 < B ^ 2 - A * C) (hsq : IsSquare (B ^ 2 - A * C)) :
    ¬ Function.Injective (halfIntQuad A B C D E n00) := by
  intro hinj
  obtain ⟨s, hs⟩ := hsq
  let r : ℤ := |s|
  have hr_sq : B ^ 2 - A * C = r ^ 2 := by
    dsimp [r]
    rw [sq_abs, hs, ← sq]
  have hr_pos : 0 < r := by
    have hr_ne : r ≠ 0 := by
      intro h0
      rw [h0] at hr_sq
      omega
    exact lt_of_le_of_ne (abs_nonneg s) hr_ne.symm
  let Ly : ℤ := 4 * A * E - 4 * B * D
  let K0 : ℤ := 8 * A * n00 - D ^ 2
  let Pfn : ℤ × ℤ → ℤ := fun z =>
    4 * r * (2 * A * z.1 + 2 * B * z.2 + D) - (8 * r ^ 2 * z.2 - Ly)
  let Qfn : ℤ × ℤ → ℤ := fun z =>
    4 * r * (2 * A * z.1 + 2 * B * z.2 + D) + (8 * r ^ 2 * z.2 - Ly)
  have hfactor : ∀ z : ℤ × ℤ,
      64 * r ^ 2 * A * halfIntQuad A B C D E n00 z =
        Pfn z * Qfn z + Ly ^ 2 + 16 * r ^ 2 * K0 := by
    intro ⟨x, y⟩
    have h4 := congrArg (fun t => 16 * r ^ 2 * t) (four_mul_halfIntQuad_eq A B C D E n00 x y)
    rw [hr_sq] at h4
    dsimp [Pfn, Qfn, Ly, K0]
    linarith [h4, (by ring :
      16 * r ^ 2 * ((2 * A * x + 2 * B * y + D) ^ 2 - 4 * r ^ 2 * y ^ 2 +
        (4 * A * E - 4 * B * D) * y + (8 * A * n00 - D ^ 2)) =
      (4 * r * (2 * A * x + 2 * B * y + D) - (8 * r ^ 2 * y - (4 * A * E - 4 * B * D))) *
        (4 * r * (2 * A * x + 2 * B * y + D) + (8 * r ^ 2 * y - (4 * A * E - 4 * B * D))) +
        (4 * A * E - 4 * B * D) ^ 2 + 16 * r ^ 2 * (8 * A * n00 - D ^ 2))]
  let z0 : ℤ × ℤ := if Pfn (0, 0) = 0 then (1, 0) else (0, 0)
  have hP0_ne : Pfn z0 ≠ 0 := by
    dsimp [z0]
    split_ifs with h0
    · intro h1
      have hdiff : Pfn (1, 0) - Pfn (0, 0) = 8 * A * r := by
        dsimp [Pfn]
        ring
      rw [h1, h0, sub_zero] at hdiff
      exact mul_ne_zero (mul_ne_zero (by decide) hA) hr_pos.ne' hdiff.symm
    · exact h0
  let P0 : ℤ := Pfn z0
  let Q0 : ℤ := Qfn z0
  let mkPt : ℤ → ℤ → ℤ × ℤ := fun dP dQ =>
    (z0.1 + A * r * (dP + dQ) - A * B * (dQ - dP), z0.2 + A ^ 2 * (dQ - dP))
  have hP_shift : ∀ dP dQ : ℤ, Pfn (mkPt dP dQ) = P0 + 16 * A ^ 2 * r ^ 2 * dP := by
    intro dP dQ
    dsimp [Pfn, mkPt, P0]
    ring
  have hQ_shift : ∀ dP dQ : ℤ, Qfn (mkPt dP dQ) = Q0 + 16 * A ^ 2 * r ^ 2 * dQ := by
    intro dP dQ
    dsimp [Qfn, mkPt, Q0]
    ring
  let z1 : ℤ × ℤ := mkPt P0 (2 * Q0)
  let z2 : ℤ × ℤ := mkPt (2 * P0) Q0
  have h64_eq :
      64 * r ^ 2 * A * halfIntQuad A B C D E n00 z1 =
        64 * r ^ 2 * A * halfIntQuad A B C D E n00 z2 := by
    rw [hfactor z1, hfactor z2]
    dsimp [z1, z2]
    rw [hP_shift, hQ_shift, hP_shift, hQ_shift]
    ring
  have h64_ne : 64 * r ^ 2 * A ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 hr_pos.ne')) hA
  have hg_eq := mul_left_cancel₀ h64_ne h64_eq
  have hz_eq : z1 = z2 := hinj hg_eq
  have hP_eq : Pfn z1 = Pfn z2 := congrArg Pfn hz_eq
  dsimp [z1, z2] at hP_eq
  rw [hP_shift, hP_shift] at hP_eq
  have hzero : 16 * A ^ 2 * r ^ 2 * P0 = 0 := by linarith
  have hcoeff_ne : 16 * A ^ 2 * r ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 hA)) (pow_ne_zero 2 hr_pos.ne')
  exact mul_ne_zero hcoeff_ne hP0_ne hzero

/-- Principal congruence Pell unit lemma: for `Δ > 0` not a square and any `M ≠ 0`, there exist
integers `s, t` with `t ≠ 0` and `(1 + M s)² - Δ (M t)² = 1`. -/
lemma exists_congruent_pell_unit {Δ M : ℤ} (hΔ : 0 < Δ) (hnonsq : ¬ IsSquare Δ) (hM : M ≠ 0) :
    ∃ s t : ℤ, (1 + M * s) ^ 2 - Δ * (M * t) ^ 2 = 1 ∧ t ≠ 0 := by
  obtain ⟨p, q, hpq, hq_ne⟩ := Pell.exists_of_not_isSquare hΔ hnonsq
  let p1 : ℤ := |p|
  let q1 : ℤ := |q|
  have hp1q1 : p1 ^ 2 - Δ * q1 ^ 2 = 1 := by
    dsimp [p1, q1]
    rw [sq_abs, sq_abs]
    exact hpq
  have hq1_pos : 1 ≤ q1 := Int.one_le_abs hq_ne
  have hp1_ge2 : 2 ≤ p1 := by
    have hp1_nonneg : 0 ≤ p1 := abs_nonneg p
    have hsq_ge2 : 2 ≤ p1 ^ 2 := by nlinarith
    nlinarith
  let pellSeq : ℕ → ℤ × ℤ := fun n =>
    Nat.rec (1, 0) (fun _ ih => (p1 * ih.1 + Δ * q1 * ih.2, q1 * ih.1 + p1 * ih.2)) n
  have hpell_eq : ∀ n : ℕ, (pellSeq n).1 ^ 2 - Δ * (pellSeq n).2 ^ 2 = 1 := by
    intro n
    induction n with
    | zero => simp [pellSeq]
    | succ n ih =>
      have hstep :
          (p1 * (pellSeq n).1 + Δ * q1 * (pellSeq n).2) ^ 2 -
            Δ * (q1 * (pellSeq n).1 + p1 * (pellSeq n).2) ^ 2 =
          (p1 ^ 2 - Δ * q1 ^ 2) * ((pellSeq n).1 ^ 2 - Δ * (pellSeq n).2 ^ 2) := by ring
      change (p1 * (pellSeq n).1 + Δ * q1 * (pellSeq n).2) ^ 2 -
        Δ * (q1 * (pellSeq n).1 + p1 * (pellSeq n).2) ^ 2 = 1
      rw [hstep, hp1q1, ih, mul_one]
  have hpell_pos : ∀ n : ℕ, 1 ≤ (pellSeq n).1 ∧ 0 ≤ (pellSeq n).2 := by
    intro n
    induction n with
    | zero => simp [pellSeq]
    | succ n ih =>
      change 1 ≤ p1 * (pellSeq n).1 + (Δ * q1) * (pellSeq n).2 ∧
        0 ≤ q1 * (pellSeq n).1 + p1 * (pellSeq n).2
      have hΔq1 : 0 ≤ Δ * q1 := by positivity
      constructor <;> nlinarith [ih.1, ih.2, hΔq1]
  have hpell_strict : StrictMono (fun n => (pellSeq n).2) := by
    refine strictMono_nat_of_lt_succ (fun n => ?_)
    have hpos := hpell_pos n
    change (pellSeq n).2 < q1 * (pellSeq n).1 + p1 * (pellSeq n).2
    nlinarith [hpos.1, hpos.2]
  let K : ℕ := M.natAbs
  have hK_pos : 0 < K := Int.natAbs_pos.mpr hM
  have : NeZero K := ⟨by omega⟩
  let φ : ℕ → ZMod K × ZMod K :=
    fun n => (((pellSeq n).1 : ZMod K), ((pellSeq n).2 : ZMod K))
  obtain ⟨a, b, hab_ne, hab_eq⟩ := Finite.exists_ne_map_eq_of_infinite φ
  have hord : ∃ m n : ℕ, m < n ∧ φ m = φ n := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact ⟨a, b, hlt, hab_eq⟩
    · exact ⟨b, a, hgt, hab_eq.symm⟩
  obtain ⟨m, n, hmn, hφ_eq⟩ := hord
  have hM_dvd_K : M ∣ (K : ℤ) := by
    dsimp [K]
    rcases le_or_gt 0 M with h0 | h0
    · refine ⟨1, ?_⟩
      rw [mul_one, Int.natCast_natAbs, abs_of_nonneg h0]
    · refine ⟨-1, ?_⟩
      rw [mul_neg_one, Int.natCast_natAbs, abs_of_neg h0]
  have hdvdP : M ∣ ((pellSeq n).1 - (pellSeq m).1) :=
    dvd_trans hM_dvd_K ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ K).mp (congrArg Prod.fst hφ_eq))
  have hdvdQ : M ∣ ((pellSeq n).2 - (pellSeq m).2) :=
    dvd_trans hM_dvd_K ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ K).mp (congrArg Prod.snd hφ_eq))
  let Pm : ℤ := (pellSeq m).1
  let Qm : ℤ := (pellSeq m).2
  let Pn : ℤ := (pellSeq n).1
  let Qn : ℤ := (pellSeq n).2
  let S : ℤ := Pn * Pm - Δ * Qn * Qm
  let T : ℤ := Qn * Pm - Pn * Qm
  have hST_pell : S ^ 2 - Δ * T ^ 2 = 1 := by
    have hid : S ^ 2 - Δ * T ^ 2 = (Pn ^ 2 - Δ * Qn ^ 2) * (Pm ^ 2 - Δ * Qm ^ 2) := by
      dsimp [S, T]
      ring
    rw [hid, hpell_eq n, hpell_eq m, mul_one]
  have hS_dvd : M ∣ (S - 1) := by
    have h1 : S - 1 = Pm * (Pn - Pm) - Δ * Qm * (Qn - Qm) := by
      have hm1 : Pm ^ 2 - Δ * Qm ^ 2 = 1 := hpell_eq m
      dsimp [S]
      linarith
    rw [h1]
    exact dvd_sub (dvd_mul_of_dvd_right hdvdP Pm) (dvd_mul_of_dvd_right hdvdQ (Δ * Qm))
  have hT_dvd : M ∣ T := by
    have h2 : T = Pm * (Qn - Qm) - Qm * (Pn - Pm) := by
      dsimp [T]
      ring
    rw [h2]
    exact dvd_sub (dvd_mul_of_dvd_right hdvdQ Pm) (dvd_mul_of_dvd_right hdvdP Qm)
  have hT_pos : 0 < T := by
    have hQm_lt : Qm < Qn := hpell_strict hmn
    have hm_pos := hpell_pos m
    have hn_pos := hpell_pos n
    have hm_eq := hpell_eq m
    have hn_eq := hpell_eq n
    by_contra hle
    push Not at hle
    have hQP : Qn * Pm ≤ Pn * Qm := by dsimp [T] at hle; linarith
    have hQnPm_nonneg : 0 ≤ Qn * Pm := by nlinarith [hm_pos.1, hm_pos.2]
    have hsq_le : Qn ^ 2 * Pm ^ 2 ≤ Pn ^ 2 * Qm ^ 2 := by
      nlinarith
    have hPm2 : Pm ^ 2 = 1 + Δ * Qm ^ 2 := by dsimp [Pm, Qm]; linarith
    have hPn2 : Pn ^ 2 = 1 + Δ * Qn ^ 2 := by dsimp [Pn, Qn]; linarith
    rw [hPm2, hPn2] at hsq_le
    nlinarith [hm_pos.2]
  obtain ⟨s, hs⟩ := hS_dvd
  obtain ⟨t, ht⟩ := hT_dvd
  have hS_eq : S = 1 + M * s := by linarith
  have ht_ne : t ≠ 0 := by
    intro ht0
    rw [ht0, mul_zero] at ht
    omega
  refine ⟨s, t, ?_, ht_ne⟩
  rw [← hS_eq, ← ht]
  exact hST_pell

/-- Regime 5 (`A ≠ 0 ∧ 0 < B² - AC ∧ ¬ IsSquare (B² - AC)`): non-square hyperbolic quadratic
polynomials admit a nontrivial principal congruence Pell automorphism fixing `g` on `ℤ × ℤ`. -/
lemma not_injective_halfIntQuad_pos_nonsquare_disc {A B C D E n00 : ℤ}
    (hA : A ≠ 0) (hΔ_pos : 0 < B ^ 2 - A * C) (hnonsq : ¬ IsSquare (B ^ 2 - A * C)) :
    ¬ Function.Injective (halfIntQuad A B C D E n00) := by
  intro hinj
  let Δ : ℤ := B ^ 2 - A * C
  let Ly : ℤ := 4 * A * E - 4 * B * D
  let K0 : ℤ := 8 * A * n00 - D ^ 2
  let Ufn : ℤ × ℤ → ℤ := fun z => 4 * Δ * (2 * A * z.1 + 2 * B * z.2 + D)
  let Vfn : ℤ × ℤ → ℤ := fun z => 8 * Δ * z.2 - Ly
  have hpell_form : ∀ z : ℤ × ℤ,
      64 * Δ ^ 2 * A * halfIntQuad A B C D E n00 z =
        Ufn z ^ 2 - Δ * Vfn z ^ 2 + Δ * Ly ^ 2 + 16 * Δ ^ 2 * K0 := by
    intro ⟨x, y⟩
    have h4 := congrArg (fun w => 16 * Δ ^ 2 * w) (four_mul_halfIntQuad_eq A B C D E n00 x y)
    dsimp [Ufn, Vfn, Δ, Ly, K0] at h4 ⊢
    linarith [h4, (by ring :
      16 * (B ^ 2 - A * C) ^ 2 * ((2 * A * x + 2 * B * y + D) ^ 2 -
        4 * (B ^ 2 - A * C) * y ^ 2 + (4 * A * E - 4 * B * D) * y + (8 * A * n00 - D ^ 2)) =
      (4 * (B ^ 2 - A * C) * (2 * A * x + 2 * B * y + D)) ^ 2 -
        (B ^ 2 - A * C) * (8 * (B ^ 2 - A * C) * y - (4 * A * E - 4 * B * D)) ^ 2 +
        (B ^ 2 - A * C) * (4 * A * E - 4 * B * D) ^ 2 +
        16 * (B ^ 2 - A * C) ^ 2 * (8 * A * n00 - D ^ 2))]
  let z0 : ℤ × ℤ := if Ufn (0, 0) = 0 then (1, 0) else (0, 0)
  have hU0_ne : Ufn z0 ≠ 0 := by
    dsimp [z0]
    split_ifs with h0
    · intro h1
      have hdiff : Ufn (1, 0) - Ufn (0, 0) = 8 * A * Δ := by
        dsimp [Ufn]
        ring
      rw [h1, h0, sub_zero] at hdiff
      exact mul_ne_zero (mul_ne_zero (by decide) hA) hΔ_pos.ne' hdiff.symm
    · exact h0
  let M : ℤ := 8 * A * Δ
  have hM_ne : M ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hA) hΔ_pos.ne'
  obtain ⟨s, t, hpell, ht_ne⟩ := exists_congruent_pell_unit hΔ_pos hnonsq hM_ne
  let U0 : ℤ := Ufn z0
  let V0 : ℤ := Vfn z0
  let y1 : ℤ := z0.2 + A * (t * U0 + s * V0)
  let x1 : ℤ := z0.1 + s * U0 + Δ * t * V0 - B * (t * U0 + s * V0)
  let S : ℤ := 1 + M * s
  let T : ℤ := M * t
  have hU1 : Ufn (x1, y1) = S * U0 + Δ * T * V0 := by
    dsimp [Ufn, x1, y1, U0, V0, S, T, M]
    ring
  have hV1 : Vfn (x1, y1) = T * U0 + S * V0 := by
    dsimp [Vfn, y1, U0, V0, S, T, M]
    ring
  have h64_eq :
      64 * Δ ^ 2 * A * halfIntQuad A B C D E n00 (x1, y1) =
        64 * Δ ^ 2 * A * halfIntQuad A B C D E n00 z0 := by
    rw [hpell_form (x1, y1), hpell_form z0, hU1, hV1]
    have hnorm_id :
        (S * U0 + Δ * T * V0) ^ 2 - Δ * (T * U0 + S * V0) ^ 2 =
          (S ^ 2 - Δ * T ^ 2) * (U0 ^ 2 - Δ * V0 ^ 2) := by ring
    have hST1 : S ^ 2 - Δ * T ^ 2 = 1 := hpell
    change (S * U0 + Δ * T * V0) ^ 2 - Δ * (T * U0 + S * V0) ^ 2 + Δ * Ly ^ 2 +
        16 * Δ ^ 2 * K0 =
      U0 ^ 2 - Δ * V0 ^ 2 + Δ * Ly ^ 2 + 16 * Δ ^ 2 * K0
    rw [hnorm_id, hST1, one_mul]
  have h64_ne : 64 * Δ ^ 2 * A ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 hΔ_pos.ne')) hA
  have hg_eq := mul_left_cancel₀ h64_ne h64_eq
  have hz_eq : (x1, y1) = z0 := hinj hg_eq
  have hU_fix : S * U0 + Δ * T * V0 = U0 := by
    rw [← hU1, hz_eq]
  have hV_fix : T * U0 + S * V0 = V0 := by
    rw [← hV1, hz_eq]
  have hdet_U0 : ((S - 1) ^ 2 - Δ * T ^ 2) * U0 = 0 := by
    have hlin :
        ((S - 1) ^ 2 - Δ * T ^ 2) * U0 =
          (S - 1) * ((S - 1) * U0 + Δ * T * V0) - Δ * T * (T * U0 + (S - 1) * V0) := by ring
    rw [hlin]
    have h1 : (S - 1) * U0 + Δ * T * V0 = 0 := by linarith
    have h2 : T * U0 + (S - 1) * V0 = 0 := by linarith
    rw [h1, h2]
    ring
  have hT_ne : T ≠ 0 := mul_ne_zero hM_ne ht_ne
  have hS_ne1 : S ≠ 1 := by
    intro hS1
    have hST1 : S ^ 2 - Δ * T ^ 2 = 1 := hpell
    rw [hS1] at hST1
    have hT2 : Δ * T ^ 2 = 0 := by linarith
    exact mul_ne_zero hΔ_pos.ne' (pow_ne_zero 2 hT_ne) hT2
  have hdet_ne : (S - 1) ^ 2 - Δ * T ^ 2 ≠ 0 := by
    have hST1 : S ^ 2 - Δ * T ^ 2 = 1 := hpell
    have heq : (S - 1) ^ 2 - Δ * T ^ 2 = 2 * (1 - S) := by linarith
    rw [heq]
    exact mul_ne_zero (by decide) (sub_ne_zero.mpr hS_ne1.symm)
  exact mul_ne_zero hdet_ne hU0_ne hdet_U0

private lemma no_halfIntQuad_bij_of_A_ne_zero {A B C D E n00 : ℤ}
    (hA : A ≠ 0)
    (hinj : Function.Injective (halfIntQuad A B C D E n00))
    (hsurj : ∀ n : ℤ, ∃ z : ℤ × ℤ, halfIntQuad A B C D E n00 z = 2 * n) :
    False := by
  rcases lt_trichotomy (B ^ 2 - A * C) 0 with hneg | hzero | hpos
  · exact not_surjective_two_int_halfIntQuad_neg_disc hA hneg hsurj
  · exact not_injective_halfIntQuad_zero_disc hA hzero hinj
  · by_cases hsq : IsSquare (B ^ 2 - A * C)
    · exact not_injective_halfIntQuad_pos_square_disc hA hpos hsq hinj
    · exact not_injective_halfIntQuad_pos_nonsquare_disc hA hpos hsq hinj

/-- **Unconditional quadratic `NoIntPairing` theorem**: no binary rational polynomial
`f : BinaryPolynomial` of `totalDegree ≤ 2` bijects `ℤ × ℤ` onto `ℤ`. -/
theorem noIntPairing_of_totalDegree_le_two (f : BinaryPolynomial)
    (hf : f.totalDegree ≤ 2) :
    ¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ)) := by
  intro hbij
  have hint : ∀ z : ℤ × ℤ, integerEvaluation f z ∈ Set.range (Int.cast : ℤ → ℚ) :=
    fun z => hbij.mapsTo (Set.mem_univ z)
  obtain ⟨A, B, C, D, E, n00, _, _, _, _, _, _, hrep⟩ := exists_halfIntQuad_of_int_valued hf hint
  have hinj : Function.Injective (halfIntQuad A B C D E n00) := by
    intro z1 z2 hgz
    have hfq : integerEvaluation f z1 = integerEvaluation f z2 := by
      have h1 := hrep z1
      have h2 := hrep z2
      have hcast : (halfIntQuad A B C D E n00 z1 : ℚ) = (halfIntQuad A B C D E n00 z2 : ℚ) := by
        exact_mod_cast hgz
      linarith
    exact hbij.injOn (Set.mem_univ z1) (Set.mem_univ z2) hfq
  have hsurj : ∀ n : ℤ, ∃ z : ℤ × ℤ, halfIntQuad A B C D E n00 z = 2 * n := by
    intro n
    obtain ⟨z, _, hz⟩ := hbij.surjOn ⟨n, rfl⟩
    refine ⟨z, ?_⟩
    have h1 := hrep z
    rw [hz] at h1
    have hq : (halfIntQuad A B C D E n00 z : ℚ) = ((2 * n : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hq
  by_cases hA : A ≠ 0
  · exact no_halfIntQuad_bij_of_A_ne_zero hA hinj hsurj
  · push Not at hA
    by_cases hC : C = 0
    · subst hA hC
      exact not_injective_halfIntQuad_zero_zero B D E n00 hinj
    · have hinj_swap : Function.Injective (halfIntQuad C B A E D n00) := by
        intro z1 z2 hgz
        rw [← halfIntQuad_swap A B C D E n00 z1, ← halfIntQuad_swap A B C D E n00 z2] at hgz
        have hp := hinj hgz
        exact Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp)
      have hsurj_swap : ∀ n : ℤ, ∃ z : ℤ × ℤ, halfIntQuad C B A E D n00 z = 2 * n := by
        intro n
        obtain ⟨⟨x, y⟩, hxy⟩ := hsurj n
        refine ⟨(y, x), ?_⟩
        rw [← halfIntQuad_swap]
        exact hxy
      exact no_halfIntQuad_bij_of_A_ne_zero hC hinj_swap hsurj_swap

/-- **Exact degree-3 frontier collapse of `NoIntPairing`**: Alpöge's full `NoIntPairing` conjecture
is equivalent to its restriction to polynomials of total degree at least `3`. -/
theorem noIntPairing_iff_totalDegree_ge_three :
    NoIntPairing ↔
      ∀ f : BinaryPolynomial, 3 ≤ f.totalDegree →
        ¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ)) := by
  constructor
  · intro h f _
    exact h f
  · intro h f
    by_cases hdeg : f.totalDegree ≤ 2
    · exact noIntPairing_of_totalDegree_le_two f hdeg
    · exact h f (by omega)

/-! ## Unconditional Non-Positive-Definite Resolution of Quadratic `NotOntoNat` -/

private lemma quad_univar_nonneg_imp {P Q R : ℤ}
    (h : ∀ t : ℤ, 0 ≤ P * t ^ 2 + Q * t + R) :
    0 ≤ P ∧ (P = 0 → Q = 0) := by
  have hP : 0 ≤ P := by
    by_contra hlt
    push Not at hlt
    let t : ℤ := |Q| + |R| + 1
    have ht_pos : 1 ≤ t := by
      dsimp [t]
      linarith [abs_nonneg Q, abs_nonneg R]
    have hQt : Q * t ≤ |Q| * t := mul_le_mul_of_nonneg_right (le_abs_self Q) (by omega)
    have hR : R ≤ |R| := le_abs_self R
    have hPt : P * t ^ 2 ≤ -t ^ 2 := by nlinarith
    have hval := h t
    have hneg : P * t ^ 2 + Q * t + R < 0 := by
      calc
        P * t ^ 2 + Q * t + R ≤ -t ^ 2 + |Q| * t + |R| := by linarith
        _ < 0 := by
          dsimp [t]
          nlinarith [abs_nonneg Q, abs_nonneg R]
    omega
  refine ⟨hP, fun hP0 => ?_⟩
  subst hP0
  by_contra hQ
  let t : ℤ := -Q * (|R| + 1)
  have hQ2 : 1 ≤ Q ^ 2 := by
    have h1 : 1 ≤ |Q| := Int.one_le_abs hQ
    nlinarith [sq_abs Q]
  have hR : R ≤ |R| := le_abs_self R
  have hval := h t
  dsimp [t] at hval
  nlinarith [abs_nonneg R]

private lemma not_onto_two_nat_of_parabolic_pos {A B C D E n00 : ℤ}
    (hA : 1 ≤ A) (hΔ : B ^ 2 - A * C = 0)
    (hnonneg : ∀ x y : ℤ, 0 ≤ halfIntQuad A B C D E n00 (x, y))
    (honto : ∀ k : ℕ, ∃ z : ℤ × ℤ, halfIntQuad A B C D E n00 z = 2 * (k : ℤ)) :
    False := by
  have hray : ∀ t : ℤ,
      0 ≤ (-A * (B ^ 2 - A * C)) * t ^ 2 + (A * E - B * D) * t + 2 * n00 := by
    intro t
    have hg := hnonneg (-B * t) (A * t)
    have hid : halfIntQuad A B C D E n00 (-B * t, A * t) =
        (-A * (B ^ 2 - A * C)) * t ^ 2 + (A * E - B * D) * t + 2 * n00 := by
      unfold halfIntQuad
      ring
    rwa [hid] at hg
  have hLy0 : 4 * A * E - 4 * B * D = 0 := by
    have hlin := (quad_univar_nonneg_imp hray).2 (by rw [hΔ]; ring)
    linarith
  let K0 : ℤ := 8 * A * n00 - D ^ 2
  have hsq_form : ∀ z : ℤ × ℤ,
      4 * A * halfIntQuad A B C D E n00 z = (2 * A * z.1 + 2 * B * z.2 + D) ^ 2 + K0 := by
    intro ⟨x, y⟩
    have h4 := four_mul_halfIntQuad_eq A B C D E n00 x y
    rw [hΔ, hLy0] at h4
    linarith
  let m : ℕ := (2 * A).toNat + K0.natAbs + 1
  have hm_ge : 2 * A + |K0| + 1 ≤ (m : ℤ) := by
    dsimp [m]
    push_cast
    have hA_toNat : ((2 * A).toNat : ℤ) = 2 * A := Int.toNat_of_nonneg (by omega)
    rw [hA_toNat]
  obtain ⟨z1, hz1⟩ := honto m
  obtain ⟨z2, hz2⟩ := honto (m + 1)
  let u1 : ℤ := |2 * A * z1.1 + 2 * B * z1.2 + D|
  let u2 : ℤ := |2 * A * z2.1 + 2 * B * z2.2 + D|
  have hu1_sq : u1 ^ 2 = 8 * A * (m : ℤ) - K0 := by
    have h1 := hsq_form z1
    rw [hz1] at h1
    dsimp [u1]
    rw [sq_abs]
    linarith
  have hu2_sq : u2 ^ 2 = 8 * A * ((m : ℤ) + 1) - K0 := by
    have h2 := hsq_form z2
    push_cast at hz2
    rw [hz2] at h2
    dsimp [u2]
    rw [sq_abs]
    linarith
  have hdiff_sq : u2 ^ 2 - u1 ^ 2 = 8 * A := by linarith
  have hu1_nonneg : 0 ≤ u1 := abs_nonneg _
  have hu2_nonneg : 0 ≤ u2 := abs_nonneg _
  have hu1_lt_u2 : u1 + 1 ≤ u2 := by nlinarith
  have hu1_le : u1 ≤ 4 * A := by nlinarith
  have hu1_sq_le : u1 ^ 2 ≤ 16 * A ^ 2 := by nlinarith
  have hK0_le : K0 ≤ |K0| := le_abs_self K0
  have hu1_sq_gt : 16 * A ^ 2 < u1 ^ 2 := by
    rw [hu1_sq]
    nlinarith [abs_nonneg K0]
  omega

/-- **Unconditional non-positive-definite quadratic `NotOntoNat` theorem**: every
`f : BinaryPolynomial` of `totalDegree ≤ 2` that is not strictly positive definite elliptic
(`0 < f_{2,0}`, `0 < f_{0,2}`, `f_{1,1}² < 4 f_{2,0} f_{0,2}`) satisfies
`Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ)`. -/
theorem notOntoNat_of_totalDegree_le_two_nonPosDef (f : BinaryPolynomial)
    (hf : f.totalDegree ≤ 2)
    (hnot : ¬ (0 < f.coeff m20 ∧ 0 < f.coeff m02 ∧
      f.coeff m11 ^ 2 < 4 * f.coeff m20 * f.coeff m02)) :
    Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ) := by
  intro hrange
  have hnat : ∀ z : ℤ × ℤ, ∃ k : ℕ, (k : ℚ) = integerEvaluation f z := by
    intro z
    have hmem : integerEvaluation f z ∈ Set.range (Nat.cast : ℕ → ℚ) := by
      rw [← hrange]
      exact ⟨z, rfl⟩
    exact hmem
  have hint : ∀ z : ℤ × ℤ, integerEvaluation f z ∈ Set.range (Int.cast : ℤ → ℚ) := by
    intro z
    obtain ⟨k, hk⟩ := hnat z
    exact ⟨(k : ℤ), by simpa using hk⟩
  obtain ⟨A, B, C, D, E, n00, hA, hB, hC, _, _, _, hrep⟩ :=
    exists_halfIntQuad_of_int_valued hf hint
  have hg_nonneg : ∀ x y : ℤ, 0 ≤ halfIntQuad A B C D E n00 (x, y) := by
    intro x y
    obtain ⟨k, hk⟩ := hnat (x, y)
    have h1 := hrep (x, y)
    rw [← hk] at h1
    have hq : (0 : ℚ) ≤ (halfIntQuad A B C D E n00 (x, y) : ℚ) := by
      rw [← h1]
      positivity
    exact_mod_cast hq
  have hg_onto : ∀ k : ℕ, ∃ z : ℤ × ℤ, halfIntQuad A B C D E n00 z = 2 * (k : ℤ) := by
    intro k
    have hmem : (k : ℚ) ∈ Set.range (integerEvaluation f) := by
      rw [hrange]
      exact ⟨k, rfl⟩
    obtain ⟨z, hz⟩ := hmem
    refine ⟨z, ?_⟩
    have h1 := hrep z
    rw [hz] at h1
    have hq : (halfIntQuad A B C D E n00 z : ℚ) = ((2 * (k : ℤ) : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hq
  have hA_axis := quad_univar_nonneg_imp (P := A) (Q := D) (R := 2 * n00) (fun t => by
    have hg := hg_nonneg t 0
    have hid : halfIntQuad A B C D E n00 (t, 0) = A * t ^ 2 + D * t + 2 * n00 := by
      unfold halfIntQuad; ring
    rwa [hid] at hg)
  have hC_axis := quad_univar_nonneg_imp (P := C) (Q := E) (R := 2 * n00) (fun t => by
    have hg := hg_nonneg 0 t
    have hid : halfIntQuad A B C D E n00 (0, t) = C * t ^ 2 + E * t + 2 * n00 := by
      unfold halfIntQuad; ring
    rwa [hid] at hg)
  have hA_nonneg : 0 ≤ A := hA_axis.1
  have hC_nonneg : 0 ≤ C := hC_axis.1
  have hAC_not_both_zero : ¬ (A = 0 ∧ C = 0) := by
    rintro ⟨hA0, hC0⟩
    have hD0 : D = 0 := hA_axis.2 hA0
    have hE0 : E = 0 := hC_axis.2 hC0
    have hB_lin := quad_univar_nonneg_imp (P := 0) (Q := 2 * B) (R := 2 * n00) (fun t => by
      have hg := hg_nonneg t 1
      have hid : halfIntQuad A B C D E n00 (t, 1) = 0 * t ^ 2 + (2 * B) * t + 2 * n00 := by
        unfold halfIntQuad
        rw [hA0, hC0, hD0, hE0]
        ring
      rwa [hid] at hg)
    have hB0 : B = 0 := by
      have h2B := hB_lin.2 rfl
      omega
    obtain ⟨z0, hz0⟩ := hg_onto 0
    obtain ⟨z1, hz1⟩ := hg_onto 1
    unfold halfIntQuad at hz0 hz1
    rw [hA0, hB0, hC0, hD0, hE0] at hz0 hz1
    omega
  have hA_pos : 1 ≤ A := by
    by_contra hle
    have hA0 : A = 0 := by omega
    have hC_pos : 1 ≤ C := by
      have hC_ne : C ≠ 0 := fun hC0 => hAC_not_both_zero ⟨hA0, hC0⟩
      omega
    have hrayC := quad_univar_nonneg_imp
      (P := -C * B ^ 2) (Q := C * D - B * E) (R := 2 * n00) (fun t => by
        have hg := hg_nonneg (C * t) (-B * t)
        have hid : halfIntQuad A B C D E n00 (C * t, -B * t) =
            (-C * B ^ 2) * t ^ 2 + (C * D - B * E) * t + 2 * n00 := by
          unfold halfIntQuad
          rw [hA0]
          ring
        rwa [hid] at hg)
    have hB0 : B = 0 := by nlinarith [hrayC.1, sq_nonneg B]
    have hg_nonneg_swap : ∀ x y : ℤ, 0 ≤ halfIntQuad C B A E D n00 (x, y) := by
      intro x y
      rw [← halfIntQuad_swap]
      exact hg_nonneg y x
    have hg_onto_swap : ∀ k : ℕ, ∃ z : ℤ × ℤ, halfIntQuad C B A E D n00 z = 2 * (k : ℤ) := by
      intro k
      obtain ⟨⟨x, y⟩, hxy⟩ := hg_onto k
      exact ⟨(y, x), by rw [← halfIntQuad_swap]; exact hxy⟩
    exact not_onto_two_nat_of_parabolic_pos hC_pos (by rw [hA0, hB0]; ring)
      hg_nonneg_swap hg_onto_swap
  have hrayA := quad_univar_nonneg_imp
    (P := -A * (B ^ 2 - A * C)) (Q := A * E - B * D) (R := 2 * n00) (fun t => by
      have hg := hg_nonneg (-B * t) (A * t)
      have hid : halfIntQuad A B C D E n00 (-B * t, A * t) =
          (-A * (B ^ 2 - A * C)) * t ^ 2 + (A * E - B * D) * t + 2 * n00 := by
        unfold halfIntQuad
        ring
      rwa [hid] at hg)
  have hΔ_nonpos : B ^ 2 - A * C ≤ 0 := by nlinarith [hrayA.1]
  have hΔ_neg : B ^ 2 - A * C < 0 := by
    rcases lt_or_eq_of_le hΔ_nonpos with hlt | heq
    · exact hlt
    · exact False.elim (not_onto_two_nat_of_parabolic_pos hA_pos heq hg_nonneg hg_onto)
  have hC_pos : 1 ≤ C := by nlinarith [sq_nonneg B]
  apply hnot
  have hc20_pos : 0 < f.coeff m20 := by
    have hAq : (0 : ℚ) < (A : ℚ) := by exact_mod_cast (by omega : 0 < A)
    linarith
  have hc02_pos : 0 < f.coeff m02 := by
    have hCq : (0 : ℚ) < (C : ℚ) := by exact_mod_cast (by omega : 0 < C)
    linarith
  have hdisc_q : f.coeff m11 ^ 2 < 4 * f.coeff m20 * f.coeff m02 := by
    have hΔq : ((B ^ 2 - A * C : ℤ) : ℚ) < 0 := by exact_mod_cast hΔ_neg
    push_cast at hΔq
    rw [hA, hB, hC] at hΔq
    linarith
  exact ⟨hc20_pos, hc02_pos, hdisc_q⟩

/-- **Exact degree-`≤ 2` positive-definite / degree-`≥ 3` frontier collapse of `NotOntoNat`**:
Alpöge's `NotOntoNat` conjecture is equivalent to proving `NotOntoNat` strictly for positive
definite elliptic quadratics (`totalDegree ≤ 2`, `f_{2,0} > 0`, `f_{0,2} > 0`,
`f_{1,1}² < 4 f_{2,0} f_{0,2}`) and polynomials of `totalDegree ≥ 3`. -/
theorem notOntoNat_iff_posDef_quadratic_and_totalDegree_ge_three :
    NotOntoNat ↔
      (∀ f : BinaryPolynomial, f.totalDegree ≤ 2 →
        0 < f.coeff m20 → 0 < f.coeff m02 →
        f.coeff m11 ^ 2 < 4 * f.coeff m20 * f.coeff m02 →
        Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ)) ∧
      (∀ f : BinaryPolynomial, 3 ≤ f.totalDegree →
        Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ)) := by
  constructor
  · intro h
    exact ⟨fun f _ _ _ _ => h f, fun f _ => h f⟩
  · rintro ⟨hquad, hhigh⟩ f
    by_cases hdeg : f.totalDegree ≤ 2
    · by_cases hpos : 0 < f.coeff m20 ∧ 0 < f.coeff m02 ∧
          f.coeff m11 ^ 2 < 4 * f.coeff m20 * f.coeff m02
      · exact hquad f hdeg hpos.1 hpos.2.1 hpos.2.2
      · exact notOntoNat_of_totalDegree_le_two_nonPosDef f hdeg hpos
    · exact hhigh f (by omega)

end TruthMines.EffectiveRothFullThueAndQuadraticNoIntPairing

