import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.IntermediateValue

/-!
# Binary Polynomial Values, Landau-Type Density Sharpness, and Sector-Packing Degree Bounds

This module formalizes and analyzes `PolynomialValues.lean` from Levent Alpöge's 2026
41-statement release (Front B: Diophantine approximation, polynomial value distribution, and
Fueter–Pólya sector bijections):

1. **Verbatim Primary Definitions (`PolynomialValues.lean`)**:
   - `BinaryPolynomial`, `evaluation`, `integerEvaluation`, `LandauFew`, `FewIfBelow`,
   - `SectorPacking` (generalized Fueter–Pólya conjecture on `{z : ℕ × ℕ | z.2 ≤ α * z.1}`),
   - `sector`, `DegreeTwo` (degree-2 rigidity for polynomial bijections on any open sector
     `sector s t` with `s < t`),
   - `FewValues`, `Sectors`, and `PolynomialValuesStatement`.

2. **Degree-`≤ 1` Settlement of `FewIfBelow` and Degree-1 / Degree-2 Necessity of `BddBelow`**:
   - `bddBelow_integerEvaluation_iff_eq_C_of_totalDegree_le_one`: an affine-linear binary
     polynomial over `ℚ` is bounded below on `ℤ × ℤ` if and only if it is constant.
   - `fewIfBelow_of_totalDegree_le_one`: unconditional proof of `FewIfBelow` for all
     `f : BinaryPolynomial` with `f.totalDegree ≤ 1`.
   - `not_landauFew_X_zero` and `not_landauFew_diff_squares`: removing `BddBelow` falsifies
     `LandauFew` both in degree `1` (`X₀`) and in degree `2` (`X₀² - X₁²`, an indefinite binary
     quadratic form of `totalDegree = 2` representing every odd integer).

3. **Unconditional Lower-Degree Half (`2 ≤ f.totalDegree`) of `SectorPacking` and `DegreeTwo`**:
   - `no_affine_injOn_of_contains_boxes`: any real affine form `c + a x + b y` mapping a subset
     `S ⊆ ℤ × ℤ` containing `(0, 0)` and arbitrarily large `L^∞` lattice boxes into `ℕ ⊆ ℝ`
     fails to be injective on `S` (via integrality of first differences and the orthogonal
     lattice shift `(-q, p)`).
   - `sector_contains_linf_boxes`: for every `s < t`, the polar sector `sector s t` contains
     arbitrarily large integer `L^∞` lattice boxes (proved via rotation and the Intermediate
     Value Theorem without inverse trigonometric functions).
   - `sectorPacking_totalDegree_ge_two` and `degreeTwo_totalDegree_ge_two`: unconditional proof
     that `2 ≤ f.totalDegree` under the hypotheses of both `SectorPacking` and `DegreeTwo`.
   - `polynomialValuesStatement_iff_reduced_core`: exact non-weakening equivalence (`↔`)
     reducing `PolynomialValuesStatement` to degree `≥ 2` in `FewIfBelow` and upper degree
     `f.totalDegree ≤ 2` (plus rationality of `α`) in `DegreeTwo` and `SectorPacking`.

4. **Constructive Degree-2 Sector Bijections (`α = p` and `α = 1 / m`)**:
   - `sectorPacking_realized_at_nat_slope`: for every integer slope `p ≥ 1`, the degree-2
     polynomial `sectorPolyNat p = (p / 2) X₀² + (1 - p / 2) X₀ + X₁` bijects
     `{z : ℕ × ℕ | (z.2 : ℝ) ≤ (p : ℝ) * z.1}` onto `Set.range (Nat.cast : ℕ → ℝ)`.
   - `sectorPacking_realized_at_inv_nat_slope`: for every reciprocal integer slope `1 / m`
     (`m ≥ 1`), the sheared degree-2 polynomial `sectorPolyInvNat m` bijects
     `{z : ℕ × ℕ | (z.2 : ℝ) ≤ (1 / (m : ℝ)) * z.1}` onto `Set.range (Nat.cast : ℕ → ℝ)`.

## Primary References
* Levent Alpöge, `PolynomialValues.lean`, in `nielsr/alpoge-lean-statements` (2026-12-07):
  https://huggingface.co/datasets/nielsr/alpoge-lean-statements
* Compiled statements PDF:
  https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf
* Structural analysis note:
  https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace TruthMines.RothThueAndSkolemPositivity

/-! ## Section 1: Verbatim Primary Definitions from `PolynomialValues.lean` -/

/-- Binary polynomials over `ℚ` (`MvPolynomial (Fin 2) ℚ`), verbatim from
`PolynomialValues.lean`. -/
abbrev BinaryPolynomial : Type := MvPolynomial (Fin 2) ℚ

/-- Rational evaluation `f(z₁, z₂)` of a binary polynomial, verbatim from
`PolynomialValues.lean`. -/
def evaluation (f : BinaryPolynomial) (z : ℚ × ℚ) : ℚ := MvPolynomial.eval ![z.1, z.2] f

/-- Integer evaluation `f(z₁, z₂)` at `(z₁, z₂) ∈ ℤ × ℤ`, verbatim from
`PolynomialValues.lean`. -/
def integerEvaluation (f : BinaryPolynomial) (z : ℤ × ℤ) : ℚ :=
  evaluation f ((z.1 : ℚ), (z.2 : ℚ))

/-- Landau-type `O(N / √(log N))` value-count bound on `Set.range (integerEvaluation f)`,
verbatim from `PolynomialValues.lean`. -/
def LandauFew (f : BinaryPolynomial) : Prop :=
  ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℚ,
    (∀ r ∈ T, r ∈ Set.range (integerEvaluation f) ∧ |(r : ℝ)| ≤ N) →
      (T.card : ℝ) ≤ C * N / Real.sqrt (Real.log N)

/-- Every binary rational polynomial whose values on `ℤ × ℤ` are bounded below satisfies
`LandauFew`, verbatim from `PolynomialValues.lean`. -/
def FewIfBelow : Prop :=
  ∀ f : BinaryPolynomial, BddBelow (Set.range (integerEvaluation f)) → LandauFew f

/-- Generalized Fueter–Pólya sector-packing rigidity on `{z : ℕ × ℕ | z.2 ≤ α * z.1}`,
verbatim from `PolynomialValues.lean`. -/
def SectorPacking : Prop :=
  ∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α →
    Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ)) →
      f.totalDegree = 2 ∧ ¬ Irrational α

/-- Closed polar sector `{r (cos θ, sin θ) | 0 ≤ r, s ≤ θ ≤ t} ⊆ ℝ × ℝ`,
verbatim from `PolynomialValues.lean`. -/
def sector (s t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ s ≤ θ ∧ θ ≤ t ∧ z = (r * Real.cos θ, r * Real.sin θ)}

/-- Degree-2 rigidity for polynomial bijections from integer points in any open polar sector
`sector s t` (`s < t`) onto `ℕ ⊆ ℝ`, verbatim from `PolynomialValues.lean`. -/
def DegreeTwo : Prop :=
  ∀ (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ), s < t →
    Set.BijOn (fun z : ℤ × ℤ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t}
      (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree = 2

/-- Alias `FewValues := FewIfBelow`, verbatim from `PolynomialValues.lean`. -/
def FewValues : Prop := FewIfBelow

/-- Alias `Sectors := DegreeTwo ∧ SectorPacking`, verbatim from `PolynomialValues.lean`. -/
def Sectors : Prop := DegreeTwo ∧ SectorPacking

/-- Full `PolynomialValues.Statement` (`FewValues ∧ Sectors`), verbatim from
`PolynomialValues.lean`. -/
def PolynomialValuesStatement : Prop := FewValues ∧ Sectors

/-! ## Section 2: Affine Decomposition, Degree-`≤ 1` Settlement of `FewIfBelow`, and Sharpness -/

private lemma fin2_finsupp_sum_eq (d : Fin 2 →₀ ℕ) :
    (d.sum fun _ e => e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Fin.sum_univ_two d

private lemma mv_coeff_add {R : Type*} [CommSemiring R] (m : Fin 2 →₀ ℕ)
    (p q : MvPolynomial (Fin 2) R) : (p + q).coeff m = p.coeff m + q.coeff m :=
  rfl

/-- Any binary polynomial `f : MvPolynomial (Fin 2) R` of total degree at most `1` is equal to
its explicit affine expansion `C c₀ + C c₁ * X 0 + C c₂ * X 1`. -/
theorem eq_affine_of_totalDegree_le_one {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin 2) R) (hdeg : f.totalDegree ≤ 1) :
    f = MvPolynomial.C (f.coeff 0) +
        MvPolynomial.C (f.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
        MvPolynomial.C (f.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1 := by
  ext d
  rw [mv_coeff_add, mv_coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_C, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
  by_cases hd01 : d 0 + d 1 ≤ 1
  · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
    · rcases Nat.eq_zero_or_pos (d 1) with h1 | h1
      · have hd : d = 0 := by
          ext i
          fin_cases i <;> simp [h0, h1]
        subst hd
        have hs0 : Finsupp.single (0 : Fin 2) 1 ≠ 0 := by
          intro h
          have := Finsupp.ext_iff.mp h 0
          simp at this
        have hs1 : Finsupp.single (1 : Fin 2) 1 ≠ 0 := by
          intro h
          have := Finsupp.ext_iff.mp h 1
          simp at this
        simp [hs0, hs1]
      · have h1_eq : d 1 = 1 := by omega
        have hd : d = Finsupp.single 1 1 := by
          ext i
          fin_cases i <;> simp [h0, h1_eq]
        subst hd
        have h0_ne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
          intro h
          have := Finsupp.ext_iff.mp h 1
          simp at this
        have h01_ne : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
          intro h
          have := Finsupp.ext_iff.mp h 0
          simp at this
        simp [h0_ne, h01_ne]
    · have h0_eq : d 0 = 1 := by omega
      have h1_eq : d 1 = 0 := by omega
      have hd : d = Finsupp.single 0 1 := by
        ext i
        fin_cases i <;> simp [h0_eq, h1_eq]
      subst hd
      have h0_ne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h
        have := Finsupp.ext_iff.mp h 0
        simp at this
      have h10_ne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
        intro h
        have := Finsupp.ext_iff.mp h 0
        simp at this
      simp [h0_ne, h10_ne]
  · have hnot_mem : d ∉ f.support := by
      intro hmem
      have hle := MvPolynomial.le_totalDegree hmem
      rw [fin2_finsupp_sum_eq] at hle
      omega
    have hcoeff0 : f.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hnot_mem
    have hne0 : (0 : Fin 2 →₀ ℕ) ≠ d := by
      intro h; subst h; simp at hd01
    have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ d := by
      intro h; subst h; simp at hd01
    have hne2 : Finsupp.single (1 : Fin 2) 1 ≠ d := by
      intro h; subst h; simp at hd01
    simp [hcoeff0, hne0, hne1, hne2]

lemma eval_eq_affine_of_totalDegree_le_one {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin 2) R) (hdeg : f.totalDegree ≤ 1) (x y : R) :
    MvPolynomial.eval ![x, y] f =
      f.coeff 0 + f.coeff (Finsupp.single 0 1) * x + f.coeff (Finsupp.single 1 1) * y := by
  conv_lhs => rw [eq_affine_of_totalDegree_le_one f hdeg]
  simp

/-- An affine-linear rational binary polynomial (`f.totalDegree ≤ 1`) is bounded below on `ℤ × ℤ`
if and only if it is constant (`f = C (f.coeff 0)`). -/
theorem bddBelow_integerEvaluation_iff_eq_C_of_totalDegree_le_one
    (f : BinaryPolynomial) (hdeg : f.totalDegree ≤ 1) :
    BddBelow (Set.range (integerEvaluation f)) ↔ f = MvPolynomial.C (f.coeff 0) := by
  constructor
  · rintro ⟨B, hB⟩
    set c := f.coeff 0
    set a := f.coeff (Finsupp.single 0 1)
    set b := f.coeff (Finsupp.single 1 1)
    have heval : ∀ x y : ℤ, integerEvaluation f (x, y) = c + a * (x : ℚ) + b * (y : ℚ) := by
      intro x y
      unfold integerEvaluation evaluation
      exact eval_eq_affine_of_totalDegree_le_one f hdeg (x : ℚ) (y : ℚ)
    have ha0 : a = 0 := by
      by_contra ha
      rcases lt_or_gt_of_ne ha with haneg | hapos
      · obtain ⟨k, hk⟩ := exists_nat_gt ((c - B) / (-a))
        have hmem : integerEvaluation f ((k : ℤ), 0) ∈ Set.range (integerEvaluation f) :=
          ⟨((k : ℤ), 0), rfl⟩
        have hle := hB hmem
        rw [heval] at hle
        push_cast at hle
        have hmul : c - B < (-a) * (k : ℚ) := (div_lt_iff₀' (neg_pos.mpr haneg)).mp hk
        linarith
      · obtain ⟨k, hk⟩ := exists_nat_gt ((c - B) / a)
        have hmem : integerEvaluation f (-(k : ℤ), 0) ∈ Set.range (integerEvaluation f) :=
          ⟨(-(k : ℤ), 0), rfl⟩
        have hle := hB hmem
        rw [heval] at hle
        push_cast at hle
        have hmul : c - B < a * (k : ℚ) := (div_lt_iff₀' hapos).mp hk
        linarith
    have hb0 : b = 0 := by
      by_contra hb
      rcases lt_or_gt_of_ne hb with hbneg | hbpos
      · obtain ⟨k, hk⟩ := exists_nat_gt ((c - B) / (-b))
        have hmem : integerEvaluation f (0, (k : ℤ)) ∈ Set.range (integerEvaluation f) :=
          ⟨(0, (k : ℤ)), rfl⟩
        have hle := hB hmem
        rw [heval] at hle
        push_cast at hle
        have hmul : c - B < (-b) * (k : ℚ) := (div_lt_iff₀' (neg_pos.mpr hbneg)).mp hk
        linarith
      · obtain ⟨k, hk⟩ := exists_nat_gt ((c - B) / b)
        have hmem : integerEvaluation f (0, -(k : ℤ)) ∈ Set.range (integerEvaluation f) :=
          ⟨(0, -(k : ℤ)), rfl⟩
        have hle := hB hmem
        rw [heval] at hle
        push_cast at hle
        have hmul : c - B < b * (k : ℚ) := (div_lt_iff₀' hbpos).mp hk
        linarith
    rw [eq_affine_of_totalDegree_le_one f hdeg]
    simp [c, a, b, ha0, hb0]
  · intro hf
    refine ⟨f.coeff 0, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [hf]
    simp [integerEvaluation, evaluation]

/-- Every constant rational binary polynomial satisfies `LandauFew` (with constant `C = 1`). -/
theorem landauFew_C (c : ℚ) : LandauFew (MvPolynomial.C c) := by
  refine ⟨1, fun N hN T hT => ?_⟩
  have hsub : T ⊆ {c} := by
    intro r hr
    rcases (hT r hr).1 with ⟨z, hz⟩
    simp only [integerEvaluation, evaluation, MvPolynomial.eval_C] at hz
    exact Finset.mem_singleton.mpr hz.symm
  have hcard_nat : T.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
  have hcard : (T.card : ℝ) ≤ 1 := by exact_mod_cast hcard_nat
  have hN_pos : 0 < N := by linarith
  have hlog_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.mpr hlog_pos
  have hlog_add_le : Real.log N + 1 ≤ N := by
    have hexp := Real.add_one_le_exp (Real.log N)
    rwa [Real.exp_log hN_pos] at hexp
  have hsqrt_le_N : Real.sqrt (Real.log N) ≤ N := by
    set u := Real.sqrt (Real.log N)
    have hu_sq : u ^ 2 = Real.log N := Real.sq_sqrt (le_of_lt hlog_pos)
    have hu_le : u ≤ u ^ 2 + 1 := by nlinarith [(sq_nonneg (u - 1))]
    linarith
  have hone_le : 1 ≤ 1 * N / Real.sqrt (Real.log N) := by
    rw [one_mul, one_le_div hsqrt_pos]
    exact hsqrt_le_N
  exact le_trans hcard hone_le

/-- Unconditional proof of `FewIfBelow` for all binary polynomials of total degree at most `1`. -/
theorem fewIfBelow_of_totalDegree_le_one (f : BinaryPolynomial)
    (hdeg : f.totalDegree ≤ 1) (hbdd : BddBelow (Set.range (integerEvaluation f))) :
    LandauFew f := by
  rw [(bddBelow_integerEvaluation_iff_eq_C_of_totalDegree_le_one f hdeg).mp hbdd]
  exact landauFew_C (f.coeff 0)

/-- General obstruction to `LandauFew`: any binary polynomial representing every positive odd
integer `2k + 1` (`k : ℕ`) on `ℤ × ℤ` has positive integer density `≥ 1 / 2` and violates
`LandauFew`. -/
lemma not_landauFew_of_represents_odd_nats (f : BinaryPolynomial)
    (hodd : ∀ k : ℕ, ((2 * k + 1 : ℕ) : ℚ) ∈ Set.range (integerEvaluation f)) :
    ¬ LandauFew f := by
  rintro ⟨C, hC⟩
  set M : ℝ := 2 * max C 0 + 3
  have hM_pos : 0 < M := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp (M ^ 2))
  have hexp_gt_two : (2 : ℝ) < Real.exp (M ^ 2) := by
    have h1 : (2 : ℝ) < M ^ 2 + 1 := by
      have : (3 : ℝ) ≤ M := by
        dsimp only [M]
        linarith [le_max_right C 0]
      nlinarith
    exact lt_of_lt_of_le h1 (Real.add_one_le_exp (M ^ 2))
  set N : ℝ := (2 * K + 1 : ℝ)
  have hexp_le_N : Real.exp (M ^ 2) ≤ N := by
    have : (K : ℝ) ≤ N := by dsimp only [N]; linarith
    linarith
  have hN_ge_two : 2 ≤ N := le_of_lt (lt_of_lt_of_le hexp_gt_two hexp_le_N)
  let oddCast : ℕ → ℚ := fun k => ((2 * k + 1 : ℕ) : ℚ)
  have hodd_inj : Function.Injective oddCast := by
    intro a b hab
    have hnat : 2 * a + 1 = 2 * b + 1 := Nat.cast_injective hab
    omega
  set T : Finset ℚ := (Finset.range (K + 1)).image oddCast
  have hT_card : T.card = K + 1 := by
    rw [Finset.card_image_of_injective _ hodd_inj, Finset.card_range]
  have hT_ok : ∀ r ∈ T, r ∈ Set.range (integerEvaluation f) ∧ |(r : ℝ)| ≤ N := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨k, hk_mem, rfl⟩
    have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    refine ⟨hodd k, ?_⟩
    dsimp only [oddCast, N]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    have hk_real : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_le
    linarith
  have hbound := hC N hN_ge_two T hT_ok
  have hlog_ge : M ^ 2 ≤ Real.log N := by
    have h1 := Real.log_le_log (Real.exp_pos (M ^ 2)) hexp_le_N
    rwa [Real.log_exp] at h1
  have hsqrt_ge : M ≤ Real.sqrt (Real.log N) := by
    have h1 := Real.sqrt_le_sqrt hlog_ge
    rwa [Real.sqrt_sq (le_of_lt hM_pos)] at h1
  have hsqrt_pos : 0 < Real.sqrt (Real.log N) := lt_of_lt_of_le hM_pos hsqrt_ge
  have hN_pos : 0 < N := by linarith
  have hupper : C * N / Real.sqrt (Real.log N) < N / 2 := by
    have hC_le : C ≤ max C 0 := le_max_left C 0
    have h1 : C * N / Real.sqrt (Real.log N) ≤ max C 0 * N / Real.sqrt (Real.log N) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (le_of_lt hN_pos))
        (le_of_lt hsqrt_pos)
    have h2 : max C 0 * N / Real.sqrt (Real.log N) ≤ max C 0 * N / M :=
      div_le_div_of_nonneg_left (mul_nonneg (le_max_right C 0) (le_of_lt hN_pos)) hM_pos hsqrt_ge
    have h3 : max C 0 * N / M < N / 2 := by
      rw [div_lt_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 2)]
      have h2C : 2 * max C 0 < M := by dsimp only [M]; linarith
      nlinarith
    exact lt_of_le_of_lt (le_trans h1 h2) h3
  have hN_half_lt : N / 2 < (T.card : ℝ) := by
    rw [hT_card]
    dsimp only [N]
    push_cast
    linarith
  linarith

/-- Degree-1 sharpness of `BddBelow`: `f = X₀` is unbounded below on `ℤ × ℤ` and violates
`LandauFew`. -/
theorem not_landauFew_X_zero : ¬ LandauFew (MvPolynomial.X 0) := by
  apply not_landauFew_of_represents_odd_nats
  intro k
  refine ⟨(((2 * k + 1 : ℕ) : ℤ), 0), ?_⟩
  simp [integerEvaluation, evaluation]

/-- Degree-2 sharpness of `BddBelow`: the indefinite binary quadratic form `f = X₀² - X₁²`
has `f.totalDegree = 2`, is unbounded below on `ℤ × ℤ`, and violates `LandauFew` because
`(k + 1)² - k² = 2k + 1` represents every odd integer. -/
theorem not_landauFew_diff_squares :
    ¬ LandauFew (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) := by
  apply not_landauFew_of_represents_odd_nats
  intro k
  refine ⟨((k : ℤ) + 1, (k : ℤ)), ?_⟩
  simp only [integerEvaluation, evaluation, map_sub, map_pow, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

/-! ## Section 3: Unconditional Lower-Degree Half (`2 ≤ f.totalDegree`) of `SectorPacking` & `DegreeTwo` -/

/-- Orthogonal lattice collision obstruction: no real affine form `g(x, y) = c + a x + b y`
can map a subset `S ⊆ ℤ × ℤ` containing arbitrarily large `L^∞` lattice boxes injectively into
`Set.range (Nat.cast : ℕ → ℝ)`. -/
theorem no_affine_injOn_of_contains_boxes
    (S : Set (ℤ × ℤ))
    (hboxes : ∀ M : ℕ, ∃ X Y : ℤ, ∀ dx dy : ℤ,
      |dx| ≤ (M : ℤ) → |dy| ≤ (M : ℤ) → (X + dx, Y + dy) ∈ S)
    (c a b : ℝ)
    (hmaps : Set.MapsTo (fun z : ℤ × ℤ => c + a * (z.1 : ℝ) + b * (z.2 : ℝ))
      S (Set.range (Nat.cast : ℕ → ℝ)))
    (hinj : Set.InjOn (fun z : ℤ × ℤ => c + a * (z.1 : ℝ) + b * (z.2 : ℝ)) S) :
    False := by
  obtain ⟨X₁, Y₁, hbox1⟩ := hboxes 1
  have h00 : (X₁, Y₁) ∈ S := by
    simpa using hbox1 0 0 (by norm_num) (by norm_num)
  have h10 : (X₁ + 1, Y₁) ∈ S := by
    simpa using hbox1 1 0 (by norm_num) (by norm_num)
  have h01 : (X₁, Y₁ + 1) ∈ S := by
    simpa using hbox1 0 1 (by norm_num) (by norm_num)
  rcases hmaps h00 with ⟨n₀, hn₀⟩
  rcases hmaps h10 with ⟨n₁, hn₁⟩
  rcases hmaps h01 with ⟨n₂, hn₂⟩
  dsimp only at hn₀ hn₁ hn₂
  set p : ℤ := (n₁ : ℤ) - (n₀ : ℤ)
  set q : ℤ := (n₂ : ℤ) - (n₀ : ℤ)
  have ha : a = (p : ℝ) := by
    dsimp only [p]
    push_cast at hn₁ ⊢
    linarith
  have hb : b = (q : ℝ) := by
    dsimp only [q]
    push_cast at hn₂ ⊢
    linarith
  by_cases hpq : p = 0 ∧ q = 0
  · have hval_eq :
        c + a * (X₁ : ℝ) + b * (Y₁ : ℝ) = c + a * ((X₁ + 1 : ℤ) : ℝ) + b * (Y₁ : ℝ) := by
      rw [ha, hb, hpq.1, hpq.2]
      simp
    have hpair_eq := hinj h00 h10 hval_eq
    have : X₁ = X₁ + 1 := congrArg Prod.fst hpair_eq
    omega
  · set M₂ : ℕ := p.natAbs + q.natAbs
    obtain ⟨X₂, Y₂, hbox2⟩ := hboxes M₂
    have hz₀ : (X₂, Y₂) ∈ S := by
      simpa using hbox2 0 0 (by positivity) (by positivity)
    have hdx : |-q| ≤ (M₂ : ℤ) := by
      rw [abs_neg, ← Int.natCast_natAbs]
      dsimp only [M₂]
      omega
    have hdy : |p| ≤ (M₂ : ℤ) := by
      rw [← Int.natCast_natAbs]
      dsimp only [M₂]
      omega
    have hz₁ : (X₂ + (-q), Y₂ + p) ∈ S := hbox2 (-q) p hdx hdy
    have hval_eq :
        c + a * ((X₂ + (-q) : ℤ) : ℝ) + b * ((Y₂ + p : ℤ) : ℝ) =
          c + a * (X₂ : ℝ) + b * (Y₂ : ℝ) := by
      rw [ha, hb]
      push_cast
      ring
    have hpair_eq := hinj hz₁ hz₀ hval_eq
    have hq0 : q = 0 := by
      have := congrArg Prod.fst hpair_eq
      omega
    have hp0 : p = 0 := by
      have := congrArg Prod.snd hpair_eq
      omega
    exact hpq ⟨hp0, hq0⟩

/-- Unconditional proof of the lower-degree half `2 ≤ f.totalDegree` of `SectorPacking`:
for every positive slope `α > 0`, no binary polynomial of total degree `≤ 1` can map
`{z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1}` bijectively onto `Set.range (Nat.cast : ℕ → ℝ)`. -/
theorem sectorPacking_totalDegree_ge_two (α : ℝ) (f : MvPolynomial (Fin 2) ℝ)
    (hα : 0 < α)
    (hbij : Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | (z.2 : ℝ) ≤ α * z.1} (Set.range (Nat.cast : ℕ → ℝ))) :
    2 ≤ f.totalDegree := by
  by_contra hlt
  have hdeg : f.totalDegree ≤ 1 := by omega
  set c := f.coeff 0
  set a := f.coeff (Finsupp.single 0 1)
  set b := f.coeff (Finsupp.single 1 1)
  let S' : Set (ℤ × ℤ) := {w | 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ (w.2 : ℝ) ≤ α * (w.1 : ℝ)}
  have hboxes : ∀ M : ℕ, ∃ X Y : ℤ, ∀ dx dy : ℤ,
      |dx| ≤ (M : ℤ) → |dy| ≤ (M : ℤ) → (X + dx, Y + dy) ∈ S' := by
    intro M
    obtain ⟨K, hK⟩ := exists_nat_gt ((2 * (M : ℝ) + 1) / α)
    refine ⟨(M : ℤ) + (K : ℤ), (M : ℤ), ?_⟩
    intro dx dy hdx hdy
    rcases abs_le.mp hdx with ⟨hdx_lo, hdx_hi⟩
    rcases abs_le.mp hdy with ⟨hdy_lo, hdy_hi⟩
    refine ⟨by omega, by omega, ?_⟩
    have hmul : 2 * (M : ℝ) + 1 < α * (K : ℝ) := (div_lt_iff₀' hα).mp hK
    have hx_ge : (K : ℝ) ≤ (((M : ℤ) + (K : ℤ) + dx : ℤ) : ℝ) := by
      have : (K : ℤ) ≤ (M : ℤ) + (K : ℤ) + dx := by omega
      exact_mod_cast this
    have hy_le : (((M : ℤ) + dy : ℤ) : ℝ) ≤ 2 * (M : ℝ) := by
      have : (M : ℤ) + dy ≤ 2 * (M : ℤ) := by omega
      exact_mod_cast this
    nlinarith
  have hmaps : Set.MapsTo (fun z : ℤ × ℤ => c + a * (z.1 : ℝ) + b * (z.2 : ℝ))
      S' (Set.range (Nat.cast : ℕ → ℝ)) := by
    intro w hw
    let z : ℕ × ℕ := (w.1.toNat, w.2.toNat)
    have hz1 : (z.1 : ℝ) = (w.1 : ℝ) := by
      dsimp only [z]
      exact_mod_cast Int.toNat_of_nonneg hw.1
    have hz2 : (z.2 : ℝ) = (w.2 : ℝ) := by
      dsimp only [z]
      exact_mod_cast Int.toNat_of_nonneg hw.2.1
    have hz_mem : z ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} := by
      show (z.2 : ℝ) ≤ α * (z.1 : ℝ)
      rw [hz1, hz2]
      exact hw.2.2
    have himg := hbij.mapsTo hz_mem
    have heq : MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f =
        c + a * (w.1 : ℝ) + b * (w.2 : ℝ) := by
      rw [hz1, hz2]
      exact eval_eq_affine_of_totalDegree_le_one f hdeg (w.1 : ℝ) (w.2 : ℝ)
    rwa [heq] at himg
  have hinj : Set.InjOn (fun z : ℤ × ℤ => c + a * (z.1 : ℝ) + b * (z.2 : ℝ)) S' := by
    intro w₁ hw₁ w₂ hw₂ hval
    let z₁ : ℕ × ℕ := (w₁.1.toNat, w₁.2.toNat)
    let z₂ : ℕ × ℕ := (w₂.1.toNat, w₂.2.toNat)
    have hz₁1 : (z₁.1 : ℝ) = (w₁.1 : ℝ) := by
      dsimp only [z₁]; exact_mod_cast Int.toNat_of_nonneg hw₁.1
    have hz₁2 : (z₁.2 : ℝ) = (w₁.2 : ℝ) := by
      dsimp only [z₁]; exact_mod_cast Int.toNat_of_nonneg hw₁.2.1
    have hz₂1 : (z₂.1 : ℝ) = (w₂.1 : ℝ) := by
      dsimp only [z₂]; exact_mod_cast Int.toNat_of_nonneg hw₂.1
    have hz₂2 : (z₂.2 : ℝ) = (w₂.2 : ℝ) := by
      dsimp only [z₂]; exact_mod_cast Int.toNat_of_nonneg hw₂.2.1
    have hz₁_mem : z₁ ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} := by
      show (z₁.2 : ℝ) ≤ α * (z₁.1 : ℝ); rw [hz₁1, hz₁2]; exact hw₁.2.2
    have hz₂_mem : z₂ ∈ {z : ℕ × ℕ | (z.2 : ℝ) ≤ α * z.1} := by
      show (z₂.2 : ℝ) ≤ α * (z₂.1 : ℝ); rw [hz₂1, hz₂2]; exact hw₂.2.2
    have heval_eq :
        MvPolynomial.eval ![(z₁.1 : ℝ), (z₁.2 : ℝ)] f =
          MvPolynomial.eval ![(z₂.1 : ℝ), (z₂.2 : ℝ)] f := by
      rw [hz₁1, hz₁2, hz₂1, hz₂2,
        eval_eq_affine_of_totalDegree_le_one f hdeg (w₁.1 : ℝ) (w₁.2 : ℝ),
        eval_eq_affine_of_totalDegree_le_one f hdeg (w₂.1 : ℝ) (w₂.2 : ℝ)]
      exact hval
    have hz_eq := hbij.injOn hz₁_mem hz₂_mem heval_eq
    have hw1_eq : w₁.1 = w₂.1 := by
      have h1 : (z₁.1 : ℤ) = (z₂.1 : ℤ) := congrArg (fun z : ℕ × ℕ => (z.1 : ℤ)) hz_eq
      simpa [z₁, z₂, Int.toNat_of_nonneg hw₁.1, Int.toNat_of_nonneg hw₂.1] using h1
    have hw2_eq : w₁.2 = w₂.2 := by
      have h2 : (z₁.2 : ℤ) = (z₂.2 : ℤ) := congrArg (fun z : ℕ × ℕ => (z.2 : ℤ)) hz_eq
      simpa [z₁, z₂, Int.toNat_of_nonneg hw₁.2.1, Int.toNat_of_nonneg hw₂.2.1] using h2
    exact Prod.ext hw1_eq hw2_eq
  exact no_affine_injOn_of_contains_boxes S' hboxes c a b hmaps hinj

/-- Polar cone IVT lemma: for every open angular interval `s < t`, `{w : ℤ × ℤ | (w.1, w.2) ∈ sector s t}`
contains arbitrarily large `L^∞` integer boxes. -/
theorem sector_contains_linf_boxes (s t : ℝ) (hst : s < t) (M : ℕ) :
    ∃ X Y : ℤ, ∀ dx dy : ℤ,
      |dx| ≤ (M : ℤ) → |dy| ≤ (M : ℤ) →
        (((X + dx : ℤ) : ℝ), ((Y + dy : ℤ) : ℝ)) ∈ sector s t := by
  set δ : ℝ := min ((t - s) / 2) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hδ_le_half : δ ≤ (t - s) / 2 := min_le_left _ _
  set θ₀ : ℝ := s + δ
  have hpi_gt_three : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsin_δ_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith)
  have hcos_δ_pos : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set ρ : ℝ := (M : ℝ) + 1
  have hρ_pos : 0 < ρ := by positivity
  set r : ℝ := 2 * ρ + (2 * ρ * Real.cos δ) / Real.sin δ + 1
  set X : ℤ := ⌊r * Real.cos θ₀⌋
  set Y : ℤ := ⌊r * Real.sin θ₀⌋
  refine ⟨X, Y, ?_⟩
  intro dx dy hdx hdy
  set u : ℝ := ((X + dx : ℤ) : ℝ)
  set v : ℝ := ((Y + dy : ℤ) : ℝ)
  have hu_dist : |u - r * Real.cos θ₀| ≤ ρ := by
    have hfl_le : (X : ℝ) ≤ r * Real.cos θ₀ := Int.floor_le _
    have hlt_fl : r * Real.cos θ₀ < (X : ℝ) + 1 := Int.lt_floor_add_one _
    have hdx_r : |(dx : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hdx
    rcases abs_le.mp hdx_r with ⟨hdx_lo, hdx_hi⟩
    have hu_eq : u = (X : ℝ) + (dx : ℝ) := by dsimp only [u]; push_cast; rfl
    rw [abs_le]
    dsimp only [ρ]
    constructor <;> linarith
  have hv_dist : |v - r * Real.sin θ₀| ≤ ρ := by
    have hfl_le : (Y : ℝ) ≤ r * Real.sin θ₀ := Int.floor_le _
    have hlt_fl : r * Real.sin θ₀ < (Y : ℝ) + 1 := Int.lt_floor_add_one _
    have hdy_r : |(dy : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hdy
    rcases abs_le.mp hdy_r with ⟨hdy_lo, hdy_hi⟩
    have hv_eq : v = (Y : ℝ) + (dy : ℝ) := by dsimp only [v]; push_cast; rfl
    rw [abs_le]
    dsimp only [ρ]
    constructor <;> linarith
  set u' : ℝ := u * Real.cos θ₀ + v * Real.sin θ₀
  set v' : ℝ := -u * Real.sin θ₀ + v * Real.cos θ₀
  have hcos_le : |Real.cos θ₀| ≤ 1 := Real.abs_cos_le_one θ₀
  have hsin_le : |Real.sin θ₀| ≤ 1 := Real.abs_sin_le_one θ₀
  have hu'_diff : |u' - r| ≤ 2 * ρ := by
    have hid : u' - r =
        (u - r * Real.cos θ₀) * Real.cos θ₀ + (v - r * Real.sin θ₀) * Real.sin θ₀ := by
      calc u' - r = u * Real.cos θ₀ + v * Real.sin θ₀ -
              r * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
        _ = (u - r * Real.cos θ₀) * Real.cos θ₀ + (v - r * Real.sin θ₀) * Real.sin θ₀ := by
            ring
    rw [hid]
    calc |(u - r * Real.cos θ₀) * Real.cos θ₀ + (v - r * Real.sin θ₀) * Real.sin θ₀|
        ≤ |(u - r * Real.cos θ₀) * Real.cos θ₀| + |(v - r * Real.sin θ₀) * Real.sin θ₀| :=
          abs_add_le _ _
      _ = |u - r * Real.cos θ₀| * |Real.cos θ₀| + |v - r * Real.sin θ₀| * |Real.sin θ₀| := by
          rw [abs_mul, abs_mul]
      _ ≤ ρ * 1 + ρ * 1 := by
          gcongr
      _ = 2 * ρ := by ring
  have hv'_abs : |v'| ≤ 2 * ρ := by
    have hid : v' =
        -(u - r * Real.cos θ₀) * Real.sin θ₀ + (v - r * Real.sin θ₀) * Real.cos θ₀ := by
      dsimp only [v']
      ring
    rw [hid]
    calc |-(u - r * Real.cos θ₀) * Real.sin θ₀ + (v - r * Real.sin θ₀) * Real.cos θ₀|
        ≤ |-(u - r * Real.cos θ₀) * Real.sin θ₀| + |(v - r * Real.sin θ₀) * Real.cos θ₀| :=
          abs_add_le _ _
      _ = |u - r * Real.cos θ₀| * |Real.sin θ₀| + |v - r * Real.sin θ₀| * |Real.cos θ₀| := by
          rw [abs_mul, abs_mul, abs_neg]
      _ ≤ ρ * 1 + ρ * 1 := by
          gcongr
      _ = 2 * ρ := by ring
  have hu'_ge : r - 2 * ρ ≤ u' := by
    have h1 := (abs_le.mp hu'_diff).1
    linarith
  have hr_sub : r - 2 * ρ = (2 * ρ * Real.cos δ) / Real.sin δ + 1 := by
    dsimp only [r]; ring
  have hu'_pos : 0 < u' := by
    have hdiv_nonneg : 0 ≤ (2 * ρ * Real.cos δ) / Real.sin δ :=
      div_nonneg (by positivity) (le_of_lt hsin_δ_pos)
    linarith
  have hwedge : |v'| * Real.cos δ ≤ u' * Real.sin δ := by
    calc |v'| * Real.cos δ ≤ (2 * ρ) * Real.cos δ :=
          mul_le_mul_of_nonneg_right hv'_abs (le_of_lt hcos_δ_pos)
      _ = ((2 * ρ * Real.cos δ) / Real.sin δ) * Real.sin δ := by
          rw [div_mul_cancel₀ _ (ne_of_gt hsin_δ_pos)]
      _ ≤ (r - 2 * ρ) * Real.sin δ := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hsin_δ_pos)
          linarith
      _ ≤ u' * Real.sin δ :=
          mul_le_mul_of_nonneg_right hu'_ge (le_of_lt hsin_δ_pos)
  let hfun : ℝ → ℝ := fun φ => u' * Real.sin φ - v' * Real.cos φ
  have hcont : ContinuousOn hfun (Set.Icc (-δ) δ) := by
    unfold hfun
    fun_prop
  have h_left : hfun (-δ) ≤ 0 := by
    dsimp only [hfun]
    rw [Real.sin_neg, Real.cos_neg]
    have h1 : -v' * Real.cos δ ≤ u' * Real.sin δ := by
      have : -v' ≤ |v'| := neg_le_abs v'
      nlinarith
    linarith
  have h_right : 0 ≤ hfun δ := by
    dsimp only [hfun]
    have h1 : v' * Real.cos δ ≤ u' * Real.sin δ := by
      have : v' ≤ |v'| := le_abs_self v'
      nlinarith
    linarith
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (hfun (-δ)) (hfun δ) := ⟨h_left, h_right⟩
  obtain ⟨φ, hφ_mem, hφ_eq⟩ := intermediate_value_Icc (by linarith) hcont hzero_mem
  rcases hφ_mem with ⟨hφ_lo, hφ_hi⟩
  have hcos_φ_pos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have huv_φ : u' * Real.sin φ = v' * Real.cos φ := by
    dsimp only [hfun] at hφ_eq
    linarith
  set R : ℝ := u' / Real.cos φ
  have hR_nonneg : 0 ≤ R := le_of_lt (div_pos hu'_pos hcos_φ_pos)
  have hR_cos : R * Real.cos φ = u' := div_mul_cancel₀ u' (ne_of_gt hcos_φ_pos)
  have hR_sin : R * Real.sin φ = v' := by
    dsimp only [R]
    rw [div_mul_eq_mul_div, huv_φ, mul_div_cancel_right₀ v' (ne_of_gt hcos_φ_pos)]
  refine ⟨R, θ₀ + φ, hR_nonneg, by dsimp only [θ₀]; linarith, by dsimp only [θ₀]; linarith, ?_⟩
  have hcs0 := Real.cos_sq_add_sin_sq θ₀
  have hu_rec : R * Real.cos (θ₀ + φ) = u := by
    rw [Real.cos_add]
    calc R * (Real.cos θ₀ * Real.cos φ - Real.sin θ₀ * Real.sin φ)
        = (R * Real.cos φ) * Real.cos θ₀ - (R * Real.sin φ) * Real.sin θ₀ := by ring
      _ = u' * Real.cos θ₀ - v' * Real.sin θ₀ := by rw [hR_cos, hR_sin]
      _ = u * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by dsimp only [u', v']; ring
      _ = u := by rw [hcs0, mul_one]
  have hv_rec : R * Real.sin (θ₀ + φ) = v := by
    rw [Real.sin_add]
    calc R * (Real.sin θ₀ * Real.cos φ + Real.cos θ₀ * Real.sin φ)
        = (R * Real.cos φ) * Real.sin θ₀ + (R * Real.sin φ) * Real.cos θ₀ := by ring
      _ = u' * Real.sin θ₀ + v' * Real.cos θ₀ := by rw [hR_cos, hR_sin]
      _ = v * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by dsimp only [u', v']; ring
      _ = v := by rw [hcs0, mul_one]
  exact Prod.ext hu_rec.symm hv_rec.symm

/-- Unconditional proof of the lower-degree half `2 ≤ f.totalDegree` of `DegreeTwo`:
for every open polar sector `sector s t` (`s < t`), no binary polynomial of total degree `≤ 1`
can map `{z : ℤ × ℤ | (z.1, z.2) ∈ sector s t}` bijectively onto `Set.range (Nat.cast : ℕ → ℝ)`. -/
theorem degreeTwo_totalDegree_ge_two (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ)
    (hst : s < t)
    (hbij : Set.BijOn (fun z : ℤ × ℤ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t} (Set.range (Nat.cast : ℕ → ℝ))) :
    2 ≤ f.totalDegree := by
  by_contra hlt
  have hdeg : f.totalDegree ≤ 1 := by omega
  set c := f.coeff 0
  set a := f.coeff (Finsupp.single 0 1)
  set b := f.coeff (Finsupp.single 1 1)
  let S : Set (ℤ × ℤ) := {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t}
  have hfun_eq : (fun z : ℤ × ℤ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f) =
      (fun z : ℤ × ℤ => c + a * (z.1 : ℝ) + b * (z.2 : ℝ)) := by
    funext z
    exact eval_eq_affine_of_totalDegree_le_one f hdeg (z.1 : ℝ) (z.2 : ℝ)
  have hmaps : Set.MapsTo (fun z : ℤ × ℤ => c + a * (z.1 : ℝ) + b * (z.2 : ℝ))
      S (Set.range (Nat.cast : ℕ → ℝ)) := by
    simpa [hfun_eq] using hbij.mapsTo
  have hinj : Set.InjOn (fun z : ℤ × ℤ => c + a * (z.1 : ℝ) + b * (z.2 : ℝ)) S := by
    simpa [hfun_eq] using hbij.injOn
  exact no_affine_injOn_of_contains_boxes S (sector_contains_linf_boxes s t hst) c a b hmaps hinj

/-- Exact non-weakening equivalence (`↔`) reducing `PolynomialValuesStatement` to its superlinear
and upper-degree core:
1. `FewIfBelow` restricted to `2 ≤ f.totalDegree` (since `f.totalDegree ≤ 1` holds unconditionally),
2. `DegreeTwo` reduced from `f.totalDegree = 2` to the upper bound `f.totalDegree ≤ 2`, and
3. `SectorPacking` reduced from `f.totalDegree = 2 ∧ ¬ Irrational α` to
   `f.totalDegree ≤ 2 ∧ ¬ Irrational α`. -/
theorem polynomialValuesStatement_iff_reduced_core :
    PolynomialValuesStatement ↔
      (∀ f : BinaryPolynomial, 2 ≤ f.totalDegree →
        BddBelow (Set.range (integerEvaluation f)) → LandauFew f) ∧
      (∀ (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ), s < t →
        Set.BijOn (fun z : ℤ × ℤ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
          {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t}
          (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree ≤ 2) ∧
      (∀ (α : ℝ) (f : MvPolynomial (Fin 2) ℝ), 0 < α →
        Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
          {z | (z.2 : ℝ) ≤ α * z.1}
          (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree ≤ 2 ∧ ¬ Irrational α) := by
  unfold PolynomialValuesStatement FewValues Sectors FewIfBelow DegreeTwo SectorPacking
  constructor
  · rintro ⟨hfew, hdeg2, hsec⟩
    refine ⟨fun f _ hbdd => hfew f hbdd, ?_, ?_⟩
    · intro s t f hst hbij
      exact le_of_eq (hdeg2 s t f hst hbij)
    · intro α f hα hbij
      rcases hsec α f hα hbij with ⟨hd, hirr⟩
      exact ⟨le_of_eq hd, hirr⟩
  · rintro ⟨hfew2, hdeg_le, hsec_le⟩
    refine ⟨?_, ?_, ?_⟩
    · intro f hbdd
      by_cases hle1 : f.totalDegree ≤ 1
      · exact fewIfBelow_of_totalDegree_le_one f hle1 hbdd
      · exact hfew2 f (by omega) hbdd
    · intro s t f hst hbij
      exact le_antisymm (hdeg_le s t f hst hbij) (degreeTwo_totalDegree_ge_two s t f hst hbij)
    · intro α f hα hbij
      rcases hsec_le α f hα hbij with ⟨hle2, hirr⟩
      exact ⟨le_antisymm hle2 (sectorPacking_totalDegree_ge_two α f hα hbij), hirr⟩

/-! ## Section 4: Constructive Degree-2 Sector Bijections (`α = p` and `α = 1 / m`) -/

/-- Recursive column-start offset `∑_{k < x} (p * k + 1)` for the integer-slope sector
`{(x, y) : ℕ × ℕ | y ≤ p * x}`. -/
def triColStart (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => triColStart p x + (p * x + 1)

lemma triColStart_cast_real (p x : ℕ) :
    (triColStart p x : ℝ) =
      ((p : ℝ) / 2) * (x : ℝ) ^ 2 + (1 - (p : ℝ) / 2) * (x : ℝ) := by
  induction x with
  | zero => simp [triColStart]
  | succ x ih =>
    simp only [triColStart, Nat.cast_add, Nat.cast_mul, Nat.cast_one, ih]
    ring

lemma triColStart_mono (p : ℕ) {x₁ x₂ : ℕ} (h : x₁ ≤ x₂) :
    triColStart p x₁ ≤ triColStart p x₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    dsimp only [triColStart]
    omega

/-- Exact `ℕ`-valued pairing `natSectorPair p (x, y) = triColStart p x + y` on
`{(x, y) : ℕ × ℕ | y ≤ p * x}`. -/
def natSectorPair (p : ℕ) (z : ℕ × ℕ) : ℕ :=
  triColStart p z.1 + z.2

lemma natSectorPair_surj (p n : ℕ) :
    ∃ z : ℕ × ℕ, z.2 ≤ p * z.1 ∧ natSectorPair p z = n := by
  induction n with
  | zero =>
    exact ⟨(0, 0), Nat.zero_le _, rfl⟩
  | succ n ih =>
    rcases ih with ⟨⟨x, y⟩, hy, hpair⟩
    dsimp only at hy
    dsimp only [natSectorPair] at hpair
    by_cases hlt : y < p * x
    · refine ⟨(x, y + 1), ?_, ?_⟩
      · dsimp only; omega
      · dsimp only [natSectorPair]; omega
    · refine ⟨(x + 1, 0), Nat.zero_le _, ?_⟩
      dsimp only [natSectorPair, triColStart]
      omega

lemma natSectorPair_bijOn (p : ℕ) :
    Set.BijOn (natSectorPair p) {z : ℕ × ℕ | z.2 ≤ p * z.1} Set.univ := by
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    change z₁.2 ≤ p * z₁.1 at hz₁
    change z₂.2 ≤ p * z₂.1 at hz₂
    dsimp only [natSectorPair] at heq
    rcases lt_trichotomy z₁.1 z₂.1 with hlt | hx_eq | hgt
    · have hle : triColStart p (z₁.1 + 1) ≤ triColStart p z₂.1 :=
        triColStart_mono p (Nat.succ_le_of_lt hlt)
      dsimp only [triColStart] at hle
      omega
    · have hy_eq : z₁.2 = z₂.2 := by rw [hx_eq] at heq; omega
      exact Prod.ext hx_eq hy_eq
    · have hle : triColStart p (z₂.1 + 1) ≤ triColStart p z₁.1 :=
        triColStart_mono p (Nat.succ_le_of_lt hgt)
      dsimp only [triColStart] at hle
      omega
  · intro n _
    rcases natSectorPair_surj p n with ⟨z, hz, hzn⟩
    exact ⟨z, hz, hzn⟩

/-- Explicit degree-2 sector-packing polynomial `(p / 2) X₀² + (1 - p / 2) X₀ + X₁` for
positive integer slope `α = p`. -/
def sectorPolyNat (p : ℕ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C ((p : ℝ) / 2) * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C (1 - (p : ℝ) / 2) * MvPolynomial.X 0 +
    MvPolynomial.X 1

lemma sectorPolyNat_eval_nat (p : ℕ) (z : ℕ × ℕ) :
    MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] (sectorPolyNat p) =
      (natSectorPair p z : ℝ) := by
  unfold sectorPolyNat natSectorPair
  simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add]
  rw [triColStart_cast_real]

lemma sectorPolyNat_totalDegree (p : ℕ) (hp : 1 ≤ p) :
    (sectorPolyNat p).totalDegree = 2 := by
  apply le_antisymm
  · unfold sectorPolyNat
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
        rw [MvPolynomial.totalDegree_X]
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
        omega
    · rw [MvPolynomial.totalDegree_X]
      omega
  · set d₂ : Fin 2 →₀ ℕ := Finsupp.single 0 2
    have hcoeff : (sectorPolyNat p).coeff d₂ = (p : ℝ) / 2 := by
      unfold sectorPolyNat
      rw [mv_coeff_add, mv_coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      dsimp only [d₂]
      have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 2 := by
        intro h; have := Finsupp.ext_iff.mp h 0; simp at this
      have h11 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 2 := by
        intro h; have := Finsupp.ext_iff.mp h 0; simp at this
      simp [h01, h11]
    have hne : (sectorPolyNat p).coeff d₂ ≠ 0 := by
      rw [hcoeff]
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
      positivity
    have hmem : d₂ ∈ (sectorPolyNat p).support := MvPolynomial.mem_support_iff.mpr hne
    have hle := MvPolynomial.le_totalDegree hmem
    simpa [d₂, fin2_finsupp_sum_eq] using hle

/-- Constructive realization of `SectorPacking` for every positive integer slope `α = p` (`p ≥ 1`):
`sectorPolyNat p` has total degree `2`, `α = (p : ℝ)` is rational (`¬ Irrational (p : ℝ)`), and
`sectorPolyNat p` bijects `{z : ℕ × ℕ | (z.2 : ℝ) ≤ (p : ℝ) * z.1}` onto `Set.range (Nat.cast : ℕ → ℝ)`. -/
theorem sectorPacking_realized_at_nat_slope (p : ℕ) (hp : 1 ≤ p) :
    0 < (p : ℝ) ∧
    Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] (sectorPolyNat p))
      {z | (z.2 : ℝ) ≤ (p : ℝ) * z.1} (Set.range (Nat.cast : ℕ → ℝ)) ∧
    (sectorPolyNat p).totalDegree = 2 ∧
    ¬ Irrational (p : ℝ) := by
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hset_eq : {z : ℕ × ℕ | (z.2 : ℝ) ≤ (p : ℝ) * z.1} = {z : ℕ × ℕ | z.2 ≤ p * z.1} := by
    ext z
    change ((z.2 : ℝ) ≤ (p : ℝ) * (z.1 : ℝ)) ↔ z.2 ≤ p * z.1
    exact_mod_cast Iff.rfl
  have hbij_nat := natSectorPair_bijOn p
  refine ⟨hp_pos, ?_, sectorPolyNat_totalDegree p hp, (Rat.not_irrational (p : ℚ))⟩
  rw [hset_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro z _
    dsimp only
    rw [sectorPolyNat_eval_nat]
    exact ⟨natSectorPair p z, rfl⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    dsimp only at heq
    rw [sectorPolyNat_eval_nat, sectorPolyNat_eval_nat] at heq
    exact hbij_nat.injOn hz₁ hz₂ (Nat.cast_injective heq)
  · rintro _ ⟨n, rfl⟩
    rcases natSectorPair_surj p n with ⟨z, hz, hzn⟩
    refine ⟨z, hz, ?_⟩
    dsimp only
    rw [sectorPolyNat_eval_nat, hzn]

/-- Explicit degree-2 sector-packing polynomial for reciprocal integer slope `α = 1 / m` (`m ≥ 1`),
obtained by composing `sectorPolyNat 1` with the unimodular shear `(X₀ - (m - 1) X₁, X₁)`. -/
def sectorPolyInvNat (m : ℕ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C (-((m : ℝ) - 1)) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
    MvPolynomial.C (((m : ℝ) - 1) ^ 2 / 2) * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 0 +
    MvPolynomial.C (1 - ((m : ℝ) - 1) / 2) * MvPolynomial.X 1

lemma sectorPolyInvNat_eval_of_le (m : ℕ) (hm : 1 ≤ m) (z : ℕ × ℕ) (hz : m * z.2 ≤ z.1) :
    MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] (sectorPolyInvNat m) =
      (natSectorPair 1 (z.1 - (m - 1) * z.2, z.2) : ℝ) := by
  have hle : (m - 1) * z.2 ≤ z.1 := by
    have : (m - 1) * z.2 ≤ m * z.2 := Nat.mul_le_mul_right z.2 (Nat.sub_le m 1)
    omega
  set s : ℕ := z.1 - (m - 1) * z.2
  have hs_cast : (s : ℝ) = (z.1 : ℝ) - ((m : ℝ) - 1) * (z.2 : ℝ) := by
    have hadd : s + (m - 1) * z.2 = z.1 := Nat.sub_add_cancel hle
    have hadd_r : (s : ℝ) + (((m - 1 : ℕ) : ℝ) * (z.2 : ℝ)) = (z.1 : ℝ) := by
      exact_mod_cast hadd
    have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simp [Nat.cast_sub hm]
    rw [hm_sub] at hadd_r
    linarith
  rw [← sectorPolyNat_eval_nat 1 (s, z.2)]
  unfold sectorPolyInvNat sectorPolyNat
  simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one]
  rw [hs_cast]
  ring

lemma sectorPolyInvNat_totalDegree (m : ℕ) :
    (sectorPolyInvNat m).totalDegree = 2 := by
  apply le_antisymm
  · unfold sectorPolyInvNat
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
          · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            rw [MvPolynomial.totalDegree_C, zero_add]
            refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
            rw [MvPolynomial.totalDegree_X]
          · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            rw [MvPolynomial.totalDegree_C, zero_add]
            refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
        · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, zero_add]
          refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
          rw [MvPolynomial.totalDegree_X]
      · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
        omega
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      omega
  · set d₂ : Fin 2 →₀ ℕ := Finsupp.single 0 2
    have hX0X1 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    have hcoeff : (sectorPolyInvNat m).coeff d₂ = (1 / 2 : ℝ) := by
      unfold sectorPolyInvNat
      rw [hX0X1, mv_coeff_add, mv_coeff_add, mv_coeff_add, mv_coeff_add,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      dsimp only [d₂]
      have hne_cross : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ Finsupp.single 0 2 := by
        intro h; have := Finsupp.ext_iff.mp h 1; simp at this
      have hne_y2 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 2 := by
        intro h; have := Finsupp.ext_iff.mp h 0; simp at this
      have hne_x1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 2 := by
        intro h; have := Finsupp.ext_iff.mp h 0; simp at this
      have hne_y1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 2 := by
        intro h; have := Finsupp.ext_iff.mp h 0; simp at this
      simp [hne_cross, hne_y2, hne_x1, hne_y1]
    have hne : (sectorPolyInvNat m).coeff d₂ ≠ 0 := by rw [hcoeff]; norm_num
    have hmem : d₂ ∈ (sectorPolyInvNat m).support := MvPolynomial.mem_support_iff.mpr hne
    have hle := MvPolynomial.le_totalDegree hmem
    simpa [d₂, fin2_finsupp_sum_eq] using hle

/-- Constructive realization of `SectorPacking` for every reciprocal integer slope `α = 1 / m`
(`m ≥ 1`): `sectorPolyInvNat m` has total degree `2`, `α = 1 / (m : ℝ)` is rational
(`¬ Irrational (1 / (m : ℝ))`), and `sectorPolyInvNat m` bijects
`{z : ℕ × ℕ | (z.2 : ℝ) ≤ (1 / (m : ℝ)) * z.1}` onto `Set.range (Nat.cast : ℕ → ℝ)`. -/
theorem sectorPacking_realized_at_inv_nat_slope (m : ℕ) (hm : 1 ≤ m) :
    0 < (1 / (m : ℝ)) ∧
    Set.BijOn (fun z : ℕ × ℕ => MvPolynomial.eval ![(z.1 : ℝ), (z.2 : ℝ)] (sectorPolyInvNat m))
      {z | (z.2 : ℝ) ≤ (1 / (m : ℝ)) * z.1} (Set.range (Nat.cast : ℕ → ℝ)) ∧
    (sectorPolyInvNat m).totalDegree = 2 ∧
    ¬ Irrational (1 / (m : ℝ)) := by
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hα_pos : 0 < (1 / (m : ℝ)) := div_pos one_pos hm_pos
  have hset_eq : {z : ℕ × ℕ | (z.2 : ℝ) ≤ (1 / (m : ℝ)) * z.1} =
      {z : ℕ × ℕ | m * z.2 ≤ z.1} := by
    ext z
    change ((z.2 : ℝ) ≤ (1 / (m : ℝ)) * (z.1 : ℝ)) ↔ m * z.2 ≤ z.1
    rw [one_div_mul_eq_div, le_div_iff₀' hm_pos]
    exact_mod_cast Iff.rfl
  have hbij1 := natSectorPair_bijOn 1
  have hrat : ¬ Irrational (1 / (m : ℝ)) := by
    have hcast : ((1 / (m : ℚ) : ℚ) : ℝ) = 1 / (m : ℝ) := by push_cast; rfl
    rw [← hcast]
    exact Rat.not_irrational (1 / (m : ℚ))
  refine ⟨hα_pos, ?_, sectorPolyInvNat_totalDegree m, hrat⟩
  rw [hset_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    dsimp only
    rw [sectorPolyInvNat_eval_of_le m hm z hz]
    exact ⟨natSectorPair 1 (z.1 - (m - 1) * z.2, z.2), rfl⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    change m * z₁.2 ≤ z₁.1 at hz₁
    change m * z₂.2 ≤ z₂.1 at hz₂
    dsimp only at heq
    rw [sectorPolyInvNat_eval_of_le m hm z₁ hz₁,
      sectorPolyInvNat_eval_of_le m hm z₂ hz₂] at heq
    have hw₁ : z₁.2 ≤ 1 * (z₁.1 - (m - 1) * z₁.2) := by
      have : (m - 1) * z₁.2 + z₁.2 = m * z₁.2 := by
        calc (m - 1) * z₁.2 + z₁.2 = ((m - 1) + 1) * z₁.2 := by ring
          _ = m * z₁.2 := by rw [Nat.sub_add_cancel hm]
      omega
    have hw₂ : z₂.2 ≤ 1 * (z₂.1 - (m - 1) * z₂.2) := by
      have : (m - 1) * z₂.2 + z₂.2 = m * z₂.2 := by
        calc (m - 1) * z₂.2 + z₂.2 = ((m - 1) + 1) * z₂.2 := by ring
          _ = m * z₂.2 := by rw [Nat.sub_add_cancel hm]
      omega
    have hpair_eq := hbij1.injOn hw₁ hw₂ (Nat.cast_injective heq)
    have hs_eq : z₁.1 - (m - 1) * z₁.2 = z₂.1 - (m - 1) * z₂.2 := (Prod.mk.inj hpair_eq).1
    have hy_eq : z₁.2 = z₂.2 := (Prod.mk.inj hpair_eq).2
    have hle₁ : (m - 1) * z₁.2 ≤ z₁.1 :=
      le_trans (Nat.mul_le_mul_right z₁.2 (Nat.sub_le m 1)) hz₁
    have hle₂ : (m - 1) * z₂.2 ≤ z₂.1 :=
      le_trans (Nat.mul_le_mul_right z₂.2 (Nat.sub_le m 1)) hz₂
    have hx_eq : z₁.1 = z₂.1 := by
      calc z₁.1 = (z₁.1 - (m - 1) * z₁.2) + (m - 1) * z₁.2 := (Nat.sub_add_cancel hle₁).symm
        _ = (z₂.1 - (m - 1) * z₂.2) + (m - 1) * z₂.2 := by rw [hs_eq, hy_eq]
        _ = z₂.1 := Nat.sub_add_cancel hle₂
    exact Prod.ext hx_eq hy_eq
  · rintro _ ⟨n, rfl⟩
    rcases natSectorPair_surj 1 n with ⟨⟨s, y⟩, hsy, hpair⟩
    dsimp only at hsy
    let z : ℕ × ℕ := (s + (m - 1) * y, y)
    have hz : m * z.2 ≤ z.1 := by
      dsimp only [z]
      have : (m - 1) * y + y = m * y := by
        calc (m - 1) * y + y = ((m - 1) + 1) * y := by ring
          _ = m * y := by rw [Nat.sub_add_cancel hm]
      omega
    refine ⟨z, hz, ?_⟩
    dsimp only
    rw [sectorPolyInvNat_eval_of_le m hm z hz]
    dsimp only [z]
    rw [Nat.add_sub_cancel, hpair]

end TruthMines.RothThueAndSkolemPositivity
