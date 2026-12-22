module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TruthMines.NonGeometricConfigSplitting.MultiColorAveraging

/-!
# The Rank-4 Bilinear Forms Scheme `H_p(3, 4)` as a Non-SRG Unbounded-Correlation Witness

Constructs and analyzes the classical **rank-4 bilinear forms association scheme `H_p(3, 4)`**
(Brouwer, Cohen & Neumaier, *Distance-Regular Graphs*, §9.5A) on the `p^{12}`-element vertex set
`Bilinear3x4Vertex p = Matrix (Fin 3) (Fin 4) (ZMod p)` for every prime `p ≥ 3`, where two matrices
`X, Y` have edge color `matRank3x4 (Y - X) ∈ {0, 1, 2, 3}`:

1. **`PrimitiveCoherentConfig` & Exact 64-Parameter Intersection Algebra**:
   Establishes `GL_3(𝔽_p) × GL_4(𝔽_p)` equivalence to `diag3x4 p r`, constructs
   `bilinear3x4Rank4PCC p : PrimitiveCoherentConfig (Bilinear3x4Vertex p) (Fin 4)`, and derives
   exact closed-form polynomial formulas (`bilinear3x4ParamZ`) for all 64 intersection numbers
   `p^c_{i, j}`.
2. **Non-Reducibility to Strongly Regular Graphs (`bilinear3x4Rank4PCC_fusion_not_srg`)**:
   Proves that **no** non-diagonal constituent graph `{1}`, `{2}`, `{3}` and **no** proper nonempty
   symmetric color-union (fusion) graph `{1, 2}`, `{1, 3}`, `{2, 3}` is a strongly regular graph
   (`SimpleGraph.IsSRGWith`), confirming that `H_p(3, 4)` cannot be handled by applying any rank-3
   SRG theorem (such as Novotný, `arXiv:2612.29404`, Theorem 1.3) to a constituent or fusion.
3. **Unbounded Multi-Color Correlation & Entry into the Capped Averaging Regime**:
   At target color `k = 2` (with dominant color `domColor = 3`), the correlation ratio
   `r_2 = p^1_{2, 2} / p^3_{2, 2} > p - 1` diverges to `∞` as `p → ∞`, entering the large-`|V|`,
   large-`r_2` capped neighbor-averaging regime for infinitely many primes `p`, and
   `coherentConfig_multicolor_averaging_splitting` at `(h = 6, A₀ = 256)` yields `O(log |V|)`
   discrete `cfgWlColor` splitting (`bilinear3x4Rank4PCC_logarithmic_splitting`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.NonGeometricConfigSplitting

open TruthMines.CliqueGeometrySplitting
open scoped BigOperators Matrix

/-- Vertex set `M_{3 × 4}(𝔽_p)` of the rank-4 bilinear forms scheme `H_p(3, 4)`. -/
abbrev Bilinear3x4Vertex (p : ℕ) := Matrix (Fin 3) (Fin 4) (ZMod p)

/-- Canonical `3 × 4` diagonal matrix of rank `r ∈ {0, 1, 2, 3}`. -/
def diag3x4 (p : ℕ) (r : Fin 4) : Bilinear3x4Vertex p :=
  Matrix.of fun i j => if i.val = j.val ∧ i.val < r.val then 1 else 0

@[simp]
private lemma diag3x4_apply (p : ℕ) (r : Fin 4) (i : Fin 3) (j : Fin 4) :
    diag3x4 p r i j = if i.val = j.val ∧ i.val < r.val then 1 else 0 := rfl

/-- Row space `span_{𝔽_p} {A_0, A_1, A_2} ≤ 𝔽_p^4` of a `3 × 4` matrix `A`. -/
def rowSpace3x4 {p : ℕ} (A : Bilinear3x4Vertex p) : Submodule (ZMod p) (Fin 4 → ZMod p) :=
  Submodule.span (ZMod p) (Set.range A)

section ElementaryUnits

variable {F : Type*} [CommRing F]

/-- Invertible permutation matrix `P_σ` with `(P_σ * A) i j = A (σ i) j`. -/
private def permMatUnit (m : ℕ) (σ : Equiv.Perm (Fin m)) : (Matrix (Fin m) (Fin m) F)ˣ where
  val := Matrix.of fun i j => if σ i = j then 1 else 0
  inv := Matrix.of fun i j => if σ.symm i = j then 1 else 0
  val_inv := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  inv_val := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma permMatUnit_mul_apply {m k : ℕ} (σ : Equiv.Perm (Fin m))
    (A : Matrix (Fin m) (Fin k) F) (i : Fin m) (j : Fin k) :
    ((permMatUnit (F := F) m σ).val * A) i j = A (σ i) j := by
  simp only [permMatUnit, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro b _ hb; simp [hb.symm]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma mul_permMatUnit_apply {m k : ℕ} (A : Matrix (Fin m) (Fin k) F)
    (σ : Equiv.Perm (Fin k)) (i : Fin m) (j : Fin k) :
    (A * (permMatUnit (F := F) k σ).val) i j = A i (σ.symm j) := by
  simp only [permMatUnit, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro b _ hb
    have hne : σ b ≠ j := fun h => hb (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Invertible diagonal scaling matrix multiplying row `i₀` (or column `i₀`) by `c ∈ Fˣ`. -/
private def scaleMatUnit (m : ℕ) (i₀ : Fin m) (c : Fˣ) : (Matrix (Fin m) (Fin m) F)ˣ where
  val := Matrix.of fun i j => if i = j then (if i = i₀ then c.val else 1) else 0
  inv := Matrix.of fun i j => if i = j then (if i = i₀ then (c⁻¹ : Fˣ).val else 1) else 0
  val_inv := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hik : i = k
      · subst hik
        by_cases hi : i = i₀
        · simp [hi, Units.mul_inv]
        · simp [hi]
      · simp [hik]
    · intro b _ hb; simp [hb.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  inv_val := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hik : i = k
      · subst hik
        by_cases hi : i = i₀
        · simp [hi, Units.inv_mul]
        · simp [hi]
      · simp [hik]
    · intro b _ hb; simp [hb.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma scaleMatUnit_mul_apply {m k : ℕ} (i₀ : Fin m) (c : Fˣ)
    (A : Matrix (Fin m) (Fin k) F) (i : Fin m) (j : Fin k) :
    ((scaleMatUnit m i₀ c).val * A) i j = (if i = i₀ then c.val else 1) * A i j := by
  simp only [scaleMatUnit, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb.symm]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma shear_mul_neg_entry (m : ℕ) (i₁ i₂ : Fin m) (hne : i₁ ≠ i₂) (a : F)
    (i k : Fin m) :
    (∑ b : Fin m, ((if i = b then (1 : F) else 0) + (if i = i₁ ∧ b = i₂ then a else 0)) *
      ((if b = k then 1 else 0) + (if b = i₁ ∧ k = i₂ then -a else 0))) =
      if i = k then 1 else 0 := by
  by_cases hi1 : i = i₁
  · rw [hi1]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ i₂⟩)]
    have hRest : ∑ b ∈ (Finset.univ.erase i₁).erase i₂,
        ((if i₁ = b then (1 : F) else 0) + (if i₁ = i₁ ∧ b = i₂ then a else 0)) *
          ((if b = k then 1 else 0) + (if b = i₁ ∧ k = i₂ then -a else 0)) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hb2 : b ≠ i₂ := (Finset.mem_erase.1 hb).1
      have hb1 : b ≠ i₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hb).2).1
      simp [hb1.symm, hb2]
    rw [hRest, add_zero]
    by_cases hk2 : k = i₂
    · rw [hk2]; simp [hne, hne.symm]
    · by_cases hk1 : i₁ = k <;> simp [hk1, hk2, hne, hne.symm, Ne.symm hk2]
  · rw [Finset.sum_eq_single i]
    · simp [hi1]
    · intro b _ hb; simp [hb.symm, hi1]
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Invertible elementary shear matrix `I + a E_{i₁, i₂}` (`i₁ ≠ i₂`). -/
private def shearMatUnit (m : ℕ) (i₁ i₂ : Fin m) (hne : i₁ ≠ i₂) (a : F) :
    (Matrix (Fin m) (Fin m) F)ˣ where
  val := Matrix.of fun i j => (if i = j then 1 else 0) + (if i = i₁ ∧ j = i₂ then a else 0)
  inv := Matrix.of fun i j => (if i = j then 1 else 0) + (if i = i₁ ∧ j = i₂ then -a else 0)
  val_inv := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    exact shear_mul_neg_entry m i₁ i₂ hne a i k
  inv_val := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    simpa using shear_mul_neg_entry m i₁ i₂ hne (-a) i k

private lemma shearMatUnit_mul_apply {m k : ℕ} (i₁ i₂ : Fin m) (hne : i₁ ≠ i₂) (a : F)
    (A : Matrix (Fin m) (Fin k) F) (i : Fin m) (j : Fin k) :
    ((shearMatUnit m i₁ i₂ hne a).val * A) i j =
      A i j + (if i = i₁ then a * A i₂ j else 0) := by
  simp only [shearMatUnit, Matrix.mul_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rw [Finset.sum_eq_single i₂]
    · by_cases hi : i = i₁ <;> simp [hi]
    · intro b _ hb; simp [hb]
    · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma mul_shearMatUnit_apply {m k : ℕ} (A : Matrix (Fin m) (Fin k) F)
    (j₁ j₂ : Fin k) (hne : j₁ ≠ j₂) (a : F) (i : Fin m) (j : Fin k) :
    (A * (shearMatUnit k j₁ j₂ hne a).val) i j =
      A i j + (if j = j₂ then a * A i j₁ else 0) := by
  simp only [shearMatUnit, Matrix.mul_apply, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rw [Finset.sum_eq_single j₁]
    · by_cases hj : j = j₂ <;> simp [hj, mul_comm]
    · intro b _ hb; simp [hb]
    · intro h; exact False.elim (h (Finset.mem_univ _))

end ElementaryUnits

section NormalFormAndCoherence

variable {p : ℕ} [Fact (Nat.Prime p)]

abbrev GL3 (p : ℕ) := (Matrix (Fin 3) (Fin 3) (ZMod p))ˣ
abbrev GL4 (p : ℕ) := (Matrix (Fin 4) (Fin 4) (ZMod p))ˣ

/-- Every `3 × 4` matrix over `𝔽_p` reduces under `GL_3(𝔽_p) × GL_4(𝔽_p)` to `diag3x4 p r`
for some `r ∈ {0, 1, 2, 3}`. -/
lemma exists_gl_diag3x4 (A : Bilinear3x4Vertex p) :
    ∃ (r : Fin 4) (P : GL3 p) (Q : GL4 p), P.val * A * Q.val = diag3x4 p r := by
  classical
  -- Helper packaging equivalence `(A ~ B)` under `GL3 × GL4`:
  let EquivGL (X Y : Bilinear3x4Vertex p) : Prop :=
    ∃ (P : GL3 p) (Q : GL4 p), P.val * X * Q.val = Y
  have hRefl : ∀ X, EquivGL X X := fun X => ⟨1, 1, by simp⟩
  have hTrans : ∀ {X Y Z}, EquivGL X Y → EquivGL Y Z → EquivGL X Z := by
    rintro X Y Z ⟨P₁, Q₁, h1⟩ ⟨P₂, Q₂, h2⟩
    refine ⟨P₂ * P₁, Q₁ * Q₂, ?_⟩
    calc
      (P₂ * P₁).val * X * (Q₁ * Q₂).val
        = P₂.val * (P₁.val * X * Q₁.val) * Q₂.val := by simp [Matrix.mul_assoc]
      _ = Z := by rw [h1, h2]
  have hLeft : ∀ (P : GL3 p) (X : Bilinear3x4Vertex p), EquivGL X (P.val * X) :=
    fun P X => ⟨P, 1, by simp⟩
  have hRight : ∀ (X : Bilinear3x4Vertex p) (Q : GL4 p), EquivGL X (X * Q.val) :=
    fun X Q => ⟨1, Q, by simp⟩
  -- Pivot 0:
  by_cases h0 : ∃ (i₀ : Fin 3) (j₀ : Fin 4), A i₀ j₀ ≠ 0
  · rcases h0 with ⟨i₀, j₀, hne0⟩
    let A0a := (permMatUnit 3 (Equiv.swap 0 i₀)).val * A *
      (permMatUnit 4 (Equiv.swap 0 j₀)).val
    have hEq0a : EquivGL A A0a := ⟨permMatUnit 3 _, permMatUnit 4 _, rfl⟩
    have hA0a_00 : A0a 0 0 ≠ 0 := by
      dsimp [A0a]
      rw [mul_permMatUnit_apply, permMatUnit_mul_apply]
      simpa using hne0
    let A0b := (scaleMatUnit 3 0 (Units.mk0 (A0a 0 0) hA0a_00)⁻¹).val * A0a
    have hEq0b : EquivGL A A0b := hTrans hEq0a (hLeft _ _)
    have hA0b_00 : A0b 0 0 = 1 := by
      dsimp [A0b]; rw [scaleMatUnit_mul_apply]; simp [inv_mul_cancel₀ hA0a_00]
    let R0 := (shearMatUnit 3 2 0 (by decide) (-A0b 2 0)) *
      (shearMatUnit 3 1 0 (by decide) (-A0b 1 0))
    let C0 := (shearMatUnit 4 0 1 (by decide) (-A0b 0 1)) *
      (shearMatUnit 4 0 2 (by decide) (-A0b 0 2)) *
      (shearMatUnit 4 0 3 (by decide) (-A0b 0 3))
    let A1 := R0.val * A0b * C0.val
    have hEq1 : EquivGL A A1 := hTrans hEq0b ⟨R0, C0, rfl⟩
    have hA1_00 : A1 0 0 = 1 := by
      simp only [A1, R0, C0, Units.val_mul, Matrix.mul_assoc, shearMatUnit_mul_apply]
      simp only [← Matrix.mul_assoc, mul_shearMatUnit_apply]
      simp [hA0b_00]
    have hA1_0j : ∀ j : Fin 4, j ≠ 0 → A1 0 j = 0 := by
      intro j hj
      fin_cases j
      · exact False.elim (hj rfl)
      all_goals
        simp only [A1, R0, C0, Units.val_mul, Matrix.mul_assoc, shearMatUnit_mul_apply]
        simp only [← Matrix.mul_assoc, mul_shearMatUnit_apply]
        simp [hA0b_00]
    have hA1_i0 : ∀ i : Fin 3, i ≠ 0 → A1 i 0 = 0 := by
      intro i hi
      fin_cases i
      · exact False.elim (hi rfl)
      all_goals
        simp only [A1, R0, C0, Units.val_mul, Matrix.mul_assoc, shearMatUnit_mul_apply]
        simp only [← Matrix.mul_assoc, mul_shearMatUnit_apply]
        simp [hA0b_00]
    -- Pivot 1:
    by_cases h1 : ∃ (i₁ : Fin 3) (j₁ : Fin 4), i₁ ≠ 0 ∧ j₁ ≠ 0 ∧ A1 i₁ j₁ ≠ 0
    · rcases h1 with ⟨i₁, j₁, hi₁, hj₁, hne1⟩
      have hSwapI0 : Equiv.swap (1 : Fin 3) i₁ 0 = 0 :=
        Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hi₁)
      have hSwapJ0 : (Equiv.swap (1 : Fin 4) j₁).symm 0 = 0 := by
        rw [Equiv.symm_swap]
        exact Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm hj₁)
      let A1a := (permMatUnit 3 (Equiv.swap 1 i₁)).val * A1 *
        (permMatUnit 4 (Equiv.swap 1 j₁)).val
      have hEq1a : EquivGL A A1a := hTrans hEq1 ⟨permMatUnit 3 _, permMatUnit 4 _, rfl⟩
      have hA1a_11 : A1a 1 1 ≠ 0 := by
        dsimp [A1a]; rw [mul_permMatUnit_apply, permMatUnit_mul_apply]; simpa using hne1
      have hA1a_00 : A1a 0 0 = 1 := by
        dsimp [A1a]; rw [mul_permMatUnit_apply, permMatUnit_mul_apply, hSwapI0, hSwapJ0, hA1_00]
      have hA1a_0j : ∀ j : Fin 4, j ≠ 0 → A1a 0 j = 0 := by
        intro j hj
        dsimp [A1a]; rw [mul_permMatUnit_apply, permMatUnit_mul_apply, hSwapI0]
        refine hA1_0j _ ?_
        intro hEq; apply hj
        have := congrArg (Equiv.swap (1 : Fin 4) j₁) hEq
        simpa [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (Ne.symm hj₁)] using this
      have hA1a_i0 : ∀ i : Fin 3, i ≠ 0 → A1a i 0 = 0 := by
        intro i hi
        dsimp [A1a]; rw [mul_permMatUnit_apply, permMatUnit_mul_apply, hSwapJ0]
        refine hA1_i0 _ ?_
        intro hEq; apply hi
        have := congrArg (Equiv.swap (1 : Fin 3) i₁) hEq
        simpa [hSwapI0] using this
      let A1b := (scaleMatUnit 3 1 (Units.mk0 (A1a 1 1) hA1a_11)⁻¹).val * A1a
      have hEq1b : EquivGL A A1b := hTrans hEq1a (hLeft _ _)
      have hA1b_11 : A1b 1 1 = 1 := by
        dsimp [A1b]; rw [scaleMatUnit_mul_apply]; simp [inv_mul_cancel₀ hA1a_11]
      have hA1b_00 : A1b 0 0 = 1 := by
        dsimp [A1b]; rw [scaleMatUnit_mul_apply]; simp [hA1a_00]
      have hA1b_0j : ∀ j : Fin 4, j ≠ 0 → A1b 0 j = 0 := by
        intro j hj; dsimp [A1b]; rw [scaleMatUnit_mul_apply]; simp [hA1a_0j j hj]
      have hA1b_i0 : ∀ i : Fin 3, i ≠ 0 → A1b i 0 = 0 := by
        intro i hi; dsimp [A1b]; rw [scaleMatUnit_mul_apply]; simp [hA1a_i0 i hi]
      let R1 := shearMatUnit 3 2 1 (by decide) (-A1b 2 1)
      let C1 := (shearMatUnit 4 1 2 (by decide) (-A1b 1 2)) *
        (shearMatUnit 4 1 3 (by decide) (-A1b 1 3))
      let A2 := R1.val * A1b * C1.val
      have hEq2 : EquivGL A A2 := hTrans hEq1b ⟨R1, C1, rfl⟩
      have hA2_top : ∀ (i : Fin 3) (j : Fin 4), (i ≠ 2 ∨ j = 0 ∨ j = 1) →
          A2 i j = diag3x4 p 2 i j := by
        intro i j hij
        dsimp only [A2, R1, C1]
        simp only [Units.val_mul, Matrix.mul_assoc, shearMatUnit_mul_apply]
        simp only [← Matrix.mul_assoc, mul_shearMatUnit_apply]
        fin_cases i <;> fin_cases j
        all_goals
          dsimp only
          try (exfalso; simp at hij; done)
        all_goals
          have hFin3_0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
          have hFin3_1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
          have hFin3_2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
          have hFin4_0 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
          have hFin4_1 : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
          have hFin4_2 : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
          have hFin4_3 : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
          simp [diag3x4_apply, hFin3_0, hFin3_1, hFin3_2, hFin4_0, hFin4_1, hFin4_2, hFin4_3,
            hA1b_00, hA1b_11, hA1b_0j 1 (by decide), hA1b_0j 2 (by decide),
            hA1b_0j 3 (by decide), hA1b_i0 1 (by decide), hA1b_i0 2 (by decide)]
      -- Pivot 2:
      by_cases h2 : ∃ j₂ : Fin 4, (j₂ = 2 ∨ j₂ = 3) ∧ A2 2 j₂ ≠ 0
      · rcases h2 with ⟨j₂, hj₂, hne2⟩
        have hSwap20 : (Equiv.swap (2 : Fin 4) j₂).symm 0 = 0 := by
          rw [Equiv.symm_swap]; rcases hj₂ with rfl | rfl <;> decide
        have hSwap21 : (Equiv.swap (2 : Fin 4) j₂).symm 1 = 1 := by
          rw [Equiv.symm_swap]; rcases hj₂ with rfl | rfl <;> decide
        let A2a := A2 * (permMatUnit 4 (Equiv.swap 2 j₂)).val
        have hEq2a : EquivGL A A2a := hTrans hEq2 (hRight _ _)
        have hA2a_22 : A2a 2 2 ≠ 0 := by
          dsimp only [A2a]; rw [mul_permMatUnit_apply]; simpa using hne2
        let A2b := (scaleMatUnit 3 2 (Units.mk0 (A2a 2 2) hA2a_22)⁻¹).val * A2a
        have hEq2b : EquivGL A A2b := hTrans hEq2a (hLeft _ _)
        let C2 := shearMatUnit 4 2 3 (by decide) (-A2b 2 3)
        let A3 := A2b * C2.val
        have hEq3 : EquivGL A A3 := hTrans hEq2b (hRight _ _)
        have hA3_eq : A3 = diag3x4 p 3 := by
          have hA2a_top : ∀ (i' : Fin 3) (j' : Fin 4), (i' ≠ 2 ∨ j' = 0 ∨ j' = 1) →
              A2a i' j' = diag3x4 p 2 i' j' := by
            intro i' j' h'
            dsimp only [A2a]; rw [mul_permMatUnit_apply]
            rcases h' with hi' | rfl | rfl
            · rw [hA2_top i' _ (Or.inl hi'), diag3x4_apply, diag3x4_apply]
              refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
              rcases hj₂ with rfl | rfl <;> revert i' j' hi' <;> decide
            · rw [hSwap20, hA2_top i' 0 (Or.inr (Or.inl rfl))]
            · rw [hSwap21, hA2_top i' 1 (Or.inr (Or.inr rfl))]
          have hA2b_22 : A2b 2 2 = 1 := by
            dsimp [A2b]; rw [scaleMatUnit_mul_apply]; simp [inv_mul_cancel₀ hA2a_22]
          have hA2b_top : ∀ (i' : Fin 3) (j' : Fin 4), (i' ≠ 2 ∨ j' = 0 ∨ j' = 1) →
              A2b i' j' = diag3x4 p 2 i' j' := by
            intro i' j' h'
            dsimp [A2b]; rw [scaleMatUnit_mul_apply, hA2a_top i' j' h']
            rcases h' with hi' | rfl | rfl
            · simp [hi']
            · fin_cases i' <;> simp [diag3x4_apply]
            · fin_cases i' <;> simp [diag3x4_apply]
          ext i j
          simp only [A3, C2, mul_shearMatUnit_apply]
          fin_cases i <;> fin_cases j
          · simp [hA2b_top 0 0 (Or.inl (by decide)), diag3x4_apply]
          · simp [hA2b_top 0 1 (Or.inl (by decide)), diag3x4_apply]
          · simp [hA2b_top 0 2 (Or.inl (by decide)), diag3x4_apply]
          · simp [hA2b_top 0 3 (Or.inl (by decide)), hA2b_top 0 2 (Or.inl (by decide)), diag3x4_apply]
          · simp [hA2b_top 1 0 (Or.inl (by decide)), diag3x4_apply]
          · simp [hA2b_top 1 1 (Or.inl (by decide)), diag3x4_apply]
          · simp [hA2b_top 1 2 (Or.inl (by decide)), diag3x4_apply]
          · simp [hA2b_top 1 3 (Or.inl (by decide)), hA2b_top 1 2 (Or.inl (by decide)), diag3x4_apply]
          · simp [hA2b_top 2 0 (Or.inr (Or.inl rfl)), diag3x4_apply]
          · simp [hA2b_top 2 1 (Or.inr (Or.inr rfl)), diag3x4_apply]
          · simp [hA2b_22, diag3x4_apply]
          · simp [hA2b_22, diag3x4_apply]
        rcases hEq3 with ⟨P, Q, hPQ⟩
        exact ⟨3, P, Q, hPQ.trans hA3_eq⟩
      · push Not at h2
        have hA2_eq : A2 = diag3x4 p 2 := by
          ext i j
          by_cases hCase : i ≠ 2 ∨ j = 0 ∨ j = 1
          · exact hA2_top i j hCase
          · push Not at hCase
            rcases hCase with ⟨rfl, hj0, hj1⟩
            have hj23 : j = 2 ∨ j = 3 := by fin_cases j <;> simp_all
            rw [h2 j hj23]
            fin_cases j <;> simp_all [diag3x4_apply]
        rcases hEq2 with ⟨P, Q, hPQ⟩
        exact ⟨2, P, Q, hPQ.trans hA2_eq⟩
    · push Not at h1
      have hA1_eq : A1 = diag3x4 p 1 := by
        ext i j
        fin_cases i <;> fin_cases j
        · simpa [diag3x4_apply] using hA1_00
        · simpa [diag3x4_apply] using hA1_0j 1 (by decide)
        · simpa [diag3x4_apply] using hA1_0j 2 (by decide)
        · simpa [diag3x4_apply] using hA1_0j 3 (by decide)
        · simpa [diag3x4_apply] using hA1_i0 1 (by decide)
        · simpa [diag3x4_apply] using h1 1 1 (by decide) (by decide)
        · simpa [diag3x4_apply] using h1 1 2 (by decide) (by decide)
        · simpa [diag3x4_apply] using h1 1 3 (by decide) (by decide)
        · simpa [diag3x4_apply] using hA1_i0 2 (by decide)
        · simpa [diag3x4_apply] using h1 2 1 (by decide) (by decide)
        · simpa [diag3x4_apply] using h1 2 2 (by decide) (by decide)
        · simpa [diag3x4_apply] using h1 2 3 (by decide) (by decide)
      rcases hEq1 with ⟨P, Q, hPQ⟩
      exact ⟨1, P, Q, hPQ.trans hA1_eq⟩
  · push Not at h0
    refine ⟨0, 1, 1, ?_⟩
    ext i j
    simp [h0 i j, diag3x4_apply]

private lemma gl3_inv_mul_cancel {q : ℕ} (P : GL3 q) (X : Bilinear3x4Vertex q) :
    (P⁻¹ : GL3 q).val * (P.val * X) = X := by
  rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

private lemma gl_inv_mul_cancel {q : ℕ} (P : GL3 q) (X : Bilinear3x4Vertex q) (Q : GL4 q) :
    (P⁻¹ : GL3 q).val * (P.val * X * Q.val) * (Q⁻¹ : GL4 q).val = X := by
  calc
    (P⁻¹ : GL3 q).val * (P.val * X * Q.val) * (Q⁻¹ : GL4 q).val
      = ((P⁻¹ * P : GL3 q).val) * X * ((Q * Q⁻¹ : GL4 q).val) := by
          simp only [Units.val_mul, Matrix.mul_assoc]
    _ = X := by simp

private lemma gl_mul_inv_cancel {q : ℕ} (P : GL3 q) (X : Bilinear3x4Vertex q) (Q : GL4 q) :
    P.val * ((P⁻¹ : GL3 q).val * X * (Q⁻¹ : GL4 q).val) * Q.val = X := by
  calc
    P.val * ((P⁻¹ : GL3 q).val * X * (Q⁻¹ : GL4 q).val) * Q.val
      = ((P * P⁻¹ : GL3 q).val) * X * ((Q⁻¹ * Q : GL4 q).val) := by
          simp only [Units.val_mul, Matrix.mul_assoc]
    _ = X := by simp

/-- Left multiplication by `P ∈ GL_3(𝔽_p)` preserves `rowSpace3x4`. -/
private lemma rowSpace3x4_left_mul (P : GL3 p) (A : Bilinear3x4Vertex p) :
    rowSpace3x4 (P.val * A) = rowSpace3x4 A := by
  have hSub : ∀ (M : Matrix (Fin 3) (Fin 3) (ZMod p)) (B : Bilinear3x4Vertex p),
      rowSpace3x4 (M * B) ≤ rowSpace3x4 B := by
    intro M B
    dsimp [rowSpace3x4]
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hRow : (M * B) i = ∑ t : Fin 3, M i t • B t := by
      ext j; simp [Matrix.mul_apply]
    rw [hRow]
    exact Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  refine le_antisymm (hSub P.val A) ?_
  calc
    rowSpace3x4 A = rowSpace3x4 ((P⁻¹ : GL3 p).val * (P.val * A)) := by
      rw [gl3_inv_mul_cancel]
    _ ≤ rowSpace3x4 (P.val * A) := hSub (P⁻¹ : GL3 p).val (P.val * A)

open Classical in
/-- Right multiplication by `Q ∈ GL_4(𝔽_p)` preserves `Fintype.card (rowSpace3x4 A)`. -/
private lemma card_rowSpace3x4_right_mul (A : Bilinear3x4Vertex p) (Q : GL4 p) :
    Fintype.card (rowSpace3x4 (A * Q.val)) = Fintype.card (rowSpace3x4 A) := by
  let e : (Fin 4 → ZMod p) ≃ₗ[ZMod p] (Fin 4 → ZMod p) :=
    { toFun := fun v j => ∑ t : Fin 4, v t * Q.val t j
      map_add' := fun u v => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by ext j; simp [mul_assoc, Finset.mul_sum]
      invFun := fun w j => ∑ t : Fin 4, w t * (Q⁻¹ : GL4 p).val t j
      left_inv := fun v => by
        ext j
        change (Matrix.vecMul (Matrix.vecMul v Q.val) (Q⁻¹ : GL4 p).val) j = v j
        rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
      right_inv := fun w => by
        ext j
        change (Matrix.vecMul (Matrix.vecMul w (Q⁻¹ : GL4 p).val) Q.val) j = w j
        rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one] }
  have hMap : (rowSpace3x4 A).map (e : (Fin 4 → ZMod p) →ₗ[ZMod p] (Fin 4 → ZMod p)) =
      rowSpace3x4 (A * Q.val) := by
    dsimp [rowSpace3x4]
    rw [Submodule.map_span]
    congr 1
    ext w
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by ext j; simp [e, Matrix.mul_apply]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨A i, ⟨i, rfl⟩, by ext j; simp [e, Matrix.mul_apply]⟩
  refine Fintype.card_congr ?_
  exact ((e.submoduleMap (rowSpace3x4 A)).trans (LinearEquiv.ofEq _ _ hMap)).toEquiv.symm

open Classical in
/-- Exact cardinality `|rowSpace3x4 (diag3x4 p r)| = p^r`. -/
private lemma card_rowSpace3x4_diag3x4 (r : Fin 4) :
    Fintype.card (rowSpace3x4 (diag3x4 p r)) = p ^ r.val := by
  have hMem : ∀ v : Fin 4 → ZMod p,
      v ∈ rowSpace3x4 (diag3x4 p r) ↔ ∀ j : Fin 4, r.val ≤ j.val → v j = 0 := by
    intro v
    constructor
    · intro hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨i, rfl⟩ j hj
        rw [diag3x4_apply]
        have hNot : ¬ (i.val = j.val ∧ i.val < r.val) := by omega
        exact ite_eq_right_of_eq_false _ _ (eq_false hNot)
      · intro j _; rfl
      · intro x y _ _ hx hy j hj; simp [hx j hj, hy j hj]
      · intro c x _ hx j hj; simp [hx j hj]
    · intro hv
      have hDecomp : v = ∑ i : Fin 3, (if i.val < r.val then v ⟨i.val, by omega⟩ else 0) •
          diag3x4 p r i := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diag3x4_apply]
        by_cases hj : j.val < r.val
        · have hj3 : j.val < 3 := by omega
          rw [Finset.sum_eq_single ⟨j.val, hj3⟩]
          · simp [hj]
          · intro b _ hb
            have hne : b.val ≠ j.val := fun h => hb (Fin.ext h)
            simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · have hv0 : v j = 0 := hv j (by omega)
          rw [hv0]
          symm
          refine Finset.sum_eq_zero fun b _ => ?_
          have hNot : ¬ (b.val = j.val ∧ b.val < r.val) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hNot), mul_zero]
      rw [hDecomp]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let e : rowSpace3x4 (diag3x4 p r) ≃ (Fin r.val → ZMod p) :=
    { toFun := fun v t => v.val ⟨t.val, by omega⟩
      invFun := fun f => ⟨fun j => if hj : j.val < r.val then f ⟨j.val, hj⟩ else 0,
        (hMem _).2 fun j hj => by
          have hNot : ¬ j.val < r.val := by omega
          simp [hNot]⟩
      left_inv := fun v => by
        ext j
        dsimp only
        by_cases hj : j.val < r.val
        · simp [hj]
        · simp [hj, ((hMem v.val).1 v.property j (by omega)).symm]
      right_inv := fun f => by
        ext t
        dsimp only
        simp [t.isLt] }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card p, Fintype.card_fin]

/-- Matrix rank `matRank3x4 A ∈ {0, 1, 2, 3}` of `A ∈ M_{3 × 4}(𝔽_p)`. -/
noncomputable def matRank3x4 (A : Bilinear3x4Vertex p) : Fin 4 :=
  (exists_gl_diag3x4 A).choose

private lemma exists_gl_mul_eq_diag3x4 (A : Bilinear3x4Vertex p) :
    ∃ (P : GL3 p) (Q : GL4 p), P.val * A * Q.val = diag3x4 p (matRank3x4 A) :=
  (exists_gl_diag3x4 A).choose_spec

open Classical in
private lemma card_rowSpace3x4_eq (A : Bilinear3x4Vertex p) :
    Fintype.card (rowSpace3x4 A) = p ^ (matRank3x4 A).val := by
  rcases exists_gl_mul_eq_diag3x4 A with ⟨P, Q, hPQ⟩
  have h1 : Fintype.card (rowSpace3x4 (P.val * A * Q.val)) =
      Fintype.card (rowSpace3x4 (P.val * A)) := card_rowSpace3x4_right_mul (P.val * A) Q
  have h2 : rowSpace3x4 (P.val * A) = rowSpace3x4 A := rowSpace3x4_left_mul P A
  have hL : Fintype.card (rowSpace3x4 (P.val * A * Q.val)) = Fintype.card (rowSpace3x4 A) := by
    rw [h1, h2]
  have hR : Fintype.card (rowSpace3x4 (P.val * A * Q.val)) = p ^ (matRank3x4 A).val := by
    rw [hPQ, card_rowSpace3x4_diag3x4]
  exact hL.symm.trans hR

open Classical in
private lemma matRank3x4_eq_iff_card (A : Bilinear3x4Vertex p) (r : Fin 4) :
    matRank3x4 A = r ↔ Fintype.card (rowSpace3x4 A) = p ^ r.val := by
  have hp1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
  rw [card_rowSpace3x4_eq A]
  exact ⟨fun h => by rw [h], fun h => Fin.ext (Nat.pow_right_injective hp1 h)⟩

@[simp]
private lemma matRank3x4_diag3x4 (r : Fin 4) : matRank3x4 (diag3x4 p r) = r := by
  rw [matRank3x4_eq_iff_card]
  exact card_rowSpace3x4_diag3x4 (p := p) r

private lemma matRank3x4_gl_mul (P : GL3 p) (A : Bilinear3x4Vertex p) (Q : GL4 p) :
    matRank3x4 (P.val * A * Q.val) = matRank3x4 A := by
  classical
  rw [matRank3x4_eq_iff_card]
  calc
    Fintype.card (rowSpace3x4 (P.val * A * Q.val))
      = Fintype.card (rowSpace3x4 (P.val * A)) := card_rowSpace3x4_right_mul (P.val * A) Q
    _ = Fintype.card (rowSpace3x4 A) := by rw [rowSpace3x4_left_mul P A]
    _ = p ^ (matRank3x4 A).val := card_rowSpace3x4_eq A

private lemma matRank3x4_neg (A : Bilinear3x4Vertex p) : matRank3x4 (-A) = matRank3x4 A := by
  have hNeg : -A = (scaleMatUnit 3 0 (-1 : (ZMod p)ˣ) *
      scaleMatUnit 3 1 (-1 : (ZMod p)ˣ) *
      scaleMatUnit 3 2 (-1 : (ZMod p)ˣ)).val * A * (1 : GL4 p).val := by
    ext i j
    simp only [Units.val_one, Matrix.mul_one, Units.val_mul, Matrix.mul_assoc,
      scaleMatUnit_mul_apply]
    fin_cases i <;> simp
  rw [hNeg, matRank3x4_gl_mul]

private lemma matRank3x4_eq_zero_iff (A : Bilinear3x4Vertex p) : matRank3x4 A = 0 ↔ A = 0 := by
  constructor
  · intro h0
    rcases exists_gl_mul_eq_diag3x4 A with ⟨P, Q, hPQ⟩
    rw [h0] at hPQ
    have hD0 : diag3x4 p 0 = 0 := by ext i j; simp [diag3x4_apply]
    rw [hD0] at hPQ
    calc
      A = (P⁻¹ : GL3 p).val * (P.val * A * Q.val) * (Q⁻¹ : GL4 p).val :=
        (gl_inv_mul_cancel P A Q).symm
      _ = 0 := by rw [hPQ]; simp
  · rintro rfl
    have hD0 : (0 : Bilinear3x4Vertex p) = diag3x4 p 0 := by ext i j; simp [diag3x4_apply]
    rw [hD0, matRank3x4_diag3x4]

private lemma matRank3x4_add_le (A B : Bilinear3x4Vertex p) :
    (matRank3x4 (A + B)).val ≤ (matRank3x4 A).val + (matRank3x4 B).val := by
  classical
  have hp1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hSub : rowSpace3x4 (A + B) ≤ rowSpace3x4 A ⊔ rowSpace3x4 B := by
    dsimp [rowSpace3x4]
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨i, rfl⟩)
      (Submodule.subset_span ⟨i, rfl⟩)
  let addMap : rowSpace3x4 A × rowSpace3x4 B → ↥(rowSpace3x4 A ⊔ rowSpace3x4 B) :=
    fun q => ⟨q.1.val + q.2.val, Submodule.add_mem_sup q.1.property q.2.property⟩
  have hSurj : Function.Surjective addMap := by
    rintro ⟨w, hw⟩
    rcases Submodule.mem_sup.1 hw with ⟨u, hu, v, hv, rfl⟩
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  have hInjInc : Function.Injective (Submodule.inclusion hSub) :=
    Submodule.inclusion_injective hSub
  have hCard1 : Fintype.card (rowSpace3x4 (A + B)) ≤
      Fintype.card ↥(rowSpace3x4 A ⊔ rowSpace3x4 B) :=
    Fintype.card_le_of_injective _ hInjInc
  have hCard2 : Fintype.card ↥(rowSpace3x4 A ⊔ rowSpace3x4 B) ≤
      Fintype.card (rowSpace3x4 A × rowSpace3x4 B) :=
    Fintype.card_le_of_surjective addMap hSurj
  have hPow : p ^ (matRank3x4 (A + B)).val ≤
      p ^ ((matRank3x4 A).val + (matRank3x4 B).val) := by
    calc
      p ^ (matRank3x4 (A + B)).val
        = Fintype.card (rowSpace3x4 (A + B)) := (card_rowSpace3x4_eq (A + B)).symm
      _ ≤ Fintype.card (rowSpace3x4 A × rowSpace3x4 B) := hCard1.trans hCard2
      _ = Fintype.card (rowSpace3x4 A) * Fintype.card (rowSpace3x4 B) := Fintype.card_prod _ _
      _ = (p ^ (matRank3x4 A).val) * (p ^ (matRank3x4 B).val) := by
          rw [card_rowSpace3x4_eq A, card_rowSpace3x4_eq B]
      _ = p ^ ((matRank3x4 A).val + (matRank3x4 B).val) := (pow_add p _ _).symm
  exact (Nat.pow_le_pow_iff_right hp1).1 hPow

/-- Underlying rank-4 `EdgeConfig` of the bilinear forms scheme `H_p(3, 4)`. -/
noncomputable def bilinear3x4EdgeConfig (p : ℕ) [Fact (Nat.Prime p)] :
    EdgeConfig (Bilinear3x4Vertex p) (Fin 4) where
  color X Y := matRank3x4 (Y - X)
  diagColor := 0
  color_diag_iff X Y := by
    rw [matRank3x4_eq_zero_iff, sub_eq_zero, eq_comm]
  transpose c := c
  color_symm X Y := by
    have hNeg : X - Y = -(Y - X) := by abel
    rw [hNeg, matRank3x4_neg]

open Classical in
/-- Canonical intersection numbers `p^c_{i, j}` of `H_p(3, 4)`, defined at `(0, diag3x4 p c)`. -/
noncomputable def bilinear3x4RawP (p : ℕ) [Fact (Nat.Prime p)] (c i j : Fin 4) : ℕ :=
  (Finset.univ.filter (fun Z : Bilinear3x4Vertex p =>
    matRank3x4 Z = i ∧ matRank3x4 (diag3x4 p c - Z) = j)).card

open Classical in
/-- Homogeneous coherent configuration structure on `H_p(3, 4)` via `GL_3(𝔽_p) × GL_4(𝔽_p)`
transitivity on each rank fiber. -/
noncomputable def bilinear3x4HomogeneousConfig (p : ℕ) [Fact (Nat.Prime p)] :
    HomogeneousCoherentConfig (Bilinear3x4Vertex p) (Fin 4) where
  toEdgeConfig := bilinear3x4EdgeConfig p
  color_surj e := ⟨0, diag3x4 p e, by
    change matRank3x4 (diag3x4 p e - 0) = e
    rw [sub_zero, matRank3x4_diag3x4]⟩
  p := bilinear3x4RawP p
  coherent := by
    intro X Y c i j hXY
    change (Finset.univ.filter (fun W : Bilinear3x4Vertex p =>
      matRank3x4 (W - X) = i ∧ matRank3x4 (Y - W) = j)).card =
      (Finset.univ.filter (fun Z : Bilinear3x4Vertex p =>
        matRank3x4 Z = i ∧ matRank3x4 (diag3x4 p c - Z) = j)).card
    have hRank : matRank3x4 (Y - X) = c := hXY
    rcases exists_gl_mul_eq_diag3x4 (Y - X) with ⟨P, Q, hPQ⟩
    rw [hRank] at hPQ
    refine Finset.card_bij (fun W _ => P.val * (W - X) * Q.val) ?_ ?_ ?_
    · intro W hW
      rcases (Finset.mem_filter.1 hW).2 with ⟨hWi, hWj⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [matRank3x4_gl_mul, hWi]
      · have hSub : diag3x4 p c - P.val * (W - X) * Q.val = P.val * (Y - W) * Q.val := by
          calc
            diag3x4 p c - P.val * (W - X) * Q.val
              = P.val * (Y - X) * Q.val - P.val * (W - X) * Q.val := by rw [hPQ]
            _ = P.val * ((Y - X) - (W - X)) * Q.val := by
                rw [← Matrix.sub_mul, ← Matrix.mul_sub]
            _ = P.val * (Y - W) * Q.val := by
                have hDiff : (Y - X) - (W - X) = Y - W := by abel
                rw [hDiff]
        rw [hSub, matRank3x4_gl_mul, hWj]
    · intro W₁ _ W₂ _ hEq
      have h1 : W₁ - X = (P⁻¹ : GL3 p).val * (P.val * (W₁ - X) * Q.val) * (Q⁻¹ : GL4 p).val :=
        (gl_inv_mul_cancel P (W₁ - X) Q).symm
      have h2 : W₂ - X = (P⁻¹ : GL3 p).val * (P.val * (W₂ - X) * Q.val) * (Q⁻¹ : GL4 p).val :=
        (gl_inv_mul_cancel P (W₂ - X) Q).symm
      have hSubEq : W₁ - X = W₂ - X := by rw [h1, h2, hEq]
      exact sub_left_inj.1 hSubEq
    · intro Z hZ
      rcases (Finset.mem_filter.1 hZ).2 with ⟨hZi, hZj⟩
      let W : Bilinear3x4Vertex p := X + (P⁻¹ : GL3 p).val * Z * (Q⁻¹ : GL4 p).val
      have hWX : W - X = (P⁻¹ : GL3 p).val * Z * (Q⁻¹ : GL4 p).val := add_sub_cancel_left _ _
      have hImg : P.val * (W - X) * Q.val = Z := by
        rw [hWX]
        exact gl_mul_inv_cancel P Z Q
      refine ⟨W, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, hImg⟩
      · rw [hWX, matRank3x4_gl_mul, hZi]
      · have hYX : Y - X = (P⁻¹ : GL3 p).val * diag3x4 p c * (Q⁻¹ : GL4 p).val := by
          rw [← hPQ]
          exact (gl_inv_mul_cancel P (Y - X) Q).symm
        have hYW : Y - W = (P⁻¹ : GL3 p).val * (diag3x4 p c - Z) * (Q⁻¹ : GL4 p).val := by
          calc
            Y - W = (Y - X) - (W - X) := by abel
            _ = (P⁻¹ : GL3 p).val * diag3x4 p c * (Q⁻¹ : GL4 p).val -
                  (P⁻¹ : GL3 p).val * Z * (Q⁻¹ : GL4 p).val := by rw [hYX, hWX]
            _ = (P⁻¹ : GL3 p).val * (diag3x4 p c - Z) * (Q⁻¹ : GL4 p).val := by
                  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        rw [hYW, matRank3x4_gl_mul, hZj]

end NormalFormAndCoherence

/-! ## Exact 64-Parameter Polynomial Intersection Table of `H_p(3, 4)` -/

@[simp] private lemma fin3_val_0 : (0 : Fin 3).val = 0 := rfl
@[simp] private lemma fin3_val_1 : (1 : Fin 3).val = 1 := rfl
@[simp] private lemma fin3_val_2 : (2 : Fin 3).val = 2 := rfl

@[simp] private lemma fin4_val_0 : (0 : Fin 4).val = 0 := rfl
@[simp] private lemma fin4_val_1 : (1 : Fin 4).val = 1 := rfl
@[simp] private lemma fin4_val_2 : (2 : Fin 4).val = 2 := rfl
@[simp] private lemma fin4_val_3 : (3 : Fin 4).val = 3 := rfl

/-- Exact closed-form integer polynomial table for all 64 intersection numbers `p^c_{i, j}` of the
rank-4 bilinear forms scheme `H_q(3, 4)` on `M_{3 × 4}(𝔽_q)` (`|V| = q^{12}`). -/
def bilinear3x4ParamZ (q : ℤ) (c i j : Fin 4) : ℤ :=
  if c = 0 then
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then
      if j = 1 then (q - 1) * (q + 1) * (q ^ 2 + 1) * (q ^ 2 + q + 1) else 0
    else if i = 2 then
      if j = 2 then q * ((q - 1) ^ 2) * (q + 1) * (q ^ 2 + 1) * ((q ^ 2 + q + 1) ^ 2) else 0
    else
      if j = 3 then (q ^ 3) * ((q - 1) ^ 3) * ((q + 1) ^ 2) * (q ^ 2 + 1) * (q ^ 2 + q + 1) else 0
  else if c = 1 then
    if i = 0 then (if j = 1 then 1 else 0)
    else if i = 1 then
      if j = 0 then 1
      else if j = 1 then q ^ 4 + q ^ 3 - q - 2
      else if j = 2 then (q ^ 2) * (q - 1) * (q + 1) * (q ^ 2 + q + 1)
      else 0
    else if i = 2 then
      if j = 1 then (q ^ 2) * (q - 1) * (q + 1) * (q ^ 2 + q + 1)
      else if j = 2 then q * (q - 1) * (q + 1) * (q ^ 2 + q + 1) * (q ^ 4 + q ^ 3 - q ^ 2 - q - 1)
      else if j = 3 then (q ^ 5) * ((q - 1) ^ 2) * (q + 1) * (q ^ 2 + q + 1)
      else 0
    else
      if j = 2 then (q ^ 5) * ((q - 1) ^ 2) * (q + 1) * (q ^ 2 + q + 1)
      else if j = 3 then (q ^ 3) * ((q - 1) ^ 2) * (q + 1) * (q ^ 2 + q + 1) * (q ^ 4 - q ^ 2 - 1)
      else 0
  else if c = 2 then
    if i = 0 then (if j = 2 then 1 else 0)
    else if i = 1 then
      if j = 1 then q * (q + 1)
      else if j = 2 then (q + 1) * (q ^ 4 + q ^ 3 - q ^ 2 - q - 1)
      else if j = 3 then (q ^ 4) * (q - 1) * (q + 1)
      else 0
    else if i = 2 then
      if j = 0 then 1
      else if j = 1 then (q + 1) * (q ^ 4 + q ^ 3 - q ^ 2 - q - 1)
      else if j = 2 then
        q * (2 * (q ^ 7) + 2 * (q ^ 6) - 5 * (q ^ 4) - 5 * (q ^ 3) + q ^ 2 + 3 * q + 3)
      else (q ^ 4) * (q - 1) * ((q + 1) ^ 2) * (q ^ 3 - 2)
    else
      if j = 1 then (q ^ 4) * (q - 1) * (q + 1)
      else if j = 2 then (q ^ 4) * (q - 1) * ((q + 1) ^ 2) * (q ^ 3 - 2)
      else if j = 3 then
        (q ^ 3) * (q - 1) * (q + 1) *
          (q ^ 7 - q ^ 5 - 2 * (q ^ 4) - q ^ 3 + 2 * (q ^ 2) + q + 1)
      else 0
  else
    if i = 0 then (if j = 3 then 1 else 0)
    else if i = 1 then
      if j = 2 then (q ^ 2) * (q ^ 2 + q + 1)
      else if j = 3 then (q ^ 2 + q + 1) * (q ^ 4 - q ^ 2 - 1)
      else 0
    else if i = 2 then
      if j = 1 then (q ^ 2) * (q ^ 2 + q + 1)
      else if j = 2 then (q ^ 2) * (q + 1) * (q ^ 3 - 2) * (q ^ 2 + q + 1)
      else if j = 3 then
        q * (q ^ 2 + q + 1) *
          (q ^ 7 - q ^ 5 - 2 * (q ^ 4) - q ^ 3 + 2 * (q ^ 2) + q + 1)
      else 0
    else
      if j = 0 then 1
      else if j = 1 then (q ^ 2 + q + 1) * (q ^ 4 - q ^ 2 - 1)
      else if j = 2 then
        q * (q ^ 2 + q + 1) *
          (q ^ 7 - q ^ 5 - 2 * (q ^ 4) - q ^ 3 + 2 * (q ^ 2) + q + 1)
      else
        (q ^ 3) *
          (q ^ 9 - 2 * (q ^ 7) - 2 * (q ^ 6) - q ^ 5 + 4 * (q ^ 4) + 4 * (q ^ 3) +
            q ^ 2 - 2 * q - 4)

section ParameterDerivation

variable {p : ℕ} [Fact (Nat.Prime p)]

lemma card_bilinear3x4Vertex : Fintype.card (Bilinear3x4Vertex p) = p ^ 12 := by
  change Fintype.card (Fin 3 → Fin 4 → ZMod p) = p ^ 12
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card p, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul]

/-- Rank-1 outer product `u ⊗ v` (`(outer3x4 u v)_{i, j} = u_i v_j`). -/
private def outer3x4 (u : Fin 3 → ZMod p) (v : Fin 4 → ZMod p) : Bilinear3x4Vertex p :=
  Matrix.of fun i j => u i * v j

@[simp]
private lemma outer3x4_apply (u : Fin 3 → ZMod p) (v : Fin 4 → ZMod p) (i : Fin 3) (j : Fin 4) :
    outer3x4 u v i j = u i * v j := rfl

private lemma matRank3x4_outer3x4 {u : Fin 3 → ZMod p} {v : Fin 4 → ZMod p}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    matRank3x4 (outer3x4 u v) = 1 := by
  classical
  have hp1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hNe0 : outer3x4 u v ≠ 0 := by
    rcases Function.ne_iff.1 hu with ⟨i₀, hi₀⟩
    rcases Function.ne_iff.1 hv with ⟨j₀, hj₀⟩
    intro h0
    have hEntry : outer3x4 u v i₀ j₀ = 0 := by rw [h0]; rfl
    exact mul_ne_zero hi₀ hj₀ hEntry
  have hRankNe0 : matRank3x4 (outer3x4 u v) ≠ 0 :=
    fun h => hNe0 ((matRank3x4_eq_zero_iff _).1 h)
  have hSub : rowSpace3x4 (outer3x4 u v) ≤ Submodule.span (ZMod p) {v} := by
    dsimp [rowSpace3x4]
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hRow : (outer3x4 u v) i = u i • v := by ext j; simp
    rw [hRow]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  let scaleMap : ZMod p → ↥(Submodule.span (ZMod p) {v}) :=
    fun c => ⟨c • v, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
  have hSurj : Function.Surjective scaleMap := by
    rintro ⟨w, hw⟩
    rcases Submodule.mem_span_singleton.1 hw with ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  have hCardLe : Fintype.card (rowSpace3x4 (outer3x4 u v)) ≤ p ^ 1 := by
    calc
      Fintype.card (rowSpace3x4 (outer3x4 u v))
        ≤ Fintype.card ↥(Submodule.span (ZMod p) {v}) :=
          Fintype.card_le_of_injective _ (Submodule.inclusion_injective hSub)
      _ ≤ Fintype.card (ZMod p) := Fintype.card_le_of_surjective scaleMap hSurj
      _ = p ^ 1 := by rw [ZMod.card p, pow_one]
  rw [card_rowSpace3x4_eq] at hCardLe
  have hValLe : (matRank3x4 (outer3x4 u v)).val ≤ 1 :=
    (Nat.pow_le_pow_iff_right hp1).1 hCardLe
  have hValNe0 : (matRank3x4 (outer3x4 u v)).val ≠ 0 :=
    fun h => hRankNe0 (Fin.ext h)
  exact Fin.ext (by omega)

private lemma exists_outer3x4_of_matRank3x4_eq_one {Z : Bilinear3x4Vertex p}
    (hZ : matRank3x4 Z = 1) :
    ∃ (u : Fin 3 → ZMod p) (v : Fin 4 → ZMod p), u ≠ 0 ∧ v ≠ 0 ∧ Z = outer3x4 u v := by
  rcases exists_gl_mul_eq_diag3x4 Z with ⟨P, Q, hPQ⟩
  rw [hZ] at hPQ
  have hZeq : Z = (P⁻¹ : GL3 p).val * diag3x4 p 1 * (Q⁻¹ : GL4 p).val := by
    rw [← hPQ]
    exact (gl_inv_mul_cancel P Z Q).symm
  let u : Fin 3 → ZMod p := fun i => (P⁻¹ : GL3 p).val i 0
  let v : Fin 4 → ZMod p := fun j => (Q⁻¹ : GL4 p).val 0 j
  have hOuter : Z = outer3x4 u v := by
    rw [hZeq]
    ext i j
    simp only [Matrix.mul_apply, diag3x4_apply, outer3x4_apply]
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · congr 1
      rw [Finset.sum_eq_single (0 : Fin 3)]
      · simp [u]
      · intro a _ ha
        have ha0 : a.val ≠ 0 := fun h => ha (Fin.ext h)
        simp [ha0]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro b _ hb
      have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
      convert zero_mul ((Q⁻¹ : GL4 p).val b j)
      refine Finset.sum_eq_zero fun a _ => ?_
      have hNot : ¬ (a.val = b.val ∧ a.val < 1) := by omega
      change (P⁻¹ : GL3 p).val i a * (if a.val = b.val ∧ a.val < 1 then 1 else 0) = 0
      rw [ite_eq_right_iff.2 (fun h => False.elim (hNot h)), mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hZne0 : Z ≠ 0 := by
    intro h0; rw [h0] at hZ
    have := (matRank3x4_eq_zero_iff (0 : Bilinear3x4Vertex p)).2 rfl
    rw [hZ] at this; exact absurd this (by decide)
  have hu : u ≠ 0 := by
    intro hu0; apply hZne0; rw [hOuter, hu0]; ext i j; simp
  have hv : v ≠ 0 := by
    intro hv0; apply hZne0; rw [hOuter, hv0]; ext i j; simp
  exact ⟨u, v, hu, hv, hOuter⟩

private lemma card_outer3x4_fiber {Z : Bilinear3x4Vertex p} (hZ : matRank3x4 Z = 1) :
    ((Finset.univ : Finset ((Fin 3 → ZMod p) × (Fin 4 → ZMod p))).filter
      (fun uv => uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ outer3x4 uv.1 uv.2 = Z)).card = p - 1 := by
  classical
  rcases exists_outer3x4_of_matRank3x4_eq_one hZ with ⟨u₀, v₀, hu₀, hv₀, rfl⟩
  rcases Function.ne_iff.1 hu₀ with ⟨i₀, hi₀⟩
  rcases Function.ne_iff.1 hv₀ with ⟨j₀, hj₀⟩
  have hCardUnits : ((Finset.univ : Finset (ZMod p)).erase 0).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
  rw [← hCardUnits]
  symm
  refine Finset.card_bij (fun (c : ZMod p) _ => (c • u₀, c⁻¹ • v₀)) ?_ ?_ ?_
  · intro c hc
    have hc0 : c ≠ 0 := (Finset.mem_erase.1 hc).1
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro h0
      dsimp only at h0
      have : (c • u₀) i₀ = 0 := congrFun h0 i₀
      exact mul_ne_zero hc0 hi₀ this
    · intro h0
      dsimp only at h0
      have : (c⁻¹ • v₀) j₀ = 0 := congrFun h0 j₀
      exact mul_ne_zero (inv_ne_zero hc0) hj₀ this
    · ext i j
      simp only [outer3x4_apply, Pi.smul_apply, smul_eq_mul]
      calc
        (c * u₀ i) * (c⁻¹ * v₀ j) = (c * c⁻¹) * (u₀ i * v₀ j) := by ring
        _ = u₀ i * v₀ j := by rw [mul_inv_cancel₀ hc0, one_mul]
  · intro c₁ _ c₂ _ hEq
    have h1 : (c₁ • u₀) i₀ = (c₂ • u₀) i₀ := congrFun (congrArg Prod.fst hEq) i₀
    exact mul_right_cancel₀ hi₀ h1
  · rintro ⟨u, v⟩ huv
    rcases (Finset.mem_filter.1 huv).2 with ⟨_, _, hEq⟩
    have hEntry00 : u i₀ * v j₀ = u₀ i₀ * v₀ j₀ := congrFun (congrFun hEq i₀) j₀
    have hui₀ : u i₀ ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hEntry00
      exact mul_ne_zero hi₀ hj₀ hEntry00.symm
    let c : ZMod p := u i₀ * (u₀ i₀)⁻¹
    have hc0 : c ≠ 0 := mul_ne_zero hui₀ (inv_ne_zero hi₀)
    have hcinv : c⁻¹ = (u i₀)⁻¹ * u₀ i₀ := by
      dsimp [c]
      rw [mul_inv_rev, inv_inv, mul_comm]
    have hvEq : c⁻¹ • v₀ = v := by
      ext j
      have hRow : u i₀ * v j = u₀ i₀ * v₀ j := congrFun (congrFun hEq i₀) j
      simp only [Pi.smul_apply, smul_eq_mul, hcinv]
      calc
        ((u i₀)⁻¹ * u₀ i₀) * v₀ j = (u i₀)⁻¹ * (u₀ i₀ * v₀ j) := by ring
        _ = (u i₀)⁻¹ * (u i₀ * v j) := by rw [← hRow]
        _ = ((u i₀)⁻¹ * u i₀) * v j := by ring
        _ = v j := by rw [inv_mul_cancel₀ hui₀, one_mul]
    have huEq : c • u₀ = u := by
      ext i
      have hCol : u i * v j₀ = u₀ i * v₀ j₀ := congrFun (congrFun hEq i) j₀
      have hvj₀ : v j₀ = c⁻¹ * v₀ j₀ := by
        simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hvEq j₀).symm
      rw [hvj₀] at hCol
      have hCancel : u i * c⁻¹ = u₀ i := by
        apply mul_right_cancel₀ hj₀
        calc
          (u i * c⁻¹) * v₀ j₀ = u i * (c⁻¹ * v₀ j₀) := by ring
          _ = u₀ i * v₀ j₀ := hCol
      simp only [Pi.smul_apply, smul_eq_mul]
      calc
        c * u₀ i = c * (u i * c⁻¹) := by rw [← hCancel]
        _ = u i * (c * c⁻¹) := by ring
        _ = u i := by rw [mul_inv_cancel₀ hc0, mul_one]
    exact ⟨c, Finset.mem_erase.2 ⟨hc0, Finset.mem_univ c⟩, Prod.ext huEq hvEq⟩

/-- Universal `(p - 1)`-to-1 rank-1 outer-product counting formula for any predicate `P`. -/
private lemma mul_sub_one_card_rank1_filter (P : Bilinear3x4Vertex p → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Bilinear3x4Vertex p)).filter
      (fun Z => matRank3x4 Z = 1 ∧ P Z)).card * (p - 1) =
    ((Finset.univ : Finset ((Fin 3 → ZMod p) × (Fin 4 → ZMod p))).filter
      (fun uv => uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ P (outer3x4 uv.1 uv.2))).card := by
  classical
  let T := (Finset.univ : Finset (Bilinear3x4Vertex p)).filter (fun Z => matRank3x4 Z = 1 ∧ P Z)
  let S := (Finset.univ : Finset ((Fin 3 → ZMod p) × (Fin 4 → ZMod p))).filter
    (fun uv => uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ P (outer3x4 uv.1 uv.2))
  have hMaps : ∀ uv ∈ S, outer3x4 uv.1 uv.2 ∈ T := by
    intro uv huv
    rcases (Finset.mem_filter.1 huv).2 with ⟨hu, hv, hP⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, matRank3x4_outer3x4 hu hv, hP⟩
  have hPart := Finset.sum_card_fiberwise_eq_card_filter
    (s := S) (t := T) (g := fun uv => outer3x4 uv.1 uv.2)
  rw [Finset.filter_true_of_mem hMaps] at hPart
  rw [← hPart]
  have hEach : ∀ Z ∈ T, (S.filter (fun uv => outer3x4 uv.1 uv.2 = Z)).card = p - 1 := by
    intro Z hZ
    rcases (Finset.mem_filter.1 hZ).2 with ⟨hZ1, hPZ⟩
    have hEqF : S.filter (fun uv => outer3x4 uv.1 uv.2 = Z) =
        Finset.univ.filter (fun uv : (Fin 3 → ZMod p) × (Fin 4 → ZMod p) =>
          uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ outer3x4 uv.1 uv.2 = Z) := by
      ext uv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hu, hv, _⟩, hEq⟩; exact ⟨hu, hv, hEq⟩
      · rintro ⟨hu, hv, hEq⟩; exact ⟨⟨hu, hv, hEq.symm ▸ hPZ⟩, hEq⟩
    rw [hEqF]
    exact card_outer3x4_fiber hZ1
  rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul]
private lemma card_pi_ne_zero (m : ℕ) :
    ((Finset.univ : Finset (Fin m → ZMod p)).filter (· ≠ 0)).card = p ^ m - 1 := by
  classical
  have hEq : (Finset.univ : Finset (Fin m → ZMod p)).filter (· ≠ 0) = Finset.univ.erase 0 := by
    ext f; simp
  rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
    Fintype.card_fun, ZMod.card p, Fintype.card_fin]

private lemma bilinear3x4_p_000 :
    ((bilinear3x4HomogeneousConfig p).p 0 0 0 : ℤ) = bilinear3x4ParamZ (p : ℤ) 0 0 0 := by
  classical
  change ((Finset.univ.filter (fun Z : Bilinear3x4Vertex p =>
    matRank3x4 Z = 0 ∧ matRank3x4 (diag3x4 p 0 - Z) = 0)).card : ℤ) = 1
  have hEq : Finset.univ.filter (fun Z : Bilinear3x4Vertex p =>
      matRank3x4 Z = 0 ∧ matRank3x4 (diag3x4 p 0 - Z) = 0) = {0} := by
    ext Z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      matRank3x4_eq_zero_iff]
    constructor
    · exact fun h => h.1
    · rintro rfl
      refine ⟨rfl, ?_⟩
      ext i j; simp [diag3x4_apply]
  rw [hEq, Finset.card_singleton]
  rfl

private lemma bilinear3x4_p_011 :
    ((bilinear3x4HomogeneousConfig p).p 0 1 1 : ℤ) = bilinear3x4ParamZ (p : ℤ) 0 1 1 := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hD0 : diag3x4 p 0 = 0 := by ext i j; simp [diag3x4_apply]
  have hF : Finset.univ.filter (fun Z : Bilinear3x4Vertex p =>
      matRank3x4 Z = 1 ∧ matRank3x4 (diag3x4 p 0 - Z) = 1) =
      Finset.univ.filter (fun Z : Bilinear3x4Vertex p => matRank3x4 Z = 1 ∧ True) := by
    ext Z
    simp [hD0, matRank3x4_neg]
  have hMul := mul_sub_one_card_rank1_filter (p := p) (fun _ => True)
  have hProd : (Finset.univ : Finset ((Fin 3 → ZMod p) × (Fin 4 → ZMod p))).filter
      (fun uv => uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ True) =
      ((Finset.univ : Finset (Fin 3 → ZMod p)).filter (· ≠ 0)) ×ˢ
      ((Finset.univ : Finset (Fin 4 → ZMod p)).filter (· ≠ 0)) := by
    ext ⟨u, v⟩; simp
  rw [← hF, hProd, Finset.card_product, card_pi_ne_zero 3, card_pi_ne_zero 4] at hMul
  have hCast : ((bilinear3x4HomogeneousConfig p).p 0 1 1 : ℤ) * ((p : ℤ) - 1) =
      bilinear3x4ParamZ (p : ℤ) 0 1 1 * ((p : ℤ) - 1) := by
    have h1 : 1 ≤ p := by omega
    have h3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p h1
    have h4 : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p h1
    have hZ : (((bilinear3x4HomogeneousConfig p).p 0 1 1 * (p - 1) : ℕ) : ℤ) =
        (((p ^ 3 - 1) * (p ^ 4 - 1) : ℕ) : ℤ) :=
      congrArg (Nat.cast : ℕ → ℤ) hMul
    push_cast [h1, h3, h4] at hZ
    calc
      ((bilinear3x4HomogeneousConfig p).p 0 1 1 : ℤ) * ((p : ℤ) - 1)
        = ((p : ℤ) ^ 3 - 1) * ((p : ℤ) ^ 4 - 1) := hZ
      _ = bilinear3x4ParamZ (p : ℤ) 0 1 1 * ((p : ℤ) - 1) := by
          simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  have hpNe : ((p : ℤ) - 1) ≠ 0 := by omega
  exact mul_right_cancel₀ hpNe hCast

private lemma bilinear3x4_p_113 :
    (bilinear3x4HomogeneousConfig p).p 1 1 3 = 0 := by
  classical
  change (Finset.univ.filter (fun Z : Bilinear3x4Vertex p =>
    matRank3x4 Z = 1 ∧ matRank3x4 (diag3x4 p 1 - Z) = 3)).card = 0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro Z _ ⟨hZ1, hZ3⟩
  have hSub : diag3x4 p 1 - Z = diag3x4 p 1 + (-Z) := sub_eq_add_neg _ _
  have hLe := matRank3x4_add_le (diag3x4 p 1) (-Z)
  rw [← hSub, hZ3, matRank3x4_diag3x4, matRank3x4_neg, hZ1] at hLe
  exact absurd hLe (by decide)

private lemma bilinear3x4_p_311 :
    (bilinear3x4HomogeneousConfig p).p 3 1 1 = 0 := by
  classical
  change (Finset.univ.filter (fun Z : Bilinear3x4Vertex p =>
    matRank3x4 Z = 1 ∧ matRank3x4 (diag3x4 p 3 - Z) = 1)).card = 0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro Z _ ⟨hZ1, hZ2⟩
  have hSum : diag3x4 p 3 = Z + (diag3x4 p 3 - Z) := by abel
  have hLe := matRank3x4_add_le Z (diag3x4 p 3 - Z)
  rw [← hSum, matRank3x4_diag3x4, hZ1, hZ2] at hLe
  exact absurd hLe (by decide)

private lemma matRank3x4_diag1_sub_outer_eq_two
    {u : Fin 3 → ZMod p} {v : Fin 4 → ZMod p} (hu : u ≠ 0) (hv : v ≠ 0) :
    matRank3x4 (diag3x4 p 1 - outer3x4 u v) = 2 ↔
      (u 1 ≠ 0 ∨ u 2 ≠ 0) ∧ (v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0) := by
  classical
  have hp1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
  let M : Bilinear3x4Vertex p := diag3x4 p 1 - outer3x4 u v
  have hRankLe2 : (matRank3x4 M).val ≤ 2 := by
    have hEq : M = diag3x4 p 1 + (-outer3x4 u v) := sub_eq_add_neg _ _
    have hLe := matRank3x4_add_le (diag3x4 p 1) (-outer3x4 u v)
    rw [← hEq, matRank3x4_diag3x4, matRank3x4_neg, matRank3x4_outer3x4 hu hv] at hLe
    change (matRank3x4 M).val ≤ 2 at hLe
    exact hLe
  constructor
  · intro hM2
    have hCardM : Fintype.card (rowSpace3x4 M) = p ^ 2 := by
      have := card_rowSpace3x4_eq M
      rwa [hM2] at this
    constructor
    · by_contra hNotU
      push Not at hNotU
      rcases hNotU with ⟨hu1, hu2⟩
      have hSub : rowSpace3x4 M ≤ Submodule.span (ZMod p) {M 0} := by
        dsimp [rowSpace3x4]
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span rfl
        · suffices M 1 = 0 by simp [this]
          ext j; simp [M, diag3x4_apply, outer3x4_apply, hu1]
        · suffices M 2 = 0 by simp [this]
          ext j; simp [M, diag3x4_apply, outer3x4_apply, hu2]
      let f0 : ZMod p → ↥(Submodule.span (ZMod p) {M 0}) :=
        fun c => ⟨c • M 0, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
      have hSurj0 : Function.Surjective f0 := by
        rintro ⟨w, hw⟩; rcases Submodule.mem_span_singleton.1 hw with ⟨c, rfl⟩; exact ⟨c, rfl⟩
      have hLeP : p ^ 2 ≤ p ^ 1 := by
        calc
          p ^ 2 = Fintype.card (rowSpace3x4 M) := hCardM.symm
          _ ≤ Fintype.card ↥(Submodule.span (ZMod p) {M 0}) :=
            Fintype.card_le_of_injective _ (Submodule.inclusion_injective hSub)
          _ ≤ Fintype.card (ZMod p) := Fintype.card_le_of_surjective f0 hSurj0
          _ = p ^ 1 := by rw [ZMod.card p, pow_one]
      have := (Nat.pow_le_pow_iff_right hp1).1 hLeP
      omega
    · by_contra hNotV
      push Not at hNotV
      rcases hNotV with ⟨hv1, hv2, hv3⟩
      let e0 : Fin 4 → ZMod p := fun j => if j = 0 then 1 else 0
      have hSub : rowSpace3x4 M ≤ Submodule.span (ZMod p) {e0} := by
        dsimp [rowSpace3x4]
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have hMi : M i = (M i 0) • e0 := by
          ext j
          fin_cases i <;> fin_cases j <;> simp [M, e0, diag3x4_apply, outer3x4_apply, hv1, hv2, hv3]
        rw [hMi]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      let f0 : ZMod p → ↥(Submodule.span (ZMod p) {e0}) :=
        fun c => ⟨c • e0, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
      have hSurj0 : Function.Surjective f0 := by
        rintro ⟨w, hw⟩; rcases Submodule.mem_span_singleton.1 hw with ⟨c, rfl⟩; exact ⟨c, rfl⟩
      have hLeP : p ^ 2 ≤ p ^ 1 := by
        calc
          p ^ 2 = Fintype.card (rowSpace3x4 M) := hCardM.symm
          _ ≤ Fintype.card ↥(Submodule.span (ZMod p) {e0}) :=
            Fintype.card_le_of_injective _ (Submodule.inclusion_injective hSub)
          _ ≤ Fintype.card (ZMod p) := Fintype.card_le_of_surjective f0 hSurj0
          _ = p ^ 1 := by rw [ZMod.card p, pow_one]
      have := (Nat.pow_le_pow_iff_right hp1).1 hLeP
      omega
  · rintro ⟨hu12, hv123⟩
    have hexU : ∃ i₁ : Fin 3, i₁.val ≠ 0 ∧ u i₁ ≠ 0 := by
      rcases hu12 with h1 | h2
      · exact ⟨1, by decide, h1⟩
      · exact ⟨2, by decide, h2⟩
    have hexV : ∃ j₁ : Fin 4, j₁.val ≠ 0 ∧ v j₁ ≠ 0 := by
      rcases hv123 with h1 | h2 | h3
      · exact ⟨1, by decide, h1⟩
      · exact ⟨2, by decide, h2⟩
      · exact ⟨3, by decide, h3⟩
    rcases hexU with ⟨i₁, hi₁0, hui₁⟩
    rcases hexV with ⟨j₁, hj₁0, hvj₁⟩
    let comb : ZMod p × ZMod p → rowSpace3x4 M := fun ab =>
      ⟨ab.1 • M 0 + ab.2 • M i₁,
        Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i₁, rfl⟩))⟩
    have hInj : Function.Injective comb := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
      have hVal := congrArg Subtype.val hEq
      let da := a₁ - a₂
      let db := b₁ - b₂
      have hAt : ∀ j : Fin 4, da * M 0 j + db * M i₁ j = 0 := by
        intro j
        have hj := congrFun hVal j
        simp only [comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
        dsimp [da, db]
        linear_combination hj
      have hM0_j1 : M 0 j₁ = -(u 0 * v j₁) := by
        change diag3x4 p 1 0 j₁ - outer3x4 u v 0 j₁ = -(u 0 * v j₁)
        have h0j1 : (0 : ℕ) ≠ j₁.val := hj₁0.symm
        simp [diag3x4_apply, outer3x4_apply, h0j1]
      have hMi1_j1 : M i₁ j₁ = -(u i₁ * v j₁) := by
        change diag3x4 p 1 i₁ j₁ - outer3x4 u v i₁ j₁ = -(u i₁ * v j₁)
        have hi1_lt : ¬ (i₁.val < 1) := by omega
        simp [diag3x4_apply, outer3x4_apply, hi1_lt]
      have hJ1 := hAt j₁
      rw [hM0_j1, hMi1_j1] at hJ1
      have hFactor : (-(da * u 0 + db * u i₁)) * v j₁ = 0 := by linear_combination hJ1
      have hLin0 : da * u 0 + db * u i₁ = 0 := by
        rcases mul_eq_zero.1 hFactor with hNeg | hv0
        · linear_combination -hNeg
        · exact False.elim (hvj₁ hv0)
      have hM0_0 : M 0 0 = 1 - u 0 * v 0 := by
        change diag3x4 p 1 0 0 - outer3x4 u v 0 0 = 1 - u 0 * v 0
        simp [diag3x4_apply, outer3x4_apply]
      have hMi1_0 : M i₁ 0 = -(u i₁ * v 0) := by
        change diag3x4 p 1 i₁ 0 - outer3x4 u v i₁ 0 = -(u i₁ * v 0)
        simp [diag3x4_apply, outer3x4_apply, hi₁0]
      have h0 := hAt 0
      rw [hM0_0, hMi1_0] at h0
      have hda0 : da = 0 := by linear_combination h0 + v 0 * hLin0
      rw [hda0, zero_mul, zero_add] at hLin0
      have hdb0 : db = 0 := (mul_eq_zero.1 hLin0).resolve_right hui₁
      exact Prod.ext (sub_eq_zero.1 hda0) (sub_eq_zero.1 hdb0)
    have hGe : p ^ 2 ≤ p ^ (matRank3x4 M).val := by
      rw [← card_rowSpace3x4_eq M]
      calc
        p ^ 2 = Fintype.card (ZMod p × ZMod p) := by
          rw [Fintype.card_prod, ZMod.card p, sq]
        _ ≤ Fintype.card (rowSpace3x4 M) := Fintype.card_le_of_injective comb hInj
    have hRankGe2 : 2 ≤ (matRank3x4 M).val := (Nat.pow_le_pow_iff_right hp1).1 hGe
    change matRank3x4 M = 2
    exact Fin.ext (by omega)

private lemma bilinear3x4_p_112 :
    ((bilinear3x4HomogeneousConfig p).p 1 1 2 : ℤ) = bilinear3x4ParamZ (p : ℤ) 1 1 2 := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hMul := mul_sub_one_card_rank1_filter (p := p)
    (fun Z => matRank3x4 (diag3x4 p 1 - Z) = 2)
  let SU := (Finset.univ : Finset (Fin 3 → ZMod p)).filter (fun u => u 1 ≠ 0 ∨ u 2 ≠ 0)
  let SV := (Finset.univ : Finset (Fin 4 → ZMod p)).filter
    (fun v => v 1 ≠ 0 ∨ v 2 ≠ 0 ∨ v 3 ≠ 0)
  have hProd : (Finset.univ : Finset ((Fin 3 → ZMod p) × (Fin 4 → ZMod p))).filter
      (fun uv => uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ matRank3x4 (diag3x4 p 1 - outer3x4 uv.1 uv.2) = 2) =
      SU ×ˢ SV := by
    ext ⟨u, v⟩
    simp only [SU, SV, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hu, hv, hR⟩
      exact (matRank3x4_diag1_sub_outer_eq_two hu hv).1 hR
    · rintro ⟨hu12, hv123⟩
      have hu : u ≠ 0 := by
        intro h0; subst h0; simp at hu12
      have hv : v ≠ 0 := by
        intro h0; subst h0; simp at hv123
      exact ⟨hu, hv, (matRank3x4_diag1_sub_outer_eq_two hu hv).2 ⟨hu12, hv123⟩⟩
  have hCardSU : SU.card = p * (p ^ 2 - 1) := by
    let TU := (Finset.univ : Finset (ZMod p)) ×ˢ
      ((Finset.univ : Finset (Fin 2 → ZMod p)).filter (· ≠ 0))
    have hBij : SU.card = TU.card := by
      refine Finset.card_bij (fun u _ => (u 0, fun t : Fin 2 => u t.succ)) ?_ ?_ ?_
      · intro u hu
        have hu12 := (Finset.mem_filter.1 hu).2
        refine Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
        intro h0
        rcases hu12 with h1 | h2
        · exact h1 (congrFun h0 0)
        · exact h2 (congrFun h0 1)
      · intro u₁ _ u₂ _ hEq
        ext i
        fin_cases i
        · exact congrArg Prod.fst hEq
        · exact congrFun (congrArg Prod.snd hEq) 0
        · exact congrFun (congrArg Prod.snd hEq) 1
      · rintro ⟨a, w⟩ haw
        have hw : w ≠ 0 := (Finset.mem_filter.1 (Finset.mem_product.1 haw).2).2
        refine ⟨Fin.cons a w, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · by_contra hNot
          push Not at hNot
          apply hw; ext t; fin_cases t
          · exact hNot.1
          · exact hNot.2
        · refine Prod.ext rfl (by ext t; fin_cases t <;> rfl)
    rw [hBij, Finset.card_product, Finset.card_univ, ZMod.card p, card_pi_ne_zero 2]
  have hCardSV : SV.card = p * (p ^ 3 - 1) := by
    let TV := (Finset.univ : Finset (ZMod p)) ×ˢ
      ((Finset.univ : Finset (Fin 3 → ZMod p)).filter (· ≠ 0))
    have hBij : SV.card = TV.card := by
      refine Finset.card_bij (fun v _ => (v 0, fun t : Fin 3 => v t.succ)) ?_ ?_ ?_
      · intro v hv
        have hv123 := (Finset.mem_filter.1 hv).2
        refine Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
        intro h0
        rcases hv123 with h1 | h2 | h3
        · exact h1 (congrFun h0 0)
        · exact h2 (congrFun h0 1)
        · exact h3 (congrFun h0 2)
      · intro v₁ _ v₂ _ hEq
        ext j
        fin_cases j
        · exact congrArg Prod.fst hEq
        · exact congrFun (congrArg Prod.snd hEq) 0
        · exact congrFun (congrArg Prod.snd hEq) 1
        · exact congrFun (congrArg Prod.snd hEq) 2
      · rintro ⟨a, w⟩ haw
        have hw : w ≠ 0 := (Finset.mem_filter.1 (Finset.mem_product.1 haw).2).2
        refine ⟨Fin.cons a w, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · by_contra hNot
          push Not at hNot
          apply hw; ext t; fin_cases t
          · exact hNot.1
          · exact hNot.2.1
          · exact hNot.2.2
        · refine Prod.ext rfl (by ext t; fin_cases t <;> rfl)
    rw [hBij, Finset.card_product, Finset.card_univ, ZMod.card p, card_pi_ne_zero 3]
  rw [hProd, Finset.card_product, hCardSU, hCardSV] at hMul
  have hCast : ((bilinear3x4HomogeneousConfig p).p 1 1 2 : ℤ) * ((p : ℤ) - 1) =
      bilinear3x4ParamZ (p : ℤ) 1 1 2 * ((p : ℤ) - 1) := by
    have h1 : 1 ≤ p := by omega
    have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p h1
    have h3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p h1
    have hZ : (((bilinear3x4HomogeneousConfig p).p 1 1 2 * (p - 1) : ℕ) : ℤ) =
        (((p * (p ^ 2 - 1)) * (p * (p ^ 3 - 1)) : ℕ) : ℤ) :=
      congrArg (Nat.cast : ℕ → ℤ) hMul
    push_cast [h1, h2, h3] at hZ
    calc
      ((bilinear3x4HomogeneousConfig p).p 1 1 2 : ℤ) * ((p : ℤ) - 1)
        = ((p : ℤ) * ((p : ℤ) ^ 2 - 1)) * ((p : ℤ) * ((p : ℤ) ^ 3 - 1)) := hZ
      _ = bilinear3x4ParamZ (p : ℤ) 1 1 2 * ((p : ℤ) - 1) := by
          simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  have hpNe : ((p : ℤ) - 1) ≠ 0 := by omega
  exact mul_right_cancel₀ hpNe hCast
private lemma matRank3x4_diag2_sub_outer_eq_three
    {u : Fin 3 → ZMod p} {v : Fin 4 → ZMod p} :
    matRank3x4 (diag3x4 p 2 - outer3x4 u v) = 3 ↔
      u 2 ≠ 0 ∧ (v 2 ≠ 0 ∨ v 3 ≠ 0) := by
  classical
  have hp1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
  let M : Bilinear3x4Vertex p := diag3x4 p 2 - outer3x4 u v
  constructor
  · intro hM3
    have hCardM : Fintype.card (rowSpace3x4 M) = p ^ 3 := by
      have := card_rowSpace3x4_eq M
      rwa [hM3] at this
    constructor
    · intro hu2
      have hSub : rowSpace3x4 M ≤
          Submodule.span (ZMod p) ({M 0, M 1} : Set (Fin 4 → ZMod p)) := by
        dsimp [rowSpace3x4]
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.subset_span (by simp)
        · exact Submodule.subset_span (by simp)
        · suffices M 2 = 0 by simp [this]
          ext j; simp [M, diag3x4_apply, outer3x4_apply, hu2]
      let f01 : ZMod p × ZMod p →
          ↥(Submodule.span (ZMod p) ({M 0, M 1} : Set (Fin 4 → ZMod p))) :=
        fun ab => ⟨ab.1 • M 0 + ab.2 • M 1,
          Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))⟩
      have hSurj01 : Function.Surjective f01 := by
        rintro ⟨w, hw⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · intro x hx
          have hx' : x = M 0 ∨ x = M 1 := by simpa using hx
          rcases hx' with rfl | rfl
          · exact ⟨(1, 0), by ext; simp [f01]⟩
          · exact ⟨(0, 1), by ext; simp [f01]⟩
        · exact ⟨(0, 0), by ext; simp [f01]⟩
        · rintro x y _ _ ⟨⟨a₁, b₁⟩, h1⟩ ⟨⟨a₂, b₂⟩, h2⟩
          refine ⟨(a₁ + a₂, b₁ + b₂), ?_⟩
          ext j
          have hj1 := congrFun (congrArg Subtype.val h1) j
          have hj2 := congrFun (congrArg Subtype.val h2) j
          simp only [f01, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj1 hj2 ⊢
          linear_combination hj1 + hj2
        · rintro c x _ ⟨⟨a, b⟩, h1⟩
          refine ⟨(c * a, c * b), ?_⟩
          ext j
          have hj1 := congrFun (congrArg Subtype.val h1) j
          simp only [f01, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj1 ⊢
          linear_combination c * hj1
      have hLeP : p ^ 3 ≤ p ^ 2 := by
        calc
          p ^ 3 = Fintype.card (rowSpace3x4 M) := hCardM.symm
          _ ≤ Fintype.card ↥(Submodule.span (ZMod p) ({M 0, M 1} : Set (Fin 4 → ZMod p))) :=
            Fintype.card_le_of_injective _ (Submodule.inclusion_injective hSub)
          _ ≤ Fintype.card (ZMod p × ZMod p) := Fintype.card_le_of_surjective f01 hSurj01
          _ = p ^ 2 := by rw [Fintype.card_prod, ZMod.card p, sq]
      have := (Nat.pow_le_pow_iff_right hp1).1 hLeP
      omega
    · by_contra hNotV
      push Not at hNotV
      rcases hNotV with ⟨hv2, hv3⟩
      have hZero23 : ∀ w ∈ rowSpace3x4 M, w 2 = 0 ∧ w 3 = 0 := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨i, rfl⟩
          fin_cases i <;> simp [M, diag3x4_apply, outer3x4_apply, hv2, hv3]
        · exact ⟨rfl, rfl⟩
        · intro x y _ _ hx hy; exact ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
        · intro c x _ hx; exact ⟨by simp [hx.1], by simp [hx.2]⟩
      let proj01 : rowSpace3x4 M → ZMod p × ZMod p := fun w => (w.val 0, w.val 1)
      have hInj01 : Function.Injective proj01 := by
        intro w₁ w₂ hEq
        ext j
        fin_cases j
        · exact congrArg Prod.fst hEq
        · exact congrArg Prod.snd hEq
        · exact (hZero23 w₁.val w₁.property).1.trans (hZero23 w₂.val w₂.property).1.symm
        · exact (hZero23 w₁.val w₁.property).2.trans (hZero23 w₂.val w₂.property).2.symm
      have hLeP : p ^ 3 ≤ p ^ 2 := by
        calc
          p ^ 3 = Fintype.card (rowSpace3x4 M) := hCardM.symm
          _ ≤ Fintype.card (ZMod p × ZMod p) := Fintype.card_le_of_injective proj01 hInj01
          _ = p ^ 2 := by rw [Fintype.card_prod, ZMod.card p, sq]
      have := (Nat.pow_le_pow_iff_right hp1).1 hLeP
      omega
  · rintro ⟨hu2, hv23⟩
    have hexV : ∃ j₂ : Fin 4, 2 ≤ j₂.val ∧ v j₂ ≠ 0 := by
      rcases hv23 with h2 | h3
      · exact ⟨2, by decide, h2⟩
      · exact ⟨3, by decide, h3⟩
    rcases hexV with ⟨j₂, hj₂_ge, hvj₂⟩
    let comb : (Fin 3 → ZMod p) → rowSpace3x4 M := fun c =>
      ⟨∑ i : Fin 3, c i • M i,
        Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
    have hInj : Function.Injective comb := by
      intro c₁ c₂ hEq
      have hVal := congrArg Subtype.val hEq
      let dc : Fin 3 → ZMod p := c₁ - c₂
      have hAt : ∀ j : Fin 4, dc 0 * M 0 j + dc 1 * M 1 j + dc 2 * M 2 j = 0 := by
        intro j
        have hj := congrFun hVal j
        simp only [comb, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
        dsimp [dc]
        linear_combination hj
      have hMj2 : ∀ i : Fin 3, M i j₂ = -(u i * v j₂) := by
        intro i
        change diag3x4 p 2 i j₂ - outer3x4 u v i j₂ = -(u i * v j₂)
        have hNot : ¬ (i.val = j₂.val ∧ i.val < 2) := by omega
        rw [diag3x4_apply, fin4_val_2, ite_eq_right_iff.2 (fun h => False.elim (hNot h)), outer3x4_apply, zero_sub]
      have hJ2 := hAt j₂
      rw [hMj2 0, hMj2 1, hMj2 2] at hJ2
      have hFactor : (-(dc 0 * u 0 + dc 1 * u 1 + dc 2 * u 2)) * v j₂ = 0 := by
        linear_combination hJ2
      have hLin : dc 0 * u 0 + dc 1 * u 1 + dc 2 * u 2 = 0 := by
        rcases mul_eq_zero.1 hFactor with hNeg | hv0
        · linear_combination -hNeg
        · exact False.elim (hvj₂ hv0)
      have h0 := hAt 0
      simp only [M, Matrix.sub_apply, diag3x4_apply, outer3x4_apply] at h0
      have hdc0 : dc 0 = 0 := by
        have h0' : dc 0 * (1 - u 0 * v 0) + dc 1 * (0 - u 1 * v 0) + dc 2 * (0 - u 2 * v 0) = 0 := by
          simpa using h0
        linear_combination h0' + v 0 * hLin
      have h1 := hAt 1
      simp only [M, Matrix.sub_apply, diag3x4_apply, outer3x4_apply] at h1
      have hdc1 : dc 1 = 0 := by
        have h1' : dc 0 * (0 - u 0 * v 1) + dc 1 * (1 - u 1 * v 1) + dc 2 * (0 - u 2 * v 1) = 0 := by
          simpa using h1
        linear_combination h1' + v 1 * hLin
      rw [hdc0, hdc1, zero_mul, zero_mul, zero_add, zero_add] at hLin
      have hdc2 : dc 2 = 0 := (mul_eq_zero.1 hLin).resolve_right hu2
      ext i
      fin_cases i
      · exact sub_eq_zero.1 hdc0
      · exact sub_eq_zero.1 hdc1
      · exact sub_eq_zero.1 hdc2
    have hGe : p ^ 3 ≤ p ^ (matRank3x4 M).val := by
      rw [← card_rowSpace3x4_eq M]
      calc
        p ^ 3 = Fintype.card (Fin 3 → ZMod p) := by
          rw [Fintype.card_fun, ZMod.card p, Fintype.card_fin]
        _ ≤ Fintype.card (rowSpace3x4 M) := Fintype.card_le_of_injective comb hInj
    have hRankGe3 : 3 ≤ (matRank3x4 M).val := (Nat.pow_le_pow_iff_right hp1).1 hGe
    have hRankLt4 : (matRank3x4 M).val < 4 := (matRank3x4 M).isLt
    change matRank3x4 M = 3
    exact Fin.ext (by omega)

private lemma bilinear3x4_p_213 :
    ((bilinear3x4HomogeneousConfig p).p 2 1 3 : ℤ) = bilinear3x4ParamZ (p : ℤ) 2 1 3 := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hMul := mul_sub_one_card_rank1_filter (p := p)
    (fun Z => matRank3x4 (diag3x4 p 2 - Z) = 3)
  let SU := (Finset.univ : Finset (Fin 3 → ZMod p)).filter (fun u => u 2 ≠ 0)
  let SV := (Finset.univ : Finset (Fin 4 → ZMod p)).filter (fun v => v 2 ≠ 0 ∨ v 3 ≠ 0)
  have hProd : (Finset.univ : Finset ((Fin 3 → ZMod p) × (Fin 4 → ZMod p))).filter
      (fun uv => uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ matRank3x4 (diag3x4 p 2 - outer3x4 uv.1 uv.2) = 3) =
      SU ×ˢ SV := by
    ext ⟨u, v⟩
    simp only [SU, SV, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hu, hv, hR⟩
      exact matRank3x4_diag2_sub_outer_eq_three.1 hR
    · rintro ⟨hu2, hv23⟩
      have hu : u ≠ 0 := by intro h0; subst h0; exact hu2 rfl
      have hv : v ≠ 0 := by intro h0; subst h0; simp at hv23
      exact ⟨hu, hv, matRank3x4_diag2_sub_outer_eq_three.2 ⟨hu2, hv23⟩⟩
  have hCardSU : SU.card = (p ^ 2) * (p - 1) := by
    let TU := ((Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))) ×ˢ
      ((Finset.univ : Finset (ZMod p)).erase 0)
    have hBij : SU.card = TU.card := by
      refine Finset.card_bij (fun u _ => ((u 0, u 1), u 2)) ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hu).2, Finset.mem_univ _⟩⟩
      · intro u₁ _ u₂ _ hEq
        ext i; fin_cases i
        · exact congrArg Prod.fst (congrArg Prod.fst hEq)
        · exact congrArg Prod.snd (congrArg Prod.fst hEq)
        · exact congrArg Prod.snd hEq
      · rintro ⟨⟨a₀, a₁⟩, a₂⟩ ha
        have ha₂ : a₂ ≠ 0 := (Finset.mem_erase.1 (Finset.mem_product.1 ha).2).1
        refine ⟨![a₀, a₁, a₂], Finset.mem_filter.2 ⟨Finset.mem_univ _, ha₂⟩, by simp⟩
    rw [hBij, Finset.card_product, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, ZMod.card p, sq]
  have hCardSV : SV.card = (p ^ 2) * (p ^ 2 - 1) := by
    let TV := ((Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))) ×ˢ
      ((Finset.univ : Finset (Fin 2 → ZMod p)).filter (· ≠ 0))
    have hBij : SV.card = TV.card := by
      refine Finset.card_bij (fun v _ => ((v 0, v 1), ![v 2, v 3])) ?_ ?_ ?_
      · intro v hv
        refine Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
        intro h0
        rcases (Finset.mem_filter.1 hv).2 with h2 | h3
        · exact h2 (congrFun h0 0)
        · exact h3 (congrFun h0 1)
      · intro v₁ _ v₂ _ hEq
        ext j; fin_cases j
        · exact congrArg Prod.fst (congrArg Prod.fst hEq)
        · exact congrArg Prod.snd (congrArg Prod.fst hEq)
        · exact congrFun (congrArg Prod.snd hEq) 0
        · exact congrFun (congrArg Prod.snd hEq) 1
      · rintro ⟨⟨b₀, b₁⟩, w⟩ hbw
        have hw : w ≠ 0 := (Finset.mem_filter.1 (Finset.mem_product.1 hbw).2).2
        refine ⟨![b₀, b₁, w 0, w 1], Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · by_contra hNot
          push Not at hNot
          apply hw; ext t; fin_cases t
          · exact hNot.1
          · exact hNot.2
        · refine Prod.ext (Prod.ext rfl rfl) (by ext t; fin_cases t <;> rfl)
    rw [hBij, Finset.card_product, Finset.card_product, Finset.card_univ, ZMod.card p,
      card_pi_ne_zero 2, sq]
  rw [hProd, Finset.card_product, hCardSU, hCardSV] at hMul
  have hCast : ((bilinear3x4HomogeneousConfig p).p 2 1 3 : ℤ) * ((p : ℤ) - 1) =
      bilinear3x4ParamZ (p : ℤ) 2 1 3 * ((p : ℤ) - 1) := by
    have h1 : 1 ≤ p := by omega
    have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p h1
    have hZ : (((bilinear3x4HomogeneousConfig p).p 2 1 3 * (p - 1) : ℕ) : ℤ) =
        ((((p ^ 2) * (p - 1)) * ((p ^ 2) * (p ^ 2 - 1)) : ℕ) : ℤ) :=
      congrArg (Nat.cast : ℕ → ℤ) hMul
    push_cast [h1, h2] at hZ
    calc
      ((bilinear3x4HomogeneousConfig p).p 2 1 3 : ℤ) * ((p : ℤ) - 1)
        = (((p : ℤ) ^ 2) * ((p : ℤ) - 1)) * (((p : ℤ) ^ 2) * ((p : ℤ) ^ 2 - 1)) := hZ
      _ = bilinear3x4ParamZ (p : ℤ) 2 1 3 * ((p : ℤ) - 1) := by
          simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  have hpNe : ((p : ℤ) - 1) ≠ 0 := by omega
  exact mul_right_cancel₀ hpNe hCast

private lemma bilinear3x4_p_033 :
    ((bilinear3x4HomogeneousConfig p).p 0 3 3 : ℤ) = bilinear3x4ParamZ (p : ℤ) 0 3 3 := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hD0 : diag3x4 p 0 = 0 := by ext i j; simp [diag3x4_apply]
  -- `matRank3x4 Z = 3` iff the linear combination map `(Fin 3 → ZMod p) → rowSpace3x4 Z` is injective.
  have hRank3_iff : ∀ Z : Bilinear3x4Vertex p,
      matRank3x4 Z = 3 ↔
        Z 0 ≠ 0 ∧ (∀ a : ZMod p, Z 1 ≠ a • Z 0) ∧
          (∀ a b : ZMod p, Z 2 ≠ a • Z 0 + b • Z 1) := by
    intro Z
    let comb : (Fin 3 → ZMod p) → rowSpace3x4 Z := fun c =>
      ⟨∑ i : Fin 3, c i • Z i,
        Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
    have hSurj : Function.Surjective comb := by
      rintro ⟨w, hw⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨i, rfl⟩
        refine ⟨fun t => if t = i then 1 else 0, ?_⟩
        ext j
        simp only [comb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · exact ⟨0, by ext j; simp [comb]⟩
      · rintro x y _ _ ⟨c₁, h1⟩ ⟨c₂, h2⟩
        refine ⟨c₁ + c₂, ?_⟩
        ext j
        have hj1 := congrFun (congrArg Subtype.val h1) j
        have hj2 := congrFun (congrArg Subtype.val h2) j
        simp only [comb, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj1 hj2 ⊢
        simp_rw [add_mul, Finset.sum_add_distrib]
        rw [hj1, hj2]
      · rintro a x _ ⟨c, h1⟩
        refine ⟨a • c, ?_⟩
        ext j
        have hj1 := congrFun (congrArg Subtype.val h1) j
        simp only [comb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj1 ⊢
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [hj1]
    have hCardDom : Fintype.card (Fin 3 → ZMod p) = p ^ 3 := by
      rw [Fintype.card_fun, ZMod.card p, Fintype.card_fin]
    have hBijIff : matRank3x4 Z = 3 ↔ Function.Injective comb := by
      rw [matRank3x4_eq_iff_card, fin4_val_3, ← hCardDom, eq_comm]
      constructor
      · intro hCardEq
        exact ((Fintype.bijective_iff_surjective_and_card comb).2 ⟨hSurj, hCardEq⟩).1
      · intro hInj
        exact Fintype.card_of_bijective ⟨hInj, hSurj⟩
    rw [hBijIff]
    constructor
    · intro hInj
      have hZero : ∀ c : Fin 3 → ZMod p, c 0 • Z 0 + c 1 • Z 1 + c 2 • Z 2 = 0 → c = 0 := by
        intro c hc
        apply hInj
        ext j
        have hj := congrFun hc j
        simpa [comb, Fin.sum_univ_three] using hj
      refine ⟨?_, ?_, ?_⟩
      · intro hZ0
        have := congrFun (hZero ![1, 0, 0] (by simp [hZ0])) 0
        exact one_ne_zero this
      · intro a hZ1
        have hRel : (-a) • Z 0 + (1 : ZMod p) • Z 1 + (0 : ZMod p) • Z 2 = 0 := by
          rw [hZ1]; ext j; simp
        have := congrFun (hZero ![-a, 1, 0] hRel) 1
        exact one_ne_zero this
      · intro a b hZ2
        have hRel : (-a) • Z 0 + (-b) • Z 1 + (1 : ZMod p) • Z 2 = 0 := by
          rw [hZ2]; ext j; simp [add_comm, add_left_comm]
        have := congrFun (hZero ![-a, -b, 1] hRel) 2
        exact one_ne_zero this
    · rintro ⟨h0, h1, h2⟩ c₁ c₂ hEq
      have hVal := congrArg Subtype.val hEq
      let dc : Fin 3 → ZMod p := c₁ - c₂
      have hSum0 : dc 0 • Z 0 + dc 1 • Z 1 + dc 2 • Z 2 = 0 := by
        ext j
        have hj := congrFun hVal j
        simp only [comb, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
        dsimp [dc]
        linear_combination hj
      have hdc2 : dc 2 = 0 := by
        by_contra hne2
        apply h2 (-(dc 2)⁻¹ * dc 0) (-(dc 2)⁻¹ * dc 1)
        ext j
        have hj := congrFun hSum0 j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
        calc
          Z 2 j = (dc 2)⁻¹ * (dc 2 * Z 2 j) := by
            rw [← mul_assoc, inv_mul_cancel₀ hne2, one_mul]
          _ = (dc 2)⁻¹ * (-(dc 0 * Z 0 j + dc 1 * Z 1 j)) := by
            congr 1; linear_combination hj
          _ = -(dc 2)⁻¹ * dc 0 * Z 0 j + -(dc 2)⁻¹ * dc 1 * Z 1 j := by ring
      rw [hdc2, zero_smul, add_zero] at hSum0
      have hdc1 : dc 1 = 0 := by
        by_contra hne1
        apply h1 (-(dc 1)⁻¹ * dc 0)
        ext j
        have hj := congrFun hSum0 j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
        calc
          Z 1 j = (dc 1)⁻¹ * (dc 1 * Z 1 j) := by
            rw [← mul_assoc, inv_mul_cancel₀ hne1, one_mul]
          _ = (dc 1)⁻¹ * (-(dc 0 * Z 0 j)) := by congr 1; linear_combination hj
          _ = -(dc 1)⁻¹ * dc 0 * Z 0 j := by ring
      rw [hdc1, zero_smul, add_zero] at hSum0
      have hdc0 : dc 0 = 0 := by
        rcases Function.ne_iff.1 h0 with ⟨j₀, hj₀⟩
        have hj := congrFun hSum0 j₀
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        exact (mul_eq_zero.1 hj).resolve_right hj₀
      ext i; fin_cases i
      · exact sub_eq_zero.1 hdc0
      · exact sub_eq_zero.1 hdc1
      · exact sub_eq_zero.1 hdc2
  -- Count `(Z 0, Z 1, Z 2)` row-by-row:
  let R0 : Finset (Fin 4 → ZMod p) := Finset.univ.erase 0
  let R1 (r₀ : Fin 4 → ZMod p) : Finset (Fin 4 → ZMod p) :=
    Finset.univ \ (Finset.univ : Finset (ZMod p)).image (fun a => a • r₀)
  let R2 (r₀ r₁ : Fin 4 → ZMod p) : Finset (Fin 4 → ZMod p) :=
    Finset.univ \
      ((Finset.univ : Finset (ZMod p × ZMod p)).image (fun ab => ab.1 • r₀ + ab.2 • r₁))
  have hCardV4 : Fintype.card (Fin 4 → ZMod p) = p ^ 4 := by
    rw [Fintype.card_fun, ZMod.card p, Fintype.card_fin]
  have hCardR0 : R0.card = p ^ 4 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hCardV4]
  have hCardR1 : ∀ r₀ ∈ R0, (R1 r₀).card = p ^ 4 - p := by
    intro r₀ hr₀
    have hr₀_ne : r₀ ≠ 0 := (Finset.mem_erase.1 hr₀).1
    rcases Function.ne_iff.1 hr₀_ne with ⟨j₀, hj₀⟩
    have hInj1 : Function.Injective (fun a : ZMod p => a • r₀) := by
      intro a₁ a₂ hEq
      exact mul_right_cancel₀ hj₀ (congrFun hEq j₀)
    have hSub1 : (Finset.univ : Finset (ZMod p)).image (fun a => a • r₀) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hSub1, Finset.card_univ, hCardV4,
      Finset.card_image_of_injective _ hInj1, Finset.card_univ, ZMod.card p]
  have hCardR2 : ∀ r₀ ∈ R0, ∀ r₁ ∈ R1 r₀, (R2 r₀ r₁).card = p ^ 4 - p ^ 2 := by
    intro r₀ hr₀ r₁ hr₁
    have hr₀_ne : r₀ ≠ 0 := (Finset.mem_erase.1 hr₀).1
    rcases Function.ne_iff.1 hr₀_ne with ⟨j₀, hj₀⟩
    have hr₁_not : ∀ a : ZMod p, r₁ ≠ a • r₀ := by
      intro a hEq
      exact (Finset.mem_sdiff.1 hr₁).2 (Finset.mem_image.2 ⟨a, Finset.mem_univ a, hEq.symm⟩)
    have hInj2 : Function.Injective (fun ab : ZMod p × ZMod p => ab.1 • r₀ + ab.2 • r₁) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
      have hdb : b₁ - b₂ = 0 := by
        by_contra hne
        apply hr₁_not (-(b₁ - b₂)⁻¹ * (a₁ - a₂))
        ext j
        have hj := congrFun hEq j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
        calc
          r₁ j = (b₁ - b₂)⁻¹ * ((b₁ - b₂) * r₁ j) := by
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
          _ = (b₁ - b₂)⁻¹ * (-(a₁ - a₂) * r₀ j) := by congr 1; linear_combination hj
          _ = -(b₁ - b₂)⁻¹ * (a₁ - a₂) * r₀ j := by ring
      have hbEq : b₁ = b₂ := sub_eq_zero.1 hdb
      subst hbEq
      have haEq : a₁ • r₀ = a₂ • r₀ := add_right_cancel hEq
      exact Prod.ext (mul_right_cancel₀ hj₀ (congrFun haEq j₀)) rfl
    have hSub2 : ((Finset.univ : Finset (ZMod p × ZMod p)).image
        (fun ab => ab.1 • r₀ + ab.2 • r₁)) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hSub2, Finset.card_univ, hCardV4,
      Finset.card_image_of_injective _ hInj2, Finset.card_univ,
      Fintype.card_prod, ZMod.card p, sq]
  have hCountNat : (bilinear3x4HomogeneousConfig p).p 0 3 3 =
      (p ^ 4 - 1) * ((p ^ 4 - p) * (p ^ 4 - p ^ 2)) := by
    change (Finset.univ.filter (fun Z : Bilinear3x4Vertex p =>
      matRank3x4 Z = 3 ∧ matRank3x4 (diag3x4 p 0 - Z) = 3)).card = _
    let S3 := R0.sigma fun r₀ => (R1 r₀).sigma fun r₁ => R2 r₀ r₁
    have hBij : (Finset.univ.filter (fun Z : Bilinear3x4Vertex p =>
        matRank3x4 Z = 3 ∧ matRank3x4 (diag3x4 p 0 - Z) = 3)).card = S3.card := by
      refine Finset.card_bij (fun Z _ => ⟨Z 0, ⟨Z 1, Z 2⟩⟩) ?_ ?_ ?_
      · intro Z hZ
        have h3 : matRank3x4 Z = 3 := (Finset.mem_filter.1 hZ).2.1
        rcases (hRank3_iff Z).1 h3 with ⟨hz0, hz1, hz2⟩
        refine Finset.mem_sigma.2 ⟨Finset.mem_erase.2 ⟨hz0, Finset.mem_univ _⟩,
          Finset.mem_sigma.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩⟩⟩
        · rintro hImg
          rcases Finset.mem_image.1 hImg with ⟨a, _, hEq⟩
          exact hz1 a hEq.symm
        · rintro hImg
          rcases Finset.mem_image.1 hImg with ⟨⟨a, b⟩, _, hEq⟩
          exact hz2 a b hEq.symm
      · intro Z₁ _ Z₂ _ hEq
        have h0 : Z₁ 0 = Z₂ 0 := congrArg Sigma.fst hEq
        have h12 : (⟨Z₁ 1, Z₁ 2⟩ : Σ _ : Fin 4 → ZMod p, Fin 4 → ZMod p) = ⟨Z₂ 1, Z₂ 2⟩ :=
          congrArg Sigma.snd hEq
        ext i j; fin_cases i
        · exact congrFun h0 j
        · exact congrFun (congrArg Sigma.fst h12) j
        · exact congrFun (congrArg Sigma.snd h12) j
      · rintro ⟨r₀, ⟨r₁, r₂⟩⟩ hr
        rcases Finset.mem_sigma.1 hr with ⟨hr₀, hr'⟩
        rcases Finset.mem_sigma.1 hr' with ⟨hr₁, hr₂⟩
        let Z : Bilinear3x4Vertex p := Matrix.of ![r₀, r₁, r₂]
        have hZ3 : matRank3x4 Z = 3 := by
          refine (hRank3_iff Z).2 ⟨(Finset.mem_erase.1 hr₀).1, ?_, ?_⟩
          · intro a hEq
            exact (Finset.mem_sdiff.1 hr₁).2
              (Finset.mem_image.2 ⟨a, Finset.mem_univ a, hEq.symm⟩)
          · intro a b hEq
            exact (Finset.mem_sdiff.1 hr₂).2
              (Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, hEq.symm⟩)
        have hZ3' : matRank3x4 (diag3x4 p 0 - Z) = 3 := by
          rw [hD0, zero_sub, matRank3x4_neg, hZ3]
        refine ⟨Z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hZ3, hZ3'⟩, rfl⟩
    rw [hBij, Finset.card_sigma]
    have hInner : ∀ r₀ ∈ R0,
        ((R1 r₀).sigma fun r₁ => R2 r₀ r₁).card = (p ^ 4 - p) * (p ^ 4 - p ^ 2) := by
      intro r₀ hr₀
      rw [Finset.card_sigma, Finset.sum_congr rfl (fun r₁ hr₁ => hCardR2 r₀ hr₀ r₁ hr₁),
        Finset.sum_const, smul_eq_mul, hCardR1 r₀ hr₀]
    rw [Finset.sum_congr rfl hInner, Finset.sum_const, smul_eq_mul, hCardR0]
  have hp1 : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have h1 : 1 ≤ p ^ 4 := Nat.one_le_pow 4 p (by omega)
  have hP_le : p ≤ p ^ 4 := by
    calc
      p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hP2_le : p ^ 2 ≤ p ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hZ := congrArg (Nat.cast : ℕ → ℤ) hCountNat
  push_cast [h1, hP_le, hP2_le] at hZ
  calc
    ((bilinear3x4HomogeneousConfig p).p 0 3 3 : ℤ)
      = ((p : ℤ) ^ 4 - 1) * (((p : ℤ) ^ 4 - (p : ℤ)) * ((p : ℤ) ^ 4 - (p : ℤ) ^ 2)) := hZ
    _ = bilinear3x4ParamZ (p : ℤ) 0 3 3 := by simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
private lemma bilinear3x4_p_symm (c i j : Fin 4) :
    (bilinear3x4HomogeneousConfig p).p c i j = (bilinear3x4HomogeneousConfig p).p c j i := by
  classical
  change (Finset.univ.filter (fun Z : Bilinear3x4Vertex p =>
    matRank3x4 Z = i ∧ matRank3x4 (diag3x4 p c - Z) = j)).card =
    (Finset.univ.filter (fun Z : Bilinear3x4Vertex p =>
      matRank3x4 Z = j ∧ matRank3x4 (diag3x4 p c - Z) = i)).card
  refine Finset.card_bij (fun Z _ => diag3x4 p c - Z) ?_ ?_ ?_
  · intro Z hZ
    rcases (Finset.mem_filter.1 hZ).2 with ⟨h1, h2⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, ?_⟩
    have hSub : diag3x4 p c - (diag3x4 p c - Z) = Z := by abel
    rw [hSub, h1]
  · intro Z₁ _ Z₂ _ hEq
    calc
      Z₁ = diag3x4 p c - (diag3x4 p c - Z₁) := by abel
      _ = diag3x4 p c - (diag3x4 p c - Z₂) := by rw [hEq]
      _ = Z₂ := by abel
  · intro W hW
    rcases (Finset.mem_filter.1 hW).2 with ⟨h1, h2⟩
    have hSub : diag3x4 p c - (diag3x4 p c - W) = W := by abel
    exact ⟨diag3x4 p c - W, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, by rw [hSub, h1]⟩, hSub⟩

private lemma bilinear3x4_p_zero_left (i j : Fin 4) (hij : i ≠ j) :
    (bilinear3x4HomogeneousConfig p).p 0 i j = 0 := by
  classical
  have hD0 : diag3x4 p 0 = 0 := by ext r s; simp [diag3x4_apply]
  change (Finset.univ.filter (fun Z : Bilinear3x4Vertex p =>
    matRank3x4 Z = i ∧ matRank3x4 (diag3x4 p 0 - Z) = j)).card = 0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro Z _ ⟨h1, h2⟩
  rw [hD0, zero_sub, matRank3x4_neg, h1] at h2
  exact hij h2

private lemma bilinear3x4_p_zero_mid (c j : Fin 4) :
    (bilinear3x4HomogeneousConfig p).p c 0 j = if c = j then 1 else 0 := by
  classical
  change (Finset.univ.filter (fun Z : Bilinear3x4Vertex p =>
    matRank3x4 Z = 0 ∧ matRank3x4 (diag3x4 p c - Z) = j)).card = _
  by_cases hcj : c = j
  · subst hcj
    have hEq : Finset.univ.filter (fun Z : Bilinear3x4Vertex p =>
        matRank3x4 Z = 0 ∧ matRank3x4 (diag3x4 p c - Z) = c) = {0} := by
      ext Z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        matRank3x4_eq_zero_iff]
      exact ⟨fun h => h.1, fun h => by subst h; simp [matRank3x4_diag3x4]⟩
    simp [hEq]
  · simp only [hcj, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro Z _ ⟨hZ0, hZc⟩
    rw [(matRank3x4_eq_zero_iff Z).1 hZ0, sub_zero, matRank3x4_diag3x4] at hZc
    exact hcj hZc

private lemma bilinear3x4_row_sum (c i : Fin 4) :
    ∑ j : Fin 4, (bilinear3x4HomogeneousConfig p).p c i j =
      (bilinear3x4HomogeneousConfig p).p 0 i i := by
  classical
  have hD0 : diag3x4 p 0 = 0 := by ext r s; simp [diag3x4_apply]
  have hR : (bilinear3x4HomogeneousConfig p).p 0 i i =
      (Finset.univ.filter (fun Z : Bilinear3x4Vertex p => matRank3x4 Z = i)).card := by
    change (Finset.univ.filter (fun Z : Bilinear3x4Vertex p =>
      matRank3x4 Z = i ∧ matRank3x4 (diag3x4 p 0 - Z) = i)).card = _
    congr 1; ext Z; simp [hD0, matRank3x4_neg]
  rw [hR]
  let S := Finset.univ.filter (fun Z : Bilinear3x4Vertex p => matRank3x4 Z = i)
  have hPart := Finset.sum_card_fiberwise_eq_card_filter
    (s := S) (t := (Finset.univ : Finset (Fin 4))) (g := fun Z => matRank3x4 (diag3x4 p c - Z))
  rw [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] at hPart
  rw [← hPart]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (Finset.univ.filter (fun Z : Bilinear3x4Vertex p =>
    matRank3x4 Z = i ∧ matRank3x4 (diag3x4 p c - Z) = j)).card = _
  congr 1; ext Z; simp [S]

private lemma bilinear3x4_sum_valencies :
    ∑ i : Fin 4, (bilinear3x4HomogeneousConfig p).p 0 i i = p ^ 12 := by
  classical
  have hD0 : diag3x4 p 0 = 0 := by ext r s; simp [diag3x4_apply]
  rw [← card_bilinear3x4Vertex (p := p), ← Finset.card_univ]
  have hPart := Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Bilinear3x4Vertex p)))
    (t := (Finset.univ : Finset (Fin 4))) (g := matRank3x4)
  rw [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] at hPart
  rw [← hPart]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Finset.univ.filter (fun Z : Bilinear3x4Vertex p =>
    matRank3x4 Z = i ∧ matRank3x4 (diag3x4 p 0 - Z) = i)).card = _
  congr 1; ext Z; simp [hD0, matRank3x4_neg]

private lemma bilinear3x4_valency_mul_p (c i j : Fin 4) :
    (bilinear3x4HomogeneousConfig p).p 0 c c * (bilinear3x4HomogeneousConfig p).p c i j =
      (bilinear3x4HomogeneousConfig p).p 0 j j * (bilinear3x4HomogeneousConfig p).p j i c := by
  classical
  let cfg := bilinear3x4HomogeneousConfig p
  have hD0 : diag3x4 p 0 = 0 := by ext r s; simp [diag3x4_apply]
  have hCount : ∀ a b : Fin 4,
      ((Finset.univ : Finset (Bilinear3x4Vertex p × Bilinear3x4Vertex p)).filter
        (fun YZ => matRank3x4 YZ.1 = a ∧ matRank3x4 YZ.2 = i ∧ matRank3x4 (YZ.1 - YZ.2) = b)).card =
      cfg.p 0 a a * cfg.p a i b := by
    intro a b
    let FA := (Finset.univ : Finset (Bilinear3x4Vertex p)).filter (fun Y => matRank3x4 Y = a)
    have hFA : FA.card = cfg.p 0 a a := by
      change FA.card = (Finset.univ.filter (fun Z : Bilinear3x4Vertex p =>
        matRank3x4 Z = a ∧ matRank3x4 (diag3x4 p 0 - Z) = a)).card
      congr 1; ext Z; simp [FA, hD0, matRank3x4_neg]
    have hFib : ∀ Y ∈ FA,
        ((Finset.univ : Finset (Bilinear3x4Vertex p)).filter
          (fun Z => matRank3x4 Z = i ∧ matRank3x4 (Y - Z) = b)).card = cfg.p a i b := by
      intro Y hY
      have h0Y : cfg.color 0 Y = a := by
        change matRank3x4 (Y - 0) = a
        rw [sub_zero]
        exact (Finset.mem_filter.1 hY).2
      have hCoh := cfg.coherent (u := (0 : Bilinear3x4Vertex p)) (v := Y) i b h0Y
      rw [← hCoh]
      congr 1; ext Z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (matRank3x4 Z = i ∧ matRank3x4 (Y - Z) = b) ↔
        (matRank3x4 (Z - 0) = i ∧ matRank3x4 (Y - Z) = b)
      rw [sub_zero]
    have hEqSigma : ((Finset.univ : Finset (Bilinear3x4Vertex p × Bilinear3x4Vertex p)).filter
        (fun YZ => matRank3x4 YZ.1 = a ∧ matRank3x4 YZ.2 = i ∧ matRank3x4 (YZ.1 - YZ.2) = b)).card =
        (FA.sigma fun Y => (Finset.univ : Finset (Bilinear3x4Vertex p)).filter
          (fun Z => matRank3x4 Z = i ∧ matRank3x4 (Y - Z) = b)).card := by
      refine Finset.card_bij (fun YZ _ => ⟨YZ.1, YZ.2⟩) ?_ ?_ ?_
      · rintro ⟨Y, Z⟩ hYZ
        rcases (Finset.mem_filter.1 hYZ).2 with ⟨h1, h2, h3⟩
        exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, h3⟩⟩
      · rintro ⟨Y₁, Z₁⟩ _ ⟨Y₂, Z₂⟩ _ hEq
        exact Prod.ext (congrArg Sigma.fst hEq) (congrArg Sigma.snd hEq)
      · rintro ⟨Y, Z⟩ hYZ
        rcases Finset.mem_sigma.1 hYZ with ⟨hY, hZ⟩
        exact ⟨(Y, Z), Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hY).2,
          (Finset.mem_filter.1 hZ).2⟩, rfl⟩
    rw [hEqSigma, Finset.card_sigma, Finset.sum_congr rfl hFib, Finset.sum_const,
      smul_eq_mul, hFA]
  rw [← hCount c j, ← hCount j c]
  refine Finset.card_bij (fun YZ _ => (YZ.1 - YZ.2, -YZ.2)) ?_ ?_ ?_
  · rintro ⟨Y, Z⟩ hYZ
    rcases (Finset.mem_filter.1 hYZ).2 with ⟨h1, h2, h3⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, by rw [matRank3x4_neg, h2], ?_⟩
    have : (Y - Z) - (-Z) = Y := by abel
    rw [this, h1]
  · rintro ⟨Y₁, Z₁⟩ _ ⟨Y₂, Z₂⟩ _ hEq
    have hZ : Z₁ = Z₂ := neg_inj.1 (congrArg Prod.snd hEq)
    subst hZ
    exact Prod.ext (sub_left_inj.1 (congrArg Prod.fst hEq)) rfl
  · rintro ⟨Y', Z'⟩ hYZ'
    rcases (Finset.mem_filter.1 hYZ').2 with ⟨h1, h2, h3⟩
    refine ⟨(Y' - Z', -Z'), Finset.mem_filter.2 ⟨Finset.mem_univ _, h3,
      by rw [matRank3x4_neg, h2], ?_⟩, ?_⟩
    · have : (Y' - Z') - (-Z') = Y' := by abel
      rw [this, h1]
    · simp

private lemma bilinear3x4_bose_mesner (c j : Fin 4) :
    ∑ t : Fin 4, (bilinear3x4HomogeneousConfig p).p c 1 t *
        (bilinear3x4HomogeneousConfig p).p t 1 j =
      ∑ s : Fin 4, (bilinear3x4HomogeneousConfig p).p c s j *
        (bilinear3x4HomogeneousConfig p).p s 1 1 := by
  classical
  let cfg := bilinear3x4HomogeneousConfig p
  let Y : Bilinear3x4Vertex p := diag3x4 p c
  let W4 := (Finset.univ : Finset (Bilinear3x4Vertex p × Bilinear3x4Vertex p)).filter
    (fun UV => matRank3x4 UV.1 = 1 ∧ matRank3x4 (UV.2 - UV.1) = 1 ∧ matRank3x4 (Y - UV.2) = j)
  have hLeft : W4.card = ∑ t : Fin 4, cfg.p c 1 t * cfg.p t 1 j := by
    have hPart := Finset.sum_card_fiberwise_eq_card_filter
      (s := W4) (t := (Finset.univ : Finset (Fin 4))) (g := fun UV => matRank3x4 (Y - UV.1))
    rw [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] at hPart
    rw [← hPart]
    refine Finset.sum_congr rfl fun t _ => ?_
    let FU := (Finset.univ : Finset (Bilinear3x4Vertex p)).filter
      (fun U => matRank3x4 U = 1 ∧ matRank3x4 (Y - U) = t)
    have hFU : FU.card = cfg.p c 1 t := rfl
    have hFib : ∀ U ∈ FU,
        ((Finset.univ : Finset (Bilinear3x4Vertex p)).filter
          (fun V => matRank3x4 (V - U) = 1 ∧ matRank3x4 (Y - V) = j)).card = cfg.p t 1 j := by
      intro U hU
      have hUY : cfg.color U Y = t := (Finset.mem_filter.1 hU).2.2
      exact cfg.coherent (u := U) (v := Y) 1 j hUY
    have hBij : (W4.filter (fun UV => matRank3x4 (Y - UV.1) = t)).card =
        (FU.sigma fun U => (Finset.univ : Finset (Bilinear3x4Vertex p)).filter
          (fun V => matRank3x4 (V - U) = 1 ∧ matRank3x4 (Y - V) = j)).card := by
      refine Finset.card_bij (fun UV _ => ⟨UV.1, UV.2⟩) ?_ ?_ ?_
      · rintro ⟨U, V⟩ hUV
        rcases Finset.mem_filter.1 hUV with ⟨hW, ht⟩
        rcases (Finset.mem_filter.1 hW).2 with ⟨h1, h2, h3⟩
        exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, ht⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, h3⟩⟩
      · rintro ⟨U₁, V₁⟩ _ ⟨U₂, V₂⟩ _ hEq
        exact Prod.ext (congrArg Sigma.fst hEq) (congrArg Sigma.snd hEq)
      · rintro ⟨U, V⟩ hUV
        rcases Finset.mem_sigma.1 hUV with ⟨hU, hV⟩
        rcases (Finset.mem_filter.1 hU).2 with ⟨h1, ht⟩
        rcases (Finset.mem_filter.1 hV).2 with ⟨h2, h3⟩
        exact ⟨(U, V), Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h3⟩, ht⟩, rfl⟩
    rw [hBij, Finset.card_sigma, Finset.sum_congr rfl hFib, Finset.sum_const,
      smul_eq_mul, hFU]
  have hRight : W4.card = ∑ s : Fin 4, cfg.p c s j * cfg.p s 1 1 := by
    have hPart := Finset.sum_card_fiberwise_eq_card_filter
      (s := W4) (t := (Finset.univ : Finset (Fin 4))) (g := fun UV => matRank3x4 UV.2)
    rw [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] at hPart
    rw [← hPart]
    refine Finset.sum_congr rfl fun s _ => ?_
    let FV := (Finset.univ : Finset (Bilinear3x4Vertex p)).filter
      (fun V => matRank3x4 V = s ∧ matRank3x4 (Y - V) = j)
    have hFV : FV.card = cfg.p c s j := rfl
    have hFib : ∀ V ∈ FV,
        ((Finset.univ : Finset (Bilinear3x4Vertex p)).filter
          (fun U => matRank3x4 U = 1 ∧ matRank3x4 (V - U) = 1)).card = cfg.p s 1 1 := by
      intro V hV
      have h0V : cfg.color 0 V = s := by
        change matRank3x4 (V - 0) = s
        rw [sub_zero]; exact (Finset.mem_filter.1 hV).2.1
      have hCoh := cfg.coherent (u := (0 : Bilinear3x4Vertex p)) (v := V) 1 1 h0V
      rw [← hCoh]
      congr 1; ext U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (matRank3x4 U = 1 ∧ matRank3x4 (V - U) = 1) ↔
        (matRank3x4 (U - 0) = 1 ∧ matRank3x4 (V - U) = 1)
      rw [sub_zero]
    have hBij : (W4.filter (fun UV => matRank3x4 UV.2 = s)).card =
        (FV.sigma fun V => (Finset.univ : Finset (Bilinear3x4Vertex p)).filter
          (fun U => matRank3x4 U = 1 ∧ matRank3x4 (V - U) = 1)).card := by
      refine Finset.card_bij (fun UV _ => ⟨UV.2, UV.1⟩) ?_ ?_ ?_
      · rintro ⟨U, V⟩ hUV
        rcases Finset.mem_filter.1 hUV with ⟨hW, hs⟩
        rcases (Finset.mem_filter.1 hW).2 with ⟨h1, h2, h3⟩
        exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hs, h3⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩⟩
      · rintro ⟨U₁, V₁⟩ _ ⟨U₂, V₂⟩ _ hEq
        exact Prod.ext (congrArg Sigma.snd hEq) (congrArg Sigma.fst hEq)
      · rintro ⟨V, U⟩ hVU
        rcases Finset.mem_sigma.1 hVU with ⟨hV, hU⟩
        rcases (Finset.mem_filter.1 hV).2 with ⟨hs, h3⟩
        rcases (Finset.mem_filter.1 hU).2 with ⟨h1, h2⟩
        exact ⟨(U, V), Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h3⟩, hs⟩, rfl⟩
    rw [hBij, Finset.card_sigma, Finset.sum_congr rfl hFib, Finset.sum_const,
      smul_eq_mul, hFV]
  exact hLeft.symm.trans hRight

/-- Every intersection number `p^c_{i, j}` of `H_p(3, 4)` equals the closed-form integer polynomial
`bilinear3x4ParamZ (p : ℤ) c i j`. -/
theorem bilinear3x4_p_eq (c i j : Fin 4) :
    ((bilinear3x4HomogeneousConfig p).p c i j : ℤ) = bilinear3x4ParamZ (p : ℤ) c i j := by
  let cfg := bilinear3x4HomogeneousConfig p
  let q : ℤ := (p : ℤ)
  let P : Fin 4 → Fin 4 → Fin 4 → ℤ := bilinear3x4ParamZ q
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  rcases Nat.exists_eq_add_of_le hp2 with ⟨t, ht_eq⟩
  have hq : q = 2 + (t : ℤ) := by dsimp [q]; omega
  -- Helper polynomial identities on `P = bilinear3x4ParamZ q`:
  have hP_symm : ∀ a b d : Fin 4, P a b d = P a d b := by
    intro a b d; fin_cases a <;> fin_cases b <;> fin_cases d <;> simp only [P, bilinear3x4ParamZ, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
  have hP_row : ∀ a b : Fin 4, (∑ d : Fin 4, P a b d) = P 0 b b := by
    intro a b; fin_cases a <;> fin_cases b <;>
      simp only [Fin.sum_univ_four, P, bilinear3x4ParamZ, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;> ring
  have hP_val : (∑ b : Fin 4, P 0 b b) = q ^ 12 := by
    simp only [Fin.sum_univ_four, P, bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  have hP_rec : ∀ a b d : Fin 4, P 0 a a * P a b d = P 0 d d * P d b a := by
    intro a b d; fin_cases a <;> fin_cases b <;> fin_cases d <;>
      simp only [P, bilinear3x4ParamZ, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;> ring
  have hP_bm : ∀ a d : Fin 4, (∑ m : Fin 4, P a 1 m * P m 1 d) =
      ∑ s : Fin 4, P a s d * P s 1 1 := by
    intro a d; fin_cases a <;> fin_cases d <;>
      simp only [Fin.sum_univ_four, P, bilinear3x4ParamZ, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;> ring
  -- Step 1: `c = 0` (all valencies and zeroes):
  have h000 : (cfg.p 0 0 0 : ℤ) = P 0 0 0 := bilinear3x4_p_000
  have h011 : (cfg.p 0 1 1 : ℤ) = P 0 1 1 := bilinear3x4_p_011
  have h033 : (cfg.p 0 3 3 : ℤ) = P 0 3 3 := bilinear3x4_p_033
  have h022 : (cfg.p 0 2 2 : ℤ) = P 0 2 2 := by
    have hSumZ : (∑ b : Fin 4, (cfg.p 0 b b : ℤ)) = q ^ 12 := by
      dsimp [cfg, q]
      exact_mod_cast bilinear3x4_sum_valencies (p := p)
    rw [← hP_val] at hSumZ
    simp only [Fin.sum_univ_four] at hSumZ
    linarith [h000, h011, h033, hSumZ]
  have hC0 : ∀ a b : Fin 4, (cfg.p 0 a b : ℤ) = P 0 a b := by
    intro a b
    by_cases hab : a = b
    · subst hab; fin_cases a <;> assumption
    · have hZero := bilinear3x4_p_zero_left (p := p) a b hab
      dsimp [cfg]; rw [hZero, Nat.cast_zero]
      fin_cases a <;> fin_cases b <;>
        first
        | exact False.elim (hab rfl)
        | simp only [P, bilinear3x4ParamZ, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
  -- Step 2: `i = 0` and `j = 0`:
  have hI0 : ∀ a d : Fin 4, (cfg.p a 0 d : ℤ) = P a 0 d := by
    intro a d
    rw [bilinear3x4_p_zero_mid]
    fin_cases a <;> fin_cases d <;> rfl
  have hJ0 : ∀ a b : Fin 4, (cfg.p a b 0 : ℤ) = P a b 0 := by
    intro a b
    rw [bilinear3x4_p_symm, hI0, hP_symm]
  -- Positivity of `k₂`, `k₃`, and `P 2 1 1 = q * (q + 1)` for `q = 2 + t`:
  have hk2_ne : P 0 2 2 ≠ 0 := by
    have hPos : 0 < P 0 2 2 := by simp only [P, bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]; rw [hq]; ring_nf; positivity
    omega
  have hk3_ne : P 0 3 3 ≠ 0 := by
    have hPos : 0 < P 0 3 3 := by simp only [P, bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]; rw [hq]; ring_nf; positivity
    omega
  have hc2_ne : P 2 1 1 ≠ 0 := by
    have hPos : 0 < P 2 1 1 := by simp only [P, bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]; rw [hq]; ring_nf; positivity
    omega
  -- Step 3: `i = 1` (all 16 entries `p a 1 d`):
  have h112 : (cfg.p 1 1 2 : ℤ) = P 1 1 2 := bilinear3x4_p_112
  have h113 : (cfg.p 1 1 3 : ℤ) = P 1 1 3 := by rw [bilinear3x4_p_113]; rfl
  have h111 : (cfg.p 1 1 1 : ℤ) = P 1 1 1 := by
    have hR : (∑ d : Fin 4, (cfg.p 1 1 d : ℤ)) = (cfg.p 0 1 1 : ℤ) := by
      exact_mod_cast bilinear3x4_row_sum (p := p) 1 1
    have hPR := hP_row 1 1
    simp only [Fin.sum_univ_four] at hR hPR
    linarith [hR, hPR, h011, hJ0 1 1, h112, h113]
  have h211 : (cfg.p 2 1 1 : ℤ) = P 2 1 1 := by
    have hRec : (cfg.p 0 2 2 : ℤ) * (cfg.p 2 1 1 : ℤ) =
        (cfg.p 0 1 1 : ℤ) * (cfg.p 1 1 2 : ℤ) := by
      exact_mod_cast bilinear3x4_valency_mul_p (p := p) 2 1 1
    rw [h022, h011, h112, ← hP_rec 2 1 1] at hRec
    exact mul_left_cancel₀ hk2_ne hRec
  have h213 : (cfg.p 2 1 3 : ℤ) = P 2 1 3 := bilinear3x4_p_213
  have h212 : (cfg.p 2 1 2 : ℤ) = P 2 1 2 := by
    have hR : (∑ d : Fin 4, (cfg.p 2 1 d : ℤ)) = (cfg.p 0 1 1 : ℤ) := by
      exact_mod_cast bilinear3x4_row_sum (p := p) 2 1
    have hPR := hP_row 2 1
    simp only [Fin.sum_univ_four] at hR hPR
    linarith [hR, hPR, h011, hJ0 2 1, h211, h213]
  have h311 : (cfg.p 3 1 1 : ℤ) = P 3 1 1 := by rw [bilinear3x4_p_311]; rfl
  have h312 : (cfg.p 3 1 2 : ℤ) = P 3 1 2 := by
    have hRec : (cfg.p 0 3 3 : ℤ) * (cfg.p 3 1 2 : ℤ) =
        (cfg.p 0 2 2 : ℤ) * (cfg.p 2 1 3 : ℤ) := by
      exact_mod_cast bilinear3x4_valency_mul_p (p := p) 3 1 2
    rw [h033, h022, h213, ← hP_rec 3 1 2] at hRec
    exact mul_left_cancel₀ hk3_ne hRec
  have h313 : (cfg.p 3 1 3 : ℤ) = P 3 1 3 := by
    have hR : (∑ d : Fin 4, (cfg.p 3 1 d : ℤ)) = (cfg.p 0 1 1 : ℤ) := by
      exact_mod_cast bilinear3x4_row_sum (p := p) 3 1
    have hPR := hP_row 3 1
    simp only [Fin.sum_univ_four] at hR hPR
    linarith [hR, hPR, h011, hJ0 3 1, h311, h312]
  have hI1 : ∀ a d : Fin 4, (cfg.p a 1 d : ℤ) = P a 1 d := by
    intro a d
    fin_cases a
    · exact hC0 1 d
    · fin_cases d
      · exact hJ0 1 1
      · exact h111
      · exact h112
      · exact h113
    · fin_cases d
      · exact hJ0 2 1
      · exact h211
      · exact h212
      · exact h213
    · fin_cases d
      · exact hJ0 3 1
      · exact h311
      · exact h312
      · exact h313
  -- Step 4: `i = 2` via Bose–Mesner (`P 3 1 1 = 0` eliminates `s = 3`!):
  have hI2 : ∀ a d : Fin 4, (cfg.p a 2 d : ℤ) = P a 2 d := by
    intro a d
    have hBM : (∑ m : Fin 4, (cfg.p a 1 m : ℤ) * (cfg.p m 1 d : ℤ)) =
        ∑ s : Fin 4, (cfg.p a s d : ℤ) * (cfg.p s 1 1 : ℤ) := by
      exact_mod_cast bilinear3x4_bose_mesner (p := p) a d
    have hPBM := hP_bm a d
    simp_rw [hI1] at hBM
    rw [hPBM] at hBM
    simp only [Fin.sum_univ_four] at hBM
    rw [hI0 a d, hI1 a d] at hBM
    have hP311 : P 3 1 1 = 0 := by
      simp only [P, bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hP311, mul_zero, mul_zero, add_zero, add_zero] at hBM
    have hMulEq : (cfg.p a 2 d : ℤ) * P 2 1 1 = P a 2 d * P 2 1 1 := by linarith [hBM]
    exact mul_right_cancel₀ hc2_ne hMulEq
  -- Step 5: `i = 3` via column sum (`∑_{b : Fin 4} p a b d = p 0 d d`):
  have hI3 : ∀ a d : Fin 4, (cfg.p a 3 d : ℤ) = P a 3 d := by
    intro a d
    have hColNat : (∑ b : Fin 4, cfg.p a b d) = cfg.p 0 d d := by
      calc
        (∑ b : Fin 4, cfg.p a b d) = ∑ b : Fin 4, cfg.p a d b :=
          Finset.sum_congr rfl fun b _ => bilinear3x4_p_symm (p := p) a b d
        _ = cfg.p 0 d d := bilinear3x4_row_sum (p := p) a d
    have hCol : (∑ b : Fin 4, (cfg.p a b d : ℤ)) = (cfg.p 0 d d : ℤ) := by
      exact_mod_cast hColNat
    have hPCol : (∑ b : Fin 4, P a b d) = P 0 d d := by
      calc
        (∑ b : Fin 4, P a b d) = ∑ b : Fin 4, P a d b :=
          Finset.sum_congr rfl fun b _ => hP_symm a b d
        _ = P 0 d d := hP_row a d
    simp only [Fin.sum_univ_four] at hCol hPCol
    linarith [hCol, hPCol, hI0 a d, hI1 a d, hI2 a d, hC0 d d]
  fin_cases i
  · exact hI0 c j
  · exact hI1 c j
  · exact hI2 c j
  · exact hI3 c j

end ParameterDerivation

/-! ## Stage 2C: Primitivity, Non-SRG Separation, and Logarithmic Splitting of `H_p(3, 4)` -/

section WitnessTheorems

private lemma exists_mid_of_p_pos {p : ℕ} [Fact (Nat.Prime p)]
    {u v : Bilinear3x4Vertex p} {c i j : Fin 4}
    (hc : (bilinear3x4HomogeneousConfig p).color u v = c)
    (hPos : 0 < bilinear3x4ParamZ (p : ℤ) c i j) :
    ∃ w : Bilinear3x4Vertex p,
      (bilinear3x4HomogeneousConfig p).color u w = i ∧
      (bilinear3x4HomogeneousConfig p).color w v = j := by
  classical
  let cfg := bilinear3x4HomogeneousConfig p
  have hCardPos : 0 < cfg.p c i j := by
    have hZ : (cfg.p c i j : ℤ) = bilinear3x4ParamZ (p : ℤ) c i j := bilinear3x4_p_eq c i j
    omega
  rw [← cfg.coherent i j hc] at hCardPos
  rcases Finset.card_pos.1 hCardPos with ⟨w, hw⟩
  exact ⟨w, (Finset.mem_filter.1 hw).2.1, (Finset.mem_filter.1 hw).2.2⟩

/-- The rank-4 bilinear forms association scheme `H_p(3, 4)` on `M_{3 × 4}(𝔽_p)` (`|V| = p^{12}`)
as a `PrimitiveCoherentConfig` for every prime `p`. -/
noncomputable def bilinear3x4Rank4PCC (p : ℕ) [Fact (Nat.Prime p)] :
    PrimitiveCoherentConfig (Bilinear3x4Vertex p) (Fin 4) where
  toHomogeneousCoherentConfig := bilinear3x4HomogeneousConfig p
  rank_ge_three := by decide
  primitive := by
    intro e he u v
    let cfg := bilinear3x4HomogeneousConfig p
    let q : ℤ := (p : ℤ)
    have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    rcases Nat.exists_eq_add_of_le hp2 with ⟨t, ht_eq⟩
    have hq : q = 2 + (t : ℤ) := by dsimp [q]; omega
    have hRel0 : cfg.color u v = 0 → u = v := (cfg.color_diag_iff u v).1
    fin_cases e
    · exact False.elim (he rfl)
    · -- Color 1: diameter 3 (`P 2 1 1 > 0` and `P 3 1 2 > 0`)
      have hReach2 : ∀ x y : Bilinear3x4Vertex p, cfg.color x y = 2 →
          Relation.ReflTransGen (fun a b => cfg.color a b = 1) x y := by
        intro x y hxy
        have hPos : 0 < bilinear3x4ParamZ q 2 1 1 := by
          simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          rw [hq]; ring_nf; positivity
        rcases exists_mid_of_p_pos hxy hPos with ⟨w, h1, h2⟩
        exact (Relation.ReflTransGen.single (r := fun a b => cfg.color a b = 1) h1).trans
          (Relation.ReflTransGen.single h2)
      generalize hEq : cfg.color u v = c
      fin_cases c
      · rw [hRel0 hEq]
      · exact Relation.ReflTransGen.single hEq
      · exact hReach2 u v hEq
      · have hPos3 : 0 < bilinear3x4ParamZ q 3 1 2 := by
          simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          rw [hq]; ring_nf; positivity
        rcases exists_mid_of_p_pos hEq hPos3 with ⟨w, h1, h2⟩
        exact (Relation.ReflTransGen.single (r := fun a b => cfg.color a b = 1) h1).trans
          (hReach2 w v h2)
    · -- Color 2: diameter 2 (`P 1 2 2 > 0` and `P 3 2 2 > 0`)
      generalize hEq : cfg.color u v = c
      fin_cases c
      · rw [hRel0 hEq]
      · have hPos1 : 0 < bilinear3x4ParamZ q 1 2 2 := by
          simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          rw [hq]; ring_nf; positivity
        rcases exists_mid_of_p_pos hEq hPos1 with ⟨w, h1, h2⟩
        exact (Relation.ReflTransGen.single (r := fun a b => cfg.color a b = 2) h1).trans
          (Relation.ReflTransGen.single h2)
      · exact Relation.ReflTransGen.single hEq
      · have hPos3 : 0 < bilinear3x4ParamZ q 3 2 2 := by
          simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          rw [hq]; ring_nf; positivity
        rcases exists_mid_of_p_pos hEq hPos3 with ⟨w, h1, h2⟩
        exact (Relation.ReflTransGen.single (r := fun a b => cfg.color a b = 2) h1).trans
          (Relation.ReflTransGen.single h2)
    · -- Color 3: diameter 2 (`P 1 3 3 > 0` and `P 2 3 3 > 0`)
      generalize hEq : cfg.color u v = c
      fin_cases c
      · rw [hRel0 hEq]
      · have hPos1 : 0 < bilinear3x4ParamZ q 1 3 3 := by
          simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          rw [hq]; ring_nf; positivity
        rcases exists_mid_of_p_pos hEq hPos1 with ⟨w, h1, h2⟩
        exact (Relation.ReflTransGen.single (r := fun a b => cfg.color a b = 3) h1).trans
          (Relation.ReflTransGen.single h2)
      · have hPos2 : 0 < bilinear3x4ParamZ q 2 3 3 := by
          simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          rw [hq]; ring_nf; positivity
        rcases exists_mid_of_p_pos hEq hPos2 with ⟨w, h1, h2⟩
        exact (Relation.ReflTransGen.single (r := fun a b => cfg.color a b = 3) h1).trans
          (Relation.ReflTransGen.single h2)
      · exact Relation.ReflTransGen.single hEq

/-- Symmetric constituent / fusion graph `⋃_{c ∈ S} R_c` of `H_p(3, 4)` for any non-diagonal
color subset `S ⊆ {1, 2, 3}`. -/
noncomputable def bilinear3x4FusionGraph (p : ℕ) [Fact (Nat.Prime p)]
    (S : Finset (Fin 4)) (h0 : (0 : Fin 4) ∉ S) : SimpleGraph (Bilinear3x4Vertex p) :=
  (bilinear3x4EdgeConfig p).colorUnionGraph S h0 (fun _ h => h)

noncomputable instance instDecidableAdjBilinear3x4FusionGraph (p : ℕ) [Fact (Nat.Prime p)]
    (S : Finset (Fin 4)) (h0 : (0 : Fin 4) ∉ S) :
    DecidableRel (bilinear3x4FusionGraph p S h0).Adj :=
  Classical.decRel _

private lemma card_commonNeighbors_bilinear3x4FusionGraph
    {p : ℕ} [Fact (Nat.Prime p)] (S : Finset (Fin 4)) (h0 : (0 : Fin 4) ∉ S) (c : Fin 4) :
    Fintype.card ((bilinear3x4FusionGraph p S h0).commonNeighbors 0 (diag3x4 p c)) =
      ∑ i ∈ S, ∑ j ∈ S, (bilinear3x4HomogeneousConfig p).p c i j := by
  classical
  let cfg := bilinear3x4HomogeneousConfig p
  let G := bilinear3x4FusionGraph p S h0
  let W := (Finset.univ : Finset (Bilinear3x4Vertex p)).filter
    (fun w => cfg.color 0 w ∈ S ∧ cfg.color w (diag3x4 p c) ∈ S)
  have hCardEq : Fintype.card (G.commonNeighbors 0 (diag3x4 p c)) = W.card := by
    rw [Fintype.card_of_finset' W]
    intro w
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_commonNeighbors]
    change (cfg.color 0 w ∈ S ∧ cfg.color w (diag3x4 p c) ∈ S) ↔
      (cfg.color 0 w ∈ S ∧ cfg.color (diag3x4 p c) w ∈ S)
    have hSymm : cfg.color (diag3x4 p c) w = cfg.color w (diag3x4 p c) := by
      change matRank3x4 (w - diag3x4 p c) = matRank3x4 (diag3x4 p c - w)
      rw [← matRank3x4_neg (diag3x4 p c - w), neg_sub]
    rw [hSymm]
  rw [hCardEq]
  have h0c : cfg.color 0 (diag3x4 p c) = c := by
    change matRank3x4 (diag3x4 p c - 0) = c
    rw [sub_zero, matRank3x4_diag3x4]
  have hPart := Finset.sum_card_fiberwise_eq_card_filter
    (s := W) (t := S ×ˢ S)
    (g := fun w => (cfg.color 0 w, cfg.color w (diag3x4 p c)))
  have hAll : W.filter (fun w => (cfg.color 0 w, cfg.color w (diag3x4 p c)) ∈ S ×ˢ S) = W := by
    refine Finset.filter_true_of_mem fun w hw => ?_
    exact Finset.mem_product.2 (Finset.mem_filter.1 hw).2
  rw [hAll] at hPart
  rw [← hPart, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [← cfg.coherent i j h0c]
  congr 1; ext w
  simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ hi, h2 ▸ hj⟩, h1, h2⟩

/-- **Non-reducibility to Strongly Regular Graphs**: for every prime `p`, no individual
constituent relation `{1}`, `{2}`, `{3}` and no proper nonempty fusion `{1, 2}`, `{1, 3}`, `{2, 3}`
of `H_p(3, 4)` is a strongly regular graph (`SimpleGraph.IsSRGWith`). -/
theorem bilinear3x4Rank4PCC_fusion_not_srg (p : ℕ) [Fact (Nat.Prime p)]
    (S : Finset (Fin 4)) (h0 : (0 : Fin 4) ∉ S)
    (hNe : S.Nonempty) (hProper : S ≠ ({1, 2, 3} : Finset (Fin 4)))
    (n k ℓ μ : ℕ) :
    ¬ (bilinear3x4FusionGraph p S h0).IsSRGWith n k ℓ μ := by
  intro hSRG
  let G := bilinear3x4FusionGraph p S h0
  let q : ℤ := (p : ℤ)
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  rcases Nat.exists_eq_add_of_le hp2 with ⟨t, ht_eq⟩
  have hq : q = 2 + (t : ℤ) := by dsimp [q]; omega
  have hDiagNe : ∀ c : Fin 4, c ≠ 0 → (0 : Bilinear3x4Vertex p) ≠ diag3x4 p c := by
    intro c hc hEq
    have : matRank3x4 (diag3x4 p c) = matRank3x4 (0 : Bilinear3x4Vertex p) := by rw [← hEq]
    rw [matRank3x4_diag3x4, (matRank3x4_eq_zero_iff 0).2 rfl] at this
    exact hc this
  have hAdjIff : ∀ c : Fin 4, G.Adj 0 (diag3x4 p c) ↔ c ∈ S := by
    intro c
    change matRank3x4 (diag3x4 p c - 0) ∈ S ↔ c ∈ S
    rw [sub_zero, matRank3x4_diag3x4]
  have hCN : ∀ c : Fin 4,
      (Fintype.card (G.commonNeighbors 0 (diag3x4 p c)) : ℤ) =
        ∑ i ∈ S, ∑ j ∈ S, bilinear3x4ParamZ q c i j := by
    intro c
    rw [card_commonNeighbors_bilinear3x4FusionGraph S h0 c]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact bilinear3x4_p_eq c i j
  by_cases h1 : (1 : Fin 4) ∈ S <;>
    by_cases h2 : (2 : Fin 4) ∈ S <;>
    by_cases h3 : (3 : Fin 4) ∈ S
  · apply hProper
    ext x; fin_cases x <;> simp [h0, h1, h2, h3]
  · have hEqS : S = {1, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    have hEqNat : Fintype.card (G.commonNeighbors 0 (diag3x4 p 1)) =
        Fintype.card (G.commonNeighbors 0 (diag3x4 p 2)) :=
      (hSRG.of_adj 0 (diag3x4 p 1) ((hAdjIff 1).2 h1)).trans
        (hSRG.of_adj 0 (diag3x4 p 2) ((hAdjIff 2).2 h2)).symm
    have hEqZ : (Fintype.card (G.commonNeighbors 0 (diag3x4 p 1)) : ℤ) =
        (Fintype.card (G.commonNeighbors 0 (diag3x4 p 2)) : ℤ) := by exact_mod_cast hEqNat
    rw [hCN 1, hCN 2, hEqS] at hEqZ
    have hDiff : 0 < (∑ i ∈ ({1, 2} : Finset (Fin 4)), ∑ j ∈ ({1, 2} : Finset (Fin 4)),
        bilinear3x4ParamZ q 1 i j) -
        (∑ i ∈ ({1, 2} : Finset (Fin 4)), ∑ j ∈ ({1, 2} : Finset (Fin 4)),
        bilinear3x4ParamZ q 2 i j) := by
      simp only [Finset.sum_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq,
        not_false_eq_true, Finset.sum_singleton, bilinear3x4ParamZ, ↓reduceIte]
      rw [hq]; ring_nf; positivity
    omega
  · have hEqS : S = {1, 3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    have hEqNat : Fintype.card (G.commonNeighbors 0 (diag3x4 p 1)) =
        Fintype.card (G.commonNeighbors 0 (diag3x4 p 3)) :=
      (hSRG.of_adj 0 (diag3x4 p 1) ((hAdjIff 1).2 h1)).trans
        (hSRG.of_adj 0 (diag3x4 p 3) ((hAdjIff 3).2 h3)).symm
    have hEqZ : (Fintype.card (G.commonNeighbors 0 (diag3x4 p 1)) : ℤ) =
        (Fintype.card (G.commonNeighbors 0 (diag3x4 p 3)) : ℤ) := by exact_mod_cast hEqNat
    rw [hCN 1, hCN 3, hEqS] at hEqZ
    have hDiff : 0 < (∑ i ∈ ({1, 3} : Finset (Fin 4)), ∑ j ∈ ({1, 3} : Finset (Fin 4)),
        bilinear3x4ParamZ q 1 i j) -
        (∑ i ∈ ({1, 3} : Finset (Fin 4)), ∑ j ∈ ({1, 3} : Finset (Fin 4)),
        bilinear3x4ParamZ q 3 i j) := by
      simp only [Finset.sum_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq,
        not_false_eq_true, Finset.sum_singleton, bilinear3x4ParamZ, ↓reduceIte]
      rw [hq]; ring_nf; positivity
    omega
  · have hEqS : S = {1} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    have hEqNat : Fintype.card (G.commonNeighbors 0 (diag3x4 p 2)) =
        Fintype.card (G.commonNeighbors 0 (diag3x4 p 3)) :=
      (hSRG.of_not_adj (hDiagNe 2 (by decide)) (mt (hAdjIff 2).1 h2)).trans
        (hSRG.of_not_adj (hDiagNe 3 (by decide)) (mt (hAdjIff 3).1 h3)).symm
    have hEqZ : (Fintype.card (G.commonNeighbors 0 (diag3x4 p 2)) : ℤ) =
        (Fintype.card (G.commonNeighbors 0 (diag3x4 p 3)) : ℤ) := by exact_mod_cast hEqNat
    rw [hCN 2, hCN 3, hEqS] at hEqZ
    have hDiff : 0 < (∑ i ∈ ({1} : Finset (Fin 4)), ∑ j ∈ ({1} : Finset (Fin 4)),
        bilinear3x4ParamZ q 2 i j) -
        (∑ i ∈ ({1} : Finset (Fin 4)), ∑ j ∈ ({1} : Finset (Fin 4)),
        bilinear3x4ParamZ q 3 i j) := by
      simp only [Finset.sum_singleton, bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hq]; ring_nf; positivity
    omega
  · have hEqS : S = {2, 3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    have hEqNat : Fintype.card (G.commonNeighbors 0 (diag3x4 p 2)) =
        Fintype.card (G.commonNeighbors 0 (diag3x4 p 3)) :=
      (hSRG.of_adj 0 (diag3x4 p 2) ((hAdjIff 2).2 h2)).trans
        (hSRG.of_adj 0 (diag3x4 p 3) ((hAdjIff 3).2 h3)).symm
    have hEqZ : (Fintype.card (G.commonNeighbors 0 (diag3x4 p 2)) : ℤ) =
        (Fintype.card (G.commonNeighbors 0 (diag3x4 p 3)) : ℤ) := by exact_mod_cast hEqNat
    rw [hCN 2, hCN 3, hEqS] at hEqZ
    have hDiff : 0 < (∑ i ∈ ({2, 3} : Finset (Fin 4)), ∑ j ∈ ({2, 3} : Finset (Fin 4)),
        bilinear3x4ParamZ q 2 i j) -
        (∑ i ∈ ({2, 3} : Finset (Fin 4)), ∑ j ∈ ({2, 3} : Finset (Fin 4)),
        bilinear3x4ParamZ q 3 i j) := by
      simp only [Finset.sum_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq,
        not_false_eq_true, Finset.sum_singleton, bilinear3x4ParamZ, ↓reduceIte]
      rw [hq]; ring_nf; positivity
    omega
  · have hEqS : S = {2} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    have hEqNat : Fintype.card (G.commonNeighbors 0 (diag3x4 p 1)) =
        Fintype.card (G.commonNeighbors 0 (diag3x4 p 3)) :=
      (hSRG.of_not_adj (hDiagNe 1 (by decide)) (mt (hAdjIff 1).1 h1)).trans
        (hSRG.of_not_adj (hDiagNe 3 (by decide)) (mt (hAdjIff 3).1 h3)).symm
    have hEqZ : (Fintype.card (G.commonNeighbors 0 (diag3x4 p 1)) : ℤ) =
        (Fintype.card (G.commonNeighbors 0 (diag3x4 p 3)) : ℤ) := by exact_mod_cast hEqNat
    rw [hCN 1, hCN 3, hEqS] at hEqZ
    have hDiff : 0 < (∑ i ∈ ({2} : Finset (Fin 4)), ∑ j ∈ ({2} : Finset (Fin 4)),
        bilinear3x4ParamZ q 1 i j) -
        (∑ i ∈ ({2} : Finset (Fin 4)), ∑ j ∈ ({2} : Finset (Fin 4)),
        bilinear3x4ParamZ q 3 i j) := by
      simp only [Finset.sum_singleton, bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hq]; ring_nf; positivity
    omega
  · have hEqS : S = {3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    have hEqNat : Fintype.card (G.commonNeighbors 0 (diag3x4 p 1)) =
        Fintype.card (G.commonNeighbors 0 (diag3x4 p 2)) :=
      (hSRG.of_not_adj (hDiagNe 1 (by decide)) (mt (hAdjIff 1).1 h1)).trans
        (hSRG.of_not_adj (hDiagNe 2 (by decide)) (mt (hAdjIff 2).1 h2)).symm
    have hEqZ : (Fintype.card (G.commonNeighbors 0 (diag3x4 p 1)) : ℤ) =
        (Fintype.card (G.commonNeighbors 0 (diag3x4 p 2)) : ℤ) := by exact_mod_cast hEqNat
    rw [hCN 1, hCN 2, hEqS] at hEqZ
    have hDiff : 0 < (∑ i ∈ ({3} : Finset (Fin 4)), ∑ j ∈ ({3} : Finset (Fin 4)),
        bilinear3x4ParamZ q 1 i j) -
        (∑ i ∈ ({3} : Finset (Fin 4)), ∑ j ∈ ({3} : Finset (Fin 4)),
        bilinear3x4ParamZ q 2 i j) := by
      simp only [Finset.sum_singleton, bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hq]; ring_nf; positivity
    omega
  · have hEqEmpty : S = ∅ := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
    rw [hEqEmpty] at hNe
    exact Finset.not_nonempty_empty hNe

/-- Exact 4-cycle count `|{(u, v) ∈ 𝔛_2(z) × 𝔛_2(w) : c(u, v) = b}| = ∑_{m : Fin 4} p^c_{2, m} p^m_{b, 2}`
in `H_p(3, 4)` whenever `c(z, w) = c`. -/
private lemma bilinear3x4_four_cycle_count {p : ℕ} [Fact (Nat.Prime p)]
    (z w : Bilinear3x4Vertex p) (b : Fin 4) :
    let cfg := bilinear3x4HomogeneousConfig p
    (((cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter (fun uv => cfg.color uv.1 uv.2 = b)).card : ℕ) =
      ∑ m : Fin 4, cfg.p (cfg.color z w) 2 m * cfg.p m b 2 := by
  intro cfg
  let c := cfg.color z w
  let S := (cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter (fun uv => cfg.color uv.1 uv.2 = b)
  have hSymmColor : ∀ x y : Bilinear3x4Vertex p, cfg.color x y = cfg.color y x := by
    intro x y
    change matRank3x4 (y - x) = matRank3x4 (x - y)
    rw [← matRank3x4_neg (x - y), neg_sub]
  have hPart := Finset.sum_card_fiberwise_eq_card_filter
    (s := S) (t := (Finset.univ : Finset (Fin 4))) (g := fun uv => cfg.color uv.1 w)
  rw [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] at hPart
  rw [← hPart]
  refine Finset.sum_congr rfl fun m _ => ?_
  let U_m := (Finset.univ : Finset (Bilinear3x4Vertex p)).filter
    (fun u => cfg.color z u = 2 ∧ cfg.color u w = m)
  have hCardUm : U_m.card = cfg.p c 2 m := cfg.coherent 2 m rfl
  have hFibV : ∀ u ∈ U_m,
      ((Finset.univ : Finset (Bilinear3x4Vertex p)).filter
        (fun v => cfg.color u v = b ∧ cfg.color v w = 2)).card = cfg.p m b 2 := by
    intro u hu
    exact cfg.coherent b 2 (Finset.mem_filter.1 hu).2.2
  have hBij : (S.filter (fun uv => cfg.color uv.1 w = m)).card =
      (U_m.sigma fun u => (Finset.univ : Finset (Bilinear3x4Vertex p)).filter
        (fun v => cfg.color u v = b ∧ cfg.color v w = 2)).card := by
    refine Finset.card_bij (fun uv _ => ⟨uv.1, uv.2⟩) ?_ ?_ ?_
    · rintro ⟨u, v⟩ huv
      rcases Finset.mem_filter.1 huv with ⟨hS, huw⟩
      rcases Finset.mem_filter.1 hS with ⟨hProd, huv_b⟩
      rcases Finset.mem_product.1 hProd with ⟨hu2, hv2⟩
      have hzu : cfg.color z u = 2 := (Finset.mem_filter.1 hu2).2
      have hvw : cfg.color v w = 2 := by
        rw [hSymmColor v w]; exact (Finset.mem_filter.1 hv2).2
      exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hzu, huw⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, huv_b, hvw⟩⟩
    · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ hEq
      exact Prod.ext (congrArg Sigma.fst hEq) (congrArg Sigma.snd hEq)
    · rintro ⟨u, v⟩ huv
      rcases Finset.mem_sigma.1 huv with ⟨hu, hv⟩
      rcases (Finset.mem_filter.1 hu).2 with ⟨hzu, huw⟩
      rcases (Finset.mem_filter.1 hv).2 with ⟨huv_b, hvw⟩
      have hwu : cfg.color w v = 2 := by rw [hSymmColor w v]; exact hvw
      exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hzu⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hwu⟩⟩, huv_b⟩, huw⟩, rfl⟩
  rw [hBij, Finset.card_sigma, Finset.sum_congr rfl hFibV, Finset.sum_const,
    smul_eq_mul, hCardUm]

private lemma bilinear3x4_mu2_poly_bound {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    let cfg := (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig
    7 * ((cfg.valency 2 : ℝ) ^ 2) ≤ 8 * ((p : ℝ) ^ 12) * (cfg.p 3 2 2 : ℝ) := by
  intro cfg
  let qz : ℤ := (p : ℤ)
  rcases Nat.exists_eq_add_of_le hp3 with ⟨t, ht_eq⟩
  have hqz : qz = 3 + (t : ℤ) := by dsimp [qz]; omega
  suffices 7 * ((cfg.p 0 2 2 : ℤ) ^ 2) ≤ 8 * (qz ^ 12) * (cfg.p 3 2 2 : ℤ) by
    have hR : 7 * ((cfg.p 0 2 2 : ℝ) ^ 2) ≤ 8 * ((qz : ℝ) ^ 12) * (cfg.p 3 2 2 : ℝ) := by
      exact_mod_cast this
    exact hR
  have h022 : (cfg.p 0 2 2 : ℤ) = bilinear3x4ParamZ qz 0 2 2 := bilinear3x4_p_eq 0 2 2
  have h322 : (cfg.p 3 2 2 : ℤ) = bilinear3x4ParamZ qz 3 2 2 := bilinear3x4_p_eq 3 2 2
  rw [h022, h322]
  suffices 0 ≤ 8 * (qz ^ 12) * bilinear3x4ParamZ qz 3 2 2 -
      7 * ((bilinear3x4ParamZ qz 0 2 2) ^ 2) by omega
  simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  rw [hqz]; ring_nf; positivity

private lemma bilinear3x4_four_cycle_cnt1_le {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p)
    {z w : Bilinear3x4Vertex p} (hzw : z ≠ w) :
    let cfg := (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig
    ((((cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter
      (fun uv => cfg.color uv.1 uv.2 = 1)).card : ℕ) : ℝ) ≤ 7 * ((p : ℝ) ^ 14) := by
  intro cfg
  let qz : ℤ := (p : ℤ)
  rcases Nat.exists_eq_add_of_le hp3 with ⟨t, ht_eq⟩
  have hqz : qz = 3 + (t : ℤ) := by dsimp [qz]; omega
  have hc_ne0 : cfg.color z w ≠ 0 := fun h0 => hzw ((cfg.color_diag_iff z w).1 h0)
  have hEqNat : ((cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter
      (fun uv => cfg.color uv.1 uv.2 = 1)).card =
      ∑ m : Fin 4, cfg.p (cfg.color z w) 2 m * cfg.p m 1 2 :=
    bilinear3x4_four_cycle_count z w 1
  suffices ((((cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter
      (fun uv => cfg.color uv.1 uv.2 = 1)).card : ℕ) : ℤ) ≤ 7 * (qz ^ 14) by
    have hR : ((((cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter
        (fun uv => cfg.color uv.1 uv.2 = 1)).card : ℕ) : ℝ) ≤ 7 * ((qz : ℝ) ^ 14) := by
      exact_mod_cast this
    simpa [qz] using hR
  rw [hEqNat]; push_cast
  have hPZ : ∀ a i j : Fin 4, (cfg.p a i j : ℤ) = bilinear3x4ParamZ qz a i j :=
    fun a i j => bilinear3x4_p_eq a i j
  simp_rw [hPZ]
  suffices 0 ≤ 7 * (qz ^ 14) -
      ∑ m : Fin 4, bilinear3x4ParamZ qz (cfg.color z w) 2 m * bilinear3x4ParamZ qz m 1 2 by omega
  generalize hcw : cfg.color z w = c at hc_ne0 ⊢
  fin_cases c
  · exact False.elim (hc_ne0 rfl)
  · simp only [Fin.sum_univ_four, bilinear3x4ParamZ, Fin.isValue, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte]; rw [hqz]; ring_nf; positivity
  · simp only [Fin.sum_univ_four, bilinear3x4ParamZ, Fin.isValue, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte]; rw [hqz]; ring_nf; positivity
  · simp only [Fin.sum_univ_four, bilinear3x4ParamZ, Fin.isValue, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte]; rw [hqz]; ring_nf; positivity

private lemma bilinear3x4_four_cycle_cnt2_le {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p)
    {z w : Bilinear3x4Vertex p} (hzw : z ≠ w) :
    let cfg := (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig
    ((((cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter
      (fun uv => cfg.color uv.1 uv.2 = 2)).card : ℕ) : ℝ) ≤ 7 * ((p : ℝ) ^ 18) := by
  intro cfg
  let qz : ℤ := (p : ℤ)
  rcases Nat.exists_eq_add_of_le hp3 with ⟨t, ht_eq⟩
  have hqz : qz = 3 + (t : ℤ) := by dsimp [qz]; omega
  have hc_ne0 : cfg.color z w ≠ 0 := fun h0 => hzw ((cfg.color_diag_iff z w).1 h0)
  have hEqNat : ((cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter
      (fun uv => cfg.color uv.1 uv.2 = 2)).card =
      ∑ m : Fin 4, cfg.p (cfg.color z w) 2 m * cfg.p m 2 2 :=
    bilinear3x4_four_cycle_count z w 2
  suffices ((((cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter
      (fun uv => cfg.color uv.1 uv.2 = 2)).card : ℕ) : ℤ) ≤ 7 * (qz ^ 18) by
    have hR : ((((cfg.fiber z 2 ×ˢ cfg.fiber w 2).filter
        (fun uv => cfg.color uv.1 uv.2 = 2)).card : ℕ) : ℝ) ≤ 7 * ((qz : ℝ) ^ 18) := by
      exact_mod_cast this
    simpa [qz] using hR
  rw [hEqNat]; push_cast
  have hPZ : ∀ a i j : Fin 4, (cfg.p a i j : ℤ) = bilinear3x4ParamZ qz a i j :=
    fun a i j => bilinear3x4_p_eq a i j
  simp_rw [hPZ]
  suffices 0 ≤ 7 * (qz ^ 18) -
      ∑ m : Fin 4, bilinear3x4ParamZ qz (cfg.color z w) 2 m * bilinear3x4ParamZ qz m 2 2 by omega
  generalize hcw : cfg.color z w = c at hc_ne0 ⊢
  fin_cases c
  · exact False.elim (hc_ne0 rfl)
  · simp only [Fin.sum_univ_four, bilinear3x4ParamZ, Fin.isValue, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte]; rw [hqz]; ring_nf; positivity
  · simp only [Fin.sum_univ_four, bilinear3x4ParamZ, Fin.isValue, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte]; rw [hqz]; ring_nf; positivity
  · simp only [Fin.sum_univ_four, bilinear3x4ParamZ, Fin.isValue, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte]; rw [hqz]; ring_nf; positivity

private lemma bilinear3x4_degree_and_overlap_bounds
    {p : ℕ} [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    let cfg := (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig
    let q : ℝ := (p : ℝ)
    cfg.p 2 2 2 ≤ cfg.p 1 2 2 ∧
    cfg.p 3 2 2 ≤ cfg.p 1 2 2 ∧
    2 * (1 + (cfg.p 0 1 1 + cfg.p 0 2 2)) ≤ p ^ 12 ∧
    cfg.p 0 1 1 + cfg.p 0 2 2 ≤ 256 * cfg.p 0 2 2 ∧
    2 * cfg.p 1 2 2 + 2 ≤ cfg.p 0 2 2 ∧
    q ^ 10 ≤ (cfg.p 0 2 2 : ℝ) ∧
    2 * (cfg.p 0 2 2 : ℝ) ≤ 3 * (q ^ 10) ∧
    2 * (cfg.p 0 1 1 : ℝ) ≤ 3 * (q ^ 6) ∧
    (0 : ℝ) < (cfg.p 3 2 2 : ℝ) ∧
    (q - 1) * (cfg.p 3 2 2 : ℝ) ≤ (cfg.p 1 2 2 : ℝ) ∧
    3 * (cfg.p 1 2 2 : ℝ) ≤ 4 * q * (cfg.p 3 2 2 : ℝ) ∧
    (cfg.p 2 2 2 : ℝ) ≤ 2 * (cfg.p 3 2 2 : ℝ) := by
  intro cfg q
  let qz : ℤ := (p : ℤ)
  rcases Nat.exists_eq_add_of_le hp3 with ⟨t, ht_eq⟩
  have hqz : qz = 3 + (t : ℤ) := by dsimp [qz]; omega
  have hPZ : ∀ c i j : Fin 4, (cfg.p c i j : ℤ) = bilinear3x4ParamZ qz c i j :=
    fun c i j => bilinear3x4_p_eq c i j
  have h1 : cfg.p 2 2 2 ≤ cfg.p 1 2 2 := by
    suffices (cfg.p 2 2 2 : ℤ) ≤ (cfg.p 1 2 2 : ℤ) by exact_mod_cast this
    rw [hPZ 2 2 2, hPZ 1 2 2]
    suffices 0 ≤ bilinear3x4ParamZ qz 1 2 2 - bilinear3x4ParamZ qz 2 2 2 by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h2 : cfg.p 3 2 2 ≤ cfg.p 1 2 2 := by
    suffices (cfg.p 3 2 2 : ℤ) ≤ (cfg.p 1 2 2 : ℤ) by exact_mod_cast this
    rw [hPZ 3 2 2, hPZ 1 2 2]
    suffices 0 ≤ bilinear3x4ParamZ qz 1 2 2 - bilinear3x4ParamZ qz 3 2 2 by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h3 : 2 * (1 + (cfg.p 0 1 1 + cfg.p 0 2 2)) ≤ p ^ 12 := by
    suffices ((2 * (1 + (cfg.p 0 1 1 + cfg.p 0 2 2)) : ℕ) : ℤ) ≤ ((p ^ 12 : ℕ) : ℤ) by
      exact_mod_cast this
    push_cast; rw [hPZ 0 1 1, hPZ 0 2 2]
    suffices 0 ≤ qz ^ 12 -
        2 * (1 + (bilinear3x4ParamZ qz 0 1 1 + bilinear3x4ParamZ qz 0 2 2)) by
      dsimp [qz] at *; omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h4 : cfg.p 0 1 1 + cfg.p 0 2 2 ≤ 256 * cfg.p 0 2 2 := by
    suffices ((cfg.p 0 1 1 + cfg.p 0 2 2 : ℕ) : ℤ) ≤ ((256 * cfg.p 0 2 2 : ℕ) : ℤ) by
      exact_mod_cast this
    push_cast; rw [hPZ 0 1 1, hPZ 0 2 2]
    suffices 0 ≤ 256 * bilinear3x4ParamZ qz 0 2 2 -
        (bilinear3x4ParamZ qz 0 1 1 + bilinear3x4ParamZ qz 0 2 2) by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h5 : 2 * cfg.p 1 2 2 + 2 ≤ cfg.p 0 2 2 := by
    suffices ((2 * cfg.p 1 2 2 + 2 : ℕ) : ℤ) ≤ (cfg.p 0 2 2 : ℤ) by exact_mod_cast this
    push_cast; rw [hPZ 1 2 2, hPZ 0 2 2]
    suffices 0 ≤ bilinear3x4ParamZ qz 0 2 2 - (2 * bilinear3x4ParamZ qz 1 2 2 + 2) by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h6 : q ^ 10 ≤ (cfg.p 0 2 2 : ℝ) := by
    suffices qz ^ 10 ≤ (cfg.p 0 2 2 : ℤ) by
      have hR : (qz : ℝ) ^ 10 ≤ (cfg.p 0 2 2 : ℝ) := by exact_mod_cast this
      simpa [qz, q] using hR
    rw [hPZ 0 2 2]
    suffices 0 ≤ bilinear3x4ParamZ qz 0 2 2 - qz ^ 10 by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h7 : 2 * (cfg.p 0 2 2 : ℝ) ≤ 3 * (q ^ 10) := by
    suffices 2 * (cfg.p 0 2 2 : ℤ) ≤ 3 * (qz ^ 10) by
      have hR : 2 * (cfg.p 0 2 2 : ℝ) ≤ 3 * ((qz : ℝ) ^ 10) := by exact_mod_cast this
      simpa [qz, q] using hR
    rw [hPZ 0 2 2]
    suffices 0 ≤ 3 * (qz ^ 10) - 2 * bilinear3x4ParamZ qz 0 2 2 by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h8 : 2 * (cfg.p 0 1 1 : ℝ) ≤ 3 * (q ^ 6) := by
    suffices 2 * (cfg.p 0 1 1 : ℤ) ≤ 3 * (qz ^ 6) by
      have hR : 2 * (cfg.p 0 1 1 : ℝ) ≤ 3 * ((qz : ℝ) ^ 6) := by exact_mod_cast this
      simpa [qz, q] using hR
    rw [hPZ 0 1 1]
    suffices 0 ≤ 3 * (qz ^ 6) - 2 * bilinear3x4ParamZ qz 0 1 1 by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h9 : (0 : ℝ) < (cfg.p 3 2 2 : ℝ) := by
    suffices (0 : ℤ) < (cfg.p 3 2 2 : ℤ) by exact_mod_cast this
    rw [hPZ 3 2 2]
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h10 : (q - 1) * (cfg.p 3 2 2 : ℝ) ≤ (cfg.p 1 2 2 : ℝ) := by
    suffices (qz - 1) * (cfg.p 3 2 2 : ℤ) ≤ (cfg.p 1 2 2 : ℤ) by
      have hR : ((qz : ℝ) - 1) * (cfg.p 3 2 2 : ℝ) ≤ (cfg.p 1 2 2 : ℝ) := by exact_mod_cast this
      simpa [qz, q] using hR
    rw [hPZ 3 2 2, hPZ 1 2 2]
    suffices 0 ≤ bilinear3x4ParamZ qz 1 2 2 - (qz - 1) * bilinear3x4ParamZ qz 3 2 2 by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h11 : 3 * (cfg.p 1 2 2 : ℝ) ≤ 4 * q * (cfg.p 3 2 2 : ℝ) := by
    suffices 3 * (cfg.p 1 2 2 : ℤ) ≤ 4 * qz * (cfg.p 3 2 2 : ℤ) by
      have hR : 3 * (cfg.p 1 2 2 : ℝ) ≤ 4 * (qz : ℝ) * (cfg.p 3 2 2 : ℝ) := by exact_mod_cast this
      simpa [qz, q] using hR
    rw [hPZ 1 2 2, hPZ 3 2 2]
    suffices 0 ≤ 4 * qz * bilinear3x4ParamZ qz 3 2 2 - 3 * bilinear3x4ParamZ qz 1 2 2 by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  have h12 : (cfg.p 2 2 2 : ℝ) ≤ 2 * (cfg.p 3 2 2 : ℝ) := by
    suffices (cfg.p 2 2 2 : ℤ) ≤ 2 * (cfg.p 3 2 2 : ℤ) by exact_mod_cast this
    rw [hPZ 2 2 2, hPZ 3 2 2]
    suffices 0 ≤ 2 * bilinear3x4ParamZ qz 3 2 2 - bilinear3x4ParamZ qz 2 2 2 by omega
    simp only [bilinear3x4ParamZ, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hqz]; ring_nf; positivity
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- Every prime `p ≥ 3` makes `H_p(3, 4)` satisfy all hypotheses of
`coherentConfig_multicolor_averaging_splitting` at `(domColor = 3, k = 2, h = 6, A₀ = 256)`,
with diverging correlation ratio `r_2 = Λ_2 / μ_2 ≥ p - 1`. -/
theorem bilinear3x4Rank4PCC_satisfies_averaging_hypotheses
    (p : ℕ) [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    let cfg := (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig
    let n : ℝ := (Fintype.card (Bilinear3x4Vertex p) : ℝ)
    let pk : ℝ := (cfg.valency 2 : ℝ) / n
    let rk : ℝ := (nondomMaxOverlap cfg 3 2 : ℝ) / (cfg.p 3 2 2 : ℝ)
    2 * (1 + cfg.nondomDeg 3) ≤ Fintype.card (Bilinear3x4Vertex p) ∧
    cfg.nondomDeg 3 ≤ 256 * cfg.valency 2 ∧
    2 * maxInOverlap cfg 2 + 2 ≤ cfg.valency 2 ∧
    (7 : ℝ) / 8 * ((cfg.valency 2 : ℝ) * pk) ≤ (cfg.p 3 2 2 : ℝ) ∧
    1 / (256 : ℝ) ≤ n * (pk ^ 6) ∧
    ((n * (pk ^ 6)) ^ 4) ≤ ((256 : ℝ) ^ 2) + rk / ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 37) ∧
    multiColorWeightedCorr cfg 3 2 6 ≤ (256 : ℝ) * rk ∧
    pk * (rk ^ 2) ≤ (256 : ℝ) ∧
    (∀ z w : Bilinear3x4Vertex p, z ≠ w →
      multiColorWeightedWalk cfg 3 2 6 z w ≤ (256 : ℝ) * (pk * rk)) ∧
    ((p : ℝ) - 1 ≤ rk) := by
  dsimp only
  have hq_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hq_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hCardV : Fintype.card (Bilinear3x4Vertex p) = p ^ 12 := card_bilinear3x4Vertex
  have hCardVR : (Fintype.card (Bilinear3x4Vertex p) : ℝ) = (p : ℝ) ^ 12 := by
    rw [hCardV]; push_cast; rfl
  have hNondom : (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.nondomColors 3 =
      ({1, 2} : Finset (Fin 4)) := by
    ext x
    change x ∈ ((Finset.univ : Finset (Fin 4)).erase 0).erase 3 ↔
      x ∈ ({1, 2} : Finset (Fin 4))
    fin_cases x <;> decide
  have hVal : ∀ b : Fin 4,
      (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency b =
      (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 0 b b := fun _ => rfl
  have hNondomDeg : (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.nondomDeg 3 =
      (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 0 1 1 +
      (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 0 2 2 := by
    simp [HomogeneousCoherentConfig.nondomDeg, hNondom, hVal]
  rcases bilinear3x4_degree_and_overlap_bounds hp3 with
    ⟨hP122_ge_222, hP122_ge_322, hDom0, hBal0, hSep0,
      hk2_lb, hk2_ub, hk1_ub, hμ2_pos, hr2_lb_poly, hr2_ub_poly, h222_ub_poly⟩
  have hμk_poly := bilinear3x4_mu2_poly_bound hp3
  have hMaxNondom :
      nondomMaxOverlap (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig 3 2 =
      (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 1 2 2 := by
    dsimp [nondomMaxOverlap]
    rw [hNondom]
    simp only [Finset.sup_insert, Finset.sup_singleton]
    exact sup_of_le_left hP122_ge_222
  have hMaxIn :
      maxInOverlap (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig 2 =
      (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 1 2 2 := by
    have hErase0 : ((Finset.univ : Finset (Fin 4)).erase
        (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.diagColor) = {1, 2, 3} := by
      ext x
      change x ∈ (Finset.univ : Finset (Fin 4)).erase 0 ↔ x ∈ ({1, 2, 3} : Finset (Fin 4))
      fin_cases x <;> decide
    dsimp [maxInOverlap]
    rw [hErase0]
    simp only [Finset.sup_insert, Finset.sup_singleton]
    exact sup_of_le_left (sup_le hP122_ge_222 hP122_ge_322)
  have hDom : 2 * (1 + (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.nondomDeg 3) ≤
      Fintype.card (Bilinear3x4Vertex p) := by
    rw [hCardV, hNondomDeg]; exact hDom0
  have hBalK : (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.nondomDeg 3 ≤
      256 * (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 := by
    rw [hNondomDeg, hVal 2]; exact hBal0
  have hSep : 2 * maxInOverlap (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig 2 + 2 ≤
      (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 := by
    rw [hMaxIn, hVal 2]; exact hSep0
  let n : ℝ := (Fintype.card (Bilinear3x4Vertex p) : ℝ)
  let pk : ℝ := ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) / n
  let rk : ℝ := (nondomMaxOverlap (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig 3 2 : ℝ) /
    ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)
  have hn_eq : n = (p : ℝ) ^ 12 := hCardVR
  have hk2_lb' : (p : ℝ) ^ 10 ≤
      ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) := hk2_lb
  have hk2_ub' : 2 * ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) ≤
      3 * ((p : ℝ) ^ 10) := hk2_ub
  have hk1_ub' : 2 * ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 1 : ℝ) ≤
      3 * ((p : ℝ) ^ 6) := hk1_ub
  have hk2_pos : (0 : ℝ) <
      ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) :=
    lt_of_lt_of_le (by positivity) hk2_lb'
  have hpk_lb : 1 / ((p : ℝ) ^ 2) ≤ pk := by
    dsimp [pk]; rw [hn_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      1 * ((p : ℝ) ^ 12) = ((p : ℝ) ^ 10) * ((p : ℝ) ^ 2) := by ring
      _ ≤ ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) * ((p : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hk2_lb' (by positivity)
  have hpk_ub : pk ≤ (3 / 2 : ℝ) / ((p : ℝ) ^ 2) := by
    dsimp [pk]; rw [hn_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) * ((p : ℝ) ^ 2)
        = (2 * ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ)) *
          (((p : ℝ) ^ 2) / 2) := by ring
      _ ≤ (3 * ((p : ℝ) ^ 10)) * (((p : ℝ) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right hk2_ub' (by positivity)
      _ = (3 / 2 : ℝ) * ((p : ℝ) ^ 12) := by ring
  have hrk_eq : rk = ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 1 2 2 : ℝ) /
      ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ) := by
    dsimp [rk]; rw [hMaxNondom]
  have hrk_lb : (p : ℝ) - 1 ≤ rk := by
    rw [hrk_eq, le_div_iff₀ hμ2_pos]
    exact hr2_lb_poly
  have hrk_ge2 : (2 : ℝ) ≤ rk := by linarith [hq_ge3, hrk_lb]
  have hrk_nonneg : (0 : ℝ) ≤ rk := by linarith
  have hrk_ub : rk ≤ (4 / 3 : ℝ) * (p : ℝ) := by
    rw [hrk_eq, div_le_iff₀ hμ2_pos]
    linarith [hr2_ub_poly]
  have hr222_ub : ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
      ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hμ2_pos]
    exact h222_ub_poly
  have hr222_nn : (0 : ℝ) ≤ ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
      ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ) := by positivity
  have hμk_lb : (7 : ℝ) / 8 *
      (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) * pk) ≤
      ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ) := by
    dsimp [pk]; rw [hn_eq]
    have hq12_pos : (0 : ℝ) < 8 * ((p : ℝ) ^ 12) := by positivity
    rw [show (7 : ℝ) / 8 *
        (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) *
          (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) / ((p : ℝ) ^ 12))) =
        (7 * (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) ^ 2)) /
          (8 * ((p : ℝ) ^ 12)) by ring]
    exact (div_le_iff₀ hq12_pos).2 (by linarith [hμk_poly])
  have hWinLB : 1 / (256 : ℝ) ≤ n * (pk ^ 6) := by
    have hPow : (1 / ((p : ℝ) ^ 2)) ^ 6 ≤ pk ^ 6 := pow_le_pow_left₀ (by positivity) hpk_lb 6
    have h1 : (1 : ℝ) ≤ n * (pk ^ 6) := by
      rw [hn_eq]
      calc
        (1 : ℝ) = ((p : ℝ) ^ 12) * ((1 / ((p : ℝ) ^ 2)) ^ 6) := by field_simp
        _ ≤ ((p : ℝ) ^ 12) * (pk ^ 6) := mul_le_mul_of_nonneg_left hPow (by positivity)
    linarith
  have hWinUB : ((n * (pk ^ 6)) ^ 4) ≤
      ((256 : ℝ) ^ 2) + rk / ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 37) := by
    have hpk_nn : (0 : ℝ) ≤ pk := le_trans (by positivity) hpk_lb
    have hPow : pk ^ 6 ≤ ((3 / 2 : ℝ) / ((p : ℝ) ^ 2)) ^ 6 := pow_le_pow_left₀ hpk_nn hpk_ub 6
    have hWin_le : n * (pk ^ 6) ≤ (3 / 2 : ℝ) ^ 6 := by
      rw [hn_eq]
      calc
        ((p : ℝ) ^ 12) * (pk ^ 6) ≤ ((p : ℝ) ^ 12) * (((3 / 2 : ℝ) / ((p : ℝ) ^ 2)) ^ 6) :=
          mul_le_mul_of_nonneg_left hPow (by positivity)
        _ = (3 / 2 : ℝ) ^ 6 := by field_simp
    have hWin_nn : (0 : ℝ) ≤ n * (pk ^ 6) := by positivity
    have h4 : (n * (pk ^ 6)) ^ 4 ≤ ((3 / 2 : ℝ) ^ 6) ^ 4 :=
      pow_le_pow_left₀ hWin_nn hWin_le 4
    have hNum : ((3 / 2 : ℝ) ^ 6) ^ 4 ≤ (256 : ℝ) ^ 2 := by norm_num
    have hExtra : (0 : ℝ) ≤ rk / ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 37) := by positivity
    linarith
  have hPhi : multiColorWeightedCorr (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig 3 2 6 ≤
      (256 : ℝ) * rk := by
    dsimp [multiColorWeightedCorr]
    rw [hNondom]
    simp only [Finset.sum_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, Finset.sum_singleton]
    rw [← hrk_eq]
    have hk12_ub : ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 1 : ℝ) /
        ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) ≤
        (3 / 2 : ℝ) / ((p : ℝ) ^ 4) := by
      rw [div_le_div_iff₀ hk2_pos (by positivity)]
      calc
        ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 1 : ℝ) * ((p : ℝ) ^ 4)
          = (2 * ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 1 : ℝ)) *
            (((p : ℝ) ^ 4) / 2) := by ring
        _ ≤ (3 * ((p : ℝ) ^ 6)) * (((p : ℝ) ^ 4) / 2) :=
            mul_le_mul_of_nonneg_right hk1_ub' (by positivity)
        _ = (3 / 2 : ℝ) * ((p : ℝ) ^ 10) := by ring
        _ ≤ (3 / 2 : ℝ) * ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hk2_lb' (by norm_num)
    have hrk4 : rk ^ 4 ≤ ((4 / 3 : ℝ) * (p : ℝ)) ^ 4 := pow_le_pow_left₀ hrk_nonneg hrk_ub 4
    have hTerm1 : (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 1 : ℝ) /
        ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ)) * (rk ^ 5) ≤
        5 * rk := by
      calc
        (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 1 : ℝ) /
            ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ)) * (rk ^ 5)
          = ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 1 : ℝ) /
              ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ)) *
              (rk ^ 4)) * rk := by ring
        _ ≤ (((3 / 2 : ℝ) / ((p : ℝ) ^ 4)) * (((4 / 3 : ℝ) * (p : ℝ)) ^ 4)) * rk := by
            refine mul_le_mul_of_nonneg_right ?_ hrk_nonneg
            exact mul_le_mul hk12_ub hrk4 (by positivity) (by positivity)
        _ = (128 / 27 : ℝ) * rk := by field_simp; ring
        _ ≤ 5 * rk := mul_le_mul_of_nonneg_right (by norm_num) hrk_nonneg
    have hTerm2 : (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) /
        ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ)) *
        ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
          ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5) ≤ 16 * rk := by
      rw [div_self (ne_of_gt hk2_pos), one_mul]
      have hPow5 : (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
          ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5 ≤ (2 : ℝ) ^ 5 :=
        pow_le_pow_left₀ hr222_nn hr222_ub 5
      linarith [hPow5, hrk_ge2]
    linarith
  have hPR2 : pk * (rk ^ 2) ≤ (256 : ℝ) := by
    have hrk2 : rk ^ 2 ≤ ((4 / 3 : ℝ) * (p : ℝ)) ^ 2 := pow_le_pow_left₀ hrk_nonneg hrk_ub 2
    calc
      pk * (rk ^ 2) ≤ ((3 / 2 : ℝ) / ((p : ℝ) ^ 2)) * (((4 / 3 : ℝ) * (p : ℝ)) ^ 2) :=
        mul_le_mul hpk_ub hrk2 (by positivity) (by positivity)
      _ = (8 / 3 : ℝ) := by field_simp; ring
      _ ≤ 256 := by norm_num
  have hWalkOff : ∀ z w : Bilinear3x4Vertex p, z ≠ w →
      multiColorWeightedWalk (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig 3 2 6 z w ≤
      (256 : ℝ) * (pk * rk) := by
    intro z w hzw
    dsimp [multiColorWeightedWalk]
    rw [hNondom]
    let base := (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.fiber z 2 ×ˢ
      (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.fiber w 2
    let F1 := base.filter
      (fun uv => (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.color uv.1 uv.2 = 1)
    let F2 := base.filter
      (fun uv => (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.color uv.1 uv.2 = 2)
    have hUnion : base.filter
        (fun uv => (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.color uv.1 uv.2 ∈
          ({1, 2} : Finset (Fin 4))) = F1 ∪ F2 := by
      ext uv
      simp only [F1, F2, Finset.mem_filter, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨hp, hc⟩ => hc.elim (fun h1 => Or.inl ⟨hp, h1⟩) (fun h2 => Or.inr ⟨hp, h2⟩),
        fun h => h.elim (fun ⟨hp, h1⟩ => ⟨hp, Or.inl h1⟩) (fun ⟨hp, h2⟩ => ⟨hp, Or.inr h2⟩)⟩
    have hDisj : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]
      intro uv h1 h2
      have hc1 := (Finset.mem_filter.1 h1).2
      have hc2 := (Finset.mem_filter.1 h2).2
      rw [hc1] at hc2
      exact absurd hc2 (by decide)
    rw [hUnion, Finset.sum_union hDisj]
    have hS1 : (∑ uv ∈ F1,
        ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p
          ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.color uv.1 uv.2) 2 2 : ℝ) /
          ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5)) =
        (F1.card : ℝ) * (rk ^ 5) := by
      have hCongr : ∀ uv ∈ F1,
          ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p
            ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.color uv.1 uv.2) 2 2 : ℝ) /
            ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5) = rk ^ 5 := by
        intro uv huv
        rw [(Finset.mem_filter.1 huv).2, hrk_eq]
      rw [Finset.sum_congr rfl hCongr, Finset.sum_const, nsmul_eq_mul]
    have hS2 : (∑ uv ∈ F2,
        ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p
          ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.color uv.1 uv.2) 2 2 : ℝ) /
          ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5)) =
        (F2.card : ℝ) *
          ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
            ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5) := by
      have hCongr : ∀ uv ∈ F2,
          ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p
            ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.color uv.1 uv.2) 2 2 : ℝ) /
            ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5) =
          ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
            ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5) := by
        intro uv huv
        rw [(Finset.mem_filter.1 huv).2]
      rw [Finset.sum_congr rfl hCongr, Finset.sum_const, nsmul_eq_mul]
    rw [hS1, hS2]
    have hCnt1 : (F1.card : ℝ) ≤ 7 * ((p : ℝ) ^ 14) := bilinear3x4_four_cycle_cnt1_le hp3 hzw
    have hCnt2 : (F2.card : ℝ) ≤ 7 * ((p : ℝ) ^ 18) := bilinear3x4_four_cycle_cnt2_le hp3 hzw
    have hrk4 : rk ^ 4 ≤ ((4 / 3 : ℝ) * (p : ℝ)) ^ 4 := pow_le_pow_left₀ hrk_nonneg hrk_ub 4
    have hPow5 : (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
        ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5 ≤ (2 : ℝ) ^ 5 :=
      pow_le_pow_left₀ hr222_nn hr222_ub 5
    have hk2_sq : (p : ℝ) ^ 20 ≤
        ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) ^ 2 := by
      calc
        (p : ℝ) ^ 20 = ((p : ℝ) ^ 10) ^ 2 := by ring
        _ ≤ ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hk2_lb' 2
    have hNum1 : (F1.card : ℝ) * (rk ^ 5) ≤ 23 * ((p : ℝ) ^ 18) * rk := by
      calc
        (F1.card : ℝ) * (rk ^ 5) = ((F1.card : ℝ) * (rk ^ 4)) * rk := by ring
        _ ≤ ((7 * ((p : ℝ) ^ 14)) * (((4 / 3 : ℝ) * (p : ℝ)) ^ 4)) * rk := by
            refine mul_le_mul_of_nonneg_right ?_ hrk_nonneg
            exact mul_le_mul hCnt1 hrk4 (by positivity) (by positivity)
        _ = (1792 / 81 : ℝ) * ((p : ℝ) ^ 18) * rk := by ring
        _ ≤ 23 * ((p : ℝ) ^ 18) * rk :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num : (1792 / 81 : ℝ) ≤ 23) (by positivity))
              hrk_nonneg
    have hNum2 : (F2.card : ℝ) *
        ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
          ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5) ≤
        112 * ((p : ℝ) ^ 18) * rk := by
      calc
        (F2.card : ℝ) *
            ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
              ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5)
          ≤ (7 * ((p : ℝ) ^ 18)) * ((2 : ℝ) ^ 5) :=
            mul_le_mul hCnt2 hPow5 (by positivity) (by positivity)
        _ = 112 * ((p : ℝ) ^ 18) * 2 := by ring
        _ ≤ 112 * ((p : ℝ) ^ 18) * rk :=
            mul_le_mul_of_nonneg_left hrk_ge2 (by positivity)
    have hDiv : ((F1.card : ℝ) * (rk ^ 5) +
        (F2.card : ℝ) *
          ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
            ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5)) /
        (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) ^ 2) ≤
        256 * ((1 / ((p : ℝ) ^ 2)) * rk) := by
      rw [div_le_iff₀ (by positivity)]
      calc
        (F1.card : ℝ) * (rk ^ 5) +
            (F2.card : ℝ) *
              ((((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 2 2 2 : ℝ) /
                ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ^ 5)
          ≤ 135 * ((p : ℝ) ^ 18) * rk := by linarith [hNum1, hNum2]
        _ ≤ 256 * ((p : ℝ) ^ 18) * rk :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num : (135 : ℝ) ≤ 256) (by positivity))
              hrk_nonneg
        _ = (256 * ((1 / ((p : ℝ) ^ 2)) * rk)) * ((p : ℝ) ^ 20) := by field_simp
        _ ≤ (256 * ((1 / ((p : ℝ) ^ 2)) * rk)) *
            (((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.valency 2 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hk2_sq (by positivity)
    exact hDiv.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpk_lb hrk_nonneg) (by norm_num))
  exact ⟨hDom, hBalK, hSep, hμk_lb, hWinLB, hWinUB, hPhi, hPR2, hWalkOff, hrk_lb⟩

/-- **Logarithmic `1-WL` splitting of the non-SRG rank-4 bilinear forms scheme `H_p(3, 4)`**:
for every prime `p ≥ 3`, `coherentConfig_multicolor_averaging_splitting` at `(h = 6, A₀ = 256)`
completely splits `bilinear3x4Rank4PCC p` into singletons using at most
`averagingPinBound 6 256 (p ^ 12) = O(log |V|)` individualizations. -/
theorem bilinear3x4Rank4PCC_logarithmic_splitting
    (p : ℕ) [Fact (Nat.Prime p)] (hp3 : 3 ≤ p) :
    ∃ pins : List (Bilinear3x4Vertex p),
      pins.length ≤ averagingPinBound 6 256 (p ^ 12) ∧
      IsDiscrete (cfgWlColor (bilinear3x4Rank4PCC p).toEdgeConfig pins) := by
  let cfg := (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig
  have hDomNe : (3 : Fin 4) ≠ cfg.diagColor := by
    change (3 : Fin 4) ≠ 0; decide
  have hkMem : (2 : Fin 4) ∈ cfg.nondomColors 3 := by
    change (2 : Fin 4) ∈ ((Finset.univ : Finset (Fin 4)).erase 0).erase 3; decide
  rcases bilinear3x4Rank4PCC_satisfies_averaging_hypotheses p hp3 with
    ⟨hDom, hBalK, hSep, hμk_lb, hWinLB, hWinUB, hPhi, hPR2, hWalkOff, _⟩
  rcases coherentConfig_multicolor_averaging_splitting cfg
    (domColor := 3) (k := 2) (h := 6) (A₀ := 256)
    hDomNe rfl hkMem rfl (by decide) (by decide)
    hDom hBalK hSep hμk_lb hWinLB hWinUB hPhi hPR2 hWalkOff with ⟨pins, hLen, hDisc⟩
  rw [card_bilinear3x4Vertex] at hLen
  exact ⟨pins, hLen, hDisc⟩

/-- **Infinite Non-Vacuity & Entry into the Large-Correlation Capped-Averaging Regime**:
for every threshold `M` and correlation ceiling `R`, there exists a prime `p` with `M ≤ p` and
`3 ≤ p` such that no constituent or proper nonempty fusion of `bilinear3x4Rank4PCC p` is an SRG,
the correlation ratio `r_2 = Λ_2 / μ_2` strictly exceeds `max R (((256 + 2) * 2^6)^40)` (entering
the large-correlation capped-averaging branch rather than the bounded-correlation fallback), and
`cfgWlColor` discretely splits `bilinear3x4Rank4PCC p` within `averagingPinBound 6 256 (p ^ 12)`
individualizations (where `card_bilinear3x4Vertex` and
`bilinear3x4Rank4PCC_satisfies_averaging_hypotheses` separately establish `|V| = p ^ 12` and the
`(h = 6, A₀ = 256)` averaging hypotheses). -/
theorem bilinear3x4Rank4PCC_enters_averaging_regime (M : ℕ) (R : ℝ) :
    ∃ (p : ℕ) (_ : Fact (Nat.Prime p)),
      M ≤ p ∧
      3 ≤ p ∧
      (∀ (S : Finset (Fin 4)) (h0 : (0 : Fin 4) ∉ S),
        S.Nonempty → S ≠ ({1, 2, 3} : Finset (Fin 4)) →
        ∀ n k ℓ μ : ℕ, ¬ (bilinear3x4FusionGraph p S h0).IsSRGWith n k ℓ μ) ∧
      max R ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 40) <
        ((nondomMaxOverlap (bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig 3 2 : ℝ) /
          ((bilinear3x4Rank4PCC p).toHomogeneousCoherentConfig.p 3 2 2 : ℝ)) ∧
      (∃ pins : List (Bilinear3x4Vertex p),
        pins.length ≤ averagingPinBound 6 256 (p ^ 12) ∧
        IsDiscrete (cfgWlColor (bilinear3x4Rank4PCC p).toEdgeConfig pins)) := by
  let B : ℕ := max (max M 3) (Nat.ceil (max R ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 40)) + 2)
  rcases Nat.exists_infinite_primes B with ⟨p, hpB, hpPrime⟩
  have : Fact (Nat.Prime p) := ⟨hpPrime⟩
  have hMB : M ≤ B := le_trans (le_max_left M 3) (le_max_left _ _)
  have h3B : 3 ≤ B := le_trans (le_max_right M 3) (le_max_left _ _)
  have hCeilB : Nat.ceil (max R ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 40)) + 2 ≤ B :=
    le_max_right _ _
  have hMp : M ≤ p := le_trans hMB hpB
  have h3p : 3 ≤ p := le_trans h3B hpB
  have hCeilP : Nat.ceil (max R ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 40)) + 2 ≤ p :=
    le_trans hCeilB hpB
  have hrk_lb := (bilinear3x4Rank4PCC_satisfies_averaging_hypotheses p h3p).2.2.2.2.2.2.2.2.2
  have hMaxLt : max R ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 40) < (p : ℝ) - 1 := by
    have hLeCeil : max R ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 40) ≤
        (Nat.ceil (max R ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 40)) : ℝ) := Nat.le_ceil _
    have hCeilPR : (Nat.ceil (max R ((((256 + 2) * (2 ^ 6) : ℕ) : ℝ) ^ 40)) : ℝ) + 2 ≤ (p : ℝ) := by
      exact_mod_cast hCeilP
    linarith
  exact ⟨p, inferInstance, hMp, h3p,
    fun S h0 hNe hProp n k ℓ μ => bilinear3x4Rank4PCC_fusion_not_srg p S h0 hNe hProp n k ℓ μ,
    lt_of_lt_of_le hMaxLt hrk_lb,
    bilinear3x4Rank4PCC_logarithmic_splitting p h3p⟩

end WitnessTheorems

end TruthMines.NonGeometricConfigSplitting
