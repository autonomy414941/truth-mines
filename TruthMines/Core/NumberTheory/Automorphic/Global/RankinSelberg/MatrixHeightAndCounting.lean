/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.StandardTest

/-! # Adelic matrix height and its bound on translated Schwartz–Bruhat functions -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct

namespace TruthMines.Core.NumberTheory.Automorphic.Global

/-- Product of entrywise adelic heights `∏_{i, j} (M i j).height ≥ 1` of an adelic matrix. -/
def adelicMatrixEntryHeight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (M : Matrix (Fin n) (Fin n) (Adele K)) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, (M i j).height

theorem one_le_adelicMatrixEntryHeight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (M : Matrix (Fin n) (Fin n) (Adele K)) :
    1 ≤ adelicMatrixEntryHeight M :=
  Finset.one_le_prod₀ (s := Finset.univ) fun _ _ =>
    Finset.one_le_prod₀ (s := Finset.univ) fun _ _ => Adele.one_le_height _

@[simp] theorem adelicMatrixEntryHeight_transpose {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (M : Matrix (Fin n) (Fin n) (Adele K)) :
    adelicMatrixEntryHeight M.transpose = adelicMatrixEntryHeight M := by
  unfold adelicMatrixEntryHeight
  rw [Finset.prod_comm]
  rfl

/-- Inversion- and transpose-invariant adelic matrix height on `AdelicGL n K`:
`adelicGLHeight g = max (∏_{i,j} (g i j).height) (∏_{i,j} ((g⁻¹) i j).height) ≥ 1`. -/
def adelicGLHeight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) : ℝ :=
  max (adelicMatrixEntryHeight g.val) (adelicMatrixEntryHeight (g⁻¹ : AdelicGL n K).val)

theorem one_le_adelicGLHeight {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) :
    1 ≤ adelicGLHeight g :=
  le_trans (one_le_adelicMatrixEntryHeight g.val) (le_max_left _ _)

theorem adelicGLHeight_pos {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) :
    0 < adelicGLHeight g :=
  lt_of_lt_of_le zero_lt_one (one_le_adelicGLHeight g)

@[simp] theorem adelicGLHeight_tinv {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (g : AdelicGL n K) : adelicGLHeight (Gn.tinv g) = adelicGLHeight g := by
  change max (adelicMatrixEntryHeight ((g⁻¹).val.transpose))
    (adelicMatrixEntryHeight (g.val.transpose)) = _
  rw [adelicMatrixEntryHeight_transpose, adelicMatrixEntryHeight_transpose, max_comm]
  rfl

/-- Finite-sum adelic height inequality derived from `Adele.height_add_bound`. -/
theorem exists_adele_height_sum_bound (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type*} (s : Finset ι) (f : ι → Adele K),
      (∑ i ∈ s, f i).height ≤ C ^ s.card * ∏ i ∈ s, (f i).height := by
  obtain ⟨C₀, _, hbd₀⟩ := Adele.height_add_bound K
  let C : ℝ := max C₀ 1
  have hC1 : 1 ≤ C := le_max_right C₀ 1
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  have h0_height : (0 : Adele K).height = 1 := by
    have hmc : (fun v : Place K => max 1 (v.moduleCharacter ((0 : Adele K) v))) = fun _ => 1 := by
      funext v
      change max 1 (v.moduleCharacter 0) = 1
      rw [map_zero]
      exact max_eq_left zero_le_one
    rw [Adele.height, hmc, finprod_one]
  refine ⟨C, hC1, fun {ι} s f => ?_⟩
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [h0_height]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.card_insert_of_notMem hat, pow_succ',
      Finset.prod_insert hat]
    have hadd : (f a + ∑ i ∈ t, f i).height ≤ C * (f a).height * (∑ i ∈ t, f i).height := by
      have h1 := hbd₀ (f a) (∑ i ∈ t, f i)
      have hleC : C₀ ≤ C := le_max_left C₀ 1
      have h2 : C₀ * ((f a).height * (∑ i ∈ t, f i).height) ≤
          C * (f a).height * (∑ i ∈ t, f i).height := by
        rw [mul_assoc C]
        exact mul_le_mul_of_nonneg_right hleC
          (mul_nonneg (Adele.height_pos _).le (Adele.height_pos _).le)
      exact h1.trans h2
    calc (f a + ∑ i ∈ t, f i).height
        ≤ (C * (f a).height) * (∑ i ∈ t, f i).height := by linarith [hadd]
      _ ≤ (C * (f a).height) * (C ^ t.card * ∏ i ∈ t, (f i).height) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg hC0 (Adele.height_pos _).le)
      _ = (C * C ^ t.card) * ((f a).height * ∏ i ∈ t, (f i).height) := by ring

/-- Uniform inverse-action height bound: for every `n : ℕ` and number field `K`, there exists
`A ≥ 1` such that `(y j).height ≤ A * adelicGLHeight g * ∏ i, (rowScaleRight 1 g y i).height`
for all `g : AdelicGL n K`, `y : Fin n → Adele K`, and `j : Fin n`. -/
theorem exists_adele_height_rowScaleRight_inv_bound (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (g : AdelicGL n K) (y : Fin n → Adele K) (j : Fin n),
      (y j).height ≤ A * adelicGLHeight g * ∏ i : Fin n, (rowScaleRight 1 g y i).height := by
  obtain ⟨C, hC1, hsum_bd⟩ := exists_adele_height_sum_bound K
  refine ⟨C ^ n, one_le_pow₀ hC1, fun g y j => ?_⟩
  let z : Fin n → Adele K := rowScaleRight 1 g y
  have hz_eq : y = z ᵥ* (g⁻¹ : AdelicGL n K).val := by
    have h1 : z = y ᵥ* g.val := by
      funext k
      simp [z, rowScaleRight, map_one, one_mul]
    rw [h1, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  have hyj : y j = ∑ i : Fin n, z i * (g⁻¹ : AdelicGL n K).val i j := by
    rw [hz_eq]
    rfl
  rw [hyj]
  have h1 := hsum_bd (Finset.univ : Finset (Fin n))
    (fun i : Fin n => z i * (g⁻¹ : AdelicGL n K).val i j)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have hprod_mul :
      (∏ i : Fin n, (z i * (g⁻¹ : AdelicGL n K).val i j).height) ≤
        (∏ i : Fin n, (z i).height) *
          (∏ i : Fin n, ((g⁻¹ : AdelicGL n K).val i j).height) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => (Adele.height_pos _).le)
      fun i _ => Adele.height_mul (z i) ((g⁻¹ : AdelicGL n K).val i j)
  have hcol_le :
      (∏ i : Fin n, ((g⁻¹ : AdelicGL n K).val i j).height) ≤ adelicGLHeight g := by
    have hmat :
        (∏ i : Fin n, ((g⁻¹ : AdelicGL n K).val i j).height) ≤
          adelicMatrixEntryHeight (g⁻¹ : AdelicGL n K).val := by
      unfold adelicMatrixEntryHeight
      rw [Finset.prod_comm]
      let f (k : Fin n) := ∏ i : Fin n, ((g⁻¹ : AdelicGL n K).val i k).height
      have hf (k : Fin n) : 1 ≤ f k :=
        Finset.one_le_prod₀ (fun i _ => Adele.one_le_height _)
      simpa only [max_eq_left (hf _), f] using Finset.le_prod_max_one (Finset.mem_univ j) f
    exact hmat.trans (le_max_right _ _)
  have hC_nn : 0 ≤ C ^ n := pow_nonneg (le_trans zero_le_one hC1) n
  have hz_nn : 0 ≤ ∏ i : Fin n, (z i).height :=
    Finset.prod_nonneg fun i _ => (Adele.height_pos _).le
  calc (∑ i : Fin n, z i * (g⁻¹ : AdelicGL n K).val i j).height
      ≤ C ^ n * ∏ i : Fin n, (z i * (g⁻¹ : AdelicGL n K).val i j).height := h1
    _ ≤ C ^ n * ((∏ i : Fin n, (z i).height) *
          (∏ i : Fin n, ((g⁻¹ : AdelicGL n K).val i j).height)) :=
        mul_le_mul_of_nonneg_left hprod_mul hC_nn
    _ ≤ C ^ n * ((∏ i : Fin n, (z i).height) * adelicGLHeight g) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcol_le hz_nn) hC_nn
    _ = C ^ n * adelicGLHeight g * ∏ i : Fin n, (z i).height := by ring

/-- Uniform row-action height estimate for any family with a uniform
polynomial height bound. The constant is shared by the full family,
not selected anew for each test. -/
theorem family_rowScaleRight_uniform_height_bound
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (P : Set ((Fin n → Adele K) → ℂ)) (k : ℕ)
    (hP : ∃ C ≥ 0, ∀ Φ∈P,∀ z : Fin n→Adele K,
      (∏ i,(z i).height^(n*k))*‖Φ z‖≤C) :
    ∃ C ≥ 0, ∀ Φ∈P,∀ (g : AdelicGL n K) (y : Fin n → Adele K),
      (∏ j : Fin n, (y j).height ^ k) * ‖Φ (rowScaleRight 1 g y)‖ ≤
        C * (adelicGLHeight g) ^ (n * k) := by
  obtain ⟨A, hA1, hinv_bd⟩ := exists_adele_height_rowScaleRight_inv_bound n K
  obtain ⟨C₀, hC₀_nn, hΦ_bd⟩ := hP
  have hA_nn : 0 ≤ A := le_trans zero_le_one hA1
  refine ⟨C₀ * A ^ (n * k), mul_nonneg hC₀_nn (pow_nonneg hA_nn _), fun Φ hΦ g y => ?_⟩
  let z : Fin n → Adele K := rowScaleRight 1 g y
  have hprod_y :
      (∏ j : Fin n, (y j).height) ≤
        (A * adelicGLHeight g) ^ n * (∏ i : Fin n, (z i).height) ^ n := by
    calc (∏ j : Fin n, (y j).height)
        ≤ ∏ _j : Fin n, (A * adelicGLHeight g * ∏ i : Fin n, (z i).height) :=
          Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => (Adele.height_pos (y j)).le)
            (fun j _ => hinv_bd g y j)
      _ = (A * adelicGLHeight g * ∏ i : Fin n, (z i).height) ^ n := by
          simp [Finset.prod_const]
      _ = (A * adelicGLHeight g) ^ n * (∏ i : Fin n, (z i).height) ^ n := mul_pow _ _ n
  have hpow_k :
      (∏ j : Fin n, (y j).height ^ k) ≤
        (A ^ (n * k) * (adelicGLHeight g) ^ (n * k)) *
          ∏ i : Fin n, (z i).height ^ (n * k) := by
    have h1 : (∏ j : Fin n, (y j).height ^ k) = (∏ j : Fin n, (y j).height) ^ k :=
      Finset.prod_pow Finset.univ k (fun j : Fin n => (y j).height)
    have h2 : (∏ i : Fin n, (z i).height) ^ (n * k) = ∏ i : Fin n, (z i).height ^ (n * k) :=
      (Finset.prod_pow Finset.univ (n * k) (fun i : Fin n => (z i).height)).symm
    rw [h1]
    calc (∏ j : Fin n, (y j).height) ^ k
        ≤ ((A * adelicGLHeight g) ^ n * (∏ i : Fin n, (z i).height) ^ n) ^ k :=
          pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => (Adele.height_pos _).le) hprod_y k
      _ = (A * adelicGLHeight g) ^ (n * k) * (∏ i : Fin n, (z i).height) ^ (n * k) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ = (A ^ (n * k) * (adelicGLHeight g) ^ (n * k)) *
            ∏ i : Fin n, (z i).height ^ (n * k) := by
          rw [mul_pow, h2]
  calc (∏ j : Fin n, (y j).height ^ k) * ‖Φ z‖
      ≤ ((A ^ (n * k) * (adelicGLHeight g) ^ (n * k)) *
          ∏ i : Fin n, (z i).height ^ (n * k)) * ‖Φ z‖ :=
        mul_le_mul_of_nonneg_right hpow_k (norm_nonneg _)
    _ = (A ^ (n * k) * (adelicGLHeight g) ^ (n * k)) *
          ((∏ i : Fin n, (z i).height ^ (n * k)) * ‖Φ z‖) := by ring
    _ ≤ (A ^ (n * k) * (adelicGLHeight g) ^ (n * k)) * C₀ :=
        mul_le_mul_of_nonneg_left (hΦ_bd Φ hΦ z)
          (mul_nonneg (pow_nonneg hA_nn _) (pow_nonneg (adelicGLHeight_pos g).le _))
    _ = (C₀ * A ^ (n * k)) * (adelicGLHeight g) ^ (n * k) := by ring

/-- Uniform Schwartz–Bruhat rapid-decay bound across all adelic matrix
translations, for a single genuine Schwartz--Bruhat test. -/
theorem schwartzBruhat_rowScaleRight_uniform_height_bound
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (k : ℕ) :
    ∃ C ≥ 0, ∀ (g : AdelicGL n K) (y : Fin n → Adele K),
      (∏ j : Fin n, (y j).height ^ k) * ‖Φ (rowScaleRight 1 g y)‖ ≤
        C * (adelicGLHeight g) ^ (n * k) := by
  obtain ⟨C₀,hC₀,hΦbd⟩ := schwartzBruhat_heightBound (n*k) hΦ
  have hP : ∃ C≥0,∀ Ψ∈({Φ}:Set _),∀ z : Fin n→Adele K,
      (∏ i,(z i).height^(n*k))*‖Ψ z‖≤C := by
    refine ⟨C₀,hC₀,?_⟩
    rintro Ψ hΨ z
    rcases Set.mem_singleton_iff.mp hΨ with rfl
    exact hΦbd z
  obtain ⟨C,hC,h⟩ := family_rowScaleRight_uniform_height_bound {Φ} k hP
  exact ⟨C,hC,h Φ (mem_singleton _)⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
