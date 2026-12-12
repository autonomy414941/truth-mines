/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TruthMines.UniformAbcAndHyperbolicSiegelSubexponential.BaseChangeAndThueMahlerDiscriminant

/-!
# Sub-Exponential Bounds for `(𝒢, ℋ)`-Connected Decomposable Form Equations in `m` Variables

For an algebraic number field `K`, a finite set of finite places `S`, and a homogeneous
decomposable form `F(X₁, …, Xₘ) ∈ K[X₁, …, Xₘ]` factoring into linear forms `c₀ ∏ᵢ ℓᵢ(X)^{eᵢ}`
over a finite extension `L / K`, Győry and Papp (1978), Evertse and Győry (*Unit Equations in
Diophantine Number Theory*, Cambridge University Press, 2015, Theorem 7.3.1), Győry and Yu
(*Acta Arithmetica* 123, 2006, Theorem 3), and Győry (*Publ. Math. Debrecen* 95, 2019 /
`arXiv:1901.11289v1`, Theorem 3) established effective upper bounds on the heights of `S`-integral
solutions `x = (x₁, …, xₘ) ∈ 𝓞_{K, S}ᵐ` to

  `F(x₁, …, xₘ) = δ` (`δ ∈ K \ {0}`)  and  `F(x₁, …, xₘ) ∈ 𝓞_{K, S}ˣ`

whenever the linear-factor system `ℒ` has full dual rank `m` (condition `(i)`) and its triangle
graph `𝒢(ℒ)` has connected component-bridge graph `ℋ` across a finite bridge set `ℬ` on which
`b(x) ≠ 0` (condition `(ii)`). Note that Győry (`arXiv:1901.11289v1`, Theorem 3) states his bound
when the linear forms already have coefficients in `K` (passing to a splitting extension `L / K`
in Corollary 4 and Evertse–Győry 2015, Theorem 7.3.1, which can enlarge the lifted place set `S_L`
and alter its third-largest prime norm `P_{S_L}'`). Because standing proofs rely on complex and
`p`-adic linear forms in logarithms (Matveev 2000; Yu 2007), Győry's bound (`arXiv:1901.11289v1`,
eq. (3.2)) contains `c₈^{|S|} (P_S' / log* P_S') (log Q_S) R_S`, which depends on the class number
`h_K` and regulator `R_K` and grows **linearly in `P_S'`** — hence **exponentially** in the Siegel
logarithmic conductor `r_K(S) = (log Q_S) / [K : ℚ]` whenever `|S| ≥ 3` contains primes of
comparable norm (`P_S' ≥ Q_S^η`), whereas for `1 ≤ |S| ≤ 2` over `K` (`P_S' = 1`) Runge's method
gives polylogarithmic growth in `Q_S`, and Baker-type bounds depend linearly on `h_K(δ)`.

As an application layer combining Győry's triangle-bridge reduction to three-term `S`-unit
identities with the repository's field-uniform sub-exponential `abc` inequality
(`uniform_number_field_abc_discriminant_polynomial`), this module establishes:

1. **Three-Term `S`-Unit Triangle Ratio Bound (`sUnit_3_term_ratio_field_uniform_bound`)**:
   For any three-term linear identity `a₁ z₁ + a₂ z₂ + a₃ z₃ = 0` (`a₁, a₂, a₃ ≠ 0`) among
   `S_L`-units `z₁, z₂, z₃ ∈ Lˣ`, both `h_L(z₁ / z₂)` and `h_L(z₁ / z₃)` are bounded
   sub-exponentially in `siegelLogConductor S_L` and polynomially in `|discr L|^{C / [L : ℚ]}`
   with zero dependence on class number or regulator.
2. **Two-Tier `(𝒢, ℋ)`-Triangle-Bridge Hyperplane-Arrangement Propagation
   (`IsGyoryConnected`, `gyory_connected_ratios_subexponential`)**:
   Intra-component ratios `z_{i'} / z_i` along `TriangleAdj`-paths are bounded by three-term
   `S`-unit applications, while inter-component ratios `z_i / z_j` across bridge forms `b ∈ ℬ`
   (`b = ∑ α_{i'} ℓ_{i'} = ∑ β_{j'} ℓ_{j'}` with `b(x) ≠ 0`) are bounded directly by canceling
   `b(x) = z_i ∑ α_{i'} (z_{i'}/z_i) = z_j ∑ β_{j'} (z_{j'}/z_j)` without auxiliary `S`-unit
   equations or `S`-unit householder reductions.
3. **Sub-Exponential Projective & Affine Decomposable-Form Theorems
   (`decomposable_form_projective_sunit_subexponential`,
   `decomposable_form_affine_subexponential`)**:
   Proves pure `siegelLogConductor S` sub-exponential projective tuple height bounds for
   `F(x) ∈ 𝓞_{K, S}ˣ` (invariant under arbitrary unknown `S`-unit scaling `x ↦ ε x`) and
   affine height bounds `max_u h_K(x_u) ≤ C₀ (1 + h_K(δ)) exp(C₁ subexpPsi(max(r_K(S) + 2 h_K(δ), 16)))`
   for `F(x) = δ` (`δ ≠ 0`).
-/

set_option autoImplicit false

namespace TruthMines.DecomposableFormSubexponential

open scoped Classical Finset BigOperators Matrix NumberField
open NumberField
open TruthMines.NumberFieldSubexponentialAbc
open TruthMines.UniformAbcAndHyperbolicSiegelSubexponential

/-! ## Section 1: Three-Term `S`-Unit Triangle Ratios and Projective Tuple Height Inequalities -/

/-- Evaluate an `m`-variable linear form `ℓ : Fin m → R` at `x : Fin m → R`. -/
def evalLinearForm {R : Type*} [CommSemiring R] {m : ℕ} (ℓ : Fin m → R) (x : Fin m → R) : R :=
  ∑ u : Fin m, ℓ u * x u

/-- Evaluate a factored decomposable form `c₀ * ∏ i : Fin n, (evalLinearForm (ℒ i) x) ^ (e i)`. -/
def evalFactoredDecomposable {R : Type*} [CommSemiring R] {m n : ℕ}
    (c₀ : R) (ℒ : Fin n → Fin m → R) (e : Fin n → ℕ) (x : Fin m → R) : R :=
  c₀ * ∏ i : Fin n, (evalLinearForm (ℒ i) x) ^ (e i)

@[simp]
lemma evalLinearForm_add {R : Type*} [CommSemiring R] {m : ℕ}
    (ℓ₁ ℓ₂ : Fin m → R) (x : Fin m → R) :
    evalLinearForm (ℓ₁ + ℓ₂) x = evalLinearForm ℓ₁ x + evalLinearForm ℓ₂ x := by
  unfold evalLinearForm
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

@[simp]
lemma evalLinearForm_smul {R : Type*} [CommSemiring R] {m : ℕ}
    (c : R) (ℓ : Fin m → R) (x : Fin m → R) :
    evalLinearForm (c • ℓ) x = c * evalLinearForm ℓ x := by
  unfold evalLinearForm
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

@[simp]
lemma evalLinearForm_zero {R : Type*} [CommSemiring R] {m : ℕ} (x : Fin m → R) :
    evalLinearForm (0 : Fin m → R) x = 0 := by
  unfold evalLinearForm
  simp

lemma evalLinearForm_finset_sum {R ι : Type*} [CommSemiring R] {m : ℕ}
    (s : Finset ι) (f : ι → Fin m → R) (x : Fin m → R) :
    evalLinearForm (∑ i ∈ s, f i) x = ∑ i ∈ s, evalLinearForm (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, evalLinearForm_add, ih, Finset.sum_insert ha]

/-- Linear-map wrapper for `evalLinearForm · x`, used to evaluate `Submodule.span` identities at a
point `x : Fin m → R`. -/
def evalAtLinearMap {R : Type*} [CommSemiring R] {m : ℕ} (x : Fin m → R) :
    (Fin m → R) →ₗ[R] R where
  toFun ℓ := evalLinearForm ℓ x
  map_add' ℓ₁ ℓ₂ := evalLinearForm_add ℓ₁ ℓ₂ x
  map_smul' c ℓ := by simp [evalLinearForm_smul]

/-- **Field-Uniform Three-Term `S`-Unit Triangle Ratio Bound**:
Across all algebraic number fields `L` with `[L : ℚ] ≤ d_max`, whenever three `S`-units
`z₁, z₂, z₃ ∈ 𝓞_{L, S}ˣ` satisfy a nonzero three-term linear identity `a₁ z₁ + a₂ z₂ + a₃ z₃ = 0`
(`a₁, a₂, a₃ ∈ L \ {0}`), the ratio `z₁ / z₂` satisfies an explicit discriminant-polynomial,
sub-exponential height bound in `siegelLogConductor S` with zero class-number or regulator
dependence. -/
theorem sUnit_3_term_ratio_field_uniform_bound (d_max : ℕ)
    {L : Type*} [Field L] [NumberField L] (hdeg : Module.finrank ℚ L ≤ d_max)
    {a₁ a₂ a₃ : L} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (S : Finset (FinitePlace L)) {z₁ z₂ z₃ : L}
    (hz₁ : IsSUnit S z₁) (hz₂ : IsSUnit S z₂) (hz₃ : IsSUnit S z₃)
    (hrel : a₁ * z₁ + a₂ * z₂ + a₃ * z₃ = 0) :
    let C := uniformAbcConst d_max
    let H_a := absoluteLogHeight a₁ + absoluteLogHeight a₂ + absoluteLogHeight a₃
    let W₀ := max (siegelLogConductor S) 16
    absoluteLogHeight (z₁ / z₂) ≤
      2 + 2 * H_a +
        |(NumberField.discr L : ℝ)| ^ (C / (Module.finrank ℚ L : ℝ)) *
          Real.exp (C * ((10 + 4 * H_a) * (2 * (10 + 4 * H_a) + 1)) * subexpPsi W₀) := by
  intro C H_a W₀
  let u : L := -(a₁ / a₂) * (z₁ / z₂)
  have hu0 : u ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero ha₁ ha₂)) (div_ne_zero hz₁.1 hz₂.1)
  have h1_sub_u : 1 - u = -(a₃ / a₂) * (z₃ / z₂) := by
    have hsum : a₁ * z₁ + a₃ * z₃ = -(a₂ * z₂) := by
      calc
        a₁ * z₁ + a₃ * z₃ = (a₁ * z₁ + a₂ * z₂ + a₃ * z₃) - a₂ * z₂ := by ring
        _ = 0 - a₂ * z₂ := by rw [hrel]
        _ = -(a₂ * z₂) := zero_sub _
    dsimp only [u]
    field_simp [ha₂, hz₂.1]
    linear_combination hsum
  have h1u_ne : 1 - u ≠ 0 := by
    rw [h1_sub_u]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero ha₃ ha₂)) (div_ne_zero hz₃.1 hz₂.1)
  have hu1_ne : u ≠ 1 := fun h => h1u_ne (by rw [h, sub_self])
  let S₁ := sUnitSupport a₁ ha₁
  let S₂ := sUnitSupport a₂ ha₂
  let S₃ := sUnitSupport a₃ ha₃
  let S_tot := S ∪ (S₁ ∪ (S₂ ∪ S₃))
  have hsub_S : S ⊆ S_tot := Finset.subset_union_left
  have hsub_1 : S₁ ⊆ S_tot := Finset.subset_union_left.trans Finset.subset_union_right
  have hsub_2 : S₂ ⊆ S_tot :=
    (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right
  have hsub_3 : S₃ ⊆ S_tot :=
    (Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_right
  have hu_unit : IsSUnit S_tot u :=
    ((((isSUnit_sUnitSupport ha₁).mono hsub_1).div ((isSUnit_sUnitSupport ha₂).mono hsub_2)).neg).mul
      ((hz₁.mono hsub_S).div (hz₂.mono hsub_S))
  have h1u_unit : IsSUnit S_tot (1 - u) := by
    rw [h1_sub_u]
    exact ((((isSUnit_sUnitSupport ha₃).mono hsub_3).div
      ((isSUnit_sUnitSupport ha₂).mono hsub_2)).neg).mul ((hz₃.mono hsub_S).div (hz₂.mono hsub_S))
  have hrad_u : logarithmicRadical u ≤ 1 * siegelLogConductor S + (8 + 4 * H_a) := by
    have h1 := logarithmicRadical_le_siegelLogConductor hu0 hu1_ne hu_unit h1u_unit
    have hc1 := siegelLogConductor_union_le S (S₁ ∪ (S₂ ∪ S₃))
    have hc2 := siegelLogConductor_union_le S₁ (S₂ ∪ S₃)
    have hc3 := siegelLogConductor_union_le S₂ S₃
    have hb1 := siegelLogConductor_sUnitSupport_le ha₁
    have hb2 := siegelLogConductor_sUnitSupport_le ha₂
    have hb3 := siegelLogConductor_sUnitSupport_le ha₃
    dsimp only [H_a]
    linarith [absoluteLogHeight_nonneg a₁, absoluteLogHeight_nonneg a₂,
      absoluteLogHeight_nonneg a₃]
  have hHa_nn : 0 ≤ H_a := by
    dsimp only [H_a]
    linarith [absoluteLogHeight_nonneg a₁, absoluteLogHeight_nonneg a₂,
      absoluteLogHeight_nonneg a₃]
  have hpsi_u :
      subexpPsi (max (logarithmicRadical u) 16) ≤
        ((10 + 4 * H_a) * (2 * (10 + 4 * H_a) + 1)) * subexpPsi W₀ := by
    have haff := subexpPsi_affine_le (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : 0 ≤ 8 + 4 * H_a) hrad_u
    have hsum_eq : (1 : ℝ) + (8 + 4 * H_a) + 1 = 10 + 4 * H_a := by ring
    rwa [hsum_eq] at haff
  have habc := uniform_number_field_abc_discriminant_polynomial d_max hdeg hu0 hu1_ne
  change absoluteLogHeight u ≤
    |(NumberField.discr L : ℝ)| ^ (C / (Module.finrank ℚ L : ℝ)) *
      Real.exp (C * subexpPsi (max (logarithmicRadical u) 16)) at habc
  have hC_pos : 0 < C := uniformAbcConst_pos d_max
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr L : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr L| := Int.one_le_abs (NumberField.discr_ne_zero L)
    rw [← Int.cast_abs]; exact_mod_cast h1
  have hpow_nn : 0 ≤ |(NumberField.discr L : ℝ)| ^ (C / (Module.finrank ℚ L : ℝ)) :=
    Real.rpow_nonneg (zero_le_one.trans hdiscr_ge1) _
  have hu_le :
      absoluteLogHeight u ≤
        |(NumberField.discr L : ℝ)| ^ (C / (Module.finrank ℚ L : ℝ)) *
          Real.exp (C * ((10 + 4 * H_a) * (2 * (10 + 4 * H_a) + 1)) * subexpPsi W₀) := by
    refine habc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hpow_nn)
    have hm := mul_le_mul_of_nonneg_left hpsi_u hC_pos.le
    linarith
  have hz_eq : z₁ / z₂ = -(a₂ / a₁) * u := by
    dsimp only [u]
    field_simp [ha₁, ha₂, hz₂.1]
  have hcoef_le : absoluteLogHeight (-(a₂ / a₁)) ≤ 2 + 2 * H_a := by
    rw [absoluteLogHeight_neg]
    have hd := absoluteLogHeight_div_le a₂ a₁
    dsimp only [H_a]
    linarith [absoluteLogHeight_nonneg a₁, absoluteLogHeight_nonneg a₂,
      absoluteLogHeight_nonneg a₃]
  calc
    absoluteLogHeight (z₁ / z₂) = absoluteLogHeight (-(a₂ / a₁) * u) := by rw [hz_eq]
    _ ≤ absoluteLogHeight (-(a₂ / a₁)) + absoluteLogHeight u := absoluteLogHeight_mul_le _ _
    _ ≤ 2 + 2 * H_a +
          |(NumberField.discr L : ℝ)| ^ (C / (Module.finrank ℚ L : ℝ)) *
            Real.exp (C * ((10 + 4 * H_a) * (2 * (10 + 4 * H_a) + 1)) * subexpPsi W₀) :=
      add_le_add hcoef_le hu_le

/-- Segre-projection inequality bounding the projective logarithmic height of an `m`-tuple by the
sum of the coordinate logarithmic heights `Height.logHeight₁ (y u)`. -/
lemma logHeight_tuple_le_sum_logHeight₁ {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
    {m : ℕ} (y : Fin m → K) :
    Height.logHeight y ≤ ∑ u : Fin m, Height.logHeight₁ (y u) := by
  let f : Fin m → Fin 2 → K := fun i => ![y i, 1]
  have hf_ne : ∀ i : Fin m, f i ≠ 0 := by
    intro i h0
    have h1 : f i 1 = 0 := congrFun h0 1
    simp [f] at h1
  let g : Fin m → (Fin m → Fin 2) := fun u i => if i = u then 0 else 1
  have hcomp : ((fun I : Fin m → Fin 2 => ∏ i : Fin m, f i (I i)) ∘ g) = y := by
    ext u
    simp only [Function.comp_apply]
    rw [Finset.prod_eq_single u]
    · simp [f, g]
    · intro i _ hiu
      simp [f, g, hiu]
    · intro hu; exact False.elim (hu (Finset.mem_univ u))
  calc
    Height.logHeight y
        = Height.logHeight ((fun I : Fin m → Fin 2 => ∏ i : Fin m, f i (I i)) ∘ g) := by
          rw [hcomp]
    _ ≤ Height.logHeight (fun I : Fin m → Fin 2 => ∏ i : Fin m, f i (I i)) :=
          Height.logHeight_comp_le g _
    _ = ∑ i : Fin m, Height.logHeight (f i) := Height.logHeight_fun_prod_eq hf_ne
    _ = ∑ i : Fin m, Height.logHeight₁ (y i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [f]
          exact (Height.logHeight₁_eq_logHeight (y i)).symm

/-- **Extension-Normalized Projective Tuple Height Bound from Scaled Coordinate Bounds**:
If `x : Fin m → K` and `z₀ ∈ L \ {0}` (`K ⊆ L`) satisfy `absoluteLogHeight (x_L u / z₀) ≤ B` for
every `u : Fin m` (with `0 ≤ B`), then the normalized projective height
`Height.logHeight x / [K : ℚ]` is at most `4 * [L : ℚ] * m * B`. -/
lemma projective_logHeight_le_of_scaled_bounds
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {m : ℕ} (x : Fin m → K) {z₀ : L} (hz₀ : z₀ ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (hcoord : ∀ u : Fin m, absoluteLogHeight (algebraMap K L (x u) / z₀) ≤ B) :
    Height.logHeight x / (Module.finrank ℚ K : ℝ) ≤
      4 * (Module.finrank ℚ L : ℝ) * (m : ℝ) * B := by
  by_cases hx0 : x = 0
  · rw [hx0, Height.logHeight_zero, zero_div]
    positivity
  · obtain ⟨v, hxv⟩ : ∃ v : Fin m, x v ≠ 0 := Function.ne_iff.mp hx0
    have hnK_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := finrank_rat_cast_pos K
    have hnL_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := finrank_rat_cast_pos L
    have hsmul : Height.logHeight ((x v)⁻¹ • x) = Height.logHeight x :=
      Height.logHeight_smul_eq_logHeight x (inv_ne_zero hxv)
    have hle_sum :
        Height.logHeight x / (Module.finrank ℚ K : ℝ) ≤
          ∑ u : Fin m, absoluteLogHeight (x u / x v) := by
      rw [← hsmul]
      have h1 := logHeight_tuple_le_sum_logHeight₁ ((x v)⁻¹ • x)
      have hdiv := div_le_div_of_nonneg_right h1 hnK_pos.le
      refine hdiv.trans (le_of_eq ?_)
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, absoluteLogHeight]
    have hterm : ∀ u : Fin m,
        absoluteLogHeight (x u / x v) ≤ 4 * (Module.finrank ℚ L : ℝ) * B := by
      intro u
      have hbc := absoluteLogHeight_le_baseChange (L := L) (x u / x v)
      have hmap_eq :
          algebraMap K L (x u / x v) =
            (algebraMap K L (x u) / z₀) / (algebraMap K L (x v) / z₀) := by
        rw [map_div₀, div_div_div_cancel_right₀ hz₀]
      rw [hmap_eq] at hbc
      have hdiv_L :=
        absoluteLogHeight_div_le (algebraMap K L (x u) / z₀) (algebraMap K L (x v) / z₀)
      have h2B :
          absoluteLogHeight ((algebraMap K L (x u) / z₀) / (algebraMap K L (x v) / z₀)) ≤
            2 * B := by
        linarith [hcoord u, hcoord v]
      have hmul := mul_le_mul_of_nonneg_left h2B (show 0 ≤ 2 * (Module.finrank ℚ L : ℝ) by positivity)
      linarith
    calc
      Height.logHeight x / (Module.finrank ℚ K : ℝ)
          ≤ ∑ u : Fin m, absoluteLogHeight (x u / x v) := hle_sum
      _ ≤ ∑ _u : Fin m, (4 * (Module.finrank ℚ L : ℝ) * B) :=
            Finset.sum_le_sum fun u _ => hterm u
      _ = 4 * (Module.finrank ℚ L : ℝ) * (m : ℝ) * B := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring

/-! ## Section 2: Győry's `(𝒢, ℋ)`-Triangle-Bridge Hyperplane-Arrangement Systems -/

/-- **Triangle Adjacency `𝒢(ℒ)` (Győry 1978 / 2019 `arXiv:1901.11289v1`, §3)**:
Two linear forms `ℒ i` and `ℒ j` are adjacent in the triangle graph `𝒢(ℒ)` if there exist an index
`c : Fin n` and nonzero scalars `a₁, a₂, a₃ ∈ L \ {0}` such that `a₁ ℒ i + a₂ ℒ j + a₃ ℒ c = 0`.
Unlike Győry's presentation, we do not additionally require `ℒ i` and `ℒ j` to be `L`-linearly
independent: proportional nonzero forms have constant ratio and satisfy the same three-term
identity, making this hypothesis slightly weaker without affecting ratio bounds. -/
def TriangleAdj {L : Type*} [Field L] {m n : ℕ}
    (ℒ : Fin n → Fin m → L) (i j : Fin n) : Prop :=
  ∃ (c : Fin n) (a₁ a₂ a₃ : L),
    a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₃ ≠ 0 ∧
      ∀ u : Fin m, a₁ * ℒ i u + a₂ * ℒ j u + a₃ * ℒ c u = 0

/-- The `L`-linear subspace spanned by the `TriangleAdj`-connected component of `i : Fin n`. -/
noncomputable def triangleComponentSpan {L : Type*} [Field L] {m n : ℕ}
    (ℒ : Fin n → Fin m → L) (i : Fin n) : Submodule L (Fin m → L) :=
  Submodule.span L
    (ℒ '' ({i' : Fin n | Relation.ReflTransGen (TriangleAdj ℒ) i i'} : Set (Fin n)))

/-- **Component-Bridge Adjacency `ℋ(ℒ_{0,1}, …, ℒ_{0,k})` (Győry 2019 `arXiv:1901.11289v1`, §3)**:
Two indices `i, j : Fin n` are linked across the finite bridge set `ℬ` if some bridge linear form
`b ∈ ℬ` lies simultaneously in the `L`-linear span of `i`'s triangle component and in the
`L`-linear span of `j`'s triangle component. -/
def BridgeAdj {L : Type*} [Field L] {m n : ℕ}
    (ℒ : Fin n → Fin m → L) (ℬ : Finset (Fin m → L)) (i j : Fin n) : Prop :=
  ∃ b ∈ ℬ, b ∈ triangleComponentSpan ℒ i ∧ b ∈ triangleComponentSpan ℒ j

/-- **Győry `(𝒢, ℋ)`-Connectivity and Full Dual Rank (Conditions `(i)` and `(ii)` of
Győry 2019 `arXiv:1901.11289v1`, Theorem 3)**:
`ℒ : Fin n → Fin m → L` is nonempty, spans `(Fin m → L)` over `L` (rank `m`), and has every pair of
factors `i, j : Fin n` connected by a chain of `TriangleAdj` and `BridgeAdj` steps. When `ℬ = ∅`,
`BridgeAdj ℒ ∅` is empty and this reduces verbatim to single-component triangular connectivity
`𝒢(ℒ)` with no bridge non-vanishing side condition. -/
structure IsGyoryConnected {L : Type*} [Field L] {m n : ℕ}
    (ℒ : Fin n → Fin m → L) (ℬ : Finset (Fin m → L)) : Prop where
  nonempty_factors : Nonempty (Fin n)
  span_eq_top : Submodule.span L (Set.range ℒ) = ⊤
  connected :
    ∀ i j : Fin n,
      Relation.ReflTransGen (fun a b => TriangleAdj ℒ a b ∨ BridgeAdj ℒ ℬ a b) i j

lemma mem_triangleComponentSpan_exists_sum {L : Type*} [Field L] {m n : ℕ}
    (ℒ : Fin n → Fin m → L) (i : Fin n) {b : Fin m → L}
    (hb : b ∈ triangleComponentSpan ℒ i) :
    ∃ α : Fin n → L,
      (∀ i' : Fin n, ¬ Relation.ReflTransGen (TriangleAdj ℒ) i i' → α i' = 0) ∧
        b = ∑ i' : Fin n, α i' • ℒ i' := by
  classical
  let P : Finset (Fin n) :=
    Finset.univ.filter (fun i' : Fin n => Relation.ReflTransGen (TriangleAdj ℒ) i i')
  have himg :
      (ℒ '' ({i' : Fin n | Relation.ReflTransGen (TriangleAdj ℒ) i i'} : Set (Fin n))) =
        ↑(P.image ℒ) := by
    ext ℓ
    simp only [P, Set.mem_image, Set.mem_ofPred_eq, Finset.coe_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]
  unfold triangleComponentSpan at hb
  rw [himg] at hb
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
  · intro ℓ hℓ
    rw [Finset.mem_coe, Finset.mem_image] at hℓ
    rcases hℓ with ⟨j₀, hj₀P, rfl⟩
    have hj₀ : Relation.ReflTransGen (TriangleAdj ℒ) i j₀ := (Finset.mem_filter.mp hj₀P).2
    refine ⟨fun i' => if i' = j₀ then 1 else 0, ?_, ?_⟩
    · intro i' hnot
      have hne : i' ≠ j₀ := fun h => hnot (h ▸ hj₀)
      simp [hne]
    · simp [Finset.sum_ite_eq']
  · refine ⟨0, fun _ _ => rfl, ?_⟩
    simp
  · rintro x y _ _ ⟨α, hα0, rfl⟩ ⟨β, hβ0, rfl⟩
    refine ⟨α + β, fun i' hnot => by simp [hα0 i' hnot, hβ0 i' hnot], ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · rintro c x _ ⟨α, hα0, rfl⟩
    refine ⟨c • α, fun i' hnot => by simp [hα0 i' hnot], ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]

lemma span_range_eq_top_exists_invCoeff {L : Type*} [Field L] {m n : ℕ}
    {ℒ : Fin n → Fin m → L} (hspan : Submodule.span L (Set.range ℒ) = ⊤) :
    ∃ invCoeff : Fin m → Fin n → L,
      ∀ (u : Fin m) (x : Fin m → L),
        x u = ∑ i : Fin n, invCoeff u i * evalLinearForm (ℒ i) x := by
  classical
  have hsingle : ∀ u : Fin m,
      ∃ coeff : Fin n → L, Pi.single u (1 : L) = ∑ i : Fin n, coeff i • ℒ i := by
    intro u
    have hmem : (Pi.single u (1 : L) : Fin m → L) ∈ Submodule.span L (Set.range ℒ) := by
      rw [hspan]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨j₀, rfl⟩
      refine ⟨fun i => if i = j₀ then 1 else 0, ?_⟩
      simp [Finset.sum_ite_eq']
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨α, rfl⟩ ⟨β, rfl⟩
      refine ⟨α + β, ?_⟩
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    · rintro c x _ ⟨α, rfl⟩
      refine ⟨c • α, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
  choose invCoeff hinv using hsingle
  refine ⟨invCoeff, fun u x => ?_⟩
  have heval := congrArg (fun ℓ => evalLinearForm ℓ x) (hinv u)
  rw [evalLinearForm_finset_sum] at heval
  have hlhs : evalLinearForm (Pi.single u (1 : L)) x = x u := by
    unfold evalLinearForm
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; simp [Pi.single_eq_of_ne hvu]
    · intro hu; exact False.elim (hu (Finset.mem_univ u))
  rw [hlhs] at heval
  refine heval.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalLinearForm_smul]

lemma triangleAdj_step_ratio_bound
    {L : Type*} [Field L] [NumberField L] {m n : ℕ}
    (ℒ : Fin n → Fin m → L) {i j : Fin n} (hij : TriangleAdj ℒ i j) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S_L : Finset (FinitePlace L)) (x : Fin m → L),
        (∀ r : Fin n, IsSUnit S_L (evalLinearForm (ℒ r) x)) →
        let W₀ := max (siegelLogConductor S_L) 16
        absoluteLogHeight (evalLinearForm (ℒ i) x / evalLinearForm (ℒ j) x) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  rcases hij with ⟨c, a₁, a₂, a₃, ha₁, ha₂, ha₃, hrel_u⟩
  let d_L : ℕ := Module.finrank ℚ L
  let C_L : ℝ := uniformAbcConst d_L
  have hCL_pos : 0 < C_L := uniformAbcConst_pos d_L
  let H_a : ℝ := absoluteLogHeight a₁ + absoluteLogHeight a₂ + absoluteLogHeight a₃
  have hHa_nn : 0 ≤ H_a := by
    dsimp only [H_a]
    linarith [absoluteLogHeight_nonneg a₁, absoluteLogHeight_nonneg a₂,
      absoluteLogHeight_nonneg a₃]
  have hnL_pos : (0 : ℝ) < (d_L : ℝ) := finrank_rat_cast_pos L
  have hdiscr_ge1 : (1 : ℝ) ≤ |(NumberField.discr L : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |NumberField.discr L| := Int.one_le_abs (NumberField.discr_ne_zero L)
    rw [← Int.cast_abs]; exact_mod_cast h1
  let D_fac : ℝ := |(NumberField.discr L : ℝ)| ^ (C_L / (d_L : ℝ))
  have hDfac_pos : 0 < D_fac := Real.rpow_pos_of_pos (zero_lt_one.trans_le hdiscr_ge1) _
  let C₀ : ℝ := 2 + 2 * H_a + D_fac
  let C₁ : ℝ := C_L * ((10 + 4 * H_a) * (2 * (10 + 4 * H_a) + 1))
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; linarith
  have hC₁_pos : 0 < C₁ := by
    dsimp only [C₁]
    have h10 : 0 < (10 + 4 * H_a) * (2 * (10 + 4 * H_a) + 1) := by nlinarith only [hHa_nn]
    exact mul_pos hCL_pos h10
  refine ⟨C₀, C₁, hC₀_pos, hC₁_pos, fun S_L x hz_unit => ?_⟩
  intro W₀
  have hrel_x :
      a₁ * evalLinearForm (ℒ i) x + a₂ * evalLinearForm (ℒ j) x +
        a₃ * evalLinearForm (ℒ c) x = 0 := by
    unfold evalLinearForm
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun u _ => ?_
    calc
      a₁ * (ℒ i u * x u) + a₂ * (ℒ j u * x u) + a₃ * (ℒ c u * x u)
          = (a₁ * ℒ i u + a₂ * ℒ j u + a₃ * ℒ c u) * x u := by ring
      _ = 0 * x u := by rw [hrel_u u]
      _ = 0 := zero_mul _
  have hstep :=
    sUnit_3_term_ratio_field_uniform_bound d_L (le_refl d_L) ha₁ ha₂ ha₃ S_L
      (hz_unit i) (hz_unit j) (hz_unit c) hrel_x
  dsimp only at hstep
  have hpsi_ge2 : 2 ≤ subexpPsi W₀ := subexpPsi_ge_2 (le_max_right _ _)
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (C₁ * subexpPsi W₀) :=
    Real.one_le_exp (mul_nonneg hC₁_pos.le ( by linarith ))
  have hsum_nn : 0 ≤ 2 + 2 * H_a := by linarith
  calc
    absoluteLogHeight (evalLinearForm (ℒ i) x / evalLinearForm (ℒ j) x)
        ≤ (2 + 2 * H_a) + D_fac * Real.exp (C₁ * subexpPsi W₀) := hstep
    _ ≤ (2 + 2 * H_a) * Real.exp (C₁ * subexpPsi W₀) +
          D_fac * Real.exp (C₁ * subexpPsi W₀) := by
          gcongr
          exact le_mul_of_one_le_right hsum_nn hexp_ge1
    _ = C₀ * Real.exp (C₁ * subexpPsi W₀) := by dsimp only [C₀]; ring

lemma triangleAdj_path_ratio_bound
    {L : Type*} [Field L] [NumberField L] {m n : ℕ}
    (ℒ : Fin n → Fin m → L) {i j : Fin n}
    (hij : Relation.ReflTransGen (TriangleAdj ℒ) i j) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S_L : Finset (FinitePlace L)) (x : Fin m → L),
        (∀ r : Fin n, IsSUnit S_L (evalLinearForm (ℒ r) x)) →
        let W₀ := max (siegelLogConductor S_L) 16
        absoluteLogHeight (evalLinearForm (ℒ i) x / evalLinearForm (ℒ j) x) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  induction hij with
  | refl =>
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun S_L x hz_unit => ?_⟩
    intro W₀
    rw [div_self (hz_unit i).1, absoluteLogHeight_one]
    positivity
  | @tail p q _ hpq ih =>
    rcases ih with ⟨C₀, C₁, hC₀, hC₁, hbound₁⟩
    rcases triangleAdj_step_ratio_bound ℒ hpq with ⟨C₀', C₁', hC₀', hC₁', hbound₂⟩
    refine ⟨C₀ + C₀', max C₁ C₁', add_pos hC₀ hC₀', lt_max_of_lt_left hC₁,
      fun S_L x hz_unit => ?_⟩
    intro W₀
    have hpsi_nn : 0 ≤ subexpPsi W₀ :=
      zero_le_two.trans (subexpPsi_ge_2 (le_max_right _ _))
    have hmul_eq :
        evalLinearForm (ℒ i) x / evalLinearForm (ℒ q) x =
          (evalLinearForm (ℒ i) x / evalLinearForm (ℒ p) x) *
            (evalLinearForm (ℒ p) x / evalLinearForm (ℒ q) x) := by
      rw [div_mul_div_cancel₀ (hz_unit p).1]
    have h1 := hbound₁ S_L x hz_unit
    have h2 := hbound₂ S_L x hz_unit
    have he1 :
        Real.exp (C₁ * subexpPsi W₀) ≤ Real.exp (max C₁ C₁' * subexpPsi W₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hpsi_nn)
    have he2 :
        Real.exp (C₁' * subexpPsi W₀) ≤ Real.exp (max C₁ C₁' * subexpPsi W₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hpsi_nn)
    calc
      absoluteLogHeight (evalLinearForm (ℒ i) x / evalLinearForm (ℒ q) x)
          ≤ absoluteLogHeight (evalLinearForm (ℒ i) x / evalLinearForm (ℒ p) x) +
              absoluteLogHeight (evalLinearForm (ℒ p) x / evalLinearForm (ℒ q) x) := by
            rw [hmul_eq]; exact absoluteLogHeight_mul_le _ _
      _ ≤ C₀ * Real.exp (C₁ * subexpPsi W₀) + C₀' * Real.exp (C₁' * subexpPsi W₀) :=
            add_le_add h1 h2
      _ ≤ C₀ * Real.exp (max C₁ C₁' * subexpPsi W₀) +
            C₀' * Real.exp (max C₁ C₁' * subexpPsi W₀) :=
            add_le_add (mul_le_mul_of_nonneg_left he1 hC₀.le)
              (mul_le_mul_of_nonneg_left he2 hC₀'.le)
      _ = (C₀ + C₀') * Real.exp (max C₁ C₁' * subexpPsi W₀) := by ring

lemma triangleAdj_all_pairs_ratio_bound
    {L : Type*} [Field L] [NumberField L] {m n : ℕ}
    (ℒ : Fin n → Fin m → L) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (i j : Fin n),
        Relation.ReflTransGen (TriangleAdj ℒ) i j →
        ∀ (S_L : Finset (FinitePlace L)) (x : Fin m → L),
          (∀ r : Fin n, IsSUnit S_L (evalLinearForm (ℒ r) x)) →
          let W₀ := max (siegelLogConductor S_L) 16
          absoluteLogHeight (evalLinearForm (ℒ i) x / evalLinearForm (ℒ j) x) ≤
            C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  classical
  let pairBound (p : Fin n × Fin n) : ℝ × ℝ :=
    if h : Relation.ReflTransGen (TriangleAdj ℒ) p.1 p.2 then
      ((triangleAdj_path_ratio_bound ℒ h).choose,
       (triangleAdj_path_ratio_bound ℒ h).choose_spec.choose)
    else (0, 0)
  have hpair_nn : ∀ p : Fin n × Fin n, 0 ≤ (pairBound p).1 ∧ 0 ≤ (pairBound p).2 := by
    intro p
    dsimp only [pairBound]
    split_ifs with h
    · exact ⟨(triangleAdj_path_ratio_bound ℒ h).choose_spec.choose_spec.1.le,
             (triangleAdj_path_ratio_bound ℒ h).choose_spec.choose_spec.2.1.le⟩
    · exact ⟨le_rfl, le_rfl⟩
  let C₀ : ℝ := 1 + ∑ p : Fin n × Fin n, (pairBound p).1
  let C₁ : ℝ := 1 + ∑ p : Fin n × Fin n, (pairBound p).2
  have hC₀_pos : 0 < C₀ :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun p _ => (hpair_nn p).1)
  have hC₁_pos : 0 < C₁ :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun p _ => (hpair_nn p).2)
  refine ⟨C₀, C₁, hC₀_pos, hC₁_pos, fun i j hij S_L x hz_unit => ?_⟩
  intro W₀
  let c₀_ij := (triangleAdj_path_ratio_bound ℒ hij).choose
  let c₁_ij := (triangleAdj_path_ratio_bound ℒ hij).choose_spec.choose
  have hspec := (triangleAdj_path_ratio_bound ℒ hij).choose_spec.choose_spec
  have hc₀_le : c₀_ij ≤ C₀ := by
    have hmem : (i, j) ∈ (Finset.univ : Finset (Fin n × Fin n)) := Finset.mem_univ _
    have hle_sum : (pairBound (i, j)).1 ≤ ∑ p : Fin n × Fin n, (pairBound p).1 :=
      Finset.single_le_sum (fun p _ => (hpair_nn p).1) hmem
    have heq : (pairBound (i, j)).1 = c₀_ij := by
      simp only [pairBound, hij, ↓reduceDIte, c₀_ij]
    dsimp only [C₀]; linarith
  have hc₁_le : c₁_ij ≤ C₁ := by
    have hmem : (i, j) ∈ (Finset.univ : Finset (Fin n × Fin n)) := Finset.mem_univ _
    have hle_sum : (pairBound (i, j)).2 ≤ ∑ p : Fin n × Fin n, (pairBound p).2 :=
      Finset.single_le_sum (fun p _ => (hpair_nn p).2) hmem
    have heq : (pairBound (i, j)).2 = c₁_ij := by
      simp only [pairBound, hij, ↓reduceDIte, c₁_ij]
    dsimp only [C₁]; linarith
  have hpsi_nn : 0 ≤ subexpPsi W₀ :=
    zero_le_two.trans (subexpPsi_ge_2 (le_max_right _ _))
  calc
    absoluteLogHeight (evalLinearForm (ℒ i) x / evalLinearForm (ℒ j) x)
        ≤ c₀_ij * Real.exp (c₁_ij * subexpPsi W₀) := hspec.2.2 S_L x hz_unit
    _ ≤ C₀ * Real.exp (C₁ * subexpPsi W₀) :=
          mul_le_mul hc₀_le
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc₁_le hpsi_nn))
            (Real.exp_pos _).le hC₀_pos.le

lemma bridgeAdj_step_ratio_bound
    {L : Type*} [Field L] [NumberField L] {m n : ℕ}
    (ℒ : Fin n → Fin m → L) (ℬ : Finset (Fin m → L))
    {i j : Fin n} (hij : BridgeAdj ℒ ℬ i j) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S_L : Finset (FinitePlace L)) (x : Fin m → L),
        (∀ r : Fin n, IsSUnit S_L (evalLinearForm (ℒ r) x)) →
        (∀ b ∈ ℬ, evalLinearForm b x ≠ 0) →
        let W₀ := max (siegelLogConductor S_L) 16
        absoluteLogHeight (evalLinearForm (ℒ i) x / evalLinearForm (ℒ j) x) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  rcases hij with ⟨b, hb_mem, hbi, hbj⟩
  obtain ⟨α, hα0, hbi_eq⟩ := mem_triangleComponentSpan_exists_sum ℒ i hbi
  obtain ⟨β, hβ0, hbj_eq⟩ := mem_triangleComponentSpan_exists_sum ℒ j hbj
  obtain ⟨C₀_tri, C₁_tri, hC₀_tri, hC₁_tri, htri_all⟩ := triangleAdj_all_pairs_ratio_bound ℒ
  let H_αβ : ℝ :=
    2 * Real.log (n : ℝ) +
      (∑ i' : Fin n, absoluteLogHeight (α i')) +
      (∑ j' : Fin n, absoluteLogHeight (β j'))
  have hHαβ_nn : 0 ≤ H_αβ := by
    dsimp only [H_αβ]
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact Real.log_nonneg (by exact_mod_cast hn)
    have h1 : 0 ≤ ∑ i' : Fin n, absoluteLogHeight (α i') :=
      Finset.sum_nonneg fun i' _ => absoluteLogHeight_nonneg _
    have h2 : 0 ≤ ∑ j' : Fin n, absoluteLogHeight (β j') :=
      Finset.sum_nonneg fun j' _ => absoluteLogHeight_nonneg _
    linarith
  let C₀ : ℝ := 1 + H_αβ + 2 * (n : ℝ) * C₀_tri
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]
    have h3 : 0 ≤ 2 * (n : ℝ) * C₀_tri := by positivity
    linarith
  refine ⟨C₀, C₁_tri, hC₀_pos, hC₁_tri, fun S_L x hz_unit hb_ne => ?_⟩
  intro W₀
  have hbx_ne : evalLinearForm b x ≠ 0 := hb_ne b hb_mem
  have hzi_ne : evalLinearForm (ℒ i) x ≠ 0 := (hz_unit i).1
  have hzj_ne : evalLinearForm (ℒ j) x ≠ 0 := (hz_unit j).1
  let A_val : L := ∑ i' : Fin n, α i' * (evalLinearForm (ℒ i') x / evalLinearForm (ℒ i) x)
  let B_val : L := ∑ j' : Fin n, β j' * (evalLinearForm (ℒ j') x / evalLinearForm (ℒ j) x)
  have hA_mul : evalLinearForm (ℒ i) x * A_val = evalLinearForm b x := by
    dsimp only [A_val]
    rw [Finset.mul_sum, hbi_eq, evalLinearForm_finset_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [evalLinearForm_smul]
    field_simp [hzi_ne]
  have hB_mul : evalLinearForm (ℒ j) x * B_val = evalLinearForm b x := by
    dsimp only [B_val]
    rw [Finset.mul_sum, hbj_eq, evalLinearForm_finset_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [evalLinearForm_smul]
    field_simp [hzj_ne]
  have hA_ne : A_val ≠ 0 := fun h0 => hbx_ne (by rw [← hA_mul, h0, mul_zero])
  have hB_ne : B_val ≠ 0 := fun h0 => hbx_ne (by rw [← hB_mul, h0, mul_zero])
  have hrat_eq : evalLinearForm (ℒ i) x / evalLinearForm (ℒ j) x = B_val / A_val := by
    rw [div_eq_div_iff hzj_ne hA_ne]
    exact hA_mul.trans (hB_mul.symm.trans (mul_comm _ _))
  let E_tri : ℝ := C₀_tri * Real.exp (C₁_tri * subexpPsi W₀)
  have hE_pos : 0 < E_tri := mul_pos hC₀_tri (Real.exp_pos _)
  have hA_term : ∀ i' : Fin n,
      absoluteLogHeight (α i' * (evalLinearForm (ℒ i') x / evalLinearForm (ℒ i) x)) ≤
        absoluteLogHeight (α i') + E_tri := by
    intro i'
    by_cases hconn_i : Relation.ReflTransGen (TriangleAdj ℒ) i i'
    · have hinv :
          evalLinearForm (ℒ i') x / evalLinearForm (ℒ i) x =
            (evalLinearForm (ℒ i) x / evalLinearForm (ℒ i') x)⁻¹ := (inv_div _ _).symm
      have hle_i :
          absoluteLogHeight (evalLinearForm (ℒ i') x / evalLinearForm (ℒ i) x) ≤ E_tri := by
        rw [hinv, absoluteLogHeight_inv]
        exact htri_all i i' hconn_i S_L x hz_unit
      have hm := absoluteLogHeight_mul_le (α i') (evalLinearForm (ℒ i') x / evalLinearForm (ℒ i) x)
      linarith
    · rw [hα0 i' hconn_i, zero_mul, absoluteLogHeight_zero]
      linarith [hE_pos.le]
  have hB_term : ∀ j' : Fin n,
      absoluteLogHeight (β j' * (evalLinearForm (ℒ j') x / evalLinearForm (ℒ j) x)) ≤
        absoluteLogHeight (β j') + E_tri := by
    intro j'
    by_cases hconn_j : Relation.ReflTransGen (TriangleAdj ℒ) j j'
    · have hinv :
          evalLinearForm (ℒ j') x / evalLinearForm (ℒ j) x =
            (evalLinearForm (ℒ j) x / evalLinearForm (ℒ j') x)⁻¹ := (inv_div _ _).symm
      have hle_j :
          absoluteLogHeight (evalLinearForm (ℒ j') x / evalLinearForm (ℒ j) x) ≤ E_tri := by
        rw [hinv, absoluteLogHeight_inv]
        exact htri_all j j' hconn_j S_L x hz_unit
      have hm := absoluteLogHeight_mul_le (β j') (evalLinearForm (ℒ j') x / evalLinearForm (ℒ j) x)
      linarith
    · rw [hβ0 j' hconn_j, zero_mul, absoluteLogHeight_zero]
      linarith [hE_pos.le]
  have hA_le :
      absoluteLogHeight A_val ≤
        Real.log (n : ℝ) + (∑ i' : Fin n, absoluteLogHeight (α i')) + (n : ℝ) * E_tri := by
    have hs := absoluteLogHeight_finset_sum_le (Finset.univ : Finset (Fin n))
      (fun i' => α i' * (evalLinearForm (ℒ i') x / evalLinearForm (ℒ i) x))
    simp only [Finset.card_univ, Fintype.card_fin] at hs
    have hsum_le :
        (∑ i' : Fin n,
          absoluteLogHeight (α i' * (evalLinearForm (ℒ i') x / evalLinearForm (ℒ i) x))) ≤
        (∑ i' : Fin n, absoluteLogHeight (α i')) + (n : ℝ) * E_tri := by
      calc
        (∑ i' : Fin n,
          absoluteLogHeight (α i' * (evalLinearForm (ℒ i') x / evalLinearForm (ℒ i) x)))
            ≤ ∑ i' : Fin n, (absoluteLogHeight (α i') + E_tri) :=
              Finset.sum_le_sum fun i' _ => hA_term i'
        _ = (∑ i' : Fin n, absoluteLogHeight (α i')) + (n : ℝ) * E_tri := by
              rw [Finset.sum_add_distrib]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hB_le :
      absoluteLogHeight B_val ≤
        Real.log (n : ℝ) + (∑ j' : Fin n, absoluteLogHeight (β j')) + (n : ℝ) * E_tri := by
    have hs := absoluteLogHeight_finset_sum_le (Finset.univ : Finset (Fin n))
      (fun j' => β j' * (evalLinearForm (ℒ j') x / evalLinearForm (ℒ j) x))
    simp only [Finset.card_univ, Fintype.card_fin] at hs
    have hsum_le :
        (∑ j' : Fin n,
          absoluteLogHeight (β j' * (evalLinearForm (ℒ j') x / evalLinearForm (ℒ j) x))) ≤
        (∑ j' : Fin n, absoluteLogHeight (β j')) + (n : ℝ) * E_tri := by
      calc
        (∑ j' : Fin n,
          absoluteLogHeight (β j' * (evalLinearForm (ℒ j') x / evalLinearForm (ℒ j) x)))
            ≤ ∑ j' : Fin n, (absoluteLogHeight (β j') + E_tri) :=
              Finset.sum_le_sum fun j' _ => hB_term j'
        _ = (∑ j' : Fin n, absoluteLogHeight (β j')) + (n : ℝ) * E_tri := by
              rw [Finset.sum_add_distrib]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hpsi_ge2 : 2 ≤ subexpPsi W₀ := subexpPsi_ge_2 (le_max_right _ _)
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (C₁_tri * subexpPsi W₀) :=
    Real.one_le_exp (mul_nonneg hC₁_tri.le (zero_le_two.trans hpsi_ge2))
  have hdiv_BA := absoluteLogHeight_div_le B_val A_val
  rw [hrat_eq]
  have htot :
      absoluteLogHeight (B_val / A_val) ≤ H_αβ + 2 * (n : ℝ) * E_tri := by
    dsimp only [H_αβ]
    linarith
  calc
    absoluteLogHeight (B_val / A_val)
        ≤ H_αβ + 2 * (n : ℝ) * (C₀_tri * Real.exp (C₁_tri * subexpPsi W₀)) := htot
    _ ≤ (1 + H_αβ) * Real.exp (C₁_tri * subexpPsi W₀) +
          2 * (n : ℝ) * C₀_tri * Real.exp (C₁_tri * subexpPsi W₀) := by
          have h1H : H_αβ ≤ (1 + H_αβ) * Real.exp (C₁_tri * subexpPsi W₀) := by
            calc
              H_αβ ≤ 1 + H_αβ := by linarith
              _ ≤ (1 + H_αβ) * Real.exp (C₁_tri * subexpPsi W₀) :=
                le_mul_of_one_le_right (by linarith) hexp_ge1
          linarith
    _ = C₀ * Real.exp (C₁_tri * subexpPsi W₀) := by dsimp only [C₀]; ring

/-- **Uniform Sub-Exponential Ratio Bound Across All `(𝒢, ℋ)`-Connected Hyperplane Evaluations**:
Whenever `ℒ : Fin n → Fin m → L` is `(𝒢, ℋ)`-connected across bridge set `ℬ`, there exist
`C₀, C₁ > 0` (independent of `S_L` and `x`) bounding every pairwise evaluation ratio
`absoluteLogHeight (evalLinearForm (ℒ i) x / evalLinearForm (ℒ j) x)` for all `x : Fin m → L`
whose linear factors are `S_L`-units and whose bridge forms are nonzero at `x`. -/
theorem gyory_connected_ratios_subexponential
    {L : Type*} [Field L] [NumberField L] {m n : ℕ}
    (ℒ : Fin n → Fin m → L) (ℬ : Finset (Fin m → L))
    (hconn : ∀ i j : Fin n,
      Relation.ReflTransGen (fun a b => TriangleAdj ℒ a b ∨ BridgeAdj ℒ ℬ a b) i j) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (i j : Fin n) (S_L : Finset (FinitePlace L)) (x : Fin m → L),
        (∀ r : Fin n, IsSUnit S_L (evalLinearForm (ℒ r) x)) →
        (∀ b ∈ ℬ, evalLinearForm b x ≠ 0) →
        let W₀ := max (siegelLogConductor S_L) 16
        absoluteLogHeight (evalLinearForm (ℒ i) x / evalLinearForm (ℒ j) x) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  classical
  have hpath : ∀ i j : Fin n,
      ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
        ∀ (S_L : Finset (FinitePlace L)) (x : Fin m → L),
          (∀ r : Fin n, IsSUnit S_L (evalLinearForm (ℒ r) x)) →
          (∀ b ∈ ℬ, evalLinearForm b x ≠ 0) →
          let W₀ := max (siegelLogConductor S_L) 16
          absoluteLogHeight (evalLinearForm (ℒ i) x / evalLinearForm (ℒ j) x) ≤
            C₀ * Real.exp (C₁ * subexpPsi W₀) := by
    intro i j
    induction (hconn i j) with
    | refl =>
      refine ⟨1, 1, zero_lt_one, zero_lt_one, fun S_L x hz_unit _ => ?_⟩
      intro W₀
      rw [div_self (hz_unit i).1, absoluteLogHeight_one]
      positivity
    | @tail p q _ hpq ih =>
      rcases ih with ⟨C₀, C₁, hC₀, hC₁, hbound₁⟩
      have hstep_pq :
          ∃ (C₀' C₁' : ℝ), 0 < C₀' ∧ 0 < C₁' ∧
            ∀ (S_L : Finset (FinitePlace L)) (x : Fin m → L),
              (∀ r : Fin n, IsSUnit S_L (evalLinearForm (ℒ r) x)) →
              (∀ b ∈ ℬ, evalLinearForm b x ≠ 0) →
              let W₀ := max (siegelLogConductor S_L) 16
              absoluteLogHeight (evalLinearForm (ℒ p) x / evalLinearForm (ℒ q) x) ≤
                C₀' * Real.exp (C₁' * subexpPsi W₀) := by
        rcases hpq with htri | hbr
        · rcases triangleAdj_step_ratio_bound ℒ htri with ⟨c₀, c₁, hc₀, hc₁, hb⟩
          exact ⟨c₀, c₁, hc₀, hc₁, fun S_L x hz _ => hb S_L x hz⟩
        · exact bridgeAdj_step_ratio_bound ℒ ℬ hbr
      rcases hstep_pq with ⟨C₀', C₁', hC₀', hC₁', hbound₂⟩
      refine ⟨C₀ + C₀', max C₁ C₁', add_pos hC₀ hC₀', lt_max_of_lt_left hC₁,
        fun S_L x hz_unit hb_ne => ?_⟩
      intro W₀
      have hpsi_nn : 0 ≤ subexpPsi W₀ :=
        zero_le_two.trans (subexpPsi_ge_2 (le_max_right _ _))
      have hmul_eq :
          evalLinearForm (ℒ i) x / evalLinearForm (ℒ q) x =
            (evalLinearForm (ℒ i) x / evalLinearForm (ℒ p) x) *
              (evalLinearForm (ℒ p) x / evalLinearForm (ℒ q) x) := by
        rw [div_mul_div_cancel₀ (hz_unit p).1]
      have h1 := hbound₁ S_L x hz_unit hb_ne
      have h2 := hbound₂ S_L x hz_unit hb_ne
      have he1 :
          Real.exp (C₁ * subexpPsi W₀) ≤ Real.exp (max C₁ C₁' * subexpPsi W₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hpsi_nn)
      have he2 :
          Real.exp (C₁' * subexpPsi W₀) ≤ Real.exp (max C₁ C₁' * subexpPsi W₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hpsi_nn)
      calc
        absoluteLogHeight (evalLinearForm (ℒ i) x / evalLinearForm (ℒ q) x)
            ≤ absoluteLogHeight (evalLinearForm (ℒ i) x / evalLinearForm (ℒ p) x) +
                absoluteLogHeight (evalLinearForm (ℒ p) x / evalLinearForm (ℒ q) x) := by
              rw [hmul_eq]; exact absoluteLogHeight_mul_le _ _
        _ ≤ C₀ * Real.exp (C₁ * subexpPsi W₀) + C₀' * Real.exp (C₁' * subexpPsi W₀) :=
              add_le_add h1 h2
        _ ≤ C₀ * Real.exp (max C₁ C₁' * subexpPsi W₀) +
              C₀' * Real.exp (max C₁ C₁' * subexpPsi W₀) :=
              add_le_add (mul_le_mul_of_nonneg_left he1 hC₀.le)
                (mul_le_mul_of_nonneg_left he2 hC₀'.le)
        _ = (C₀ + C₀') * Real.exp (max C₁ C₁' * subexpPsi W₀) := by ring
  choose c₀_fn c₁_fn hc₀_pos hc₁_pos hbound_fn using hpath
  let C₀ : ℝ := 1 + ∑ p : Fin n × Fin n, c₀_fn p.1 p.2
  let C₁ : ℝ := 1 + ∑ p : Fin n × Fin n, c₁_fn p.1 p.2
  have hC₀_pos : 0 < C₀ :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun p _ => (hc₀_pos p.1 p.2).le)
  have hC₁_pos : 0 < C₁ :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg fun p _ => (hc₁_pos p.1 p.2).le)
  refine ⟨C₀, C₁, hC₀_pos, hC₁_pos, fun i j S_L x hz_unit hb_ne => ?_⟩
  intro W₀
  have hc₀_le : c₀_fn i j ≤ C₀ := by
    have hmem : (i, j) ∈ (Finset.univ : Finset (Fin n × Fin n)) := Finset.mem_univ _
    have hle := Finset.single_le_sum (f := fun p : Fin n × Fin n => c₀_fn p.1 p.2)
      (fun p _ => (hc₀_pos p.1 p.2).le) hmem
    dsimp only [C₀]; linarith
  have hc₁_le : c₁_fn i j ≤ C₁ := by
    have hmem : (i, j) ∈ (Finset.univ : Finset (Fin n × Fin n)) := Finset.mem_univ _
    have hle := Finset.single_le_sum (f := fun p : Fin n × Fin n => c₁_fn p.1 p.2)
      (fun p _ => (hc₁_pos p.1 p.2).le) hmem
    dsimp only [C₁]; linarith
  have hpsi_nn : 0 ≤ subexpPsi W₀ :=
    zero_le_two.trans (subexpPsi_ge_2 (le_max_right _ _))
  calc
    absoluteLogHeight (evalLinearForm (ℒ i) x / evalLinearForm (ℒ j) x)
        ≤ c₀_fn i j * Real.exp (c₁_fn i j * subexpPsi W₀) :=
          hbound_fn i j S_L x hz_unit hb_ne
    _ ≤ C₀ * Real.exp (C₁ * subexpPsi W₀) :=
          mul_le_mul hc₀_le
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc₁_le hpsi_nn))
            (Real.exp_pos _).le hC₀_pos.le

/-! ## Section 3: Sub-Exponential Projective, Affine, and Field-Uniform Decomposable-Form Bounds -/

/-- A `K`-valued map `Φ : (Fin m → K) → K` admits a linear factorization over `L / K` if
`algebraMap K L (Φ x)` equals `c₀ * ∏ i : Fin n, (evalLinearForm (ℒ i) (algebraMap K L ∘ x)) ^ (e i)`
with `c₀ ≠ 0` and positive multiplicities `1 ≤ e i`. -/
structure IsFactoredMap (L : Type*) {K : Type*} [Field K] [Field L] [Algebra K L]
    {m n : ℕ} (Φ : (Fin m → K) → K) (c₀ : L)
    (ℒ : Fin n → Fin m → L) (e : Fin n → ℕ) : Prop where
  c₀_ne_zero : c₀ ≠ 0
  pos_exp : ∀ i : Fin n, 1 ≤ e i
  map_eval :
    ∀ x : Fin m → K,
      algebraMap K L (Φ x) = evalFactoredDecomposable c₀ ℒ e (fun u => algebraMap K L (x u))

/-- A multivariate polynomial `F ∈ K[X₁, …, Xₘ]` admits a linear factorization over `L / K` if
`F` evaluates over `L` as `c₀ * ∏ i : Fin n, (evalLinearForm (ℒ i) x) ^ (e i)` with `c₀ ≠ 0` and
positive multiplicities `1 ≤ e i`. -/
structure IsLinearFactorization (L : Type*) {K : Type*} [Field K] [Field L] [Algebra K L]
    {m n : ℕ} (F : MvPolynomial (Fin m) K) (c₀ : L)
    (ℒ : Fin n → Fin m → L) (e : Fin n → ℕ) : Prop where
  c₀_ne_zero : c₀ ≠ 0
  pos_exp : ∀ i : Fin n, 1 ≤ e i
  eval_eq :
    ∀ x : Fin m → L,
      MvPolynomial.eval₂ (algebraMap K L) x F = evalFactoredDecomposable c₀ ℒ e x

lemma IsLinearFactorization.map_eval {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m n : ℕ} {F : MvPolynomial (Fin m) K} {c₀ : L}
    {ℒ : Fin n → Fin m → L} {e : Fin n → ℕ}
    (hfac : IsLinearFactorization L F c₀ ℒ e) (x : Fin m → K) :
    algebraMap K L (MvPolynomial.eval x F) =
      evalFactoredDecomposable c₀ ℒ e (fun u => algebraMap K L (x u)) := by
  have hm :
      ∀ P : MvPolynomial (Fin m) K,
        algebraMap K L (MvPolynomial.eval x P) =
          MvPolynomial.eval₂ (algebraMap K L) (fun u => algebraMap K L (x u)) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add, map_add, MvPolynomial.eval₂_add, hp, hq]
    | mul_X p u hp =>
      rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X, hp]
  exact (hm F).trans (hfac.eval_eq _)

lemma IsLinearFactorization.toIsFactoredMap {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m n : ℕ} {F : MvPolynomial (Fin m) K} {c₀ : L}
    {ℒ : Fin n → Fin m → L} {e : Fin n → ℕ}
    (hfac : IsLinearFactorization L F c₀ ℒ e) :
    IsFactoredMap L (fun x => MvPolynomial.eval x F) c₀ ℒ e :=
  ⟨hfac.c₀_ne_zero, hfac.pos_exp, hfac.map_eval⟩

private lemma scaled_coord_height_le_of_invCoeff
    {L : Type*} [Field L] [NumberField L] {m n : ℕ}
    (ℒ : Fin n → Fin m → L) (invCoeff : Fin m → Fin n → L)
    (hinvCoeff : ∀ (u : Fin m) (x : Fin m → L),
      x u = ∑ i : Fin n, invCoeff u i * evalLinearForm (ℒ i) x)
    (x_L : Fin m → L) (i₀ : Fin n) {B_rat : ℝ}
    (hrat : ∀ i : Fin n,
      absoluteLogHeight (evalLinearForm (ℒ i) x_L / evalLinearForm (ℒ i₀) x_L) ≤ B_rat)
    (u : Fin m) :
    absoluteLogHeight (x_L u / evalLinearForm (ℒ i₀) x_L) ≤
      (Real.log (n : ℝ) + ∑ u' : Fin m, ∑ i : Fin n, absoluteLogHeight (invCoeff u' i)) +
        (n : ℝ) * B_rat := by
  set z₀ : L := evalLinearForm (ℒ i₀) x_L
  have hxu : x_L u / z₀ = ∑ i : Fin n, invCoeff u i * (evalLinearForm (ℒ i) x_L / z₀) := by
    rw [hinvCoeff u x_L, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by rw [mul_div_assoc]
  rw [hxu]
  have hs := absoluteLogHeight_finset_sum_le (Finset.univ : Finset (Fin n))
    (fun i => invCoeff u i * (evalLinearForm (ℒ i) x_L / z₀))
  simp only [Finset.card_univ, Fintype.card_fin] at hs
  have hsum_u :
      (∑ i : Fin n, absoluteLogHeight (invCoeff u i)) ≤
        ∑ u' : Fin m, ∑ i : Fin n, absoluteLogHeight (invCoeff u' i) :=
    Finset.single_le_sum
      (f := fun u' : Fin m => ∑ i : Fin n, absoluteLogHeight (invCoeff u' i))
      (fun u' _ => Finset.sum_nonneg fun i _ => absoluteLogHeight_nonneg _)
      (Finset.mem_univ u)
  have hterm_le :
      (∑ i : Fin n, absoluteLogHeight (invCoeff u i * (evalLinearForm (ℒ i) x_L / z₀))) ≤
        (∑ i : Fin n, absoluteLogHeight (invCoeff u i)) + (n : ℝ) * B_rat := by
    calc
      (∑ i : Fin n, absoluteLogHeight (invCoeff u i * (evalLinearForm (ℒ i) x_L / z₀)))
          ≤ ∑ i : Fin n, (absoluteLogHeight (invCoeff u i) + B_rat) :=
            Finset.sum_le_sum fun i _ => by
              have hm := absoluteLogHeight_mul_le (invCoeff u i) (evalLinearForm (ℒ i) x_L / z₀)
              linarith [hrat i]
      _ = (∑ i : Fin n, absoluteLogHeight (invCoeff u i)) + (n : ℝ) * B_rat := by
            rw [Finset.sum_add_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- Finite set of bad places of `L` determined solely by `(c₀, ℒ)` outside which `c₀` is a unit
and all linear-form coefficients `ℒ i u` are integral. -/
noncomputable def linearSystemBadPlaces {L : Type*} [Field L] [NumberField L] {m n : ℕ}
    (c₀ : L) (hc₀ : c₀ ≠ 0) (ℒ : Fin n → Fin m → L) : Finset (FinitePlace L) :=
  sUnitSupport c₀ hc₀ ∪
    Finset.univ.biUnion fun i : Fin n =>
      Finset.univ.biUnion fun u : Fin m =>
        if h : ℒ i u = 0 then ∅ else sUnitSupport (ℒ i u) h

lemma isSUnit_c₀_linearSystemBadPlaces {L : Type*} [Field L] [NumberField L] {m n : ℕ}
    {c₀ : L} (hc₀ : c₀ ≠ 0) (ℒ : Fin n → Fin m → L) :
    IsSUnit (linearSystemBadPlaces c₀ hc₀ ℒ) c₀ :=
  (isSUnit_sUnitSupport hc₀).mono Finset.subset_union_left

lemma isSIntegral_coeff_linearSystemBadPlaces {L : Type*} [Field L] [NumberField L] {m n : ℕ}
    {c₀ : L} (hc₀ : c₀ ≠ 0) (ℒ : Fin n → Fin m → L) (i : Fin n) (u : Fin m) :
    IsSIntegral (linearSystemBadPlaces c₀ hc₀ ℒ) (ℒ i u) := by
  by_cases h0 : ℒ i u = 0
  · rw [h0]; exact IsSIntegral.zero _
  · refine ((isSUnit_sUnitSupport h0).isSIntegral).mono ?_
    intro w hw
    refine Finset.mem_union_right _ ?_
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ i, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨u, Finset.mem_univ u, ?_⟩
    simpa [h0] using hw

lemma isSUnit_factors_of_factoredDecomposable_isSUnit
    {L : Type*} [Field L] [NumberField L] {m n : ℕ}
    {S_L : Finset (FinitePlace L)} {c₀ : L} {ℒ : Fin n → Fin m → L} {e : Fin n → ℕ}
    {x_L : Fin m → L}
    (hc₀_unit : IsSUnit S_L c₀)
    (hℒ_int : ∀ (i : Fin n) (u : Fin m), IsSIntegral S_L (ℒ i u))
    (hpos : ∀ i : Fin n, 1 ≤ e i)
    (hx_int : ∀ u : Fin m, IsSIntegral S_L (x_L u))
    (hF_unit : IsSUnit S_L (evalFactoredDecomposable c₀ ℒ e x_L)) :
    ∀ i : Fin n, IsSUnit S_L (evalLinearForm (ℒ i) x_L) := by
  have hz_int : ∀ i : Fin n, IsSIntegral S_L (evalLinearForm (ℒ i) x_L) := fun i =>
    IsSIntegral.finset_sum Finset.univ fun u _ => (hℒ_int i u).mul (hx_int u)
  have hpow_int : ∀ i : Fin n, IsSIntegral S_L ((evalLinearForm (ℒ i) x_L) ^ (e i)) :=
    fun i => (hz_int i).pow (e i)
  have hprod_unit : IsSUnit S_L (∏ i : Fin n, (evalLinearForm (ℒ i) x_L) ^ (e i)) := by
    have hdiv := hF_unit.div hc₀_unit
    unfold evalFactoredDecomposable at hdiv
    rwa [mul_div_cancel_left₀ _ hc₀_unit.1] at hdiv
  have hpow_unit : ∀ i : Fin n, IsSUnit S_L ((evalLinearForm (ℒ i) x_L) ^ (e i)) := fun i =>
    IsSUnit.of_finset_prod_isSUnit (fun j _ => hpow_int j) hprod_unit i (Finset.mem_univ i)
  intro i
  have hsplit : (evalLinearForm (ℒ i) x_L) ^ (e i) =
      evalLinearForm (ℒ i) x_L * (evalLinearForm (ℒ i) x_L) ^ (e i - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (hpos i)]
  have hm := hpow_unit i
  rw [hsplit] at hm
  exact (IsSUnit.of_mul_isSUnit (hz_int i) ((hz_int i).pow (e i - 1)) hm).1

/-- Sub-exponential projective `S`-unit bound for any map `Φ : (Fin m → K) → K` factoring into a
`(𝒢, ℋ)`-connected rank-`m` linear-form product over `L / K`. -/
theorem factored_map_projective_sunit_subexponential
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {m n : ℕ} (Φ : (Fin m → K) → K) (c₀ : L)
    (ℒ : Fin n → Fin m → L) (e : Fin n → ℕ) (ℬ : Finset (Fin m → L))
    (hfac : IsFactoredMap L Φ c₀ ℒ e)
    (hgyory : IsGyoryConnected ℒ ℬ) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x : Fin m → K),
        (∀ u : Fin m, IsSIntegral S (x u)) →
        IsSUnit S (Φ x) →
        (∀ b ∈ ℬ, evalLinearForm b (fun u => algebraMap K L (x u)) ≠ 0) →
        let W₀ := max (siegelLogConductor S) 16
        Height.logHeight x / (Module.finrank ℚ K : ℝ) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) := by
  have : Nonempty (Fin n) := hgyory.nonempty_factors
  let i₀ : Fin n := Classical.arbitrary (Fin n)
  obtain ⟨invCoeff, hinvCoeff⟩ := span_range_eq_top_exists_invCoeff hgyory.span_eq_top
  obtain ⟨C₀_rat, C₁_rat, hC₀_rat, hC₁_rat, hrat_bound⟩ :=
    gyory_connected_ratios_subexponential ℒ ℬ hgyory.connected
  let S_sys : Finset (FinitePlace L) := linearSystemBadPlaces c₀ hfac.c₀_ne_zero ℒ
  let n_K : ℝ := (Module.finrank ℚ K : ℝ)
  let n_L : ℝ := (Module.finrank ℚ L : ℝ)
  have hnK_pos : 0 < n_K := finrank_rat_cast_pos K
  have hnL_pos : 0 < n_L := finrank_rat_cast_pos L
  let B_sys : ℝ := siegelLogConductor S_sys
  have hBsys_nn : 0 ≤ B_sys := siegelLogConductor_nonneg S_sys
  let M_aff : ℝ := (n_K + B_sys + 1) * (2 * (n_K + B_sys + 1) + 1)
  have hMaff_pos : 0 < M_aff := by dsimp only [M_aff]; nlinarith only [hnK_pos, hBsys_nn]
  let H_inv : ℝ :=
    Real.log (n : ℝ) + ∑ u : Fin m, ∑ i : Fin n, absoluteLogHeight (invCoeff u i)
  have hHinv_nn : 0 ≤ H_inv := by
    dsimp only [H_inv]
    have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Fin.pos i₀)
    have hs_nn : 0 ≤ ∑ u : Fin m, ∑ i : Fin n, absoluteLogHeight (invCoeff u i) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun i _ => absoluteLogHeight_nonneg _
    linarith
  let C₀_coord : ℝ := 1 + H_inv + (n : ℝ) * C₀_rat
  have hC₀_coord_pos : 0 < C₀_coord := by
    dsimp only [C₀_coord]
    have : 0 ≤ (n : ℝ) * C₀_rat := by positivity
    linarith
  let C₀ : ℝ := 1 + 4 * n_L * (m : ℝ) * C₀_coord
  let C₁ : ℝ := C₁_rat * M_aff
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]
    have : 0 ≤ 4 * n_L * (m : ℝ) * C₀_coord := by positivity
    linarith
  have hC₁_pos : 0 < C₁ := mul_pos hC₁_rat hMaff_pos
  refine ⟨C₀, C₁, hC₀_pos, hC₁_pos, fun S x hx_int hF_unit hb_ne => ?_⟩
  intro W₀
  let x_L : Fin m → L := fun u => algebraMap K L (x u)
  let S_L : Finset (FinitePlace L) := liftFinitePlaceSet L S ∪ S_sys
  have hsub_lift : liftFinitePlaceSet L S ⊆ S_L := Finset.subset_union_left
  have hsub_sys : S_sys ⊆ S_L := Finset.subset_union_right
  have hxL_int : ∀ u : Fin m, IsSIntegral S_L (x_L u) := fun u =>
    ((hx_int u).baseChange L).mono hsub_lift
  have hFL_unit : IsSUnit S_L (evalFactoredDecomposable c₀ ℒ e x_L) := by
    rw [← hfac.map_eval x]
    exact (hF_unit.baseChange L).mono hsub_lift
  have hz_unit : ∀ i : Fin n, IsSUnit S_L (evalLinearForm (ℒ i) x_L) :=
    isSUnit_factors_of_factoredDecomposable_isSUnit
      ((isSUnit_c₀_linearSystemBadPlaces hfac.c₀_ne_zero ℒ).mono hsub_sys)
      (fun i u => (isSIntegral_coeff_linearSystemBadPlaces hfac.c₀_ne_zero ℒ i u).mono hsub_sys)
      hfac.pos_exp hxL_int hFL_unit
  have hcond_SL : siegelLogConductor S_L ≤ n_K * siegelLogConductor S + B_sys := by
    have hu := siegelLogConductor_union_le (liftFinitePlaceSet L S) S_sys
    have hlift := siegelLogConductor_liftFinitePlaceSet_le L S
    dsimp only [n_K, B_sys] at *
    linarith
  have hpsi_SL : subexpPsi (max (siegelLogConductor S_L) 16) ≤ M_aff * subexpPsi W₀ :=
    subexpPsi_affine_le hnK_pos.le hBsys_nn hcond_SL
  let E_W : ℝ := Real.exp (C₁ * subexpPsi W₀)
  have hpsi_W_ge2 : 2 ≤ subexpPsi W₀ := subexpPsi_ge_2 (le_max_right _ _)
  have hEW_ge1 : (1 : ℝ) ≤ E_W :=
    Real.one_le_exp (mul_nonneg hC₁_pos.le (zero_le_two.trans hpsi_W_ge2))
  have hrat_i₀ : ∀ i : Fin n,
      absoluteLogHeight (evalLinearForm (ℒ i) x_L / evalLinearForm (ℒ i₀) x_L) ≤
        C₀_rat * E_W := by
    intro i
    have h1 := hrat_bound i i₀ S_L x_L hz_unit hb_ne
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀_rat.le)
    dsimp only [C₁]
    nlinarith [hC₁_rat.le]
  let z₀ : L := evalLinearForm (ℒ i₀) x_L
  have hz₀_ne : z₀ ≠ 0 := (hz_unit i₀).1
  have hcoord : ∀ u : Fin m,
      absoluteLogHeight (x_L u / z₀) ≤ C₀_coord * E_W := by
    intro u
    have hraw := scaled_coord_height_le_of_invCoeff ℒ invCoeff hinvCoeff x_L i₀ hrat_i₀ u
    change absoluteLogHeight (x_L u / z₀) ≤ H_inv + (n : ℝ) * (C₀_rat * E_W) at hraw
    have h1H : H_inv ≤ (1 + H_inv) * E_W := by
      calc
        H_inv ≤ 1 + H_inv := by linarith
        _ ≤ (1 + H_inv) * E_W := le_mul_of_one_le_right (by linarith) hEW_ge1
    calc
      absoluteLogHeight (x_L u / z₀)
          ≤ H_inv + (n : ℝ) * (C₀_rat * E_W) := hraw
      _ ≤ (1 + H_inv) * E_W + (n : ℝ) * C₀_rat * E_W := by linarith
      _ = C₀_coord * E_W := by dsimp only [C₀_coord]; ring
  have hproj :=
    projective_logHeight_le_of_scaled_bounds x hz₀_ne
      (mul_nonneg hC₀_coord_pos.le (Real.exp_pos _).le) hcoord
  have hextra : 0 ≤ E_W := (Real.exp_pos _).le
  calc
    Height.logHeight x / (Module.finrank ℚ K : ℝ)
        ≤ 4 * n_L * (m : ℝ) * (C₀_coord * E_W) := hproj
    _ ≤ (1 + 4 * n_L * (m : ℝ) * C₀_coord) * E_W := by nlinarith
    _ = C₀ * E_W := rfl

/-- **Sub-Exponential Projective `S`-Unit Decomposable-Form Theorem**:
For every algebraic number field `K`, splitting extension `L / K`, and `m`-variable decomposable
form `F ∈ K[X₁, …, Xₘ]` satisfying Győry's `(𝒢, ℋ)`-connectivity and rank-`m` conditions over `L`
with bridge set `ℬ`, there exist `C₀, C₁ > 0` (independent of `S` and `x`) such that every
`S`-integral tuple `x ∈ 𝓞_{K, S}ᵐ` whose value `F(x)` is an `S`-unit (and `b(x) ≠ 0` on `ℬ`) has
normalized projective height bounded sub-exponentially in `siegelLogConductor S` alone — invariant
under arbitrary `S`-unit scaling `x ↦ ε • x` (`ε ∈ 𝓞_{K, S}ˣ`). -/
theorem decomposable_form_projective_sunit_subexponential
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {m n : ℕ} (F : MvPolynomial (Fin m) K) (c₀ : L)
    (ℒ : Fin n → Fin m → L) (e : Fin n → ℕ) (ℬ : Finset (Fin m → L))
    (hfac : IsLinearFactorization L F c₀ ℒ e)
    (hgyory : IsGyoryConnected ℒ ℬ) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) (x : Fin m → K),
        (∀ u : Fin m, IsSIntegral S (x u)) →
        IsSUnit S (MvPolynomial.eval x F) →
        (∀ b ∈ ℬ, evalLinearForm b (fun u => algebraMap K L (x u)) ≠ 0) →
        let W₀ := max (siegelLogConductor S) 16
        Height.logHeight x / (Module.finrank ℚ K : ℝ) ≤
          C₀ * Real.exp (C₁ * subexpPsi W₀) :=
  factored_map_projective_sunit_subexponential (fun x => MvPolynomial.eval x F) c₀ ℒ e ℬ
    hfac.toIsFactoredMap hgyory

/-- Sub-exponential affine `Φ x = δ` bound for any map `Φ : (Fin m → K) → K` factoring into a
`(𝒢, ℋ)`-connected rank-`m` linear-form product over `L / K`. -/
theorem factored_map_affine_subexponential
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {m n : ℕ} (Φ : (Fin m → K) → K) (c₀ : L)
    (ℒ : Fin n → Fin m → L) (e : Fin n → ℕ) (ℬ : Finset (Fin m → L))
    (hfac : IsFactoredMap L Φ c₀ ℒ e)
    (hgyory : IsGyoryConnected ℒ ℬ) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) {δ : K}, δ ≠ 0 →
        ∀ (x : Fin m → K),
          (∀ u : Fin m, IsSIntegral S (x u)) →
          Φ x = δ →
          (∀ b ∈ ℬ, evalLinearForm b (fun u => algebraMap K L (x u)) ≠ 0) →
          let W_δ := max (siegelLogConductor S + 2 * absoluteLogHeight δ) 16
          ∀ u : Fin m,
            absoluteLogHeight (x u) ≤
              C₀ * (1 + absoluteLogHeight δ) * Real.exp (C₁ * subexpPsi W_δ) := by
  have : Nonempty (Fin n) := hgyory.nonempty_factors
  let i₀ : Fin n := Classical.arbitrary (Fin n)
  obtain ⟨invCoeff, hinvCoeff⟩ := span_range_eq_top_exists_invCoeff hgyory.span_eq_top
  obtain ⟨C₀_rat, C₁_rat, hC₀_rat, hC₁_rat, hrat_bound⟩ :=
    gyory_connected_ratios_subexponential ℒ ℬ hgyory.connected
  let S_sys : Finset (FinitePlace L) := linearSystemBadPlaces c₀ hfac.c₀_ne_zero ℒ
  let n_K : ℝ := (Module.finrank ℚ K : ℝ)
  let n_L : ℝ := (Module.finrank ℚ L : ℝ)
  have hnK_pos : 0 < n_K := finrank_rat_cast_pos K
  have hnL_pos : 0 < n_L := finrank_rat_cast_pos L
  let B_sys : ℝ := siegelLogConductor S_sys
  have hBsys_nn : 0 ≤ B_sys := siegelLogConductor_nonneg S_sys
  let M_aff : ℝ := (n_K + B_sys + 1) * (2 * (n_K + B_sys + 1) + 1)
  have hMaff_pos : 0 < M_aff := by dsimp only [M_aff]; nlinarith only [hnK_pos, hBsys_nn]
  let D : ℕ := ∑ i : Fin n, e i
  have hD_pos : 0 < D := by
    have h1 : 1 ≤ e i₀ := hfac.pos_exp i₀
    have hle : e i₀ ≤ ∑ i : Fin n, e i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
    dsimp only [D]; omega
  have hD_pos_real : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
  let H_inv : ℝ :=
    Real.log (n : ℝ) + ∑ u : Fin m, ∑ i : Fin n, absoluteLogHeight (invCoeff u i)
  have hHinv_nn : 0 ≤ H_inv := by
    dsimp only [H_inv]
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast Fin.pos i₀)
    have hs_nn : 0 ≤ ∑ u : Fin m, ∑ i : Fin n, absoluteLogHeight (invCoeff u i) :=
      Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun i _ => absoluteLogHeight_nonneg _
    linarith
  let C₀_base : ℝ := 1 + absoluteLogHeight c₀ + H_inv + 2 * (n : ℝ) * C₀_rat
  have hC₀_base_pos : 0 < C₀_base := by
    dsimp only [C₀_base]
    have : 0 ≤ 2 * (n : ℝ) * C₀_rat := by positivity
    linarith [absoluteLogHeight_nonneg c₀]
  let C₀ : ℝ := 2 * n_L * (2 * n_K + C₀_base)
  let C₁ : ℝ := C₁_rat * M_aff
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]
    have : 0 < 2 * n_K + C₀_base := by linarith
    positivity
  have hC₁_pos : 0 < C₁ := mul_pos hC₁_rat hMaff_pos
  refine ⟨C₀, C₁, hC₀_pos, hC₁_pos, fun S δ hδ x hx_int hFx hb_ne => ?_⟩
  intro W_δ u
  let S_δ : Finset (FinitePlace K) := S ∪ sUnitSupport δ hδ
  have hsub_S : S ⊆ S_δ := Finset.subset_union_left
  have hsub_δ : sUnitSupport δ hδ ⊆ S_δ := Finset.subset_union_right
  have hcond_Sδ : siegelLogConductor S_δ ≤ siegelLogConductor S + 2 * absoluteLogHeight δ := by
    have hu := siegelLogConductor_union_le S (sUnitSupport δ hδ)
    have hsup := siegelLogConductor_sUnitSupport_le hδ
    linarith
  let x_L : Fin m → L := fun v => algebraMap K L (x v)
  let S_L : Finset (FinitePlace L) := liftFinitePlaceSet L S_δ ∪ S_sys
  have hsub_lift : liftFinitePlaceSet L S_δ ⊆ S_L := Finset.subset_union_left
  have hsub_sys : S_sys ⊆ S_L := Finset.subset_union_right
  have hxL_int : ∀ v : Fin m, IsSIntegral S_L (x_L v) := fun v =>
    (((hx_int v).mono hsub_S).baseChange L).mono hsub_lift
  have hδ_unit : IsSUnit S_δ δ := (isSUnit_sUnitSupport hδ).mono hsub_δ
  have hFL_eq : evalFactoredDecomposable c₀ ℒ e x_L = algebraMap K L δ := by
    rw [← hfac.map_eval x, hFx]
  have hFL_unit : IsSUnit S_L (evalFactoredDecomposable c₀ ℒ e x_L) := by
    rw [hFL_eq]
    exact (hδ_unit.baseChange L).mono hsub_lift
  have hz_unit : ∀ i : Fin n, IsSUnit S_L (evalLinearForm (ℒ i) x_L) :=
    isSUnit_factors_of_factoredDecomposable_isSUnit
      ((isSUnit_c₀_linearSystemBadPlaces hfac.c₀_ne_zero ℒ).mono hsub_sys)
      (fun i v => (isSIntegral_coeff_linearSystemBadPlaces hfac.c₀_ne_zero ℒ i v).mono hsub_sys)
      hfac.pos_exp hxL_int hFL_unit
  have hcond_SL :
      siegelLogConductor S_L ≤
        n_K * (siegelLogConductor S + 2 * absoluteLogHeight δ) + B_sys := by
    have hu := siegelLogConductor_union_le (liftFinitePlaceSet L S_δ) S_sys
    have hlift := siegelLogConductor_liftFinitePlaceSet_le L S_δ
    have hmul := mul_le_mul_of_nonneg_left hcond_Sδ hnK_pos.le
    dsimp only [n_K, B_sys] at *
    linarith
  have hpsi_SL : subexpPsi (max (siegelLogConductor S_L) 16) ≤ M_aff * subexpPsi W_δ :=
    subexpPsi_affine_le hnK_pos.le hBsys_nn hcond_SL
  let E_W : ℝ := Real.exp (C₁ * subexpPsi W_δ)
  have hpsi_W_ge2 : 2 ≤ subexpPsi W_δ := subexpPsi_ge_2 (le_max_right _ _)
  have hEW_ge1 : (1 : ℝ) ≤ E_W :=
    Real.one_le_exp (mul_nonneg hC₁_pos.le (zero_le_two.trans hpsi_W_ge2))
  have hrat_all : ∀ i j : Fin n,
      absoluteLogHeight (evalLinearForm (ℒ i) x_L / evalLinearForm (ℒ j) x_L) ≤
        C₀_rat * E_W := by
    intro i j
    have h1 := hrat_bound i j S_L x_L hz_unit hb_ne
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₀_rat.le)
    dsimp only [C₁]
    nlinarith [hC₁_rat.le]
  let z₀ : L := evalLinearForm (ℒ i₀) x_L
  have hz₀_ne : z₀ ≠ 0 := (hz_unit i₀).1
  have hz₀_pow_eq :
      z₀ ^ D =
        (algebraMap K L δ / c₀) *
          ∏ i : Fin n, (z₀ / evalLinearForm (ℒ i) x_L) ^ (e i) := by
    have hprod_pow : z₀ ^ D = ∏ i : Fin n, z₀ ^ (e i) := by
      dsimp only [D]
      rw [Finset.prod_pow_eq_pow_sum]
    have hrhs_prod :
        (∏ i : Fin n, (z₀ / evalLinearForm (ℒ i) x_L) ^ (e i)) *
            (∏ i : Fin n, (evalLinearForm (ℒ i) x_L) ^ (e i)) =
          ∏ i : Fin n, z₀ ^ (e i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← mul_pow, div_mul_cancel₀ _ (hz_unit i).1]
    have hδ_eq :
        algebraMap K L δ = c₀ * ∏ i : Fin n, (evalLinearForm (ℒ i) x_L) ^ (e i) :=
      hFL_eq.symm
    have hprod_ne : (∏ i : Fin n, (evalLinearForm (ℒ i) x_L) ^ (e i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hz_unit i).1
    rw [hprod_pow, ← hrhs_prod, hδ_eq, mul_div_cancel_left₀ _ hfac.c₀_ne_zero]
    ring
  have hz₀_height :
      absoluteLogHeight z₀ ≤
        2 * n_K * absoluteLogHeight δ + absoluteLogHeight c₀ + C₀_rat * E_W := by
    have hpow_h : (D : ℝ) * absoluteLogHeight z₀ = absoluteLogHeight (z₀ ^ D) :=
      (absoluteLogHeight_pow z₀ D).symm
    have h1 := absoluteLogHeight_mul_le (algebraMap K L δ / c₀)
      (∏ i : Fin n, (z₀ / evalLinearForm (ℒ i) x_L) ^ (e i))
    have h2 := absoluteLogHeight_div_le (algebraMap K L δ) c₀
    have h3 : absoluteLogHeight (algebraMap K L δ) ≤ 2 * n_K * absoluteLogHeight δ :=
      absoluteLogHeight_baseChange_le (L := L) δ
    have h4 := absoluteLogHeight_finset_prod_le (Finset.univ : Finset (Fin n))
      (fun i => (z₀ / evalLinearForm (ℒ i) x_L) ^ (e i))
    have h5 :
        (∑ i : Fin n, absoluteLogHeight ((z₀ / evalLinearForm (ℒ i) x_L) ^ (e i))) ≤
          (D : ℝ) * (C₀_rat * E_W) := by
      calc
        (∑ i : Fin n, absoluteLogHeight ((z₀ / evalLinearForm (ℒ i) x_L) ^ (e i)))
            = ∑ i : Fin n, (e i : ℝ) * absoluteLogHeight (z₀ / evalLinearForm (ℒ i) x_L) := by
              refine Finset.sum_congr rfl fun i _ => absoluteLogHeight_pow _ _
        _ ≤ ∑ i : Fin n, (e i : ℝ) * (C₀_rat * E_W) :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hrat_all i₀ i) (Nat.cast_nonneg _)
        _ = (D : ℝ) * (C₀_rat * E_W) := by
              rw [← Finset.sum_mul]; dsimp only [D]; push_cast; rfl
    have hD_mul_le :
        (D : ℝ) * absoluteLogHeight z₀ ≤
          2 * n_K * absoluteLogHeight δ + absoluteLogHeight c₀ + (D : ℝ) * (C₀_rat * E_W) := by
      rw [hpow_h, hz₀_pow_eq]
      linarith
    have hsum_nn : 0 ≤ 2 * n_K * absoluteLogHeight δ + absoluteLogHeight c₀ :=
      add_nonneg (mul_nonneg (by positivity) (absoluteLogHeight_nonneg δ))
        (absoluteLogHeight_nonneg c₀)
    have hscale :
        2 * n_K * absoluteLogHeight δ + absoluteLogHeight c₀ ≤
          (D : ℝ) * (2 * n_K * absoluteLogHeight δ + absoluteLogHeight c₀) :=
      le_mul_of_one_le_left hsum_nn hD_ge1
    have hD_tot :
        (D : ℝ) * absoluteLogHeight z₀ ≤
          (D : ℝ) * (2 * n_K * absoluteLogHeight δ + absoluteLogHeight c₀ + C₀_rat * E_W) := by
      linarith
    exact le_of_mul_le_mul_left hD_tot hD_pos_real
  have hcoord_ratio :
      absoluteLogHeight (x_L u / z₀) ≤ (H_inv + (n : ℝ) * C₀_rat) * E_W := by
    have hraw :=
      scaled_coord_height_le_of_invCoeff ℒ invCoeff hinvCoeff x_L i₀ (fun i => hrat_all i i₀) u
    change absoluteLogHeight (x_L u / z₀) ≤ H_inv + (n : ℝ) * (C₀_rat * E_W) at hraw
    have hH_ew : H_inv ≤ H_inv * E_W := le_mul_of_one_le_right hHinv_nn hEW_ge1
    linarith
  have hxu_L :
      absoluteLogHeight (x_L u) ≤
        2 * n_K * absoluteLogHeight δ + C₀_base * E_W := by
    have hmul_x : x_L u = z₀ * (x_L u / z₀) := by rw [mul_div_cancel₀ _ hz₀_ne]
    have hm := absoluteLogHeight_mul_le z₀ (x_L u / z₀)
    rw [← hmul_x] at hm
    have hc₀_ew :
        1 + absoluteLogHeight c₀ ≤ (1 + absoluteLogHeight c₀) * E_W :=
      le_mul_of_one_le_right (by linarith [absoluteLogHeight_nonneg c₀]) hEW_ge1
    have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Fin.pos i₀
    have hrat_n : C₀_rat * E_W ≤ (n : ℝ) * (C₀_rat * E_W) :=
      le_mul_of_one_le_left (mul_nonneg hC₀_rat.le (Real.exp_pos _).le) h1_le_n
    dsimp only [C₀_base]
    linarith
  have hbc_u : absoluteLogHeight (x u) ≤ 2 * n_L * absoluteLogHeight (x_L u) :=
    absoluteLogHeight_le_baseChange (L := L) (x u)
  have hδ_nn : 0 ≤ absoluteLogHeight δ := absoluteLogHeight_nonneg δ
  have hδ_ew :
      2 * n_K * absoluteLogHeight δ ≤ 2 * n_K * (1 + absoluteLogHeight δ) * E_W := by
    have h1 : 2 * n_K * absoluteLogHeight δ ≤ 2 * n_K * (1 + absoluteLogHeight δ) := by nlinarith
    exact h1.trans (le_mul_of_one_le_right (by positivity) hEW_ge1)
  have hbase_ew :
      C₀_base * E_W ≤ C₀_base * (1 + absoluteLogHeight δ) * E_W := by
    have h1 : (1 : ℝ) ≤ 1 + absoluteLogHeight δ := by linarith
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₀_base_pos.le h1)
      (Real.exp_pos _).le
  have h1 : 2 * n_K * absoluteLogHeight δ + C₀_base * E_W ≤
      (2 * n_K + C₀_base) * (1 + absoluteLogHeight δ) * E_W := by
    linarith
  have hmul_nL := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * n_L by positivity)
  calc
    absoluteLogHeight (x u)
        ≤ 2 * n_L * (2 * n_K * absoluteLogHeight δ + C₀_base * E_W) :=
          hbc_u.trans (mul_le_mul_of_nonneg_left hxu_L (by positivity))
    _ ≤ 2 * n_L * ((2 * n_K + C₀_base) * (1 + absoluteLogHeight δ) * E_W) := hmul_nL
    _ = C₀ * (1 + absoluteLogHeight δ) * E_W := by dsimp only [C₀]; ring

/-- **Sub-Exponential Affine Decomposable-Form Equation Theorem
(Sub-Exponential `S`-Aspect vs. Győry 2019 `arXiv:1901.11289v1`, Theorem 3)**:
For every algebraic number field `K`, splitting extension `L / K`, and `m`-variable decomposable
form `F ∈ K[X₁, …, Xₘ]` satisfying Győry's `(𝒢, ℋ)`-connectivity and rank-`m` conditions over `L`
with bridge set `ℬ`, there exist `C₀, C₁ > 0` (independent of `S`, `δ`, and `x`) such that every
`S`-integral solution `x ∈ 𝓞_{K, S}ᵐ` to `F(x) = δ` (`δ ∈ K \ {0}`, with `b(x) ≠ 0` on `ℬ`)
satisfies
`max_u h_K(x_u) ≤ C₀ * (1 + h_K(δ)) * exp(C₁ * subexpPsi (max (siegelLogConductor S + 2 * h_K(δ)) 16))`.
In the `S`-aspect, this improves Győry's `P_S' / log* P_S'` bound whenever `|S| ≥ 3` has primes of
comparable norm (while trading Baker-linear `h_K(δ)` dependence for `2 h_K(δ)` inside `subexpPsi`). -/
theorem decomposable_form_affine_subexponential
    {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {m n : ℕ} (F : MvPolynomial (Fin m) K) (c₀ : L)
    (ℒ : Fin n → Fin m → L) (e : Fin n → ℕ) (ℬ : Finset (Fin m → L))
    (hfac : IsLinearFactorization L F c₀ ℒ e)
    (hgyory : IsGyoryConnected ℒ ℬ) :
    ∃ (C₀ C₁ : ℝ), 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (S : Finset (FinitePlace K)) {δ : K}, δ ≠ 0 →
        ∀ (x : Fin m → K),
          (∀ u : Fin m, IsSIntegral S (x u)) →
          MvPolynomial.eval x F = δ →
          (∀ b ∈ ℬ, evalLinearForm b (fun u => algebraMap K L (x u)) ≠ 0) →
          let W_δ := max (siegelLogConductor S + 2 * absoluteLogHeight δ) 16
          ∀ u : Fin m,
            absoluteLogHeight (x u) ≤
              C₀ * (1 + absoluteLogHeight δ) * Real.exp (C₁ * subexpPsi W_δ) :=
  factored_map_affine_subexponential (fun x => MvPolynomial.eval x F) c₀ ℒ e ℬ
    hfac.toIsFactoredMap hgyory

end TruthMines.DecomposableFormSubexponential

