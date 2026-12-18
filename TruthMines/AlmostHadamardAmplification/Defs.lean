import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.LocalExtr
import TruthMines.Core.LinearAlgebra.Unitary

/-!
# Almost-Hadamard Amplification: Core Definitions and Flat Global Extremality

Faithful Mathlib definitions for entrywise `ℓ^p` energy on the complex unitary group `U(ι)`:
- `entryEnergy p W = ∑ i, ∑ j, ‖W i j‖ ^ p`;
- `IsFlat U` (`‖U i j‖ = (√|ι|)⁻¹` for all `i, j`), closed under Kronecker products;
- `IsLocalMaxOnUnitary`, `IsLocalMinOnUnitary`, `IsGlobalMaxOnUnitary`, `IsGlobalMinOnUnitary`
  using Mathlib's `IsLocalMaxOn`/`IsLocalMinOn` on `Matrix.unitaryGroup ι ℂ` with its subspace
  topology;
- `entryPhase`, `normalizedCurvature` (`Q_{p, θ}`), `RealizesPhase`, `MonomialEquiv`;
- the order-four complex Hadamard family `hadamard4 z` and the cyclic Fourier matrices
  `fourierMatrix m`;
- global extremality of flat unitaries for `0 < p < 2` (maxima) and `p > 2` (minima).
-/

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker Topology

namespace TruthMines.AlmostHadamardAmplification

open TruthMines.Core

section BasicDefs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Entrywise `ℓ^p` energy `E_p(W) = ∑_{i,j} ‖W i j‖ ^ p`. -/
noncomputable def entryEnergy (p : ℝ) (W : Matrix ι ι ℂ) : ℝ :=
  ∑ i, ∑ j, ‖W i j‖ ^ p

/-- A matrix of order `n = Fintype.card ι` is flat if every entry has modulus `1 / √n`. -/
def IsFlat (U : Matrix ι ι ℂ) : Prop :=
  ∀ i j, ‖U i j‖ = (Real.sqrt (Fintype.card ι))⁻¹

/-- Unit-modulus entry phase `w / |w|` for `w ≠ 0`, and `0` at zero entries. -/
noncomputable def entryPhase (U : Matrix ι ι ℂ) (i j : ι) : ℂ :=
  if U i j = 0 then 0 else U i j / (‖U i j‖ : ℂ)

/-- `W` is a local maximizer of `E_p` on the complex unitary group `U(ι)`. -/
def IsLocalMaxOnUnitary (p : ℝ) (W : Matrix ι ι ℂ) : Prop :=
  W ∈ Matrix.unitaryGroup ι ℂ ∧
    IsLocalMaxOn (entryEnergy p) (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) W

/-- `W` is a local minimizer of `E_p` on the complex unitary group `U(ι)`. -/
def IsLocalMinOnUnitary (p : ℝ) (W : Matrix ι ι ℂ) : Prop :=
  W ∈ Matrix.unitaryGroup ι ℂ ∧
    IsLocalMinOn (entryEnergy p) (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) W

/-- `W` is a global maximizer of `E_p` on the complex unitary group `U(ι)`. -/
def IsGlobalMaxOnUnitary (p : ℝ) (W : Matrix ι ι ℂ) : Prop :=
  W ∈ Matrix.unitaryGroup ι ℂ ∧
    IsMaxOn (entryEnergy p) (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) W

/-- `W` is a global minimizer of `E_p` on the complex unitary group `U(ι)`. -/
def IsGlobalMinOnUnitary (p : ℝ) (W : Matrix ι ι ℂ) : Prop :=
  W ∈ Matrix.unitaryGroup ι ℂ ∧
    IsMinOn (entryEnergy p) (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) W

theorem IsGlobalMaxOnUnitary.isLocalMaxOnUnitary {p : ℝ} {W : Matrix ι ι ℂ}
    (h : IsGlobalMaxOnUnitary p W) : IsLocalMaxOnUnitary p W :=
  ⟨h.1, h.2.isLocalMaxOn⟩

theorem IsGlobalMinOnUnitary.isLocalMinOnUnitary {p : ℝ} {W : Matrix ι ι ℂ}
    (h : IsGlobalMinOnUnitary p W) : IsLocalMinOnUnitary p W :=
  ⟨h.1, h.2.isLocalMinOn⟩

/-- Normalized second-derivative quadratic form `Q_{p, θ}(U, C)` along a product direction
`C ⊗ D` whose auxiliary factor realizes phase `θ` modulo `π`. -/
noncomputable def normalizedCurvature (p θ : ℝ) (U C : Matrix ι ι ℂ) : ℝ :=
  (∑ a, ∑ b, ‖U a b‖ ^ (p - 2) *
      (‖(U * C) a b‖ ^ 2 +
        (p - 2) * (Complex.exp (Complex.I * (θ : ℂ)) * (U * C) a b * star (entryPhase U a b)).im ^ 2)) -
    ∑ a, ∑ b, ‖U a b‖ ^ (p - 2) * (star (U a b) * (U * (C * C)) a b).re

/-- A matrix `H` realizes phase `θ` modulo `π` if there is a nonzero Hermitian matrix `D`
such that every entry of `(H * D) ∘ conj (entryPhase H)` lies in `e^{i θ} ℝ`. -/
def RealizesPhase (H : Matrix κ κ ℂ) (θ : ℝ) : Prop :=
  ∃ D : Matrix κ κ ℂ, D.IsHermitian ∧ D ≠ 0 ∧
    ∀ k l, ((H * D) k l * star (entryPhase H k l) * Complex.exp (-(Complex.I * (θ : ℂ)))).im = 0

/-- Two matrices are monomial-unitarily equivalent if `H₂ = L * H₁ * R` for permutations and
unit-modulus diagonal rephasings on rows and columns. -/
def MonomialEquiv (H₁ H₂ : Matrix κ κ ℂ) : Prop :=
  ∃ (σ τ : Equiv.Perm κ) (α β : κ → ℂ),
    (∀ i, ‖α i‖ = 1) ∧ (∀ j, ‖β j‖ = 1) ∧
    ∀ i j, H₂ i j = α i * H₁ (σ i) (τ j) * β j

omit [DecidableEq ι] [DecidableEq κ] in
theorem entryEnergy_kronecker (p : ℝ) (U : Matrix ι ι ℂ) (H : Matrix κ κ ℂ) :
    entryEnergy p (U ⊗ₖ H) = entryEnergy p U * entryEnergy p H := by
  unfold entryEnergy
  simp only [Fintype.sum_prod_type, Matrix.kronecker_apply, norm_mul]
  calc ∑ a, ∑ k, ∑ b, ∑ l, (‖U a b‖ * ‖H k l‖) ^ p
      = ∑ a, ∑ b, ∑ k, ∑ l, ‖U a b‖ ^ p * ‖H k l‖ ^ p := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun l _ => Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
    _ = (∑ a, ∑ b, ‖U a b‖ ^ p) * (∑ k, ∑ l, ‖H k l‖ ^ p) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]

omit [DecidableEq ι] in
theorem IsFlat.norm_sq {U : Matrix ι ι ℂ} (hU : IsFlat U) (i j : ι) :
    ‖U i j‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ := by
  rw [hU i j, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

omit [DecidableEq ι] in
theorem isFlat_iff_norm_sq {U : Matrix ι ι ℂ} :
    IsFlat U ↔ ∀ i j, ‖U i j‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ := by
  constructor
  · exact fun h => h.norm_sq
  · intro h i j
    have hsq : ‖U i j‖ ^ 2 = ((Real.sqrt (Fintype.card ι))⁻¹) ^ 2 := by
      rw [h i j, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have h1 : 0 ≤ ‖U i j‖ := norm_nonneg _
    have h2 : 0 ≤ (Real.sqrt (Fintype.card ι))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    nlinarith [sq_abs ‖U i j‖]

omit [DecidableEq ι] in
theorem IsFlat.ne_zero {U : Matrix ι ι ℂ} (hU : IsFlat U) (i j : ι) : U i j ≠ 0 := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  intro h0
  have h := hU i j
  rw [h0, norm_zero] at h
  have hpos : 0 < (Real.sqrt (Fintype.card ι))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hcard))
  linarith

omit [DecidableEq ι] [DecidableEq κ] in
theorem IsFlat.kronecker {U : Matrix ι ι ℂ} {H : Matrix κ κ ℂ}
    (hU : IsFlat U) (hH : IsFlat H) : IsFlat (U ⊗ₖ H) := by
  intro ⟨a, k⟩ ⟨b, l⟩
  simp only [Matrix.kronecker_apply, norm_mul, Fintype.card_prod, Nat.cast_mul]
  rw [hU a b, hH k l, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]

omit [Fintype ι] [DecidableEq ι] in
theorem entryPhase_apply_of_ne_zero {U : Matrix ι ι ℂ} {i j : ι} (h : U i j ≠ 0) :
    entryPhase U i j = U i j / (‖U i j‖ : ℂ) := by
  simp [entryPhase, h]

omit [Fintype ι] [DecidableEq ι] in
theorem norm_entryPhase_of_ne_zero {U : Matrix ι ι ℂ} {i j : ι} (h : U i j ≠ 0) :
    ‖entryPhase U i j‖ = 1 := by
  rw [entryPhase_apply_of_ne_zero h, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr h)

omit [Fintype ι] [DecidableEq ι] in
theorem mul_star_entryPhase_of_ne_zero {U : Matrix ι ι ℂ} {i j : ι} (h : U i j ≠ 0) :
    U i j * star (entryPhase U i j) = (‖U i j‖ : ℂ) := by
  rw [entryPhase_apply_of_ne_zero h, star_div₀, show star (‖U i j‖ : ℂ) = (‖U i j‖ : ℂ) by
    rw [Complex.star_def, Complex.conj_ofReal], mul_div_assoc', complex_mul_star_eq_norm_sq, sq,
    Complex.ofReal_mul,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]

omit [Fintype ι] [DecidableEq ι] in
theorem norm_mul_entryPhase (U : Matrix ι ι ℂ) (i j : ι) :
    (‖U i j‖ : ℂ) * entryPhase U i j = U i j := by
  by_cases h : U i j = 0
  · simp [entryPhase, h]
  · rw [entryPhase_apply_of_ne_zero h,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem entryPhase_kronecker (U : Matrix ι ι ℂ) (H : Matrix κ κ ℂ) (a b : ι) (k l : κ) :
    entryPhase (U ⊗ₖ H) (a, k) (b, l) = entryPhase U a b * entryPhase H k l := by
  by_cases hU : U a b = 0
  · simp [entryPhase, hU]
  · by_cases hH : H k l = 0
    · simp [entryPhase, hH]
    · have hUH : (U ⊗ₖ H) (a, k) (b, l) ≠ 0 := by
        simp [hU, hH]
      rw [entryPhase_apply_of_ne_zero hUH, entryPhase_apply_of_ne_zero hU,
        entryPhase_apply_of_ne_zero hH]
      simp only [Matrix.kronecker_apply, norm_mul, Complex.ofReal_mul]
      ring

omit [DecidableEq ι] in
theorem normalizedCurvature_one_eq {U C : Matrix ι ι ℂ} (θ : ℝ)
    (hU : ∀ a b, U a b ≠ 0) :
    normalizedCurvature 1 θ U C =
      (∑ a, ∑ b, (Complex.exp (Complex.I * (θ : ℂ)) * (U * C) a b * star (entryPhase U a b)).re ^ 2 /
          ‖U a b‖) -
      ∑ a, ∑ b, (star (entryPhase U a b) * (U * (C * C)) a b).re := by
  unfold normalizedCurvature
  congr 1
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hnorm : ‖Complex.exp (Complex.I * (θ : ℂ)) * (U * C) a b * star (entryPhase U a b)‖ =
        ‖(U * C) a b‖ := by
      have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
        simp
      rw [norm_mul, norm_mul, hexp, one_mul, norm_star,
        norm_entryPhase_of_ne_zero (hU a b), mul_one]
    have hsq : ‖(U * C) a b‖ ^ 2 =
        (Complex.exp (Complex.I * (θ : ℂ)) * (U * C) a b * star (entryPhase U a b)).re ^ 2 +
        (Complex.exp (Complex.I * (θ : ℂ)) * (U * C) a b * star (entryPhase U a b)).im ^ 2 := by
      rw [← hnorm, Complex.sq_norm, Complex.normSq_apply]
      ring
    have hpow : ‖U a b‖ ^ ((1 : ℝ) - 2) = ‖U a b‖⁻¹ := by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    rw [hpow, hsq]
    ring
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hpow : ‖U a b‖ ^ ((1 : ℝ) - 2) = ‖U a b‖⁻¹ := by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    have hphase : star (entryPhase U a b) = (‖U a b‖⁻¹ : ℝ) * star (U a b) := by
      rw [entryPhase_apply_of_ne_zero (hU a b), star_div₀, Complex.star_def, Complex.conj_ofReal,
        div_eq_inv_mul, ← Complex.ofReal_inv]
    rw [hpow, hphase, mul_assoc, Complex.re_ofReal_mul]

end BasicDefs

/-! ## Explicit auxiliary unitary families -/

section Families

/-- The one-parameter order-four complex Hadamard family `H(z)` indexed by bit pairs
`(a, b), (c, d) : Fin 2 × Fin 2`:
`H(z)_{ab, cd} = (1/2) * (-1)^(a*c + b*d) * z^(b*c)`. -/
noncomputable def hadamard4 (z : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun ab cd =>
    (2 : ℂ)⁻¹ * ((-1 : ℂ) ^ (ab.1.1 * cd.1.1 + ab.2.1 * cd.2.1)) * z ^ (ab.2.1 * cd.1.1)

/-- The cyclic Fourier unitary matrix `F_m` of order `m`:
`(F_m)_{a, b} = (1 / √m) * exp (2 π i a b / m)`. -/
noncomputable def fourierMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b =>
    ((Real.sqrt m : ℝ) : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * ((a.1 * b.1 : ℕ) : ℂ) / (m : ℂ))

end Families

/-! ## Global extremality of flat unitaries -/

section FlatGlobalExtremality

private lemma rpow_le_tangent_of_lt_one {q c x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ q ≤ c ^ q + q * c ^ (q - 1) * (x - c) := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    (le_of_lt hq0) (sub_nonneg.mpr (le_of_lt hq1))
    (div_nonneg hx (le_of_lt hc)) (by norm_num : (0 : ℝ) ≤ 1)
    (by ring : q + (1 - q) = 1)
  rw [Real.one_rpow, mul_one, mul_one] at hgm
  have hcq_pos : 0 < c ^ q := Real.rpow_pos_of_pos hc q
  have hmul := mul_le_mul_of_nonneg_left hgm (le_of_lt hcq_pos)
  have hlhs : c ^ q * (x / c) ^ q = x ^ q := by
    rw [← Real.mul_rpow (le_of_lt hc) (div_nonneg hx (le_of_lt hc)),
      mul_div_cancel₀ _ (ne_of_gt hc)]
  have hrhs : c ^ q * (q * (x / c) + (1 - q)) = c ^ q + q * c ^ (q - 1) * (x - c) := by
    rw [Real.rpow_sub_one (ne_of_gt hc)]
    field_simp [ne_of_gt hc]
    ring
  linarith

private lemma tangent_le_rpow_of_one_lt {q c x : ℝ} (hq1 : 1 < q)
    (hc : 0 < c) (hx : 0 ≤ x) :
    c ^ q + q * c ^ (q - 1) * (x - c) ≤ x ^ q := by
  have hq0 : 0 < q := by linarith
  have hqi0 : 0 < q⁻¹ := inv_pos.mpr hq0
  have hqi1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    (le_of_lt hqi0) (sub_nonneg.mpr (le_of_lt hqi1))
    (Real.rpow_nonneg (div_nonneg hx (le_of_lt hc)) q) (by norm_num : (0 : ℝ) ≤ 1)
    (by ring : q⁻¹ + (1 - q⁻¹) = 1)
  rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul (div_nonneg hx (le_of_lt hc)),
    mul_inv_cancel₀ (ne_of_gt hq0), Real.rpow_one] at hgm
  have hstep : 1 + q * (x / c - 1) ≤ (x / c) ^ q := by
    have hmul := mul_le_mul_of_nonneg_left hgm (le_of_lt hq0)
    have hsimp : q * (q⁻¹ * (x / c) ^ q + (1 - q⁻¹)) = (x / c) ^ q + (q - 1) := by
      field_simp [ne_of_gt hq0]
    linarith
  have hcq_pos : 0 < c ^ q := Real.rpow_pos_of_pos hc q
  have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt hcq_pos)
  have hrhs : c ^ q * (x / c) ^ q = x ^ q := by
    rw [← Real.mul_rpow (le_of_lt hc) (div_nonneg hx (le_of_lt hc)),
      mul_div_cancel₀ _ (ne_of_gt hc)]
  have hlhs : c ^ q * (1 + q * (x / c - 1)) = c ^ q + q * c ^ (q - 1) * (x - c) := by
    rw [Real.rpow_sub_one (ne_of_gt hc)]
    field_simp [ne_of_gt hc]
  linarith

private lemma norm_sq_rpow_half (z : ℂ) (p : ℝ) : (‖z‖ ^ 2) ^ (p / 2) = ‖z‖ ^ p := by
  rw [← Real.rpow_two ‖z‖, ← Real.rpow_mul (norm_nonneg z)]
  congr 1
  ring

private lemma flat_entryEnergy_eq_const_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsFlat U) (p : ℝ) :
    entryEnergy p U = ∑ _i : ι, ∑ _j : ι, ((Fintype.card ι : ℝ)⁻¹) ^ (p / 2) := by
  unfold entryEnergy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hU.norm_sq i j, norm_sq_rpow_half]

private lemma unitary_sum_sub_inv_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) (hn : 0 < Fintype.card ι) :
    ∑ i : ι, ∑ j : ι, (‖W i j‖ ^ 2 - (Fintype.card ι : ℝ)⁻¹) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hhs : ∑ i : ι, ∑ j : ι, ‖W i j‖ ^ 2 = (Fintype.card ι : ℝ) := hsNormSq_unitary hW
  rw [hhs]
  field_simp [hcard]
  ring

/-- Every flat unitary matrix is a global maximizer of `E_p` on `U(ι)` for `0 < p < 2`. -/
theorem flat_isGlobalMaxOnUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hflat : IsFlat U) :
    IsGlobalMaxOnUnitary p U := by
  refine ⟨hU, ?_⟩
  intro W hW
  by_cases hn : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    simp [entryEnergy]
  · have hpos : 0 < Fintype.card ι := Nat.pos_of_ne_zero hn
    have hc : 0 < (Fintype.card ι : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hpos)
    have hq0 : 0 < p / 2 := by linarith
    have hq1 : p / 2 < 1 := by linarith
    have hsum :
        entryEnergy p W ≤
          ∑ i : ι, ∑ j : ι, (((Fintype.card ι : ℝ)⁻¹) ^ (p / 2) +
            (p / 2) * ((Fintype.card ι : ℝ)⁻¹) ^ (p / 2 - 1) *
              (‖W i j‖ ^ 2 - (Fintype.card ι : ℝ)⁻¹)) := by
      unfold entryEnergy
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [← norm_sq_rpow_half (W i j) p]
      exact rpow_le_tangent_of_lt_one hq0 hq1 hc (sq_nonneg _)
    have hzero :
        (∑ i : ι, ∑ j : ι, (p / 2) * ((Fintype.card ι : ℝ)⁻¹) ^ (p / 2 - 1) *
            (‖W i j‖ ^ 2 - (Fintype.card ι : ℝ)⁻¹)) = 0 := by
      simp_rw [← Finset.mul_sum]
      rw [unitary_sum_sub_inv_card hW hpos, mul_zero]
    rw [flat_entryEnergy_eq_const_sum hflat p]
    simp_rw [Finset.sum_add_distrib] at hsum
    rw [hzero, add_zero] at hsum
    exact hsum

/-- Every flat unitary matrix is a global minimizer of `E_p` on `U(ι)` for `p > 2`. -/
theorem flat_isGlobalMinOnUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp2 : 2 < p)
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hflat : IsFlat U) :
    IsGlobalMinOnUnitary p U := by
  refine ⟨hU, ?_⟩
  intro W hW
  by_cases hn : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    simp [entryEnergy]
  · have hpos : 0 < Fintype.card ι := Nat.pos_of_ne_zero hn
    have hc : 0 < (Fintype.card ι : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hpos)
    have hq1 : 1 < p / 2 := by linarith
    have hsum :
        (∑ i : ι, ∑ j : ι, (((Fintype.card ι : ℝ)⁻¹) ^ (p / 2) +
            (p / 2) * ((Fintype.card ι : ℝ)⁻¹) ^ (p / 2 - 1) *
              (‖W i j‖ ^ 2 - (Fintype.card ι : ℝ)⁻¹))) ≤ entryEnergy p W := by
      unfold entryEnergy
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [← norm_sq_rpow_half (W i j) p]
      exact tangent_le_rpow_of_one_lt hq1 hc (sq_nonneg _)
    have hzero :
        (∑ i : ι, ∑ j : ι, (p / 2) * ((Fintype.card ι : ℝ)⁻¹) ^ (p / 2 - 1) *
            (‖W i j‖ ^ 2 - (Fintype.card ι : ℝ)⁻¹)) = 0 := by
      simp_rw [← Finset.mul_sum]
      rw [unitary_sum_sub_inv_card hW hpos, mul_zero]
    rw [flat_entryEnergy_eq_const_sum hflat p]
    simp_rw [Finset.sum_add_distrib] at hsum
    rw [hzero, add_zero] at hsum
    exact hsum

theorem flat_isLocalMaxOnUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hflat : IsFlat U) :
    IsLocalMaxOnUnitary p U :=
  (flat_isGlobalMaxOnUnitary hp0 hp2 hU hflat).isLocalMaxOnUnitary

theorem flat_isLocalMinOnUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp2 : 2 < p)
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hflat : IsFlat U) :
    IsLocalMinOnUnitary p U :=
  (flat_isGlobalMinOnUnitary hp2 hU hflat).isLocalMinOnUnitary

end FlatGlobalExtremality

end TruthMines.AlmostHadamardAmplification
