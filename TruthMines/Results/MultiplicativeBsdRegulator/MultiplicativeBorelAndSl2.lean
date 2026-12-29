module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases

set_option autoImplicit false

/-!
# Multiplicative Borel–`SL₂` Dichotomy, Perfectness, and Vélu Exponential Cutoff

For an elliptic curve `E / ℚ` with potentially multiplicative reduction `v_p(j(E)) = -n_p < 0`, the downstream local Tate
uniformization argument passes to the Tate model `E_{q_E}` after at most a
quadratic extension or twist (`Core.NumberTheory.EllipticArithmetic.TateCurve.Padic`,
`Core.NumberTheory.EllipticArithmetic.TateCurve.Coordinates`) and obtains in the mod-`ℓ`
Galois image (`ℓ ∤ 6 p n_p Δ`) the upper unipotent transvection group `U_ℓ⁺` fixing the
unique local Tate `μ_ℓ`-line `L_{1, ℓ} ⊂ E[ℓ]`. This module proves the Borel–`SL₂` generation
criterion, `SL(2, ZMod ℓ)` perfectness (`ℓ ≥ 5`), and the exponential-vs-polynomial Vélu cutoff.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.MultiplicativeBsdRegulator

open Matrix Filter
open scoped MatrixGroups BigOperators

/-! ## Section 1: Elementary Borel–`SL₂` Generation Criterion and Perfectness -/

section Sl2BorelDichotomy

/-- Upper unipotent transvection `u⁺(b) = !![1, b; 0, 1] ∈ SL(2, R)`. -/
def upperTransvection {R : Type*} [CommRing R] (b : R) : SL(2, R) :=
  ⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- Lower unipotent transvection `u⁻(s) = !![1, 0; s, 1] ∈ SL(2, R)`. -/
def lowerTransvection {R : Type*} [CommRing R] (s : R) : SL(2, R) :=
  ⟨!![1, 0; s, 1], by simp [Matrix.det_fin_two_of]⟩

@[simp] theorem upperTransvection_zero {R : Type*} [CommRing R] :
    upperTransvection (0 : R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperTransvection]

theorem upperTransvection_add {R : Type*} [CommRing R] (a b : R) :
    upperTransvection (a + b) = upperTransvection a * upperTransvection b := by
  ext i j
  change (upperTransvection (a + b) : Matrix (Fin 2) (Fin 2) R) i j =
    ((upperTransvection a : Matrix (Fin 2) (Fin 2) R) *
      (upperTransvection b : Matrix (Fin 2) (Fin 2) R)) i j
  fin_cases i <;> fin_cases j <;> simp [upperTransvection, add_comm]

theorem upperTransvection_pow_nat {R : Type*} [CommRing R] (b : R) (n : ℕ) :
    upperTransvection b ^ n = upperTransvection ((n : R) * b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, upperTransvection_add]

theorem upperTransvection_mem_of_one_mem_zmod {ℓ : ℕ} [NeZero ℓ]
    (H : Subgroup SL(2, ZMod ℓ)) (h1 : upperTransvection (1 : ZMod ℓ) ∈ H)
    (b : ZMod ℓ) : upperTransvection b ∈ H := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod ℓ) = b := ⟨b.val, ZMod.natCast_zmod_val b⟩
  have hpow : upperTransvection (1 : ZMod ℓ) ^ n ∈ H := pow_mem h1 n
  simpa only [upperTransvection_pow_nat, mul_one] using hpow

theorem eq_upper_or_lowerTransvection_of_fin2 {R : Type*} [CommRing R]
    (i j : Fin 2) (hij : i ≠ j) (c : R) :
    SpecialLinearGroup.transvection hij c = upperTransvection c ∨
      SpecialLinearGroup.transvection hij c = lowerTransvection c := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · left
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [SpecialLinearGroup.transvection, Matrix.transvection, Matrix.single, upperTransvection]
  · right
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [SpecialLinearGroup.transvection, Matrix.transvection, Matrix.single, lowerTransvection]
  · exact (hij rfl).elim

/-- **Elementary Borel–`SL₂` Dichotomy Theorem**:
Over any field `F`, a subgroup `H ≤ SL(2, F)` containing all upper transvections `!![1, b; 0, 1]`
either fixes the line `F · e₀` (`∀ g ∈ H, g 1 0 = 0`) or equals all of `SL(2, F)`. -/
theorem sl2_eq_top_of_upperTransvections_and_not_fixing_e0 {F : Type*} [Field F]
    (H : Subgroup SL(2, F)) (hU : ∀ b : F, upperTransvection b ∈ H)
    (hmove : ∃ g ∈ H, (g : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0) :
    H = ⊤ := by
  obtain ⟨g, hgH, hc⟩ := hmove
  set a : F := (g : Matrix (Fin 2) (Fin 2) F) 0 0
  set b : F := (g : Matrix (Fin 2) (Fin 2) F) 0 1
  set c : F := (g : Matrix (Fin 2) (Fin 2) F) 1 0
  set d : F := (g : Matrix (Fin 2) (Fin 2) F) 1 1
  have hdet : a * d - b * c = 1 := by
    have hd := g.2
    rw [Matrix.det_fin_two] at hd
    exact hd
  -- Row-col elimination puts the Weyl element w = !![0, -c⁻¹; c, 0] inside H.
  let w : SL(2, F) := upperTransvection (-a * c⁻¹) * g * upperTransvection (-d * c⁻¹)
  have hwH : w ∈ H := mul_mem (mul_mem (hU _) hgH) (hU _)
  have hw_mat : (w : Matrix (Fin 2) (Fin 2) F) = !![0, -c⁻¹; c, 0] := by
    have hbc : b - a * c⁻¹ * d = -c⁻¹ := by
      field_simp [hc]
      linear_combination -hdet
    change (upperTransvection (-a * c⁻¹) : Matrix (Fin 2) (Fin 2) F) *
      (g : Matrix (Fin 2) (Fin 2) F) *
      (upperTransvection (-d * c⁻¹) : Matrix (Fin 2) (Fin 2) F) = !![0, -c⁻¹; c, 0]
    rw [← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, upperTransvection, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change ((1 : F) * a + (-a * c⁻¹) * c) * 1 + ((1 : F) * b + (-a * c⁻¹) * d) * 0 = 0
      field_simp [hc]; try ring
    · change ((1 : F) * a + (-a * c⁻¹) * c) * (-d * c⁻¹) + ((1 : F) * b + (-a * c⁻¹) * d) * 1 =
          -c⁻¹
      have h00 : (1 : F) * a + (-a * c⁻¹) * c = 0 := by field_simp [hc]; try ring
      rw [h00, zero_mul, zero_add, mul_one, one_mul]
      linear_combination hbc
    · change ((0 : F) * a + 1 * c) * 1 + ((0 : F) * b + 1 * d) * 0 = c
      ring
    · change ((0 : F) * a + 1 * c) * (-d * c⁻¹) + ((0 : F) * b + 1 * d) * 1 = 0
      field_simp [hc]; try ring
  have hw_inv_mat : ((w⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = !![0, c⁻¹; -c, 0] := by
    rw [SpecialLinearGroup.coe_inv, hw_mat, Matrix.adjugate_fin_two]
    rw [← Matrix.ext_iff]
    simp
  -- Conjugating upperTransvection (-s * (c ^ 2)⁻¹) by w produces every lowerTransvection s!
  have hL : ∀ s : F, lowerTransvection s ∈ H := fun s ↦ by
    have hconj_mem : w * upperTransvection (-s * (c ^ 2)⁻¹) * w⁻¹ ∈ H :=
      mul_mem (mul_mem hwH (hU _)) (inv_mem hwH)
    have hconj_eq : w * upperTransvection (-s * (c ^ 2)⁻¹) * w⁻¹ = lowerTransvection s := by
      apply Subtype.ext
      change (w : Matrix (Fin 2) (Fin 2) F) *
        (upperTransvection (-s * (c ^ 2)⁻¹) : Matrix (Fin 2) (Fin 2) F) *
        ((w⁻¹ : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
        (lowerTransvection s : Matrix (Fin 2) (Fin 2) F)
      rw [hw_mat, hw_inv_mat, ← Matrix.ext_iff]
      simp only [Fin.forall_fin_two, upperTransvection, lowerTransvection, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨⟨by field_simp [hc]; try ring, by ring⟩,
        ⟨by field_simp [hc]; try ring, by field_simp [hc]; try ring⟩⟩
    rwa [← hconj_eq]
  rw [eq_top_iff]
  intro A _
  refine Matrix.SL2.transvection_induction (fun X ↦ X ∈ H) (fun i j hij t ↦ ?_)
    (fun X Y hX hY ↦ mul_mem hX hY) A
  rcases eq_upper_or_lowerTransvection_of_fin2 i j hij t with heq | heq
  · rw [heq]; exact hU t
  · rw [heq]; exact hL t

/-- Embedding `SL(2, R) →* GL (Fin 2) R`. -/
def sl2ToGL {R : Type*} [CommRing R] : SL(2, R) →* Matrix.GeneralLinearGroup (Fin 2) R :=
  Matrix.SpecialLinearGroup.toGL

/-- **Perfectness of `SL(2, ZMod ℓ)` for `ℓ ≥ 5`**:
The commutator subgroup of `SL(2, ZMod ℓ)` is `⊤` whenever `ℓ ≥ 5` is prime. -/
theorem sl2_zmod_commutator_eq_top {ℓ : ℕ} [Fact (Nat.Prime ℓ)] (hℓ : 5 ≤ ℓ) :
    commutator SL(2, ZMod ℓ) = ⊤ := by
  have hp : Nat.Prime ℓ := Fact.out
  have h2 : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0)
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h2sq : (2 : ZMod ℓ) ^ 2 ≠ 1 := by
    intro h1
    have h3 : ((3 : ℕ) : ZMod ℓ) = 0 := by
      have hsub : (2 : ZMod ℓ) ^ 2 - 1 = 0 := sub_eq_zero.mpr h1
      have heq3 : ((3 : ℕ) : ZMod ℓ) = (2 : ZMod ℓ) ^ 2 - 1 := by norm_num
      rw [heq3]
      exact hsub
    have hdvd : ℓ ∣ 3 := (ZMod.natCast_eq_zero_iff 3 ℓ).mp h3
    have hle : ℓ ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  exact Matrix.SL2.commutator_eq_top h2 h2sq

end Sl2BorelDichotomy

/-! ## Section 2: Vélu Exponential-vs-Polynomial Cutoff -/

section VeluExponentialCutoff

/-- **Eventual Exponential-vs-Polynomial Vélu Cutoff**:
For `p ≥ 2`, `n_p ≥ 1`, any exponent `d : ℕ`, and any constant `M : ℝ`, for all sufficiently large
`ℓ : ℕ`, `M * (ℓ : ℝ) ^ d < (p : ℝ) ^ (n_p * ℓ)`. -/
theorem eventually_const_mul_pow_lt_exp_mul {p n_p d : ℕ} (hp : 2 ≤ p) (hnp : 1 ≤ n_p)
    (M : ℝ) :
    ∀ᶠ ℓ : ℕ in atTop, M * (ℓ : ℝ) ^ d < (p : ℝ) ^ (n_p * ℓ) := by
  set r : ℝ := (p : ℝ) ^ n_p
  have hr_gt_one : 1 < r := by
    dsimp only [r]
    have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
    exact one_lt_pow₀ hp_gt (by omega : n_p ≠ 0)
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt_one
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hlim : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ d / r ^ ℓ) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d hr_gt_one
  filter_upwards [hlim.eventually (gt_mem_nhds (one_div_pos.mpr hM'_pos))] with ℓ hℓ
  have h1 : (ℓ : ℝ) ^ d < (1 / M') * r ^ ℓ :=
    (div_lt_iff₀ (pow_pos hr_pos ℓ)).mp hℓ
  have h2 : M' * (ℓ : ℝ) ^ d < r ^ ℓ := by
    calc M' * (ℓ : ℝ) ^ d < M' * ((1 / M') * r ^ ℓ) :=
          mul_lt_mul_of_pos_left h1 hM'_pos
      _ = r ^ ℓ := by field_simp [hM'_pos.ne']
  calc M * (ℓ : ℝ) ^ d ≤ M' * (ℓ : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right (le_max_left M 1) (pow_nonneg (Nat.cast_nonneg ℓ) d)
    _ < r ^ ℓ := h2
    _ = (p : ℝ) ^ (n_p * ℓ) := by dsimp only [r]; rw [← pow_mul]

end VeluExponentialCutoff

end TruthMines.Results.MultiplicativeBsdRegulator

end
