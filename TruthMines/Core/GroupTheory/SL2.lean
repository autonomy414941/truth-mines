/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elementary transvections and perfectness of `SL₂`

The upper and lower coordinates are the native Mathlib transvections in dimension two.
The Borel generation criterion and finite-field perfectness specialize Mathlib's
transvection induction and commutator theorem. The image consequence is used by
both the rational and arbitrary number-field elliptic Galois-image arguments.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.GroupTheory.SL2

open Matrix
open scoped MatrixGroups

/-- Upper transvection `!![1, b; 0, 1]`, specialized from Mathlib. -/
abbrev upperTransvection {R : Type*} [CommRing R] (b : R) : SL(2, R) :=
  SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one b

/-- Lower transvection `!![1, 0; b, 1]`, specialized from Mathlib. -/
abbrev lowerTransvection {R : Type*} [CommRing R] (b : R) : SL(2, R) :=
  SpecialLinearGroup.transvection (i := (1 : Fin 2)) (j := 0) one_ne_zero b

theorem upperTransvection_coe {R : Type*} [CommRing R] (b : R) :
    (upperTransvection b : Matrix (Fin 2) (Fin 2) R) = !![1, b; 0, 1] := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [upperTransvection, SpecialLinearGroup.transvection, Matrix.transvection, Matrix.single]

theorem lowerTransvection_coe {R : Type*} [CommRing R] (b : R) :
    (lowerTransvection b : Matrix (Fin 2) (Fin 2) R) = !![1, 0; b, 1] := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [lowerTransvection, SpecialLinearGroup.transvection, Matrix.transvection, Matrix.single]

private theorem transvection_pow_nat {R : Type*} [CommRing R] {i j : Fin 2}
    (hij : i ≠ j) (b : R) (n : ℕ) :
    SpecialLinearGroup.transvection hij b ^ n =
      SpecialLinearGroup.transvection hij ((n : R) * b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, SpecialLinearGroup.transvection_add]

theorem upperTransvection_pow_nat {R : Type*} [CommRing R] (b : R) (n : ℕ) :
    upperTransvection b ^ n = upperTransvection ((n : R) * b) :=
  transvection_pow_nat _ _ _

theorem lowerTransvection_pow_nat {R : Type*} [CommRing R] (b : R) (n : ℕ) :
    lowerTransvection b ^ n = lowerTransvection ((n : R) * b) :=
  transvection_pow_nat _ _ _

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
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact (hij rfl).elim

/-- Upper and lower transvections generate the actual special linear group over a field. -/
theorem sl2_mem_of_transvections {F : Type*} [Field F] {H : Subgroup SL(2, F)}
    (hU : ∀ b : F, upperTransvection b ∈ H)
    (hL : ∀ b : F, lowerTransvection b ∈ H) (A : SL(2, F)) : A ∈ H := by
  refine Matrix.SL2.transvection_induction (fun X ↦ X ∈ H) (fun i j hij t ↦ ?_)
    (fun X Y hX hY ↦ mul_mem hX hY) A
  rcases eq_upper_or_lowerTransvection_of_fin2 i j hij t with heq | heq
  · rw [heq]; exact hU t
  · rw [heq]; exact hL t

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
    simp only [Fin.forall_fin_two, upperTransvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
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
      simp only [Fin.forall_fin_two, upperTransvection_coe, lowerTransvection_coe, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨⟨by field_simp [hc]; try ring, by ring⟩,
        ⟨by field_simp [hc]; try ring, by field_simp [hc]; try ring⟩⟩
    rwa [← hconj_eq]
  rw [eq_top_iff]
  intro A _
  exact sl2_mem_of_transvections hU hL A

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


/-- An image containing the native `SL₂` has a commutator subgroup containing it too,
for every prime `ℓ ≥ 5`. -/
theorem sl2_range_le_commutator {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 5 ≤ ℓ)
    {H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod ℓ))}
    (hH : Matrix.SpecialLinearGroup.toGL.range ≤ H) :
    Matrix.SpecialLinearGroup.toGL.range ≤ ⁅H, H⁆ := by
  rintro _ ⟨s, rfl⟩
  have hs : s ∈ commutator SL(2, ZMod ℓ) := by
    rw [sl2_zmod_commutator_eq_top hℓ]
    trivial
  have himg : Matrix.SpecialLinearGroup.toGL s ∈
      (commutator SL(2, ZMod ℓ)).map Matrix.SpecialLinearGroup.toGL :=
    ⟨s, hs, rfl⟩
  rw [map_commutator_eq] at himg
  exact Subgroup.commutator_mono hH hH himg

end TruthMines.Core.GroupTheory.SL2

end
