module

public import TruthMines.MixedRamification.Normal
public import Mathlib.Tactic.Ring

/-!
# A rational embedding of the partner into the eight-dimensional locus

In diagonal coordinates the ambient form is two positive and six negative
unit squares, or two hyperbolic planes and four negative unit squares.
An integral rectangular matrix checks the embedding with denominator 12.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open Matrix
open scoped Matrix

def ambient : Sq 8 := diagonal ![1, 1, -1, -1, -1, -1, -1, -1]

theorem ambient_apply {K : Type} [Field K] (x : Fin 8 → K) :
    form K ambient x = x 0^2 + x 1^2 - x 2^2 - x 3^2 - x 4^2 - x 5^2 - x 6^2 - x 7^2 := by
  rw [ambient, form_diagonal]
  norm_num [Fin.sum_univ_succ]
  ring

def columns : Rect 8 6 := Entries.read 8 6
  [[-252, -432, -66, -64, -32, -14],
   [315, -807, -312, -82, -29, 397],
   [-18, -30, 0, 8, 10, -14],
   [-180, -408, -78, -64, -32, 22],
   [-150, 558, 208, 72, 34, -242],
   [312, -480, -208, -36, -4, 296],
   [108, 36, 0, 36, 12, 84],
   [33, 363, 104, 42, 17, -73]]

private def dual : Rect 6 6 := Entries.read 6 6
  [[-52, 34, -102, 78, 0, 0],
   [34, -18, 54, -51, 0, 0],
   [-102, 54, -282, 303, -90, -30],
   [78, -51, 303, -222, 30, -45],
   [0, 0, -90, 30, -60, 90],
   [0, 0, -30, -45, 90, 30]]

private theorem gram : columnsᵀ * ambient * columns = (12 : ℤ)^2 • partner := by
  apply Entries.ext
  rw [Entries.product_eval, Entries.product_eval]
  decide +kernel

private theorem inverse : dual * partner = (330 : ℤ) • (1 : Sq 6) := by
  apply Entries.ext
  rw [Entries.product_eval]
  decide +kernel

def inclusion : Matrix (Fin 8) (Fin 6) ℚ :=
  (12 : ℚ)⁻¹ • columns.map (Int.castRingHom ℚ)

theorem inclusion_gram : inclusionᵀ * scalar ℚ ambient * inclusion = scalar ℚ partner := by
  have h := congrArg (fun A : Sq 6 => A.map (Int.castRingHom ℚ)) gram
  rw [Matrix.map_mul, Matrix.map_mul] at h
  have e : (columns.map (Int.castRingHom ℚ))ᵀ * scalar ℚ ambient *
      columns.map (Int.castRingHom ℚ) = (12 : ℚ)^2 • scalar ℚ partner := by
    refine h.trans ?_
    ext i j
    simp only [Matrix.map_apply, Int.coe_castRingHom, scalar_apply, Matrix.smul_apply,
      smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [inclusion, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    e, smul_smul, smul_smul, ← sq, inv_pow, inv_mul_cancel₀ (by norm_num), one_smul]

theorem inclusion_injective : Function.Injective inclusion.mulVec := by
  have e : scalar ℚ dual * scalar ℚ partner = (330 : ℚ) • (1 : Matrix (Fin 6) (Fin 6) ℚ) := by
    rw [scalar, scalar, ← map_mul, inverse]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
      Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Matrix.one_apply]
    split <;> norm_num
  intro x y h
  have he := congrArg (fun z => scalar ℚ dual *ᵥ (inclusionᵀ * scalar ℚ ambient) *ᵥ z) h
  change scalar ℚ dual *ᵥ (inclusionᵀ * scalar ℚ ambient) *ᵥ inclusion *ᵥ x =
    scalar ℚ dual *ᵥ (inclusionᵀ * scalar ℚ ambient) *ᵥ inclusion *ᵥ y at he
  simp only [mulVec_mulVec, inclusion_gram, e, smul_mulVec, one_mulVec] at he
  funext i
  exact mul_left_cancel₀ (by norm_num : (330 : ℚ) ≠ 0) (congrFun he i)

theorem partner_embedding :
    ∃ f : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 8 → ℚ), Function.Injective f ∧
      ∀ x, form ℚ ambient (f x) = form ℚ partner x := by
  refine ⟨inclusion.mulVecLin, inclusion_injective, fun x => ?_⟩
  rw [mulVecLin_apply, form_apply, form_apply, ← inclusion_gram, dotProduct_mulVec,
    vecMul_mulVec, ← mulVec_mulVec]
  exact (dotProduct_mulVec x (inclusionᵀ * scalar ℚ ambient) (inclusion *ᵥ x)).symm

end

end TruthMines.MixedRamification
