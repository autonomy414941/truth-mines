/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.GaloisTorsionCoordinates
public import TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve.ComplexUniformization
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Complex periods and finite elliptic torsion coordinates

The same coordinate construction is used for algebraic division points over
rational and number-field base points. Work with their actual affine point
group, an injective comparison into the complex point group, and the given
translated division-point formula. The common construction and compatibility
proofs are independent of the choice of base point.
-/

@[expose] public section

noncomputable section

open Complex Matrix WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.EllipticArithmetic.TateCurve

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

section

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F}
variable {ω₁ : ℝ} (hω₁ : 0 < ω₁) (τ : UpperHalfPlane) {A B : ℂ}
variable (hA_τ : scaleLam ω₁ ^ 4 * tateShortA (cexp (2 * Real.pi * I * (τ : ℂ))) = A)
  (hB_τ : scaleLam ω₁ ^ 6 * tateShortB (cexp (2 * Real.pi * I * (τ : ℂ))) = B)
variable (f : W.Point →+ (shortWeierstrassCurve A B).toAffine.Point)
  (hf : Function.Injective f)

/-- A translated family of division points with the stated complex parameters
defines the native finite torsion-coordinate homomorphism by taking
differences from the unshifted division point. -/
def torsionHomOfTranslatedDivision (m : ℕ) [NeZero m] (z : ℂ)
    (P : ℤ → ℤ → W.Point)
    (hP : ∀ a₁ a₂, f (P a₁ a₂) = ellipticParamPoint hω₁ τ hA_τ hB_τ
      ((z + (a₁ : ℂ) * (ω₁ : ℂ) + (a₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m : ℂ))) :
    (Fin 2 → ZMod m) →+ torsionAddSubgroup W m where
  toFun v := ⟨P ((v 0).val : ℤ) ((v 1).val : ℤ) - P 0 0, by
    change m • (P ((v 0).val : ℤ) ((v 1).val : ℤ) - P 0 0) = 0
    apply hf
    rw [map_zero, map_nsmul, map_sub, hP, hP]
    change m • ((ellipticParamAddHom hω₁ τ hA_τ hB_τ) _ -
        (ellipticParamAddHom hω₁ τ hA_τ hB_τ) _) = 0
    rw [← map_sub, ← map_nsmul]
    change ellipticParamPoint hω₁ τ hA_τ hB_τ _ = 0
    rw [ellipticParamPoint_eq_zero_iff]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    refine ⟨((v 0).val : ℤ), ((v 1).val : ℤ), ?_⟩
    rw [nsmul_eq_mul]
    field_simp [hm_ne]; ring⟩
  map_zero' := by
    apply Subtype.ext
    change P ((0 : ZMod m).val : ℤ) ((0 : ZMod m).val : ℤ) - P 0 0 = 0
    simp
  map_add' v w := by
    apply Subtype.ext
    apply hf
    change f (P (((v + w) 0).val : ℤ) (((v + w) 1).val : ℤ) -
        P 0 0) =
      f ((P ((v 0).val : ℤ) ((v 1).val : ℤ) - P 0 0) +
        (P ((w 0).val : ℤ) ((w 1).val : ℤ) - P 0 0))
    simp only [map_add, map_sub, hP]
    let φ := ellipticParamAddHom hω₁ τ hA_τ hB_τ
    change φ _ - φ _ = (φ _ - φ _) + (φ _ - φ _)
    rw [← map_sub, ← map_sub, ← map_sub, ← map_add, ← sub_eq_zero, ← map_sub]
    change ellipticParamPoint hω₁ τ hA_τ hB_τ _ = 0
    rw [ellipticParamPoint_eq_zero_iff]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hmod : ∀ j : Fin 2, ∃ qj : ℤ,
        (((v + w) j).val : ℤ) - ((v j).val : ℤ) - ((w j).val : ℤ) = (m : ℤ) * qj := by
      intro j
      have hdvd : (m : ℤ) ∣ (((v + w) j).val : ℤ) - (((v j).val : ℤ) + ((w j).val : ℤ)) := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_
        push_cast; simp [Pi.add_apply]
      obtain ⟨qj, hqj⟩ := hdvd
      exact ⟨qj, by linarith⟩
    obtain ⟨q₀, hq₀⟩ := hmod 0
    obtain ⟨q₁, hq₁⟩ := hmod 1
    refine ⟨q₀, q₁, ?_⟩
    have hq₀C : ((((v + w) 0).val : ℤ) : ℂ) - (((v 0).val : ℤ) : ℂ) - (((w 0).val : ℤ) : ℂ) =
        (m : ℂ) * (q₀ : ℂ) := by exact_mod_cast hq₀
    have hq₁C : ((((v + w) 1).val : ℤ) : ℂ) - (((v 1).val : ℤ) : ℂ) - (((w 1).val : ℤ) : ℂ) =
        (m : ℂ) * (q₁ : ℂ) := by exact_mod_cast hq₁
    field_simp [hm_ne]
    linear_combination (ω₁ : ℂ) * hq₀C + ((ω₁ : ℂ) * (τ : ℂ)) * hq₁C

/-- The complex image of the torsion coordinate is independent of the
base point of the translated division family. -/
theorem map_torsionHomOfTranslatedDivision (m : ℕ) [NeZero m] (z : ℂ)
    (P : ℤ → ℤ → W.Point)
    (hP : ∀ a₁ a₂, f (P a₁ a₂) = ellipticParamPoint hω₁ τ hA_τ hB_τ
      ((z + (a₁ : ℂ) * (ω₁ : ℂ) + (a₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m : ℂ)))
    (v : Fin 2 → ZMod m) :
    f ((torsionHomOfTranslatedDivision hω₁ τ hA_τ hB_τ f hf m z P hP) v).1 =
      ellipticParamPoint hω₁ τ hA_τ hB_τ
        ((((v 0).val : ℂ) * (ω₁ : ℂ) + ((v 1).val : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m : ℂ)) := by
  change f (P ((v 0).val : ℤ) ((v 1).val : ℤ) - P 0 0) = _
  rw [map_sub, hP, hP]
  change (ellipticParamAddHom hω₁ τ hA_τ hB_τ) _ - (ellipticParamAddHom hω₁ τ hA_τ hB_τ) _ =
    (ellipticParamAddHom hω₁ τ hA_τ hB_τ) _
  rw [← map_sub]
  congr 1; push_cast; ring

/-- Injectivity follows from the actual rank-two complex period lattice,
for any torsion homomorphism with these complex coordinates. -/
theorem torsionHom_injective_of_complexImage (m : ℕ) [NeZero m]
    (T : (Fin 2 → ZMod m) →+ torsionAddSubgroup W m)
    (hT : ∀ v : Fin 2 → ZMod m, f (T v).1 =
      ellipticParamPoint hω₁ τ hA_τ hB_τ
        ((((v 0).val : ℂ) * (ω₁ : ℂ) + ((v 1).val : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m : ℂ))) :
    Function.Injective T := by
  rw [injective_iff_map_eq_zero]
  intro v hv0
  have h0C : f (T v).1 = 0 := by
    rw [hv0]; exact map_zero (f)
  rw [hT, ellipticParamPoint_eq_zero_iff] at h0C
  obtain ⟨k₁, k₂, hk⟩ := h0C
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hmul : ((v 0).val : ℂ) * (ω₁ : ℂ) + ((v 1).val : ℂ) * ((ω₁ : ℂ) * (τ : ℂ)) =
      (m : ℂ) * ((k₁ : ℂ) * (ω₁ : ℂ) + (k₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) := by
    have hk' := (div_eq_iff hm_ne).mp hk
    linear_combination hk'
  have him := congrArg Complex.im hmul
  simp only [Complex.add_im, Complex.mul_im, Complex.natCast_im, Complex.natCast_re,
    Complex.intCast_im, Complex.intCast_re, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_mul, add_zero, zero_add] at him
  have hω₂_im : ω₁ * (τ : ℂ).im ≠ 0 := (mul_pos hω₁ τ.im_pos).ne'
  have hv₁_R : ((v 1).val : ℝ) = (m : ℝ) * (k₂ : ℝ) :=
    mul_right_cancel₀ hω₂_im (by linarith)
  have hv₁_Z : ((v 1).val : ℤ) = (m : ℤ) * k₂ := by exact_mod_cast hv₁_R
  have hv₁_C : ((v 1).val : ℂ) = (m : ℂ) * (k₂ : ℂ) := by exact_mod_cast hv₁_Z
  have hv₀_C : ((v 0).val : ℂ) * (ω₁ : ℂ) = (m : ℂ) * (k₁ : ℂ) * (ω₁ : ℂ) := by
    linear_combination hmul - ((ω₁ : ℂ) * (τ : ℂ)) * hv₁_C
  have hv₀_Z : ((v 0).val : ℤ) = (m : ℤ) * k₁ := by
    have hC := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hω₁.ne') hv₀_C
    exact_mod_cast hC
  ext j
  fin_cases j <;> dsimp
  · rw [← ZMod.natCast_zmod_val (v 0)]
    have : (((v 0).val : ℤ) : ZMod m) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr ⟨k₁, hv₀_Z⟩
    simpa using this
  · rw [← ZMod.natCast_zmod_val (v 1)]
    have : (((v 1).val : ℤ) : ZMod m) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr ⟨k₂, hv₁_Z⟩
    simpa using this

include hf in
/-- Reduction between two finite torsion levels is the actual multiplication
map on the elliptic points under their period coordinates. -/
theorem div_nsmul_torsionHom_of_complexImage {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (T₁ : (Fin 2 → ZMod m₁) →+ torsionAddSubgroup W m₁)
    (T₂ : (Fin 2 → ZMod m₂) →+ torsionAddSubgroup W m₂)
    (hT₁ : ∀ v : Fin 2 → ZMod m₁, f (T₁ v).1 =
      ellipticParamPoint hω₁ τ hA_τ hB_τ
        ((((v 0).val : ℂ) * (ω₁ : ℂ) + ((v 1).val : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m₁ : ℂ)))
    (hT₂ : ∀ v : Fin 2 → ZMod m₂, f (T₂ v).1 =
      ellipticParamPoint hω₁ τ hA_τ hB_τ
        ((((v 0).val : ℂ) * (ω₁ : ℂ) + ((v 1).val : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m₂ : ℂ)))
    (hdvd : m₁ ∣ m₂) (v : Fin 2 → ZMod m₂) :
    (m₂ / m₁) • (T₂ v).1 = (T₁ (fun j ↦ (v j).cast)).1 := by
  apply hf
  rw [map_nsmul, hT₂, hT₁,
    ← ellipticParamPoint_nsmul]
  let φ := ellipticParamAddHom hω₁ τ hA_τ hB_τ
  change φ _ = φ _
  rw [← sub_eq_zero, ← map_sub]
  change ellipticParamPoint hω₁ τ hA_τ hB_τ _ = 0
  rw [ellipticParamPoint_eq_zero_iff]
  have hm₁ : (m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m₁)
  have hm₂ : (m₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m₂)
  have hmod : ∀ j : Fin 2, ∃ qj : ℤ,
      ((v j).val : ℤ) - (((v j).cast : ZMod m₁).val : ℤ) = (m₁ : ℤ) * qj := by
    intro j
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m₁).mp ?_
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.cast_eq_val, ZMod.natCast_val, sub_self]
  obtain ⟨q₀, hq₀⟩ := hmod 0
  obtain ⟨q₁, hq₁⟩ := hmod 1
  refine ⟨q₀, q₁, ?_⟩
  have hq₀C : ((v 0).val : ℂ) - (((v 0).cast : ZMod m₁).val : ℂ) = (m₁ : ℂ) * (q₀ : ℂ) := by
    exact_mod_cast hq₀
  have hq₁C : ((v 1).val : ℂ) - (((v 1).cast : ZMod m₁).val : ℂ) = (m₁ : ℂ) * (q₁ : ℂ) := by
    exact_mod_cast hq₁
  rw [Nat.cast_div hdvd hm₁]
  field_simp [hm₁, hm₂]
  linear_combination (ω₁ : ℂ) * hq₀C + ((ω₁ : ℂ) * (τ : ℂ)) * hq₁C

/-- The compatible multiplication rule also identifies a lower-level torsion
coordinate with the corresponding embedded higher-level coordinate. -/
theorem torsionHom_mul_quot_of_div {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (T₁ : (Fin 2 → ZMod m₁) →+ torsionAddSubgroup W m₁)
    (T₂ : (Fin 2 → ZMod m₂) →+ torsionAddSubgroup W m₂)
    (hdvd : m₁ ∣ m₂)
    (hdiv : ∀ v : Fin 2 → ZMod m₂,
      (m₂ / m₁) • (T₂ v).1 = (T₁ (fun j ↦ (v j).cast)).1)
    (u : Fin 2 → ZMod m₁) :
    (T₂ (fun j ↦ ((m₂ / m₁ : ℕ) : ZMod m₂) * ((u j).val : ZMod m₂))).1 =
      (T₁ u).1 := by
  have hsmul : (fun j : Fin 2 ↦ ((m₂ / m₁ : ℕ) : ZMod m₂) * ((u j).val : ZMod m₂)) =
      (m₂ / m₁) • (fun j : Fin 2 ↦ ((u j).val : ZMod m₂)) := by
    ext j; simp [Pi.smul_apply, nsmul_eq_mul]
  rw [hsmul, map_nsmul, AddSubgroup.coe_nsmul, hdiv]
  congr 2
  ext j
  rw [ZMod.cast_natCast hdvd, ZMod.natCast_zmod_val]

include hf in
/-- A member of any translated division family differs from its origin by
the torsion coordinate of its integer shifts, reduced modulo the level. -/
theorem translatedDivision_eq_add_torsionHom_of_complexImage (m : ℕ) [NeZero m]
    (z : ℂ) (P : ℤ → ℤ → W.Point)
    (hP : ∀ a₁ a₂, f (P a₁ a₂) = ellipticParamPoint hω₁ τ hA_τ hB_τ
      ((z + (a₁ : ℂ) * (ω₁ : ℂ) + (a₂ : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m : ℂ)))
    (T : (Fin 2 → ZMod m) →+ torsionAddSubgroup W m)
    (hT : ∀ v : Fin 2 → ZMod m, f (T v).1 =
      ellipticParamPoint hω₁ τ hA_τ hB_τ
        ((((v 0).val : ℂ) * (ω₁ : ℂ) + ((v 1).val : ℂ) * ((ω₁ : ℂ) * (τ : ℂ))) / (m : ℂ)))
    (a₁ a₂ : ℤ) :
    P a₁ a₂ = P 0 0 + (T ![(a₁ : ZMod m), (a₂ : ZMod m)]).1 := by
  apply hf
  rw [map_add, hP, hP,
    hT]
  let φ := ellipticParamAddHom hω₁ τ hA_τ hB_τ
  change φ _ = φ _ + φ _
  rw [← map_add, ← sub_eq_zero, ← map_sub]
  change ellipticParamPoint hω₁ τ hA_τ hB_τ _ = 0
  rw [ellipticParamPoint_eq_zero_iff]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  obtain ⟨q₀, hq₀⟩ : (m : ℤ) ∣ a₁ - ((a₁ : ZMod m).val : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_
    push_cast; simp
  obtain ⟨q₁, hq₁⟩ : (m : ℤ) ∣ a₂ - ((a₂ : ZMod m).val : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ?_
    push_cast; simp
  refine ⟨q₀, q₁, ?_⟩
  have hq₀C : (a₁ : ℂ) - ((a₁ : ZMod m).val : ℂ) = (m : ℂ) * (q₀ : ℂ) := by exact_mod_cast hq₀
  have hq₁C : (a₂ : ℂ) - ((a₂ : ZMod m).val : ℂ) = (m : ℂ) * (q₁ : ℂ) := by exact_mod_cast hq₁
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hm]
  linear_combination (ω₁ : ℂ) * hq₀C + ((ω₁ : ℂ) * (τ : ℂ)) * hq₁C

end

end TruthMines.Core.NumberTheory.EllipticArithmetic
