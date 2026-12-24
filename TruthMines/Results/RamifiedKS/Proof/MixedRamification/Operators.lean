module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Normal
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Scale
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Uniform

/-!
# The real multiplication operator on the rational six-space

Express the comparison of normalized polarizations by integral matrix
identities before changing scale.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open Matrix
open scoped Matrix

abbrev Six := Fin 6 → ℚ

def action (A : Sq 6) : Module.End ℚ Six := (scalar ℚ A).mulVecLin

def radical : Sq 6 := unitTwice - 1

/-- Real multiplication by the positive square root at the distinguished place. -/
def sqrtFive : Module.End ℚ Six := action radical

theorem scalar_z (m : ℤ) (A : Sq 6) : scalar ℚ (m • A) = (m : ℚ) • scalar ℚ A := by
  ext i j
  simp only [scalar_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]

theorem action_mul (A B : Sq 6) (x : Six) :
    action (A * B) x = action A (action B x) := by
  simp only [action, mulVecLin_apply, scalar, map_mul, mulVec_mulVec]

theorem action_expansion (m n : ℤ) (A : Sq 6) (x : Six) :
    action (m • (1 : Sq 6) + n • A) x = (m : ℚ) • x + (n : ℚ) • action A x := by
  have e : scalar ℚ (m • (1 : Sq 6) + n • A) =
      (m : ℚ) • 1 + (n : ℚ) • scalar ℚ A := by
    rw [scalar, map_add]
    change scalar ℚ (m • (1 : Sq 6)) + scalar ℚ (n • A) = _
    rw [scalar_z, scalar_z, scalar, map_one]
  simp only [action, mulVecLin_apply, e, add_mulVec, smul_mulVec, one_mulVec]

theorem square_five (x : Six) : sqrtFive (sqrtFive x) = (5 : ℚ) • x := by
  have h : radical * radical = (5 : ℤ) • (1 : Sq 6) := by
    apply Entries.ext
    rw [Entries.product_eval]
    decide +kernel
  rw [sqrtFive, ← action_mul, h, action, mulVecLin_apply, scalar_z, scalar, map_one, smul_mulVec,
    one_mulVec, Int.cast_ofNat]

theorem form_transformed (A X : Sq 6) (x : Six) :
    form ℚ A (action X x) = form ℚ (Xᵀ * A * X) x := by
  have e : scalar ℚ (Xᵀ * A * X) = (scalar ℚ X)ᵀ * scalar ℚ A * scalar ℚ X := by
    rw [scalar, map_mul, map_mul]
    rfl
  rw [action, mulVecLin_apply, form_apply, form_apply, e, dotProduct_mulVec, vecMul_mulVec,
    ← mulVec_mulVec]
  exact (dotProduct_mulVec x ((scalar ℚ X)ᵀ * scalar ℚ A) (scalar ℚ X *ᵥ x)).symm

theorem multiplication {A : Sq 6} (e : radicalᵀ * A * radical = (5 : ℤ) • A) (m : ℤ) :
    KS.RM (form ℚ (m • A)) sqrtFive 5 := by
  refine ⟨by norm_num, square_five, fun x => ?_⟩
  rw [form_scale, sqrtFive, form_transformed, e, form_scale, form_scale, Int.cast_ofNat, mul_left_comm]

theorem matrix_polar {A R X : Sq 6} {k : ℤ}
    (e₁ : Xᵀ * R = k • A) (e₂ : R * X = k • A) (x : Six) :
    QuadraticMap.polar (form ℚ R) (action X x) x = 2 * k * form ℚ A x := by
  have l : (scalar ℚ X)ᵀ * scalar ℚ R = (k : ℚ) • scalar ℚ A := by
    rw [← scalar_z, ← e₁]
    unfold scalar
    rw [map_mul]
    rfl
  have r : scalar ℚ R * scalar ℚ X = (k : ℚ) • scalar ℚ A := by
    rw [← scalar_z, ← e₂]
    unfold scalar
    rw [map_mul]
  rw [QuadraticMap.polar, action, mulVecLin_apply]
  simp only [form_apply, mulVec_add, add_dotProduct, dotProduct_add]
  have h₁ : (scalar ℚ X *ᵥ x) ⬝ᵥ scalar ℚ R *ᵥ x = k * (x ⬝ᵥ scalar ℚ A *ᵥ x) := by
    rw [dotProduct_mulVec, vecMul_mulVec, l, ← dotProduct_mulVec, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  have h₂ : x ⬝ᵥ scalar ℚ R *ᵥ scalar ℚ X *ᵥ x = k * (x ⬝ᵥ scalar ℚ A *ᵥ x) := by
    rw [mulVec_mulVec, r, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [h₁, h₂]
  ring

end

end TruthMines.MixedRamification
