module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.SchurShape

/-!
# Central shifts of genuine spherical Whittaker functions
-/

@[expose] public section

open Matrix Set Topology
open scoped BigOperators

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

open LinearAlgebra.GeneralLinear Arith Intertwining Whittaker.Genericity Whittaker.Support

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Nv" => inversionUnipotent Fv (Fin.revPerm (n := n))

def centralMonomial (α : Fin n → ℂˣ) (z : ℤ) : ℂ :=
  ∏ i, (α i : ℂ)^z

private theorem diagonalUniform_commute (z : ℤ) (g : Gv) :
    g * torusDiagonal v (fun _ => z) = torusDiagonal v (fun _ => z) * g := by
  apply Units.ext
  change g.val * Matrix.diagonal (fun _ : Fin n => ((v.uniformizer^z : Fvˣ) : Fv)) =
    Matrix.diagonal (fun _ : Fin n => ((v.uniformizer^z : Fvˣ) : Fv)) * g.val
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  exact mul_comm _ _

private theorem borel_diag_orders (m : Fin n → ℤ) :
    (fun i => v.ord (upperBorelDiagonal n (diagonalInBorel (torusUnits v m)) i)) = m := by
  funext i
  simp [torusUnits,v.ord_zpow,v.ord_uniformizer]

private theorem positiveRootOrderSum_uniform (m : Fin n → ℤ) (z : ℤ) :
    positiveRootOrderSum (m + fun _ => z) = positiveRootOrderSum m := by
  unfold positiveRootOrderSum
  apply Finset.sum_congr rfl
  intro p hp
  simp only [Pi.add_apply]
  omega

private theorem torusHalf_uniform (m : Fin n → ℤ) (z : ℤ) :
    torusHalf v (m + fun _ => z) = torusHalf v m := by
  unfold torusHalf
  rw [borelHalfModulus_eq_zpow,borelHalfModulus_eq_zpow,borel_diag_orders,borel_diag_orders,
    positiveRootOrderSum_uniform]

private theorem center_character (α : Fin n → ℂˣ) (z : ℤ) :
    (normalizedUnramifiedCharacter v α
      (diagonalInBorel (torusUnits v (fun _ : Fin n => z))) : ℂ) = centralMonomial α z := by
  let b := diagonalInBorel (torusUnits v (fun _ : Fin n => z))
  have horders := borel_diag_orders v (fun _ : Fin n => z)
  have hHalf : borelHalfModulus v n b = 1 := by
    rw [borelHalfModulus_eq_zpow]
    change residueCardSqrt v ^ positiveRootOrderSum
      (fun i => v.ord (upperBorelDiagonal n (diagonalInBorel (torusUnits v (fun _ : Fin n => z))) i)) = 1
    rw [horders]
    simp [positiveRootOrderSum]
  change (normalizedUnramifiedCharacter v α b : ℂ) = centralMonomial α z
  rw [show normalizedUnramifiedCharacter v α b =
    unramifiedBorelCharacter v α b * borelHalfModulus v n b from rfl,hHalf,mul_one]
  change (Units.coeHom ℂ) (∏ i : Fin n, (α i)^v.ord (upperBorelDiagonal n b i)) = _
  rw [map_prod]
  simp only [Units.coeHom_apply,Units.val_zpow_eq_zpow_val]
  unfold centralMonomial
  exact Finset.prod_congr rfl (fun i _ => by rw [congrFun horders i])

private theorem center_acts (α : Fin n → ℂˣ) (z : ℤ) (f : UnramifiedPrincipalSeriesSpace v α) :
    unramifiedPrincipalSeries v α (torusDiagonal v (fun _ => z)) f =
      centralMonomial α z • f := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change value v α (g * torusDiagonal v (fun _ => z)) f = centralMonomial α z * value v α g f
  rw [diagonalUniform_commute]
  let b := diagonalInBorel (torusUnits v (fun _ : Fin n => z))
  change value v α (b.val*g) f = _
  rw [value_borel_mul,center_character]

/-- Central translation in the true spherical Whittaker function. -/
theorem normalizedTorusValue_uniform_shift (α : Fin n → ℂˣ) (ψ : Nv →* ℂˣ)
    (hψ : SmoothGeneric ψ) (m : Fin n → ℤ) (z : ℤ) :
    normalizedTorusValue v α ψ hψ (m + fun _ => z) =
      centralMonomial α z * normalizedTorusValue v α ψ hψ m := by
  unfold normalizedTorusValue
  rw [torusHalf_uniform]
  have hW :
      sphericalWhittaker v α ψ hψ (torusDiagonal v (m + fun _ => z)) =
        centralMonomial α z * sphericalWhittaker v α ψ hψ (torusDiagonal v m) := by
    rw [torusDiagonal_mul]
    unfold sphericalWhittaker
    rw [map_mul]
    change whittakerFunctional v α ψ hψ
      (unramifiedPrincipalSeries v α (torusDiagonal v m)
        (unramifiedPrincipalSeries v α (torusDiagonal v (fun _ => z))
          (normalizedSphericalVector v α).val)) = _
    rw [center_acts,LinearMap.map_smul,LinearMap.map_smul,smul_eq_mul]
  rw [hW,mul_div_assoc]

end Spherical
