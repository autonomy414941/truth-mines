module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TruthMines.Core.OperatorTheory.Resolvent

/-!
# The regular representations of a discrete group

The left and right translations of a discrete group `Γ` on the Hilbert space `ℓ²(Γ, ℂ)`, their
action on the point masses, and the matrix coefficients of the operators that commute with one of
the two actions. Right translation is the conjugate (`TruthMines.Core.OperatorTheory.conjIsometry`) of left
translation by the unitary `f ↦ f (·⁻¹)`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace ENNReal

namespace TruthMines.Core.OperatorTheory.OperatorAlgebras

/-- Reindexing the coordinates of `ℓ²` along a permutation, as a unitary. -/
def l2Reindex {α : Type*} (e : α ≃ α) :
    lp (fun _ : α => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : α => ℂ) 2 where
  toFun f := ⟨fun i => f (e i), memℓp_gen
    ((e.summable_iff (f := fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal)).mpr
      ((memℓp_gen_iff (by norm_num)).mp f.2))⟩
  invFun f := ⟨fun i => f (e.symm i), memℓp_gen
    ((e.symm.summable_iff (f := fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal)).mpr
      ((memℓp_gen_iff (by norm_num)).mp f.2))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by ext i; exact congrArg f (e.apply_symm_apply i)
  right_inv f := by ext i; exact congrArg f (e.symm_apply_apply i)
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    exact congrArg (· ^ (1 / (2 : ℝ≥0∞).toReal)) (e.tsum_eq fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal)

@[simp]
theorem l2Reindex_apply {α : Type*} (e : α ≃ α) (f : lp (fun _ : α => ℂ) 2) (i : α) :
    l2Reindex e f i = f (e i) := rfl

variable {Γ : Type*} [Group Γ]

/-- Left translation `(λ_g f)(h) = f (g⁻¹ h)` on `ℓ²(Γ)`. -/
def leftTranslation (g : Γ) : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2 :=
  (l2Reindex (Equiv.mulLeft g⁻¹)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Right translation `(ρ_g f)(h) = f (h g)` on `ℓ²(Γ)`: the conjugate of left translation by the
unitary that inverts the coordinates. -/
def rightTranslation (g : Γ) : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2 :=
  conjIsometry (l2Reindex (Equiv.inv Γ)) (leftTranslation g)

@[simp]
theorem leftTranslation_apply (g : Γ) (f : lp (fun _ : Γ => ℂ) 2) (h : Γ) :
    leftTranslation g f h = f (g⁻¹ * h) := rfl

@[simp]
theorem rightTranslation_apply (g : Γ) (f : lp (fun _ : Γ => ℂ) 2) (h : Γ) :
    rightTranslation g f h = f (h * g) := by
  rw [rightTranslation, conjIsometry_apply, l2Reindex_apply, leftTranslation_apply]
  change f ((g⁻¹ * h⁻¹)⁻¹) = f (h * g)
  rw [mul_inv_rev, inv_inv, inv_inv]

open Classical in
/-- The point mass `δ_g` in `ℓ²(Γ)`. -/
def pointMass (g : Γ) : lp (fun _ : Γ => ℂ) 2 := lp.single 2 g 1

open Classical in
omit [Group Γ] in
theorem pointMass_apply (g h : Γ) : pointMass g h = if h = g then 1 else 0 := by
  rw [pointMass, lp.coeFn_single, Pi.single_apply]

@[simp]
theorem leftTranslation_pointMass (g h : Γ) :
    leftTranslation g (pointMass h) = pointMass (g * h) := by
  classical
  ext k
  simp [pointMass_apply, inv_mul_eq_iff_eq_mul]

@[simp]
theorem rightTranslation_pointMass (g h : Γ) :
    rightTranslation g (pointMass h) = pointMass (h * g⁻¹) := by
  classical
  ext k
  simp [pointMass_apply, eq_mul_inv_iff_mul_eq]

@[simp]
theorem leftTranslation_one : leftTranslation (1 : Γ) = 1 := by
  ext f k
  simp

theorem leftTranslation_mul (g h : Γ) :
    leftTranslation (g * h) = leftTranslation g * leftTranslation h := by
  ext f k
  simp [mul_assoc]

theorem leftTranslation_commute_rightTranslation (g h : Γ) :
    leftTranslation g * rightTranslation h = rightTranslation h * leftTranslation g := by
  ext f k
  simp [mul_assoc]

@[simp]
theorem star_leftTranslation (g : Γ) : star (leftTranslation g) = leftTranslation g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← (Equiv.mulLeft g⁻¹).tsum_eq]
  simp

@[simp]
theorem star_rightTranslation (g : Γ) : star (rightTranslation g) = rightTranslation g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← (Equiv.mulRight g).tsum_eq]
  simp

/-! ### Matrix coefficients -/

omit [Group Γ] in
/-- The matrix of a bounded operator on `ℓ²(Γ)` in the basis of point masses. -/
theorem apply_eq_tsum_matrix (S : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2)
    (x : lp (fun _ : Γ => ℂ) 2) (k : Γ) : S x k = ∑' h, x h * S (pointMass h) k := by
  classical
  have hx : HasSum (fun h => x h • pointMass h) x := by
    refine (lp.hasSum_single (by norm_num) x).congr_fun fun h => ?_
    rw [pointMass, ← lp.single_smul, smul_eq_mul, mul_one]
  have h := (hx.mapL S).mapL (lp.evalCLM ℂ (fun _ : Γ => ℂ) 2 k)
  refine h.tsum_eq.symm.trans (tsum_congr fun j => ?_)
  rw [map_smul, map_smul]
  rfl

omit [Group Γ] in
/-- Bounded operators on `ℓ²(Γ)` that agree on the point masses are equal. -/
theorem ext_pointMass {S T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2}
    (h : ∀ g, S (pointMass g) = T (pointMass g)) : S = T := by
  ext x k
  rw [apply_eq_tsum_matrix S, apply_eq_tsum_matrix T]
  exact tsum_congr fun g => by rw [h g]

/-- An operator commuting with the left translations is right convolution by its value at `δ_1`. -/
theorem apply_pointMass_of_mem_centralizer_left
    {T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2}
    (hT : T ∈ Set.centralizer (Set.range (leftTranslation (Γ := Γ)))) (g h : Γ) :
    T (pointMass g) h = T (pointMass 1) (g⁻¹ * h) := by
  have hc := congrArg (fun R : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2 =>
    R (pointMass 1) h) (hT _ ⟨g, rfl⟩)
  simpa using hc.symm

/-- An operator commuting with the right translations is left convolution by its value at `δ_1`. -/
theorem apply_pointMass_of_mem_centralizer_right
    {S : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2}
    (hS : S ∈ Set.centralizer (Set.range (rightTranslation (Γ := Γ)))) (g h : Γ) :
    S (pointMass g) h = S (pointMass 1) (h * g⁻¹) := by
  have hc := congrArg (fun R : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2 =>
    R (pointMass 1) h) (hS _ ⟨g⁻¹, rfl⟩)
  simpa using hc.symm

/-- The commutants of the left and of the right translations commute with each other. -/
theorem commute_of_mem_centralizers {S T : lp (fun _ : Γ => ℂ) 2 →L[ℂ] lp (fun _ : Γ => ℂ) 2}
    (hS : S ∈ Set.centralizer (Set.range (rightTranslation (Γ := Γ))))
    (hT : T ∈ Set.centralizer (Set.range (leftTranslation (Γ := Γ)))) : S * T = T * S := by
  refine ext_pointMass fun g => ?_
  ext k
  change S (T (pointMass g)) k = T (S (pointMass g)) k
  rw [apply_eq_tsum_matrix S, apply_eq_tsum_matrix T,
    ← (((Equiv.inv Γ).trans (Equiv.mulLeft g)).trans (Equiv.mulRight k)).tsum_eq]
  refine tsum_congr fun h => ?_
  rw [apply_pointMass_of_mem_centralizer_left hT g _,
    apply_pointMass_of_mem_centralizer_right hS _ k,
    apply_pointMass_of_mem_centralizer_left hT h k,
    apply_pointMass_of_mem_centralizer_right hS g h]
  simp [mul_assoc, mul_comm (T (pointMass 1) _)]

end TruthMines.Core.OperatorTheory.OperatorAlgebras
