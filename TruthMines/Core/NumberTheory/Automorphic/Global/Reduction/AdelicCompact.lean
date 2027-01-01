/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.ParabolicCoordinates
public import TruthMines.Core.NumberTheory.Automorphic.Iwasawa.Unitary
public import TruthMines.Core.NumberTheory.Automorphic.AdelicGroup.RestrictedProduct
public import TruthMines.Core.NumberTheory.Arith.Adele.Ray
public import TruthMines.Core.NumberTheory.Arith.Place.Infinity
public import TruthMines.Core.LinearAlgebra.Unitary

/-! # The actual compact factors for adelic reduction -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set Matrix Topology Filter NumberField
open scoped Matrix Classical RestrictedProduct
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K]

/-- At an infinite place use the orthogonal or unitary group in the
canonical complex embedding of the actual completion. -/
def infiniteCompactMatrices (n : ℕ) (v : InfinitePlace K) :
    Submonoid (Matrix (Fin n) (Fin n) (Place.inf v).Completion) :=
  (Matrix.unitaryGroup (Fin n) ℂ).comap (Place.Infinity.embedding v).mapMatrix.toMonoidHom

/-- The units of the actual local orthogonal/unitary matrix monoid. -/
def infiniteCompactGL (n : ℕ) (v : InfinitePlace K) : Subgroup (PlaceGL n (Place.inf v)) :=
  (infiniteCompactMatrices n v).units

theorem norm_unitary_entry {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U∈Matrix.unitaryGroup (Fin n) ℂ) (i j : Fin n) : ‖U i j‖ ≤ 1 := by
  have h := Finset.single_le_sum (f := fun j => ‖U i j‖^2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  rw [TruthMines.Core.LinearAlgebra.unitary_row_normSq_sum hU i] at h
  nlinarith [norm_nonneg (U i j)]

private theorem infiniteCompactMatrices_closed (n : ℕ) (v : InfinitePlace K) :
    IsClosed (infiniteCompactMatrices n v : Set (Matrix (Fin n) (Fin n) (Place.inf v).Completion)) := by
  let f : Matrix (Fin n) (Fin n) (Place.inf v).Completion → Matrix (Fin n) (Fin n) ℂ :=
    fun A => A.map (Place.Infinity.embedding v)
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    exact (Place.Infinity.isometry_embedding v).continuous.comp (continuous_id.matrix_elem i j)
  change IsClosed {A : Matrix (Fin n) (Fin n) (Place.inf v).Completion | A.map (Place.Infinity.embedding v)∈Matrix.unitaryGroup (Fin n) ℂ}
  simp only [Matrix.mem_unitaryGroup_iff]
  exact isClosed_eq (hf.mul hf.star) continuous_const

theorem isCompact_infiniteCompactGL (n : ℕ) (v : InfinitePlace K) :
    IsCompact (infiniteCompactGL n v : Set (PlaceGL n (Place.inf v))) := by
  rw [infiniteCompactGL]
  apply Submonoid.units_isCompact
  let D : Set (Matrix (Fin n) (Fin n) (Place.inf v).Completion) :=
    univ.pi fun _ => univ.pi fun _ => Metric.closedBall 0 1
  have hD : IsCompact D := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply hD.of_isClosed_subset (infiniteCompactMatrices_closed n v)
  intro A hA
  change A.map (Place.Infinity.embedding v) ∈ Matrix.unitaryGroup (Fin n) ℂ at hA
  intro i _ j _
  change dist (A i j) 0 ≤ 1
  simpa only [dist_zero_right,Matrix.map_apply,Place.Infinity.norm_embedding] using norm_unitary_entry hA i j

/-- At finite places the compact subgroup is the genuine hyperspecial
subgroup; at infinity it is the genuine orthogonal/unitary group. -/
def localCompactGL (n : ℕ) : (v : Place K) → Subgroup (PlaceGL n v)
  | .fin v => finitePlaceIntegralSubgroup n v
  | .inf v => infiniteCompactGL n v

theorem isCompact_localCompactGL (n : ℕ) (v : Place K) :
    IsCompact (localCompactGL n v : Set (PlaceGL n v)) := by
  cases v with
  | fin v => exact finitePlaceIntegralSubgroup_isCompact n v
  | inf v => exact isCompact_infiniteCompactGL n v

theorem localCompactGL_le_reference (n : ℕ) (v : Place K) :
    localCompactGL n v ≤ placeGLSubgroup n v := by
  cases v with
  | fin v => exact le_rfl
  | inf v => rw [placeGLSubgroup_inf]; exact le_top

/-- The compact subgroup of the true adelic group, using the existing
restricted-product comparison and the actual local subgroups. -/
def adelicCompactGL (n : ℕ) (K : Type*) [Field K] [NumberField K] : Subgroup (AdelicGL n K) :=
  ⨅ v : Place K, (localCompactGL n v).comap (adelicGLEval n v)

theorem mem_adelicCompactGL {n : ℕ} {g : AdelicGL n K} :
    g∈adelicCompactGL n K ↔ ∀ v : Place K, adelicGLEval n v g∈localCompactGL n v := by
  simp [adelicCompactGL]

theorem isCompact_adelicCompactGL (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    IsCompact (adelicCompactGL n K : Set (AdelicGL n K)) := by
  let e := adelicGLRestrictedProductEquiv n K
  have hOpen (v : Place K) : IsOpen (placeGLSubgroup n v : Set (PlaceGL n v)) := by
    cases v with
    | fin v => exact finitePlaceIntegralSubgroup_isOpen n v
    | inf v => rw [placeGLSubgroup_inf,Subgroup.coe_top]; exact isOpen_univ
  have h := RProd.isCompact_pi (X := fun v : Place K => PlaceGL n v) hOpen
    (fun v => isCompact_localCompactGL n v)
    (Filter.Eventually.of_forall (localCompactGL_le_reference n))
  have hpre := e.toHomeomorph.isCompact_preimage.mpr h
  convert hpre using 1
  ext g
  simp only [SetLike.mem_coe,mem_adelicCompactGL,mem_preimage,RProd.pi,mem_ofPred_eq]
  rfl

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
