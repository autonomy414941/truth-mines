module

public import TruthMines.Core.LinearAlgebra.Matrix.TensorPower
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.Gram
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSpinFoam.TensorHaar

/-! # Balanced Haar moments by the genuine Weingarten Gram inverse

We use the existing compact-group Haar orthogonal projection for the true
tensor-power representation tensored with its complex conjugate. Its invariant
subspace is identified with the permutation synthesis space by Schur–Weyl
duality, and its orthogonal projection is evaluated using the singular-range
Gram inverse.

Collins, Proc. ICM 2022, vol. 4, Theorems 2.2–2.3;
Collins–Śniady, CMP 264 (2006), Corollary 2.4 (11).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix Kronecker InnerProductSpace
open Matrix Finset MeasureTheory
open TruthMines.Core.LinearAlgebra.TensorPower
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

open TruthMines.Core.NumberTheory.Transcendence.MatrixApprox
  TruthMines.Core.NumberTheory.Transcendence.TPower

open CompactGraph

variable {N k : ℕ}

/-- The genuine tensor power of the fundamental SU(N) representation. -/
def tensorPowerRep (N k : ℕ) : SUN N →* Matrix.unitaryGroup (MultiIndex N k) ℂ where
  toFun g := ⟨tmat (Fin k) g.val, tensorPower_unitary (sunUnitaryInclusion N g).prop⟩
  map_one' := Subtype.ext tmat_one
  map_mul' g h := Subtype.ext (tmat_mul g.val h.val)

theorem continuous_tensorPowerRep (N k : ℕ) : Continuous (tensorPowerRep N k) :=
  (continuous_tensorPower.comp continuous_subtype_val).subtype_mk _

/-- The actual multi-index basis of r defining and s conjugate tensor factors. -/
abbrev MixedIndex (N r s : ℕ) := MultiIndex N r × MultiIndex N s

/-- The genuine mixed tensor representation formed with the existing tensor and conjugate operations. -/
def mixedRep (N r s : ℕ) : SUN N →* Matrix.unitaryGroup (MixedIndex N r s) ℂ :=
  tensorUnitaryRep (tensorPowerRep N r) (conjugateMatrixRep (tensorPowerRep N s))

theorem mixedRep_entry {r s : ℕ} (g : SUN N) (i j : MixedIndex N r s) :
    (mixedRep N r s g).val i j =
      tmat (Fin r) g.val i.1 j.1 * star (tmat (Fin s) g.val i.2 j.2) := rfl

theorem continuous_mixedRep (N r s : ℕ) : Continuous (mixedRep N r s) :=
  continuous_tensorUnitaryRep _ _ (continuous_tensorPowerRep N r)
    (conjugateMatrixRep_continuous _ (continuous_tensorPowerRep N s))

/-- The original balanced defining representation is the r=s specialization. -/
def balancedRep (N k : ℕ) : SUN N →* Matrix.unitaryGroup (PairIndex N k) ℂ :=
  mixedRep N k k

theorem continuous_balancedRep (N k : ℕ) : Continuous (balancedRep N k) :=
  continuous_mixedRep N k k

theorem balancedRep_entry (g : SUN N) (i j : PairIndex N k) :
    (balancedRep N k g).val i j =
      tmat (Fin k) g.val i.1 j.1 * star (tmat (Fin k) g.val i.2 j.2) :=
  mixedRep_entry g i j

private theorem conjugation_entry (g : SUN N) (A : TensorMat N k) (i j : MultiIndex N k) :
    ((balancedRep N k g).val *ᵥ fun p => A p.1 p.2) (i,j) =
      (tmat (Fin k) g.val * A * (tmat (Fin k) g.val)ᴴ) i j := by
  simp only [Matrix.mulVec, dotProduct, balancedRep_entry, Fintype.sum_prod_type,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl fun v _ => ?_
  apply Finset.sum_congr rfl fun u _ => ?_
  ring

/-- The invariants are exactly operators in the SU(N) tensor commutant,
using the genuine matrix-entry vectorization. -/
theorem mem_balanced_invariants_iff (x : EuclideanSpace ℂ (PairIndex N k)) :
    x ∈ (euclideanMatrixRep (balancedRep N k)).invariants ↔
      CommutesSUN (Matrix.of fun i j => x (i,j)) := by
  rw [Representation.mem_invariants]
  constructor
  · intro hx g
    let T : TensorMat N k := Matrix.of fun i j => x (i,j)
    let U := tmat (Fin k) g.val
    have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (tensorPowerRep N k g).prop
    have hconj : U * T * Uᴴ = T := by
      ext i j
      have h := congrArg (fun z : EuclideanSpace ℂ (PairIndex N k) => z (i,j)) (hx g)
      change ((balancedRep N k g).val *ᵥ fun p => T p.1 p.2) (i,j) = T i j at h
      simpa only [conjugation_entry] using h
    have hh := congrArg (fun A : TensorMat N k => A * U) hconj
    rw [Matrix.mul_assoc, hU, mul_one] at hh
    exact hh.symm
  · intro hx g
    let T : TensorMat N k := Matrix.of fun i j => x (i,j)
    let U := tmat (Fin k) g.val
    have hU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (tensorPowerRep N k g).prop
    have hconj : U * T * Uᴴ = T := by
      rw [← (hx g).eq, Matrix.mul_assoc, hU, mul_one]
    apply PiLp.ext
    intro p
    rcases p with ⟨i,j⟩
    change ((balancedRep N k g).val *ᵥ fun p => T p.1 p.2) (i,j) = T i j
    rw [conjugation_entry,hconj]

private theorem synthesis_invariant (hN : 0 < N)
    (c : Equiv.Perm (Fin k) → ℂ) :
    WithLp.toLp 2 (synthesis N k *ᵥ c) ∈ (euclideanMatrixRep (balancedRep N k)).invariants := by
  rw [mem_balanced_invariants_iff, schurWeyl_commutant hN]
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  refine ⟨c, ?_⟩
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.mulVec, dotProduct, synthesis]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem invariant_synthesis (hN : 0 < N) {x : EuclideanSpace ℂ (PairIndex N k)}
    (hx : x ∈ (euclideanMatrixRep (balancedRep N k)).invariants) :
    ∃ c : Equiv.Perm (Fin k) → ℂ, WithLp.toLp 2 (synthesis N k *ᵥ c) = x := by
  rw [mem_balanced_invariants_iff, schurWeyl_commutant hN] at hx
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  refine ⟨c, ?_⟩
  apply PiLp.ext
  rintro ⟨i,j⟩
  have h := congrArg (fun A : TensorMat N k => A i j) hc
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at h
  change (∑ σ, placeMatrix σ i j * c σ) = x (i,j)
  simpa only [mul_comm (placeMatrix _ _ _) (_ : ℂ)] using h

/-- The actual Haar-invariant orthogonal projection is the permutation Gram
projection, even in the rank-deficient range. -/
theorem balanced_projection (hN : 0 < N) (x : EuclideanSpace ℂ (PairIndex N k)) :
    (euclideanMatrixRep (balancedRep N k)).invariants.starProjection x =
      (weingartenProjection N k).toEuclideanLin x := by
  let P := weingartenProjection N k
  let S := (euclideanMatrixRep (balancedRep N k)).invariants
  have hmem : P.toEuclideanLin x ∈ S := by
    let c := (weingartenMatrix N k * (synthesis N k)ᴴ) *ᵥ (fun p => x p)
    have h : P.toEuclideanLin x = WithLp.toLp 2 (synthesis N k *ᵥ c) := by
      apply PiLp.ext
      intro p
      change (P *ᵥ fun q => x q) p = (synthesis N k *ᵥ c) p
      change (weingartenProjection N k *ᵥ fun q => x q) p = _
      rw [weingartenProjection, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [h]
    exact synthesis_invariant hN c
  have hfix (w : EuclideanSpace ℂ (PairIndex N k)) (hw : w ∈ S) : P.toEuclideanLin w = w := by
    obtain ⟨c,rfl⟩ := invariant_synthesis hN hw
    apply PiLp.ext
    intro p
    change (P *ᵥ (synthesis N k *ᵥ c)) p = (synthesis N k *ᵥ c) p
    rw [Matrix.mulVec_mulVec,weingartenProjection_synthesis]
  have hadj : P.toEuclideanLin.adjoint = P.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, (weingartenProjection_hermitian N k).eq]
  apply S.eq_starProjection_of_mem_of_inner_eq_zero hmem
  intro w hw
  rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero,
    ← LinearMap.adjoint_inner_left, hadj, hfix w hw]

/-- **Balanced Weingarten integration formula**, for every tensor degree
and positive rank, including the singular Gram range. -/
theorem balanced_haar_weingarten (hN : 0 < N) (i i' j j' : MultiIndex N k) :
    (∫ g : SUN N, (∏ t, g.val (i t) (j t)) * star (∏ t, g.val (i' t) (j' t)) ∂sunHaar N) =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
        (if i = placePerm σ i' then (1 : ℂ) else 0) *
          weingartenMatrix N k σ τ *
        (if j = placePerm τ j' then (1 : ℂ) else 0) := by
  classical
  let R := euclideanMatrixRep (balancedRep N k)
  let B := stdOrthonormalBasis ℂ R.invariants
  let e := EuclideanSpace.basisFun (PairIndex N k) ℂ (j,j')
  have h := integral_matrixEntry_eq_intertwiners (balancedRep N k)
    (continuous_balancedRep N k) (sunHaar N) B (i,i') (j,j')
  change (∫ g : SUN N, (balancedRep N k g).val (i,i') (j,j') ∂sunHaar N) = _
  rw [h, ← projectionEntry_eq_basis R.invariants B, balanced_projection hN]
  change ((weingartenProjection N k) *ᵥ (fun p => e p)) (i,i') = _
  simp only [Matrix.mulVec, dotProduct, e, EuclideanSpace.basisFun_apply, PiLp.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hs (τ : Equiv.Perm (Fin k)) :
      star (placeMatrix τ j j') = placeMatrix τ j j' := by
    rw [placeMatrix_apply]
    split_ifs <;> simp
  simp only [weingartenProjection, Matrix.mul_apply, Matrix.conjTranspose_apply, synthesis,
    Matrix.of_apply, Finset.sum_mul, hs]
  rw [Finset.sum_comm]
  simp only [placeMatrix_apply]
  apply Finset.sum_congr rfl fun σ _ => ?_
  apply Finset.sum_congr rfl fun τ _ => ?_
  split_ifs <;> simp

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
