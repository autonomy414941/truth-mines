/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LatticeRelativeLength
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Quotient.Pi
public import Mathlib.Data.ENat.BigOperators

/-! # Determinant and lattice index

The order of the determinant computes the length of a lattice quotient over
a one-dimensional noetherian domain (Stacks Project, Tag 02MI). The proof
allows arbitrary rank, singular local rings and inseparable function fields.
-/

@[expose] public noncomputable section

open Function Module Submodule
open scoped BigOperators

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
variable {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
section
variable [IsNoetherianRing R] [Ring.KrullDimLE 1 R]

/-- The integral index character of the fraction-field general linear group.
It does not depend on which lattice is chosen. -/
def indexCharacter (L : Submodule R V) [Submodule.IsLattice K L] :
    (V ≃ₗ[K] V) →* Multiplicative ℤ where
  toFun e := Multiplicative.ofAdd (relativeColength L (latticeImage e L))
  map_one' := by
    change relativeColength L (L.map LinearMap.id) = 0
    simp [relativeColength]
  map_mul' e f := by
    change relativeColength L (latticeImage (f.trans e) L) = _ + _
    rw [relativeColength_image_trans, add_comm]
    rfl

end

variable (R K) (ι : Type*)

/-- The integral-coordinate inclusion for the standard lattice. -/
private def integralCoordinates : (ι → R) →ₗ[R] (ι → K) :=
  LinearMap.pi fun i ↦ (Algebra.linearMap R K).comp (LinearMap.proj i)

private theorem integralCoordinates_injective : Injective (integralCoordinates R K ι) := by
  intro x y h
  funext i
  exact (FaithfulSMul.algebraMap_injective R K) (congrFun h i)

private abbrev standardLattice : Submodule R (ι → K) :=
  (integralCoordinates R K ι).range

variable [Fintype ι]

private instance : Submodule.IsLattice K (standardLattice R K ι) where
  fg := by simp [standardLattice]
  span_eq_top := by
    classical
    rw [eq_top_iff, ← (Pi.basisFun K ι).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    ext j
    change algebraMap R K ((Pi.single i 1 : ι → R) j) = _
    by_cases h : j = i
    · subst j
      simp
    · simp [h]

private def coordinateEquiv : (ι → R) ≃ₗ[R] standardLattice R K ι :=
  LinearEquiv.ofInjective _ (integralCoordinates_injective R K ι)

variable {R K ι}

/-- Under an integral diagonal map, the quotient is the product of the
principal quotients of the actual coefficient ring, not its normalization. -/
private def integralDiagonalQuotient (d : ι → R) (e : (ι → K) ≃ₗ[K] (ι → K))
    (he : ∀ x : ι → R, e (integralCoordinates R K ι x) =
      integralCoordinates R K ι (fun i ↦ d i * x i)) :
    RelativeQuotient (latticeImage e (standardLattice R K ι)) (standardLattice R K ι) ≃ₗ[R]
      (∀ i, R ⧸ Ideal.span {d i}) := by
  classical
  let b := coordinateEquiv R K ι
  let P : Submodule R (ι → R) := Submodule.pi Set.univ fun i ↦ (Ideal.span {d i} : Ideal R)
  let A := standardLattice R K ι
  let B := latticeImage e A
  have hmem (y : ι → R) : b y ∈ B.comap A.subtype ↔ y ∈ P := by
    change integralCoordinates R K ι y ∈ (A.map (e.restrictScalars R).toLinearMap) ↔ _
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, hx⟩ i _
      change e (integralCoordinates R K ι x) = integralCoordinates R K ι y at hx
      rw [he] at hx
      have h := congrFun (integralCoordinates_injective R K ι hx) i
      exact Ideal.mem_span_singleton.mpr ⟨x i,h.symm⟩
    · intro hy
      have H : ∀ i, d i ∣ y i := fun i ↦ Ideal.mem_span_singleton.mp (hy i (Set.mem_univ i))
      choose x hx using H
      refine ⟨integralCoordinates R K ι x, ⟨x,rfl⟩, ?_⟩
      change e _ = _
      rw [he]
      exact congrArg (integralCoordinates R K ι) (funext fun i ↦ (hx i).symm)
  have hmap : P.map b.toLinearMap = B.comap A.subtype := by
    ext v
    obtain ⟨y,rfl⟩ := b.surjective v
    simpa only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] using (hmem y).symm
  exact (Submodule.Quotient.equiv P _ b hmap).symm.trans
    (Submodule.quotientPi (fun i ↦ (Ideal.span {d i} : Ideal R)))

variable [IsNoetherianRing R] [Ring.KrullDimLE 1 R]

private theorem relativeColength_integralDiagonal (d : ι → R)
    (hd : ∀ i, d i ∈ nonZeroDivisors R) (e : (ι → K) ≃ₗ[K] (ι → K))
    (he : ∀ x : ι → R, e (integralCoordinates R K ι x) =
      integralCoordinates R K ι (fun i ↦ d i * x i)) :
    relativeColength (standardLattice R K ι) (latticeImage e (standardLattice R K ι)) =
      ∑ i, (Ring.ord R (d i)).toNat := by
  let A := standardLattice R K ι
  have hle : latticeImage e A ≤ A := by
    rintro _ ⟨_, ⟨x,rfl⟩,rfl⟩
    exact ⟨_,(he x).symm⟩
  have hz : colength A A = 0 := by
    simp [colength, RelativeQuotient, Submodule.comap_subtype_self]
  change relativeColength A (latticeImage e A) = _
  rw [relativeColength, sup_of_le_left hle, hz, sub_zero]
  have H := (integralDiagonalQuotient d e he).length_eq
  rw [Module.length_pi_of_fintype] at H
  change ((Module.length R (RelativeQuotient (latticeImage e A) A)).toNat : ℤ) = _
  rw [H]
  change ((∑ i, Ring.ord R (d i)).toNat : ℤ) = _
  rw [ENat.toNat_sum (fun i _ ↦ Ring.ord_ne_top (hd i))]


section Matrix

open Matrix
variable [DecidableEq ι]

private abbrev matEquiv : Matrix.GeneralLinearGroup ι K ≃* ((ι → K) ≃ₗ[K] (ι → K)) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv K (ι → K))

private def matrixIndexCharacter : Matrix.GeneralLinearGroup ι K →* Multiplicative ℤ :=
  (indexCharacter (K := K) (standardLattice R K ι)).comp matEquiv.toMonoidHom

private def matrixOrderCharacter [Nontrivial R] : Matrix.GeneralLinearGroup ι K →* WithZero (Multiplicative ℤ) :=
  (Ring.ordFrac R : K →*₀ WithZero (Multiplicative ℤ)).toMonoidHom.comp
    ((Units.coeHom K).comp Matrix.GeneralLinearGroup.det)

/-- Over every field, including characteristic two, a transvection is
conjugate to its inverse by changing the sign of one coordinate. Thus any
integral character kills it. -/
private theorem integralCharacter_transvection (φ : Matrix.GeneralLinearGroup ι K →* Multiplicative ℤ)
    (t : Matrix.TransvectionStruct ι K) :
    φ ⟨t.toMatrix,t.inv.toMatrix,t.mul_inv,t.inv_mul⟩ = 1 := by
  let g : Matrix.GeneralLinearGroup ι K := ⟨t.toMatrix,t.inv.toMatrix,t.mul_inv,t.inv_mul⟩
  let d : ι → K := fun k ↦ if k = t.i then -1 else 1
  have hd : diagonal d * diagonal d = 1 := by
    rw [diagonal_mul_diagonal,diagonal_eq_one]
    funext k
    by_cases h : k = t.i <;> simp [d,h]
  let s : Matrix.GeneralLinearGroup ι K := ⟨diagonal d,diagonal d,hd,hd⟩
  have hcomm : s * g = g⁻¹ * s := by
    apply Units.ext
    change diagonal d * t.toMatrix = t.inv.toMatrix * diagonal d
    ext a b
    rw [diagonal_mul,mul_diagonal]
    by_cases ha : a = t.i <;> by_cases hb : b = t.j <;> by_cases hab : a = b <;>
      simp_all [d,Matrix.TransvectionStruct.toMatrix,Matrix.transvection,Matrix.add_apply,
        Matrix.single, Matrix.of_apply, t.hij, Ne.symm t.hij]
    all_goals split_ifs <;> grind
  have hh := congrArg φ hcomm
  simp only [map_mul,map_inv] at hh
  change Multiplicative.toAdd (φ s) + Multiplicative.toAdd (φ g) =
    -Multiplicative.toAdd (φ g) + Multiplicative.toAdd (φ s) at hh
  change Multiplicative.toAdd (φ g) = 0
  omega

private def diagonalUnit (D : ι → Kˣ) : Matrix.GeneralLinearGroup ι K where
  val := diagonal fun i ↦ (D i : K)
  inv := diagonal fun i ↦ (↑(D i)⁻¹ : K)
  val_inv := by simp [diagonal_mul_diagonal]
  inv_val := by simp [diagonal_mul_diagonal]

private theorem diagonalUnit_mul (D E : ι → Kˣ) :
    diagonalUnit (D * E) = diagonalUnit D * diagonalUnit E := by
  apply Units.ext
  change diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal]
  rfl

private theorem diagonalUnit_apply (D : ι → Kˣ) (v : ι → K) :
    matEquiv (diagonalUnit D) v = fun i ↦ (D i : K) * v i := by
  change ((Matrix.GeneralLinearGroup.toLin (diagonalUnit D) : (ι → K) →ₗ[K] ι → K) v) = _
  rw [Matrix.GeneralLinearGroup.toLin_apply]
  exact funext (Matrix.mulVec_diagonal _ _)


variable [IsDomain R]

private abbrev withZeroIndex : Matrix.GeneralLinearGroup ι K →* WithZero (Multiplicative ℤ) :=
  WithZero.coeMonoidHom.comp (matrixIndexCharacter (R := R))

private theorem diagonalUnit_order (D : ι → Kˣ) :
    matrixOrderCharacter (R := R) (diagonalUnit D) = ∏ i, Ring.ordFrac R (D i : K) := by
  change Ring.ordFrac R (Matrix.diagonal fun i ↦ (D i : K)).det = _
  rw [Matrix.det_diagonal,map_prod]

private theorem diagonal_agrees_integral (D : ι → Kˣ) (d : ι → R)
    (hd : ∀ i, d i ∈ nonZeroDivisors R) (hD : ∀ i, (D i : K) = algebraMap R K (d i)) :
    withZeroIndex (R := R) (diagonalUnit D) = matrixOrderCharacter (R := R) (diagonalUnit D) := by
  let e := matEquiv (diagonalUnit D)
  have he (x : ι → R) : e (integralCoordinates R K ι x) =
      integralCoordinates R K ι (fun i ↦ d i * x i) := by
    rw [show e = matEquiv (diagonalUnit D) from rfl, diagonalUnit_apply]
    funext i
    change (D i : K) * algebraMap R K (x i) = algebraMap R K (d i * x i)
    rw [hD,map_mul]
  rw [diagonalUnit_order]
  change (↑(Multiplicative.ofAdd (relativeColength _ (latticeImage e _))) :
      WithZero (Multiplicative ℤ)) = _
  rw [relativeColength_integralDiagonal d hd e he]
  have ho (i : ι) : Ring.ordFrac R (D i : K) =
      (↑(Multiplicative.ofAdd ((Ring.ord R (d i)).toNat : ℤ)) : WithZero (Multiplicative ℤ)) := by
    rw [hD, Ring.ordFrac_eq_ord (R := R) (nonZeroDivisors.coe_ne_zero ⟨d i,hd i⟩)]
    exact Ring.ordMonoidWithZeroHom_eq_coe R (hd i) (ENat.natCast_toNat (Ring.ord_ne_top (hd i))).symm
  simp_rw [ho]
  push_cast
  simp
  exact map_prod WithZero.coeMonoidHom _ _

private def fieldUnit (a : R) (ha : a ∈ nonZeroDivisors R) : Kˣ :=
  Units.mk0 (algebraMap R K a) (by
    simpa only [map_zero] using
      (FaithfulSMul.algebraMap_injective R K).ne (nonZeroDivisors.coe_ne_zero ⟨a,ha⟩))

private theorem diagonal_agrees (D : ι → Kˣ) :
    withZeroIndex (R := R) (diagonalUnit D) = matrixOrderCharacter (R := R) (diagonalUnit D) := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) (fun i ↦ (D i : K))
  choose d hd using hb
  let B : ι → Kˣ := fun _ ↦ fieldUnit (K := K) b.1 b.2
  have hBD (i : ι) : ↑((B * D) i) = algebraMap R K (d i) := by
    change algebraMap R K b.1 * (D i : K) = _
    simpa only [Algebra.smul_def] using (hd i).symm
  have hdn (i : ι) : d i ∈ nonZeroDivisors R := by
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro hz
    have := hBD i
    rw [hz,map_zero] at this
    exact ((B * D) i).ne_zero this
  have hBoth := diagonal_agrees_integral (B * D) d hdn hBD
  have hB := diagonal_agrees_integral B (fun _ ↦ b.1) (fun _ ↦ b.2) (fun _ ↦ rfl)
  rw [diagonalUnit_mul, map_mul, map_mul, ← hB] at hBoth
  exact mul_left_cancel₀ (WithZero.coe_ne_zero) hBoth


private theorem matrix_agrees (g : Matrix.GeneralLinearGroup ι K) :
    withZeroIndex (R := R) g = matrixOrderCharacter (R := R) g := by
  let P (A : Matrix ι ι K) : Prop := ∀ h : Matrix.GeneralLinearGroup ι K, h.val = A →
    withZeroIndex (R := R) h = matrixOrderCharacter (R := R) h
  have H : P g.val := by
    apply Matrix.diagonal_transvection_induction_of_det_ne_zero P g.val g.det_ne_zero
    · intro D hD h hh
      have hn (i : ι) : D i ≠ 0 := by
        rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hD
        exact hD i (Finset.mem_univ i)
      let u : ι → Kˣ := fun i ↦ Units.mk0 (D i) (hn i)
      have heq : h = diagonalUnit u := Units.ext hh
      rw [heq]
      exact diagonal_agrees u
    · intro t h hh
      let u : Matrix.GeneralLinearGroup ι K := ⟨t.toMatrix,t.inv.toMatrix,t.mul_inv,t.inv_mul⟩
      have hu : h = u := Units.ext hh
      rw [hu]
      change (↑(matrixIndexCharacter (R := R) u) : WithZero (Multiplicative ℤ)) =
        Ring.ordFrac R t.toMatrix.det
      rw [integralCharacter_transvection (matrixIndexCharacter (R := R)) t,t.det,map_one]
      rfl
    · intro A B ha hb hA hB h hh
      let a := Matrix.GeneralLinearGroup.mkOfDetNeZero A ha
      let b := Matrix.GeneralLinearGroup.mkOfDetNeZero B hb
      have heq : h = a * b := Units.ext hh
      rw [heq,map_mul,map_mul,hA a rfl,hB b rfl]
  exact H g rfl

/-- The order of a determinant is the relative lattice colength for an
invertible matrix over the fraction field. Neither normality of the base nor
freeness of the chosen lattice is required. -/
theorem matrix_determinant_index (g : Matrix.GeneralLinearGroup ι K)
    (L : Submodule R (ι → K)) [Submodule.IsLattice K L] :
    (↑(Multiplicative.ofAdd (relativeColength L (latticeImage (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv L))) :
      WithZero (Multiplicative ℤ)) = Ring.ordFrac R g.val.det := by
  rw [relativeColength_image_independent (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv L
    (standardLattice R K ι)]
  exact matrix_agrees g

end Matrix


section Intrinsic

variable [IsDomain R] [FiniteDimensional K V]

/-- Coordinate-free determinant formula for a lattice over a one-dimensional
noetherian domain, including nonfree lattices. -/
theorem determinant_index (e : V ≃ₗ[K] V) (L : Submodule R V) [Submodule.IsLattice K L] :
    (↑(Multiplicative.ofAdd (relativeColength L (latticeImage e L))) :
      WithZero (Multiplicative ℤ)) = Ring.ordFrac R (LinearMap.det e.toLinearMap) := by
  classical
  let a := (Module.finBasis K V).equivFun
  let f := a.symm.trans (e.trans a)
  let g := matEquiv.symm f
  have hg : (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv = f := matEquiv.apply_symm_apply f
  have hx : latticeImage a (latticeImage e L) = latticeImage f (latticeImage a L) := by
    ext y
    simp only [latticeImage,Submodule.mem_map_equiv]
    change e.symm (a.symm y) ∈ L ↔ a.symm (a (e.symm (a.symm y))) ∈ L
    rw [LinearEquiv.symm_apply_apply]
  have hc := matrix_determinant_index g (latticeImage a L)
  rw [hg,← hx] at hc
  have hm := relativeColength_map (a.restrictScalars R) L (latticeImage e L)
  change relativeColength (latticeImage a L) (latticeImage a (latticeImage e L)) =
    relativeColength L (latticeImage e L) at hm
  rw [hm] at hc
  have hd : g.val.det = f.toLinearMap.det := by
    rw [← LinearMap.det_toLin']
    exact congrArg LinearMap.det (congrArg LinearEquiv.toLinearMap hg)
  rw [hd] at hc
  have he : f.toLinearMap.det = e.toLinearMap.det := LinearMap.det_conj e.toLinearMap a
  rwa [he] at hc

/-- In the original finite-colength form (Stacks Project, Tag 02MI), the
quotient length is the order of the determinant whenever the automorphism
maps the lattice into itself. -/
theorem determinant_order_of_image_le (e : V ≃ₗ[K] V) (L : Submodule R V)
    [Submodule.IsLattice K L] (hle : latticeImage e L ≤ L) :
    Ring.ordFrac R (LinearMap.det e.toLinearMap) =
      (↑(Multiplicative.ofAdd ((Module.length R (RelativeQuotient (latticeImage e L) L)).toNat :
        ℤ)) : WithZero (Multiplicative ℤ)) := by
  rw [← determinant_index e L, relativeColength, sup_of_le_left hle]
  simp [colength, RelativeQuotient, Submodule.comap_subtype_self]

end Intrinsic

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
