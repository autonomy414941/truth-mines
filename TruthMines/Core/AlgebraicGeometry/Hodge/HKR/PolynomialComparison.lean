module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagonalResolution
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ZeroDifferentialHomology

/-!
# Polynomial Hochschild–Kostant–Rosenberg comparison

For the polynomial algebra over any commutative base, the diagonal
Koszul resolution computes the standard relative Hochschild homology
defined by the actual derived tensor product. Its comparison to the
exterior powers of Kähler differentials sends each diagonal exterior
generator to the corresponding wedge of differentials.

The standard identification of this Tor model with the Hochschild
bar complex for a flat algebra is used as the mathematical convention,
not formalized in this file. No smooth or sheaf-level theorem is asserted.
See Loday, *Cyclic Homology*, §§3.2.2 and 3.4.4–3.4.6.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR

universe u

variable (R : Type u) [CommRing R] (m : ℕ)

/-- Tensor on the left by the multiplication module, as in the first slot of Tor. -/
abbrev tensorByDiagonal :
    ModuleCat.{u} (Envelope R m) ⥤ ModuleCat.{u} (Envelope R m) :=
  (tensoringLeft (ModuleCat.{u} (Envelope R m))).obj (diagonalModule R m)

/-- The diagonal resolution after tensoring with the left multiplication module. -/
@[expose] def tensorComplex : ChainComplex (ModuleCat.{u} (Envelope R m)) ℕ :=
  ((tensorByDiagonal R m).mapHomologicalComplex (ComplexShape.down ℕ)).obj (diagonalComplex R m)

@[simp] theorem tensorComplex_d_zero (i j : ℕ) : (tensorComplex R m).d i j = 0 := by
  rw [tensorComplex, Functor.mapHomologicalComplex_obj_d]
  by_cases h : i = j + 1
  · subst i
    rw [diagonalComplex_d]
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a z
    change DiagonalTerm R m (j + 1) at z
    change a ⊗ₜ[Envelope R m] diagonalD R m j z =
      (0 : diagonalModule R m ⊗[Envelope R m] DiagonalTerm R m j)
    simp only [diagonalD, Koszul.differential, LinearMap.sum_apply, TensorProduct.tmul_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [LinearMap.smul_apply, TensorProduct.tmul_smul]
    have hk : difference R m k • a = 0 := by
      change Algebra.TensorProduct.lmul'' R (difference R m k) * (show Poly R m from a) = 0
      rw [multiplication_difference, zero_mul]
    rw [TensorProduct.smul_tmul', hk, TensorProduct.zero_tmul]
  · rw [(diagonalComplex R m).shape _ _ (by simpa using Ne.symm h), Functor.map_zero]

/-- Native derived tensor computed by the right diagonal projective resolution. -/
def torToTensorHomology (n : ℕ) :
    hochschild R m n ≅ (tensorComplex R m).homology n :=
  (diagonalResolution R m).isoLeftDerivedObj (tensorByDiagonal R m) n

/-- All boundaries are zero after tensoring, so homology is the term. -/
def tensorHomologyIso (n : ℕ) :
    (tensorComplex R m).homology n ≅ (tensorComplex R m).X n :=
  Hochschild.ResolvedCap.zeroTermIso (tensorComplex R m) (tensorComplex_d_zero R m) n

/-- The coefficient-ring exterior term with the multiplication action. -/
abbrev wedgeOnDiagonal (n : ℕ) : ModuleCat.{u} (Envelope R m) :=
  (alongDiagonal R m).obj
    (ModuleCat.of (Poly R m) (⋀[Poly R m]^n (Fin m → Poly R m)))

local instance : Module (Poly R m) (diagonalModule R m) :=
  inferInstanceAs (Module (Poly R m) (Poly R m))

local instance : IsScalarTower (Poly R m) (Envelope R m) (diagonalModule R m) where
  smul_assoc a b p := by
    change Poly R m at p
    change Algebra.TensorProduct.lmul'' R (a • b) * p =
      a * (Algebra.TensorProduct.lmul'' R b * p)
    simp [mul_assoc]

private theorem smul_on_coefficient_tensor (n : ℕ) (s : Envelope R m)
    (x : diagonalModule R m ⊗[Poly R m] (⋀[Poly R m]^n (Fin m → Poly R m))) :
    s • x = Algebra.TensorProduct.lmul'' R s • x := by
  induction x using TensorProduct.inductionOn with
  | tmul a w =>
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    rfl
  | add x y hx hy => simp [smul_add, hx, hy]

private def restrictedTensorUnit (n : ℕ) :
    (diagonalModule R m ⊗[Poly R m] (⋀[Poly R m]^n (Fin m → Poly R m))) ≃ₗ[Envelope R m]
      wedgeOnDiagonal R m n :=
  { (TensorProduct.lid (Poly R m) (⋀[Poly R m]^n (Fin m → Poly R m))).toAddEquiv with
    map_smul' := fun s z => by
      let z' : Poly R m ⊗[Poly R m] (⋀[Poly R m]^n (Fin m → Poly R m)) := z
      let l := TensorProduct.lid (Poly R m) (⋀[Poly R m]^n (Fin m → Poly R m))
      let a : Poly R m := (Algebra.TensorProduct.lmul'' R) s
      have he : (show Poly R m ⊗[Poly R m] _ from s • z) = a • z' :=
        smul_on_coefficient_tensor R m n s z
      change l (s • z) = a • l z'
      exact (congrArg l he).trans (l.map_smul a z') }

/-- Cancel scalar extension after taking the tensor with the actual diagonal module. -/
def reduceTerm (n : ℕ) :
    (tensorComplex R m).X n ≅ wedgeOnDiagonal R m n :=
  ((TensorProduct.AlgebraTensorModule.cancelBaseChange (Poly R m) (Envelope R m)
      (Envelope R m) (diagonalModule R m) (⋀[Poly R m]^n (Fin m → Poly R m))).trans
    (restrictedTensorUnit R m n)).toModuleIso

private theorem reduceTerm_tmul (n : ℕ) (a : diagonalModule R m) (s : Envelope R m)
    (w : ⋀[Poly R m]^n (Fin m → Poly R m)) :
    (reduceTerm R m n).hom (a ⊗ₜ[Envelope R m] (s ⊗ₜ[Poly R m] w)) =
      (Algebra.TensorProduct.lmul'' R s * (show Poly R m from a)) • w := by
  rfl

/-- Map the ordered exterior basis to the corresponding basis of differential forms. -/
def coordinatesToForms (n : ℕ) :
    (⋀[Poly R m]^n (Fin m → Poly R m)) ≃ₗ[Poly R m]
      (⋀[Poly R m]^n (KaehlerDifferential R (Poly R m))) :=
  ((Pi.basisFun (Poly R m) (Fin m)).exteriorPower n).equiv
    ((KaehlerDifferential.mvPolynomialBasis R (Fin m)).exteriorPower n) (Equiv.refl _)

/-- The polynomial Hochschild–Kostant–Rosenberg isomorphism in every degree,
obtained from the actual diagonal Koszul projective resolution. -/
def polynomialHKR (n : ℕ) :
    hochschild R m n ≅ differentialForms R m n :=
  (torToTensorHomology R m n ≪≫ tensorHomologyIso R m n) ≪≫
    (reduceTerm R m n ≪≫ (alongDiagonal R m).mapIso (coordinatesToForms R m n).toModuleIso)

/-- The polynomial HKR comparison with the actual algebra action retained.
This connects the polynomial calculation to the algebra-valued base-change
model. The restricted isomorphism lifts along the surjective diagonal. -/
def algebraValuedPolynomialHKR (n : ℕ) :
    Hochschild.relative R (Poly R m) n ≅
      ModuleCat.of (Poly R m) (⋀[Poly R m]^n (KaehlerDifferential R (Poly R m))) := by
  let e := Hochschild.relativeToTor R (Poly R m) n ≪≫ polynomialHKR R m n
  refine LinearEquiv.toModuleIso
    { e.toLinearEquiv.toAddEquiv with map_smul' := ?_ }
  intro a z
  obtain ⟨r, rfl⟩ := Hochschild.multiplication_surjective R (Poly R m) a
  exact e.hom.hom.map_smul r z

/-- The Tor class of a coefficient-ring exterior term in the reduced diagonal resolution. -/
def diagonalExteriorClass (n : ℕ) (w : ⋀[Poly R m]^n (Fin m → Poly R m)) : hochschild R m n :=
  (torToTensorHomology R m n ≪≫ tensorHomologyIso R m n).inv
    ((show diagonalModule R m from (1 : Poly R m)) ⊗ₜ[Envelope R m]
      ((1 : Envelope R m) ⊗ₜ[Poly R m] w))

@[simp] theorem polynomialHKR_diagonalExteriorClass (n : ℕ) (w : ⋀[Poly R m]^n (Fin m → Poly R m)) :
    (polynomialHKR R m n).hom (diagonalExteriorClass R m n w) = coordinatesToForms R m n w := by
  let e := torToTensorHomology R m n ≪≫ tensorHomologyIso R m n
  let f := reduceTerm R m n ≪≫ (alongDiagonal R m).mapIso (coordinatesToForms R m n).toModuleIso
  let z : (tensorComplex R m).X n :=
    (show diagonalModule R m from (1 : Poly R m)) ⊗ₜ[Envelope R m]
      ((1 : Envelope R m) ⊗ₜ[Poly R m] w)
  have hz : e.hom (e.inv z) = z := by
    change (e.inv ≫ e.hom) z = z
    rw [Iso.inv_hom_id]
    rfl
  change (e ≪≫ f).hom (e.inv z) = _
  rw [Iso.trans_hom, ModuleCat.comp_apply, hz]
  change (alongDiagonal R m).map (coordinatesToForms R m n).toModuleIso.hom
    ((reduceTerm R m n).hom z) = _
  have hu : ((Algebra.TensorProduct.lmul'' R (1 : Envelope R m)) * (1 : Poly R m)) • w = w := by
    simp
  have hr : (reduceTerm R m n).hom z = (show wedgeOnDiagonal R m n from w) :=
    (reduceTerm_tmul R m n (show diagonalModule R m from (1 : Poly R m)) 1 w).trans hu
  exact congrArg (fun t : wedgeOnDiagonal R m n =>
    (alongDiagonal R m).map (coordinatesToForms R m n).toModuleIso.hom t) hr

/-- The isomorphism sends the ordered class for each set of diagonal generators
to the wedge of the corresponding `dXᵢ`, not just to an unspecified element
of a module of the same rank. -/
theorem polynomialHKR_on_basis (n : ℕ) (s : Set.powersetCard (Fin m) n) :
    (polynomialHKR R m n).hom
      (diagonalExteriorClass R m n (((Pi.basisFun (Poly R m) (Fin m)).exteriorPower n) s)) =
    exteriorPower.ιMulti_family (Poly R m) n
      (fun i => KaehlerDifferential.D R (Poly R m) (MvPolynomial.X i)) s := by
  rw [polynomialHKR_diagonalExteriorClass, coordinatesToForms, Module.Basis.equiv_apply,
    Equiv.refl_apply, exteriorPower.basis_apply]
  change exteriorPower.ιMulti_family (Poly R m) n
      (fun i => KaehlerDifferential.mvPolynomialBasis R (Fin m) i) s =
    exteriorPower.ιMulti_family (Poly R m) n
      (fun i => KaehlerDifferential.D R (Poly R m) (MvPolynomial.X i)) s
  exact congrArg (fun v : Fin m → KaehlerDifferential R (Poly R m) =>
    exteriorPower.ιMulti_family (Poly R m) n v s)
    (funext (KaehlerDifferential.mvPolynomialBasis_apply R (Fin m)))

end TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR
