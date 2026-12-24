/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.Matrix.PrimaryModules
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.RationalNorm
public import Mathlib.RingTheory.Norm.Transitivity

/-!
# Primary roots of cyclic matrix norms

The determinant of each actual primary-multiplicity residue yields a
scalar field norm whenever the full matrix-module norm is the variable action.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Matrix Polynomial Module
namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimaryNorm
attribute [local instance] TruthMines.Core.LinearAlgebra.CyclicModules.Primary.coeffInvPair TruthMines.Core.LinearAlgebra.CyclicModules.Primary.coeffInvPairSymm
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.LinearAlgebra.CyclicModules TruthMines.Core.LinearAlgebra.CyclicModules.Primary

variable {K L β : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] [Fintype β] [DecidableEq β]

def fieldUnitAut (σ : Gal(L/K)) : MulAut Lˣ := Units.mapEquiv σ.toRingEquiv.toMulEquiv

omit [FiniteDimensional K L] [IsGalois K L] in
theorem fieldUnitAut_pow_val (σ : Gal(L/K)) (m : ℕ) (x : Lˣ) :
    ((fieldUnitAut σ ^ m) x).val = (σ^m) x.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',pow_succ',MulAut.mul_apply,AlgEquiv.mul_apply]
    change σ (((fieldUnitAut σ ^ m) x).val) = σ ((σ^m) x.val)
    rw [ih]

theorem fieldUnit_norm_eq (σ : Gal(L/K)) (hσ : Subgroup.zpowers σ = ⊤) (y : Lˣ) :
    (twistedNorm (fieldUnitAut σ) (orderOf σ) y).val = algebraMap K L (Algebra.norm K y.val) := by
  classical
  have hp (m : ℕ) : (twistedNorm (fieldUnitAut σ) m y).val =
      ∏ i ∈ Finset.range m, (σ^i) y.val := by
    induction m with
    | zero => simp [twistedNorm]
    | succ m ih => rw [twistedNorm,Units.val_mul,ih,Finset.prod_range_succ,fieldUnitAut_pow_val]
  rw [hp,Algebra.norm_eq_prod_automorphisms,← Fin.prod_univ_eq_prod_range]
  let e : Fin (orderOf σ) ≃ Gal(L/K) :=
    (finEquivZPowers (isOfFinOrder_of_finite σ)).trans
      ((MulEquiv.subgroupCongr hσ).toEquiv.trans Subgroup.topEquiv.toEquiv)
  exact Fintype.prod_equiv e _ _ (fun i => rfl)

theorem cyclicNorm_det_val (σ : Gal(L/K)) (hσ : Subgroup.zpowers σ = ⊤)
    {n : ℕ} (a : GeneralLinearGroup (Fin n) L) :
    (cyclicNorm σ n a).val.det = algebraMap K L (Algebra.norm K a.val.det) := by
  have hi (x : GeneralLinearGroup (Fin n) L) :
      GeneralLinearGroup.det (glCoefficients n σ x) =
        fieldUnitAut σ (GeneralLinearGroup.det x) :=
    GeneralLinearGroup.map_det σ.toRingHom x
  change (GeneralLinearGroup.det (twistedNorm (glCoefficients n σ) (orderOf σ) a)).val = _
  rw [twistedNorm_map_intertwining _ _ _ hi,fieldUnit_norm_eq σ hσ]
  rfl

variable (p : β → L[X]) (k m : β → ℕ)
variable (σ : Gal(L/K)) (hpoly : ∀ b,(p b).map σ.toRingHom = p b)

/-- Galois action on the genuine primary polynomial endomorphism group. -/
def primaryEndAut : MulAut ((Module.End L[X] (V p k m))ˣ) :=
  Units.mapEquiv (familyCoefficients p k m σ.toRingEquiv hpoly).conjRingEquiv.toMulEquiv

/-- The determinant of the evaluated primary-multiplicity matrix gives
a genuine scalar field norm, whenever the full endomorphism norm is
the variable action. All other lengths and primary factors are retained
in the source endomorphism ring. -/
theorem local_root_power_norm (hk : ∀ b, 0 < k b) (hσ : Subgroup.zpowers σ = ⊤)
    (hmonic : ∀ b,(p b).Monic)
    (hpair : ∀ a b, p a = p b ∨ IsCoprime (p a) (p b))
    (hinj : Function.Injective (fun b => (p b,k b))) (b : β) (r : K)
    (hr : (p b).eval (algebraMap K L r) = 0)
    (a : (Module.End L[X] (V p k m))ˣ)
    (ha : (twistedNorm (primaryEndAut p k m σ hpoly) (orderOf σ) a).val =
      Algebra.lsmul L[X] L[X] (V p k m) (X : L[X])) :
    ∃ y : Lˣ, Algebra.norm K y.val = r^m b := by
  let P := rootMultiplicityMap p k m hk hmonic hpair hinj b (algebraMap K L r) hr
  let f := Units.map P.toMonoidHom
  have hi (x : (Module.End L[X] (V p k m))ˣ) :
      f (primaryEndAut p k m σ hpoly x) = glCoefficients (m b) σ (f x) := by
    apply Units.ext
    exact rootMultiplicityMap_coefficients p k m hk σ.toRingEquiv hpoly
      hmonic hpair hinj b (algebraMap K L r) hr (σ.commutes r) x.val
  have hn := twistedNorm_map_intertwining f (primaryEndAut p k m σ hpoly)
    (glCoefficients (m b) σ) hi (orderOf σ) a
  have hval : (cyclicNorm σ (m b) (f a)).val = Matrix.scalar (Fin (m b)) (algebraMap K L r) := by
    change (twistedNorm (glCoefficients (m b) σ) (orderOf σ) (f a)).val = _
    rw [← hn]
    change P (twistedNorm (primaryEndAut p k m σ hpoly) (orderOf σ) a).val = _
    rw [ha]
    exact rootMultiplicityMap_X p k m hk hmonic hpair hinj b (algebraMap K L r) hr
  refine ⟨GeneralLinearGroup.det (f a),(algebraMap K L).injective ?_⟩
  have hdet := congrArg Matrix.det hval
  rw [cyclicNorm_det_val σ hσ, Matrix.scalar_apply, Matrix.det_diagonal,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_pow] at hdet
  exact hdet
end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.PrimaryNorm
