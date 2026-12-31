module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.KoszulFunctoriality
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-!
# Contraction as a degree-one Koszul endomorphism

Anticommutation with the Koszul differential is the closedness condition
for an endomorphism of degree one of the associated cochain complex.
Under the native determinant pairing, its action on an exterior power is
adjoint to left wedge on the dual. This prepares the calculation of the
smooth affine HKR Yoneda product without division by factorials.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex HomComplex
open scoped BigOperators
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

namespace TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

universe u

variable {A V : Type u} [CommRing A] [AddCommGroup V] [Module A V]

/-- The Koszul chain complex, placed in nonpositive cochain degrees. -/
abbrev intKoszul (f : V →ₗ[A] A) : CochainComplex (ModuleCat.{u} A) ℤ :=
  (covectorComplex f).extend ComplexShape.embeddingDownNat

private abbrev coord (f : V →ₗ[A] A) (i : ℤ) (n : ℕ)
    (hi : -(n : ℤ) = i) : (intKoszul f).X i ≅ (covectorComplex f).X n :=
  (covectorComplex f).extendXIso ComplexShape.embeddingDownNat hi

private def step (f g : V →ₗ[A] A) (p q : ℤ) (n : ℕ)
    (hp : -((n + 1 : ℕ) : ℤ) = p) (hq : -(n : ℤ) = q) :
    (intKoszul f).X p ⟶ (intKoszul f).X q :=
  (coord f p (n + 1) hp).hom ≫ ModuleCat.ofHom (contract g n) ≫ (coord f q n hq).inv

private theorem step_congr (f g : V →ₗ[A] A) (p q : ℤ) {n m : ℕ}
    (hp : -((n + 1 : ℕ) : ℤ) = p) (hq : -(n : ℤ) = q)
    (hp' : -((m + 1 : ℕ) : ℤ) = p) (hq' : -(m : ℤ) = q) (h : n = m) :
    step f g p q n hp hq = step f g p q m hp' hq' := by
  subst m
  rfl

private def contractCochain (f g : V →ₗ[A] A) : Cochain (intKoszul f) (intKoszul f) 1 :=
  Cochain.mk fun p q hpq =>
    if hq : q ≤ 0 then
      let n := (-q).toNat
      step f g p q n (by dsimp [n]; omega) (by dsimp [n]; omega)
    else 0

private theorem contractCochain_neg (f g : V →ₗ[A] A) (n : ℕ) :
    (contractCochain f g).v (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by omega) =
      (coord f _ (n + 1) rfl).hom ≫ ModuleCat.ofHom (contract g n) ≫
        (coord f _ n rfl).inv := by
  simp only [contractCochain, Cochain.mk_v, dite_eq_left (show -(n : ℤ) ≤ 0 by omega)]
  change step f g _ _ _ _ _ = step f g _ _ n rfl rfl
  exact step_congr _ _ _ _ _ _ _ _ (by omega)

set_option backward.isDefEq.respectTransparency false in
private theorem intKoszul_d (f : V →ₗ[A] A) (n : ℕ) :
    (intKoszul f).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) =
      (coord f _ (n + 1) rfl).hom ≫ ModuleCat.ofHom (contract f n) ≫
        (coord f _ n rfl).inv := by
  have h := HomologicalComplex.extend_d_eq (covectorComplex f) ComplexShape.embeddingDownNat
    (i := n + 1) (i' := -((n + 1 : ℕ) : ℤ)) (j := n) (j' := -(n : ℤ)) rfl rfl
  exact h.trans (congrArg (fun k => (coord f _ (n + 1) rfl).hom ≫ k ≫ (coord f _ n rfl).inv)
    (covectorComplex_d f n))

set_option backward.isDefEq.respectTransparency false in
/-- Contraction by a second covector is a closed degree-one endomorphism
of the Koszul complex; the anticommutation supplies the shifted sign. -/
def contractionCocycle (f g : V →ₗ[A] A) : Cocycle (intKoszul f) (intKoszul f) 1 :=
  Cocycle.mk (contractCochain f g) 2 rfl (by
    apply Cochain.ext
    intro i j hij
    by_cases hj : j ≤ 0
    · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hj
      have hi : i = -((n + 2 : ℕ) : ℤ) := by omega
      subst i
      rw [δ_v 1 2 rfl _ _ _ hij (-((n + 1 : ℕ) : ℤ)) (-((n + 1 : ℕ) : ℤ))
        (by omega) (by omega)]
      rw [contractCochain_neg f g (n + 1), contractCochain_neg f g n,
        intKoszul_d f (n + 1), intKoszul_d f n]
      simp only [show (2 : ℤ).negOnePow = 1 by decide, one_smul, Category.assoc,
        Iso.inv_hom_id_assoc, Cochain.zero_v]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      let y := (coord f (-((n + 2 : ℕ) : ℤ)) (n + 2) rfl).hom x
      let k := (coord f (-(n : ℤ)) n rfl).inv.hom
      change k (contract f n (contract g (n + 1) y)) +
        k (contract g n (contract f (n + 1) y)) = 0
      rw [← map_add, contract_contract_swap f g, neg_add_cancel, map_zero]
    · have hz : IsZero ((intKoszul f).X j) :=
        CochainComplex.isZero_of_isStrictlyLE (intKoszul f) 0 j (by omega)
      exact hz.eq_of_tgt _ _)


/-- The shifted cocycle is the original exterior contraction on every term
of the nonnegative homological Koszul resolution. -/
theorem contractionCocycle_neg (f g : V →ₗ[A] A) (n : ℕ) :
    (contractionCocycle f g : Cochain (intKoszul f) (intKoszul f) 1).v
        (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by omega) =
      ((covectorComplex f).extendXIso ComplexShape.embeddingDownNat
        (show -((n + 1 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) from rfl)).hom ≫
        ModuleCat.ofHom (contract g n) ≫ ((covectorComplex f).extendXIso
          ComplexShape.embeddingDownNat (show -(n : ℤ) = -(n : ℤ) from rfl)).inv :=
  contractCochain_neg f g n

/-- A decomposable exterior power is left wedge by its first entry. -/
theorem wedge_head (n : ℕ) (v : Fin (n + 1) → V) :
    exteriorPower.ιMulti A (n + 1) v =
      wedge (v 0) n (exteriorPower.ιMulti A n (fun j => v j.succ)) := by
  apply Subtype.ext
  exact ExteriorAlgebra.ιMulti_succ_apply (R := A) v

/-- In the exterior module itself, contraction is signed deletion on any
ordered wedge, without any independence assumption on the entries. -/
theorem contract_wedge_multi (f : V →ₗ[A] A) (n : ℕ) (v : Fin (n + 1) → V) :
    contract f n (exteriorPower.ιMulti A (n + 1) v) =
      ∑ i : Fin (n + 1), (((-1 : A) ^ i.val) * f (v i)) •
        exteriorPower.ιMulti A n (fun j => v (i.succAbove j)) := by
  induction n with
  | zero =>
    rw [wedge_head 0 v, contract_wedge_zero, Fin.sum_univ_one]
    simp
  | succ n hn =>
    rw [wedge_head (n + 1) v, contract_wedge_succ, hn, map_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro i _hi
    have hw : exteriorPower.ιMulti A (n + 1) (fun j => v (i.succ.succAbove j)) =
        wedge (v 0) n (exteriorPower.ιMulti A n (fun j => v (i.succAbove j).succ)) := by
      rw [wedge_head]
      simp
    rw [hw, map_smul]
    simp [pow_succ]; exact (neg_smul _ _).symm

/-- Wedge on the dual is adjoint to contraction for the native determinant
pairing, with the chosen first-column convention and no characteristic
assumptions. -/
theorem pairingDual_wedge_contract (f : Module.Dual A V) (n : ℕ)
    (z : ⋀[A]^n (Module.Dual A V)) (w : ⋀[A]^(n + 1) V) :
    exteriorPower.pairingDual A V (n + 1) (wedge f n z) w =
      exteriorPower.pairingDual A V n z (contract f n w) := by
  have h : (exteriorPower.pairingDual A V (n + 1)).comp (wedge f n) =
      (contract f n).dualMap.comp (exteriorPower.pairingDual A V n) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro z
    change exteriorPower.pairingDual A V (n + 1) (wedge f n (exteriorPower.ιMulti A n z)) =
      (contract f n).dualMap (exteriorPower.pairingDual A V n (exteriorPower.ιMulti A n z))
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    change exteriorPower.pairingDual A V (n + 1) (wedge f n (exteriorPower.ιMulti A n z))
      (exteriorPower.ιMulti A (n + 1) w) =
        exteriorPower.pairingDual A V n (exteriorPower.ιMulti A n z)
          (contract f n (exteriorPower.ιMulti A (n + 1) w))
    have hz : wedge f n (exteriorPower.ιMulti A n z) =
        exteriorPower.ιMulti A (n + 1) (Fin.cons f z) := by
      rw [wedge_head]
      simp
    rw [hz, exteriorPower.pairingDual_ιMulti_ιMulti, contract_wedge_multi, map_sum,
      Matrix.det_succ_column_zero]
    apply Finset.sum_congr rfl
    intro i _hi
    simp [Matrix.submatrix]
  exact DFunLike.congr_fun (DFunLike.congr_fun h z) w


end TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul
