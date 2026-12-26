/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.RelativeCrossedClass
public import TruthMines.Core.Algebra.CentralSimple.CrossedProduct
public import Mathlib.RingTheory.SimpleRing.Basic

/-! Scalar extension of a genuine crossed product when the two finite
Galois groups are identified by an equivariant coefficient embedding
and the field degree is preserved. -/

@[expose] public noncomputable section

open CategoryTheory groupCohomology
open scoped TensorProduct
open TruthMines.Core.Algebra.CentralSimple
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct
open TruthMines.Core.Algebra.BrauerGroup

namespace TruthMines.Core.Algebra.CentralSimple.CrossedProduct

set_option backward.isDefEq.respectTransparency false

universe u
variable {K L F M : Type u} [Field K] [Field L] [Field F] [Field M]
  [Algebra K L] [Algebra K F] [Algebra F M] [Algebra K M] [IsScalarTower K F M]
  [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional F M] [IsGalois F M]

local instance : Fintype Gal(L/K) := Fintype.ofFinite _
local instance : DecidableEq Gal(L/K) := Classical.decEq _
local instance : Fintype Gal(M/F) := Fintype.ofFinite _
local instance : DecidableEq Gal(M/F) := Classical.decEq _

variable (i : L →ₐ[K] M) (e : Gal(L/K) ≃* Gal(M/F))
  (he : ∀ g x, e g (i x) = i (g x))
local notation "C" => i.toRingHom

/-- Extend the actual native factor set along the constant-field
embedding and the actual Galois group equivalence. -/
def baseChangeFactorSet (z : FactorSet K L) : FactorSet (F) (M) := by
  refine ⟨fun gh => Additive.ofMul (Units.map C (z ((e).symm gh.1,(e).symm gh.2)).toMul),
    (mem_cocycles₂_iff _).2 ?_⟩
  intro g h j
  apply congrArg Additive.ofMul
  apply Units.ext
  change C (factor z ((e).symm (g*h)) ((e).symm j)) * C (factor z ((e).symm g) ((e).symm h)) =
    g (C (factor z ((e).symm h) ((e).symm j))) * C (factor z ((e).symm g) ((e).symm (h*j)))
  rw [map_mul (e).symm, map_mul (e).symm, ← map_mul]
  have hg (x : L) : g (C x) = C ((e).symm g x) := by
    calc
      g (C x) = e ((e).symm g) (C x) := congrArg (fun h : Gal(M/F) => h (C x))
        ((e).apply_symm_apply g).symm
      _ = _ := he _ _
  rw [hg, ← map_mul C]
  apply congrArg C
  exact (mul_comm _ _).trans (factor_mul z ((e).symm g) ((e).symm h) ((e).symm j))

@[simp] theorem baseChangeFactorSet_apply (z : FactorSet K L) (g h : Gal(L/K)) :
    factor (baseChangeFactorSet i e he z) (e g) (e h) = C (factor z g h) := by
  change C (factor z ((e).symm (e g)) ((e).symm (e h))) = _
  rw [(e).symm_apply_apply,(e).symm_apply_apply]

variable (z : FactorSet K L)
local notation "z'" => (baseChangeFactorSet i e he z)

/-- Extend the actual crossed-product coefficients. -/
def baseChangeCrossedLinearMap : algebra z →ₗ[K] algebra z' where
  toFun x := ((coordinates z').restrictScalars K) (fun g => C ((coordinates z).symm x ((e).symm g)))
  map_add' x y := by
    rw [← map_add]
    apply congrArg ((coordinates z').restrictScalars K)
    funext g
    simp only [map_add, Pi.add_apply]
  map_smul' r x := by
    rw [← map_smul]
    apply congrArg ((coordinates z').restrictScalars K)
    funext g
    rw [map_smul]
    simp only [Pi.smul_apply, RingHom.id_apply, Algebra.smul_def]
    change C (algebraMap K L r * (coordinates z).symm x ((e).symm g)) =
      algebraMap K (M) r * C ((coordinates z).symm x ((e).symm g))
    rw [map_mul]
    change i (algebraMap K L r) * _ = _
    rw [i.commutes]

@[simp] theorem baseChangeCrossedLinearMap_mono (g : Gal(L/K)) (a : L) :
    baseChangeCrossedLinearMap i e he z (mono z g a) = mono z' (e g) (C a) := by
  change coordinates z' (fun h => C ((coordinates z).symm (coordinates z (Pi.single g a)) ((e).symm h))) =
    coordinates z' (Pi.single (e g) (C a))
  rw [(coordinates z).symm_apply_apply]
  congr 1
  funext h
  by_cases hh : h = e g
  · subst h
    simp
  · have hn : (e).symm h ≠ g := by intro he; exact hh (by simpa using congrArg e he)
    simp [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne hh]

theorem baseChangeCrossedLinearMap_fieldEmbedding (a : L) :
    baseChangeCrossedLinearMap i e he z (fieldEmbedding z a) = fieldEmbedding z' (C a) := by
  rw [fieldEmbedding_eq_mono, baseChangeCrossedLinearMap_mono, fieldEmbedding_eq_mono,
    map_one, map_div₀]
  have h : factor z' 1 1 = C (factor z 1 1) := by simpa only [map_one] using baseChangeFactorSet_apply i e he z 1 1
  rw [h]

/-- The genuine algebra map from the original crossed product. -/
def baseChangeCrossedAlgHom : algebra z →ₐ[K] algebra z' where
  __ := baseChangeCrossedLinearMap i e he z
  map_zero' := (baseChangeCrossedLinearMap i e he z).map_zero
  map_one' := by
    change baseChangeCrossedLinearMap i e he z 1 = 1
    rw [← map_one (fieldEmbedding z),baseChangeCrossedLinearMap_fieldEmbedding,map_one,map_one]
  map_mul' x y := by
    obtain ⟨a,rfl⟩ := (coordinates z).surjective x
    obtain ⟨b,rfl⟩ := (coordinates z).surjective y
    change baseChangeCrossedLinearMap i e he z (coordinates z a * coordinates z b) =
      baseChangeCrossedLinearMap i e he z (coordinates z a) * baseChangeCrossedLinearMap i e he z (coordinates z b)
    rw [← sum_mono z a, ← sum_mono z b]
    simp only [Finset.sum_mul,Finset.mul_sum,map_sum, mono_mul,baseChangeCrossedLinearMap_mono]
    apply Finset.sum_congr rfl
    intro g hg
    apply Finset.sum_congr rfl
    intro h hh
    rw [map_mul e, map_mul C, map_mul C, baseChangeFactorSet_apply]
    change mono z' (e h*e g) (C (a h) * C (h (b g)) * C (factor z h g)) =
      mono z' (e h*e g) (C (a h) * e h (C (b g)) * C (factor z h g))
    congr 2
    exact congrArg (C (a h) * ·) (he h (b g)).symm
  commutes' r := by
    change baseChangeCrossedLinearMap i e he z (algebraMap K (algebra z) r) = _
    rw [← (fieldEmbedding z).commutes, baseChangeCrossedLinearMap_fieldEmbedding]
    change fieldEmbedding z' (i (algebraMap K L r)) = _
    rw [i.commutes, IsScalarTower.algebraMap_apply K F M,
      (fieldEmbedding z').commutes, ← IsScalarTower.algebraMap_apply]

variable (hdegree : Module.finrank K L = Module.finrank F M)

/-- Scalar extension of a genuine crossed product is the actual
extended crossed product. -/
def baseChangeCrossedTensorEquiv : F ⊗[K] algebra z ≃ₐ[F] algebra z' := by
  let f := Algebra.TensorProduct.lift (Algebra.ofId (F) (algebra z'))
    (baseChangeCrossedAlgHom i e he z) (fun a b => Algebra.commutes _ _)
  letI : IsSimpleRing (algebra z) := (centralSimple z).2.1
  letI : Algebra.IsCentral K (algebra z) := (centralSimple z).1
  letI : IsSimpleRing (F ⊗[K] algebra z) :=
    (centralSimple_baseChange K (F) (algebra z)).2.1
  have hi : Function.Injective f := f.toRingHom.injective
  have hd : Module.finrank (F) (F ⊗[K] algebra z) =
      Module.finrank (F) (algebra z') := by
    rw [Module.finrank_baseChange,finrank_algebra,finrank_algebra,hdegree]
  exact AlgEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hd).1 hi⟩

include hdegree in
/-- Actual scalar extension of Brauer classes agrees with the
extended factor set. -/
theorem baseChangeCrossedBrauerClass :
    brauerBaseChange (K := K) (L := F) (crossedRelativeClass z).val =
      (crossedRelativeClass z').val := by
  change (Quotient.mk _ (baseChangeCSA (L := F) (crossedCSA z)) :
    _root_.BrauerGroup.{u,u} (F)) = Quotient.mk _ (crossedCSA z')
  apply Quotient.sound
  exact ⟨1,1,one_ne_zero,one_ne_zero,⟨(baseChangeCrossedTensorEquiv i e he z hdegree).mapMatrix⟩⟩

end TruthMines.Core.Algebra.CentralSimple.CrossedProduct
