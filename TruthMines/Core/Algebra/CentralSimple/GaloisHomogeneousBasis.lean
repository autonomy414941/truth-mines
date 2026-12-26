/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.CrossedProductCohomology
public import TruthMines.Core.Algebra.CentralSimple.InnerAutomorphism
public import TruthMines.Core.Algebra.CentralSimple.CentralizerConsequences

/-!
# Homogeneous basis for a full-degree Galois-field embedding

The left and right field actions on an algebra give the actual
Galois tensor representation. Its split idempotents separate
homogeneous vectors with distinct Galois characters. Consequently
implementing units of the field automorphisms are linearly
independent over the field; for a full-degree embedding they give
all coordinates of the ambient algebra.
-/

@[expose] public noncomputable section

open scoped TensorProduct BigOperators
open TensorProduct Module
open TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.TensorNorm

namespace TruthMines.Core.Algebra.CentralSimple

universe u
variable {K L A : Type u} [Field K] [Field L] [Algebra K L]
  [Ring A] [Algebra K A] [FiniteDimensional K L]
local instance : Fintype Gal(L/K) := Fintype.ofFinite _
local instance : DecidableEq Gal(L/K) := Classical.decEq _

variable (j : L →ₐ[K] A) (w : Gal(L/K) → Aˣ)

/-- The ground-field linear map that sums homogeneous coordinates in
the actual embedded field and chosen implementing units. -/
def galoisHomogeneousMap : (Gal(L/K) → L) →ₗ[K] A where
  toFun x := ∑ g, j (x g) * (w g : A)
  map_add' x y := by simp [map_add,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by simp [map_smul,Finset.smul_sum]

@[simp] theorem galoisHomogeneousMap_apply (x : Gal(L/K) → L) :
    galoisHomogeneousMap j w x = ∑ g, j (x g) * (w g : A) := rfl

@[simp] theorem galoisHomogeneousMap_single (g : Gal(L/K)) (a : L) :
    galoisHomogeneousMap j w (Pi.single g a) = j a * (w g : A) := by
  rw [galoisHomogeneousMap_apply,Finset.sum_eq_single g]
  · simp
  · intro h hh hne
    simp [Pi.single_eq_of_ne hne]
  · simp

variable [IsGalois K L] [Nontrivial A]

/-- Actual homogeneous implementing units are independent, with no
assumption on the dimension of the ambient algebra. The native
tensor splitting separates their distinct Galois characters. -/
theorem galoisHomogeneousMap_injective (ht : ∀ g a, (w g : A) * j a = j (g a) * (w g : A)) :
    Function.Injective (galoisHomogeneousMap j w) := by
  let : Module L A := Module.compHom A j.toRingHom
  have hsmul (l : L) (x : A) : l • x = j l * x := rfl
  let : IsScalarTower K L A := ⟨fun k l x => by rw [hsmul,hsmul,map_smul,smul_mul_assoc]⟩
  let r : L →ₐ[K] Module.End L A := {
    toFun b := {
      toFun x := x*j b
      map_add' := fun x y => add_mul x y _
      map_smul' := by intro a x; rw [hsmul,hsmul,RingHom.id_apply,mul_assoc] }
    map_one' := by apply LinearMap.ext; intro x; change x*j 1 = x; rw [map_one,mul_one]
    map_mul' a b := by
      apply LinearMap.ext
      intro x
      change x * j (a*b) = (x*j b)*j a
      rw [mul_comm a b,map_mul,mul_assoc]
    map_zero' := by apply LinearMap.ext; intro x; change x*j 0 = 0; rw [map_zero,mul_zero]
    map_add' a b := by apply LinearMap.ext; intro x; change x*j (a+b) = _; rw [map_add,mul_add]; rfl
    commutes' a := by
      apply LinearMap.ext; intro x
      change x*j (algebraMap K L a) = a • x
      rw [AlgHom.commutes,Algebra.smul_def,Algebra.commutes] }
  let ρ : L ⊗[K] L →ₐ[L] Module.End L A :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) r (fun a b => Algebra.commutes a (r b))
  have hρ (q : L ⊗[K] L) (g : Gal(L/K)) :
      ρ q (w g : A) = (splitEquiv K L L q g) • (w g : A) := by
    induction q using TensorProduct.inductionOn with
    | add q₁ q₂ h₁ h₂ => rw [map_add,map_add,LinearMap.add_apply,Pi.add_apply,add_smul,h₁,h₂]
    | tmul a b =>
      have he : splitEquiv K L L (a ⊗ₜ[K] b) g = a * g b := by
        simp [splitEquiv,splitEvaluation]
      rw [he]
      change ((Algebra.ofId L _ a) * r b) (w g : A) = _
      change a • ((w g : A) * j b) = _
      rw [ht,← hsmul,smul_smul]
  have hselect (i : Gal(L/K)) (x : Gal(L/K) → L) :
      ρ ((splitEquiv K L L).symm (Pi.single i 1)) (galoisHomogeneousMap j w x) = j (x i) * (w i : A) := by
    let q := (splitEquiv K L L).symm (Pi.single i 1)
    rw [galoisHomogeneousMap_apply,map_sum]
    have hf (g : Gal(L/K)) : ρ q (j (x g) * (w g : A)) = (x g * (Pi.single i (1:L) : Gal(L/K) → L) g) • (w g : A) := by
      change ρ q (x g • (w g : A)) = _
      rw [map_smul,hρ,smul_smul]
      change (x g * (splitEquiv K L L ((splitEquiv K L L).symm (Pi.single i 1)) g)) • (w g : A) = _
      rw [AlgEquiv.apply_symm_apply]
    change (∑ g, ρ q (j (x g) * (w g : A))) = _
    simp_rw [hf]
    rw [Finset.sum_eq_single i]
    · simp [hsmul]
    · intro g hg hne; simp [Pi.single_eq_of_ne hne]
    · simp
  intro x y h
  funext i
  have h' := congrArg (fun a => ρ ((splitEquiv K L L).symm (Pi.single i 1)) a) h
  rw [hselect,hselect] at h'
  apply j.injective
  have hh := congrArg (fun a => a * ((w i)⁻¹ : Aˣ).val) h'
  simpa [mul_assoc] using hh

variable [FiniteDimensional K A]

/-- At the full field degree the homogeneous coordinates exhaust the
whole algebra. This is the actual linear equivalence, obtained from
independence and the finite dimension formula. -/
def galoisHomogeneousEquiv (ht : ∀ g a, (w g : A) * j a = j (g a) * (w g : A))
    (hd : Module.finrank K A = Module.finrank K L ^ 2) : (Gal(L/K) → L) ≃ₗ[K] A := by
  have he : Module.finrank K (Gal(L/K) → L) = Module.finrank K A := by
    rw [Module.finrank_pi_fintype,hd]
    simp [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank K L,pow_two]
  exact LinearEquiv.ofBijective (galoisHomogeneousMap j w)
    ⟨galoisHomogeneousMap_injective j w ht,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := galoisHomogeneousMap j w) he).1
        (galoisHomogeneousMap_injective j w ht)⟩

end TruthMines.Core.Algebra.CentralSimple
