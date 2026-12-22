module

public import TruthMines.Core.Geometry.Hodge.HKR.BalancingKernel
public import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Étale base change for affine Hochschild Tor

The affine comparison of Weibel–Geller is an isomorphism in every degree,
in the ordinary enveloping-algebra Tor model of relative Hochschild homology.
For a ground-flat algebra this is the classical Hochschild homology.
The map is constructed by flat base change followed by multiplication on the
balanced coefficient algebra, before choosing any diagonal localization.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace TruthMines.Core.Geometry.Hodge.Hochschild

universe u

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- The balanced relative enveloping algebra, with action from the ground
enveloping algebra. -/
def balancedModule : ModuleCat.{u} (Envelope R B) :=
  (ModuleCat.restrictScalars (balance R A B).toRingHom).obj
    (ModuleCat.of (Envelope A B) (Envelope A B))

/-- The balanced multiplication map, over the new ground enveloping algebra. -/
abbrev balancedMultiplicationAlg :
    letI : Algebra (Envelope R B) (Envelope A B) := balanceAlgebra R A B
    letI : Algebra (Envelope R B) B := diagonalAlgebra R B
    Envelope A B →ₐ[Envelope R B] B := by
  letI : Algebra (Envelope R B) (Envelope A B) := balanceAlgebra R A B
  letI : Algebra (Envelope R B) B := diagonalAlgebra R B
  exact { multiplication A B with commutes' := multiplication_balance R A B }

/-- Multiplication on the balanced coefficient module. -/
def balancedMultiplication : balancedModule R A B ⟶ diagonal R B := by
  refine ConcreteCategory.ofHom (C := ModuleCat (Envelope R B))
    (X := balancedModule R A B) (Y := diagonal R B) ?_
  refine
    { toFun := fun c => multiplication A B (show Envelope A B from c)
      map_add' := fun a b => map_add (multiplication A B) a b
      map_smul' := ?_ }
  intro r c
  change Envelope A B at c
  change multiplication A B (balance R A B r * c) =
    multiplication R B r * multiplication A B c
  rw [map_mul, multiplication_balance]

/-- A map that presents the target as the localization of the source
becomes bijective after extending both from the common base localization. -/
private theorem bijective_tensorMap_of_isLocalization
    {T C B U : Type u} [CommRing T] [CommRing C] [CommRing B] [CommRing U]
    [Algebra T C] [Algebra T B] [Algebra T U]
    (t : T) [IsLocalization.Away t U] (φ : C →ₐ[T] B)
    (h : letI : Algebra C B := φ.toRingHom.toAlgebra
         IsLocalization.Away (algebraMap T C t) B) :
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id U U) φ) := by
  let _ : Algebra C B := φ.toRingHom.toAlgebra
  let _ : IsLocalization.Away (algebraMap T C t) B := h
  have hj : IsUnit (algebraMap T B t) := by
    rw [← φ.commutes]
    exact IsLocalization.Away.algebraMap_isUnit (S := B) (algebraMap T C t)
  let _ : Algebra C (U ⊗[T] C) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra B (U ⊗[T] B) := Algebra.TensorProduct.rightAlgebra
  let _ : IsLocalization.Away (algebraMap T C t) (U ⊗[T] C) :=
    IsLocalization.Away.tensorRight t U
  let _ : IsLocalization.Away (algebraMap T B t) B :=
    IsLocalization.away_of_isUnit_of_bijective B hj Function.bijective_id
  let _ : IsLocalization.Away (algebraMap T B t) (U ⊗[T] B) :=
    IsLocalization.Away.tensorRight t U
  let eC := IsLocalization.algEquiv (Submonoid.powers (algebraMap T C t)) (U ⊗[T] C) B
  let eB := IsLocalization.algEquiv (Submonoid.powers (algebraMap T B t)) (U ⊗[T] B) B
  let F := Algebra.TensorProduct.map (AlgHom.id U U) φ
  have hco : eB.toRingHom.comp F.toRingHom = eC.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap T C t))
    apply RingHom.ext
    intro c
    change eB (F ((1 : U) ⊗ₜ[T] c)) = eC (algebraMap C (U ⊗[T] C) c)
    rw [eC.commutes]
    change eB ((1 : U) ⊗ₜ[T] φ c) = φ c
    exact eB.commutes (φ c)
  have hEF : Function.Bijective (eB ∘ F) := by
    change Function.Bijective (eB.toRingHom.comp F.toRingHom)
    rw [hco]
    exact eC.bijective
  exact (Function.Bijective.of_comp_iff' eB.bijective F).mp hEF

/-- Localization at a lift of the diagonal idempotent turns actual
multiplication on the balanced coefficient module into an isomorphism. -/
theorem isIso_localizedBalancedMultiplication (t : Envelope R B)
    (h : letI : Algebra (Envelope A B) B := diagonalAlgebra A B
         IsLocalization.Away (balance R A B t) B) :
    IsIso ((ModuleCat.extendScalars
      (algebraMap (Envelope R B) (Localization.Away t))).map (balancedMultiplication R A B)) := by
  let _ : Algebra (Envelope R B) (Envelope A B) := balanceAlgebra R A B
  let _ : Algebra (Envelope R B) B := diagonalAlgebra R B
  have hb := bijective_tensorMap_of_isLocalization (U := Localization.Away t) t
    (balancedMultiplicationAlg R A B) h
  let T := Envelope R B
  let U := Localization.Away t
  let f := algebraMap T U
  let X := balancedModule R A B
  let Y := diagonal R B
  let V := (ModuleCat.restrictScalars f).obj (ModuleCat.of U U)
  -- Use the balancing algebra action, rather than an inherited tensor-factor action.
  let _ : Module T (Envelope A B) := Algebra.toModule
  let _ : SMul T (Envelope A B) := (balanceAlgebra R A B).toSMul
  let eU : V ≃ₗ[T] U :=
    { AddEquiv.refl U with
      map_smul' := by
        intro r x
        change algebraMap T U r * (show U from x) = r • (show U from x)
        exact (Algebra.smul_def r (show U from x)).symm }
  let eC : X ≃ₗ[T] Envelope A B :=
    { AddEquiv.refl (Envelope A B) with
      map_smul' := by
        intro r x
        change balance R A B r * (show Envelope A B from x) =
          r • (show Envelope A B from x)
        exact (Algebra.smul_def r (show Envelope A B from x)).symm }
  let eB : Y ≃ₗ[T] B :=
    { AddEquiv.refl B with map_smul' := fun _ _ => rfl }
  let eX := TensorProduct.congr eU eC
  let eY := TensorProduct.congr eU eB
  let F := Algebra.TensorProduct.map (AlgHom.id U U) (balancedMultiplicationAlg R A B)
  let G : (V ⊗[T] X) → (V ⊗[T] Y) :=
    ((ModuleCat.extendScalars f).map (balancedMultiplication R A B)).hom
  have hEq : (eY ∘ G) = (F ∘ eX) := by
    funext z
    induction z using TensorProduct.inductionOn with
    | tmul u c => rfl
    | add x y hx hy =>
      simp only [Function.comp_apply] at hx hy ⊢
      have hG : G (x + y) = G x + G y :=
        map_add ((ModuleCat.extendScalars f).map (balancedMultiplication R A B)).hom x y
      rw [hG, map_add eY, map_add eX, map_add F, hx, hy]
  have hbij : Function.Bijective (eY ∘ G) := hEq.symm ▸ hb.comp eX.bijective
  rw [ConcreteCategory.isIso_iff_bijective]
  exact (Function.Bijective.of_comp_iff' eY.bijective G).mp hbij

/-- Changing both factors of the enveloping algebra is flat if the
underlying algebra map is flat; this uses ordinary tensor base change. -/
theorem envelopeMap_flat [Module.Flat A B] : (envelopeMap R A B).toRingHom.Flat := by
  have h : (IsScalarTower.toAlgHom R A B).toRingHom.Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  exact RingHom.Flat.tensorProductMap h h

/-- The multiplication square for a homomorphism of commutative algebras. -/
theorem multiplication_comp_envelopeMap :
    (multiplication R B).comp (envelopeMap R A B).toRingHom =
      (algebraMap A B).comp (multiplication R A) := by
  apply RingHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    change algebraMap A B x * algebraMap A B y = algebraMap A B (x * y)
    rw [map_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Changing scalars on the multiplication module gives the balanced module. -/
def extendDiagonalIso :
    (ModuleCat.extendScalars (envelopeMap R A B).toRingHom).obj (diagonal R A) ≅
      balancedModule R A B := by
  letI : Algebra (Envelope R A) (Envelope R B) := envelopeExtension R A B
  letI : Algebra (Envelope R A) A := diagonalAlgebra R A
  letI : Algebra (Envelope R B) (Envelope A B) := balanceAlgebra R A B
  exact (extendDiagonalEquiv R A B).toLinearEquiv.toModuleIso

/-- The flat comparison uses the standard multiplication map on the changed
diagonal: the coefficient-level map sends `z ⊗ a` to
`multiplication R B z * algebraMap A B a`. -/
theorem balancedMultiplication_extendDiagonalIso_tmul (z : Envelope R B) (a : A) :
    balancedMultiplication R A B ((extendDiagonalIso R A B).hom
      (z ⊗ₜ[Envelope R A,(envelopeMap R A B).toRingHom] (show diagonal R A from a))) =
        multiplication R B z * algebraMap A B a := by
  let _ : Algebra (Envelope R A) (Envelope R B) := envelopeExtension R A B
  let _ : Algebra (Envelope R A) A := diagonalAlgebra R A
  let _ : Algebra (Envelope R B) (Envelope A B) := balanceAlgebra R A B
  obtain ⟨s, rfl⟩ := multiplication_surjective R A a
  change multiplication A B (extendDiagonalEquiv R A B
    (z ⊗ₜ[Envelope R A] multiplication R A s)) =
      multiplication R B z * algebraMap A B (multiplication R A s)
  rw [extendDiagonalEquiv_tmul_multiplication, multiplication_balance, map_mul]
  exact congrArg (multiplication R B z * ·)
    (RingHom.congr_fun (multiplication_comp_envelopeMap R A B) s)

/-- The flat comparison with balanced coefficients, before imposing the
étale hypothesis. Weibel–Geller, Theorem 2.1, in the ordinary Tor model. -/
def flatBaseChangeWithBalancedCoefficients [Module.Flat A B] (n : ℕ) :
    (ModuleCat.extendScalars (algebraMap A B)).obj (relative R A n) ≅
      ((ModuleCat.extendScalars (multiplication R B)).leftDerived n).obj (balancedModule R A B) := by
  let f := (envelopeMap R A B).toRingHom
  let g := multiplication R B
  let D := (ModuleCat.extendScalars g).leftDerived n
  exact exactExtensionAfterDerived (multiplication R A) (algebraMap A B)
      (RingHom.flat_algebraMap_iff.mpr inferInstance) (diagonal R A) n ≪≫
    eqToIso (by rw [multiplication_comp_envelopeMap]) ≪≫
    flatExtensionComposition f g (envelopeMap_flat R A B) (diagonal R A) n ≪≫
    D.mapIso (extendDiagonalIso R A B)

/-- The actual Hochschild base-change morphism in the ordinary Tor model.
The construction uses multiplication on the balanced coefficient module;
it does not use a choice of an idempotent or its lift. -/
def baseChangeMap [Module.Flat A B] (n : ℕ) :
    (ModuleCat.extendScalars (algebraMap A B)).obj (relative R A n) ⟶ relative R B n :=
  (flatBaseChangeWithBalancedCoefficients R A B n).hom ≫
    ((ModuleCat.extendScalars (multiplication R B)).leftDerived n).map
      (balancedMultiplication R A B)

theorem isIso_derivedBalancedMultiplication [Algebra.Etale A B] (n : ℕ) :
    IsIso (((ModuleCat.extendScalars (multiplication R B)).leftDerived n).map
      (balancedMultiplication R A B)) := by
  obtain ⟨t, _, ht⟩ := exists_liftedEtaleDiagonal R A B
  let T := Envelope R B
  let U := Localization.Away t
  let f := algebraMap T U
  have hunit : IsUnit (multiplication R B t) := by
    let _ : Algebra (Envelope A B) B := diagonalAlgebra A B
    let _ : IsLocalization.Away (balance R A B t) B := ht
    rw [← multiplication_balance R A B]
    exact IsLocalization.Away.algebraMap_isUnit (S := B) (balance R A B t)
  let g : U →+* B := IsLocalization.Away.lift t hunit
  have hg : g.comp f = multiplication R B := IsLocalization.Away.lift_comp t hunit
  have hf : f.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat U (Submonoid.powers t))
  let _ := isIso_localizedBalancedMultiplication R A B t ht
  have hi : IsIso (((ModuleCat.extendScalars (g.comp f)).leftDerived n).map
      (balancedMultiplication R A B)) :=
    (NatIso.isIso_map_iff (flatExtensionCompositionNatIso f g hf n)
      (balancedMultiplication R A B)).mpr (by
        change IsIso (((ModuleCat.extendScalars g).leftDerived n).map
          ((ModuleCat.extendScalars f).map (balancedMultiplication R A B)))
        infer_instance)
  rwa [hg] at hi

/-- Étale base change: the actual affine Hochschild Tor base-change map is
an isomorphism in every degree (Weibel–Geller, Theorem 0.1, in the ordinary
enveloping-algebra model). -/
def etaleBaseChange [Algebra.Etale A B] (n : ℕ) :
    (ModuleCat.extendScalars (algebraMap A B)).obj (relative R A n) ≅ relative R B n := by
  letI := isIso_derivedBalancedMultiplication R A B n
  exact (flatBaseChangeWithBalancedCoefficients R A B n) ≪≫
    asIso (((ModuleCat.extendScalars (multiplication R B)).leftDerived n).map
      (balancedMultiplication R A B))

@[simp] theorem etaleBaseChange_hom [Algebra.Etale A B] (n : ℕ) :
    (etaleBaseChange R A B n).hom = baseChangeMap R A B n := rfl

end TruthMines.Core.Geometry.Hodge.Hochschild
