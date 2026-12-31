module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagonalDegreeOne
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.SmoothAffineYoneda
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# Intrinsic signs and the smooth affine degree-one HKR class

A lift of the augmentation to the two-term cone computes the native
extension class by the negative of the corresponding degree-one cocycle.
Exact localization identifies the two actual diagonal ideal sequences.
The cocycle at a lifted generator is its original Kähler functional,
which fixes the sign of the intrinsic smooth HKR class.
-/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings ModuleCat.Algebra
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

open CochainComplex HomComplex DiagonalDegreeOne

section ConnectingCocycle

variable {C : Type*} [Category C] [CategoryTheory.Abelian C] [HasExt C]
  {S : ShortComplex C} (hs : S.ShortExact) (P : ProjectiveResolution S.X₃)
  (b : P.complex.X 0 ⟶ S.X₂) (a : P.complex.X 1 ⟶ S.X₁)
  (hb : b ≫ S.g = P.π.f 0 ≫ (HomologicalComplex.singleObjXSelf (.down ℕ) 0 S.X₃).hom)
  (ha : a ≫ S.f = P.complex.d 1 0 ≫ b)

include ha in
omit [HasExt C] in
private theorem differential_comp_extracted [Mono S.f] : P.complex.d 2 1 ≫ a = 0 := by
  rw [← cancel_mono S.f, Category.assoc, ha, ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp, zero_comp]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 450000 in
include hb ha in
private theorem extClass_eq_negative_cocycle :
    hs.extClass = P.extMk (-a) 2 rfl (by
      have := hs.mono_f
      rw [Preadditive.comp_neg, differential_comp_extracted P b a ha, neg_zero]) := by
  have := hs.mono_f
  let K := P.cochainComplex
  let S' := S.map (CochainComplex.singleFunctor C 0)
  let hS' : S'.ShortExact := hs.map_of_exact (HomologicalComplex.single C (.up ℤ) 0)
  let b' : K.X 0 ⟶ S.X₂ := (P.cochainComplexXIso 0 0 rfl).hom ≫ b
  let a' : K.X (-1) ⟶ S.X₁ := (P.cochainComplexXIso (-1) 1 rfl).hom ≫ a
  have ha' : a' ≫ S.f = K.d (-1) 0 ≫ b' := by
    simp [a', b', K, P.cochainComplex_d (-1) 0 1 0 rfl rfl, ha, Category.assoc]
  have hac : K.d (-2) (-1) ≫ a' = 0 := by
    simp [K, a', P.cochainComplex_d (-2) (-1) 2 1 rfl rfl, Category.assoc,
      differential_comp_extracted P b a ha]
  let α : Cocycle K S'.X₁ 1 := Cocycle.toSingleMk a' (by norm_num) (-2) (by norm_num) hac
  let β : Cochain K S'.X₂ 0 := Cochain.toSingleMk b' rfl
  have heq : δ 0 1 β + α.1.comp (Cochain.ofHom S'.f) (add_zero 1) = 0 := by
    change δ 0 1 (Cochain.toSingleMk (q := 0) b' (rfl : (0 : ℤ) + 0 = 0)) +
      (Cochain.toSingleMk a' (by norm_num : (-1 : ℤ) + 1 = 0)).comp
        (Cochain.ofHom ((CochainComplex.singleFunctor C 0).map S.f)) (add_zero 1) = 0
    rw [Cochain.δ_toSingleMk _ _ 1 (-1) (by norm_num), ← Cochain.toSingleMk_postcomp, ha']
    simp
  let r : K ⟶ mappingCone S'.f := mappingCone.lift S'.f α β heq
  let q := mappingCone.descShortComplex S'
  have hπ : r ≫ q = P.π' := by
    apply HomologicalComplex.to_single_hom_ext
    change r.f 0 ≫ q.f 0 = P.π'.f 0
    rw [show r.f 0 = α.1.v 0 1 (by norm_num) ≫
        (mappingCone.inl S'.f).v 1 0 (by norm_num) + β.v 0 0 rfl ≫ (mappingCone.inr S'.f).f 0 from
      mappingCone.lift_f _ _ _ _ 0 1 (by norm_num)]
    simp only [Preadditive.add_comp, Category.assoc, q, mappingCone.inl_v_descShortComplex_f,
      comp_zero, zero_add, mappingCone.inr_f_descShortComplex_f]
    rw [show β.v 0 0 rfl = b' ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 S.X₂).inv from
      Cochain.toSingleMk_v _ _]
    change (b' ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 S.X₂).inv) ≫
         ((CochainComplex.singleFunctor C 0).map S.g).f 0 = P.π'.f 0
    rw [HomologicalComplex.single_map_f_self, P.π'_f_zero]
    simp only [b', Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hb]
    simp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq]
  have hc : r ≫ (mappingCone.triangle S'.f).mor₃ =
      Cocycle.equivHomShift.symm (-α) := by
    have htri : (mappingCone.triangle S'.f).mor₃ =
        Cocycle.equivHomShift.symm (-(mappingCone.fst S'.f)) := rfl
    rw [htri, ← Cocycle.equivHomShift_symm_precomp]
    congr 1
    apply Subtype.ext
    change (Cochain.ofHom r).comp (-(mappingCone.fst S'.f).1) (zero_add 1) = -α.1
    rw [Cochain.comp_neg, mappingCone.lift_fst]
  let := HasDerivedCategory.standard C
  symm
  apply Ext.homEquiv.injective
  change (P.extMk _ _ _ _).hom = hs.extClass.hom
  rw [P.extMk_hom, hs.extClass_hom]
  simp only [Int.cast_ofNat_Int]
  have hneg : (P.cochainComplexXIso (-1) 1 rfl).hom ≫ (-a) = -a' := by
    exact Preadditive.comp_neg _ _
  have hC (hf : K.d (-2) (-1) ≫ ((P.cochainComplexXIso (-1) 1 rfl).hom ≫ (-a)) = 0) :
      Cocycle.toSingleMk ((P.cochainComplexXIso (-1) 1 rfl).hom ≫ (-a))
        (q := 0) (n := 1) (by norm_num) (-2) (by norm_num) hf = -α := by
    apply Subtype.ext
    change Cochain.toSingleMk (q := 0) (n := 1) ((P.cochainComplexXIso (-1) 1 rfl).hom ≫ (-a))
      (by norm_num) = -Cochain.toSingleMk a' (by norm_num : (-1 : ℤ) + 1 = 0)
    rw [hneg, Cochain.toSingleMk_neg]
  rw [hC]
  simp only [DerivedCategory.singleFunctorIsoCompQ, Iso.refl_hom, Iso.refl_inv,
    NatTrans.id_app, Category.id_comp, ShiftedHom.mk₀_comp]
  let η : ShiftedHom (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj S'.X₁) (1 : ℤ) :=
    ShiftedHom.map (Cocycle.equivHomShift.symm (-α)) DerivedCategory.Q
  change inv (DerivedCategory.Q.map P.π') ≫
      η.comp (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 (DerivedCategory.Q.obj S'.X₁))) (zero_add 1) =
    hs.singleδ
  rw [ShiftedHom.comp_mk₀_id, ← cancel_epi (DerivedCategory.Q.map P.π'), IsIso.hom_inv_id_assoc]
  change DerivedCategory.Q.map (Cocycle.equivHomShift.symm (-α)) ≫
      (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app S'.X₁ =
    DerivedCategory.Q.map P.π' ≫ DerivedCategory.triangleOfSESδ hS'
  rw [← hπ, Functor.map_comp, Category.assoc, DerivedCategory.descShortComplex_triangleOfSESδ,
    ← Functor.map_comp_assoc, hc]

end ConnectingCocycle


section ExactSequenceComparison

variable {C : Type*} [Category C] [CategoryTheory.Abelian C]
  {S T : ShortComplex C}

/-- A compatible pair of isomorphisms of the middle and final objects
of short exact sequences induces the actual isomorphism of sequences. -/
private def shortExactIsoOfRight (hs : S.ShortExact) (ht : T.ShortExact)
    (e₂ : S.X₂ ≅ T.X₂) (e₃ : S.X₃ ≅ T.X₃)
    (h : e₂.hom ≫ T.g = S.g ≫ e₃.hom) : S ≅ T := by
  let : Mono S.f := hs.mono_f
  let : Mono T.f := ht.mono_f
  have h' : e₂.inv ≫ S.g = T.g ≫ e₃.inv := by
    rw [← cancel_mono e₃.hom, Category.assoc, Category.assoc, e₃.inv_hom_id, Category.comp_id,
      ← h, e₂.inv_hom_id_assoc]
  let l := KernelFork.IsLimit.lift' ht.exact.fIsKernel (S.f ≫ e₂.hom) (by rw [Category.assoc, h, S.zero_assoc, zero_comp])
  let r := KernelFork.IsLimit.lift' hs.exact.fIsKernel (T.f ≫ e₂.inv) (by rw [Category.assoc, h', T.zero_assoc, zero_comp])
  have hl : l.1 ≫ T.f = S.f ≫ e₂.hom := l.2
  have hr : r.1 ≫ S.f = T.f ≫ e₂.inv := r.2
  let e₁ : S.X₁ ≅ T.X₁ :=
    { hom := l.1
      inv := r.1
      hom_inv_id := by
        rw [← cancel_mono S.f, Category.assoc, hr, ← Category.assoc, hl, Category.assoc,
          e₂.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono T.f, Category.assoc, hl, ← Category.assoc, hr, Category.assoc,
          e₂.inv_hom_id, Category.comp_id, Category.id_comp] }
  exact ShortComplex.isoMk e₁ e₂ e₃ hl h

variable [HasExt C]

/-- Transport the connecting class paired with a given coefficient
morphism through an actual isomorphism of short exact sequences. -/
private theorem connecting_map_of_shortExactIso (hs : S.ShortExact) (ht : T.ShortExact)
    (e : S ≅ T) (f : S.X₁ ⟶ S.X₃) :
    ((hs.extClass.comp (Ext.mk₀ f) (add_zero 1)).comp (Ext.mk₀ e.hom.τ₃) (add_zero 1)) =
      (Ext.mk₀ e.hom.τ₃).comp (ht.extClass.comp
        (Ext.mk₀ (e.inv.τ₁ ≫ f ≫ e.hom.τ₃)) (add_zero 1)) (zero_add 1) := by
  have h₁ : e.hom.τ₁ ≫ e.inv.τ₁ = 𝟙 S.X₁ :=
    (ShortComplex.π₁.mapIso e).hom_inv_id
  let k := (e.inv.τ₁ ≫ f ≫ e.hom.τ₃)
  calc
    _ = hs.extClass.comp (Ext.mk₀ (f ≫ e.hom.τ₃)) (add_zero 1) := by
      rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    _ = hs.extClass.comp (Ext.mk₀ (e.hom.τ₁ ≫ k)) (add_zero 1) := by
      rw [show e.hom.τ₁ ≫ k = f ≫ e.hom.τ₃ from by
        change e.hom.τ₁ ≫ (e.inv.τ₁ ≫ f ≫ e.hom.τ₃) = _
        rw [← Category.assoc, h₁, Category.id_comp]]
    _ = (hs.extClass.comp (Ext.mk₀ e.hom.τ₁) (add_zero 1)).comp (Ext.mk₀ k) (add_zero 1) := by
      rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    _ = _ := by
      rw [hs.extClass_naturality ht e.hom]
      exact Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) (by omega)

end ExactSequenceComparison

section LocalNormalization

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A]

private abbrev D := Envelope R A
private abbrev U := smoothDiagonalEnvelope R A
private abbrev α := algebraMap (D R A) (U R A)
private abbrev β := smoothDiagonalMultiplication R A
private abbrev L := ModuleCat.extendScalars (α R A)
private abbrev Qlocal := quotientModule (β R A)
private abbrev J := RingHom.ker (β R A)

private abbrev localSES := quotientSES (β R A)

private theorem localSES_exact : (localSES R A).ShortExact :=
  quotientSES_exact _ (liftedMultiplication_surjective R A _ (smoothDiagonalDenominator_mem R A))

private abbrev regularExtensionIso :
    (L R A).obj (diagonalSES R A).X₂ ≅ (localSES R A).X₂ :=
  extendScalarsRegularIso (D := D R A) (B := U R A)

set_option backward.isDefEq.respectTransparency false in
private theorem regularExtensionIso_comm :
    (regularExtensionIso R A).hom ≫ (localSES R A).g =
      (L R A).map (diagonalSES R A).g ≫ (smoothDiagonalExtensionIso R A).hom := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change β R A ((regularExtensionIso R A).hom ((1 : U R A) ⊗ₜ[D R A, α R A] x)) =
    (smoothDiagonalExtensionIso R A).hom ((1 : U R A) ⊗ₜ[D R A, α R A]
      (show diagonal R A from multiplication R A x))
  rw [extendScalarsRegularIso_one, smoothDiagonalExtensionIso_unit]
  exact DFunLike.congr_fun (liftedMultiplication_comp R A (smoothDiagonalDenominator R A)
    (smoothDiagonalDenominator_mem R A)) x

set_option backward.isDefEq.respectTransparency false in
private def localSESIso :
    (diagonalSES R A).map (L R A) ≅ localSES R A := by
  let : PreservesFiniteLimits (L R A) := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (smoothDiagonalLocalization_flat R A)
  exact shortExactIsoOfRight ((diagonalSES_exact R A).map_of_exact (L R A))
    (localSES_exact R A) (regularExtensionIso R A) (smoothDiagonalExtensionIso R A)
    (regularExtensionIso_comm R A)

private def localIdealCocycle
    (f : (diagonalSES R A).X₁ ⟶ (diagonalSES R A).X₃) :
    (localSES R A).X₁ ⟶ (localSES R A).X₃ :=
  (localSESIso R A).inv.τ₁ ≫ (L R A).map f ≫ (localSESIso R A).hom.τ₃

set_option backward.isDefEq.respectTransparency false in
private theorem localConnecting_comp
    (f : (diagonalSES R A).X₁ ⟶ (diagonalSES R A).X₃) :
    smoothLocalExt R A 1 ((diagonalSES_exact R A).extClass.comp (Ext.mk₀ f) (add_zero 1)) =
      (localSES_exact R A).extClass.comp (Ext.mk₀ (localIdealCocycle R A f)) (add_zero 1) := by
  let : PreservesFiniteLimits (L R A) := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (smoothDiagonalLocalization_flat R A)
  let S := diagonalSES R A
  let T := localSES R A
  let E := localSESIso R A
  let hs := diagonalSES_exact R A
  let ht := localSES_exact R A
  have he := smoothLocalExt_intertwines R A (hs.extClass.comp (Ext.mk₀ f) (add_zero 1))
  change ((hs.extClass.comp (Ext.mk₀ f) (add_zero 1)).mapExactFunctor (L R A)).comp
      (Ext.mk₀ E.hom.τ₃) (add_zero 1) =
    (Ext.mk₀ E.hom.τ₃).comp
      (smoothLocalExt R A 1 (hs.extClass.comp (Ext.mk₀ f) (add_zero 1))) (zero_add 1) at he
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_extClass] at he
  have h := he.symm.trans (connecting_map_of_shortExactIso (hs.map_of_exact (L R A)) ht E ((L R A).map f))
  have hi : E.inv.τ₃ ≫ E.hom.τ₃ = 𝟙 T.X₃ := (ShortComplex.π₃.mapIso E).inv_hom_id
  have hh := congrArg (fun x : Ext (S.map (L R A)).X₃ T.X₃ 1 =>
      (Ext.mk₀ E.inv.τ₃).comp x (zero_add 1)) h
  let z : Ext T.X₃ T.X₃ 1 := smoothLocalExt R A 1 (hs.extClass.comp (Ext.mk₀ f) (add_zero 1))
  let w : Ext T.X₃ T.X₃ 1 := ht.extClass.comp (Ext.mk₀ (localIdealCocycle R A f)) (add_zero 1)
  have eq : (Ext.mk₀ (𝟙 T.X₃)).comp z (zero_add 1) = (Ext.mk₀ (𝟙 T.X₃)).comp w (zero_add 1) := by
    simp only [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hi] at hh
    exact hh
  change z = w
  exact (Ext.mk₀_id_comp z).symm.trans (eq.trans (Ext.mk₀_id_comp w))


open TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

private abbrev P := smoothDiagonalResolution R A
private abbrev V := smoothDiagonalGenerators R A

private def pZeroToRing : (P R A).complex.X 0 ⟶ (localSES R A).X₂ :=
  (exteriorPower.zeroEquiv (U R A) (V R A)).toModuleIso.hom

set_option backward.isDefEq.respectTransparency false in
private def pOneToIdeal : (P R A).complex.X 1 ⟶ (localSES R A).X₁ :=
  ModuleCat.ofHom (X := (P R A).complex.X 1) (Y := (localSES R A).X₁)
    (((smoothDiagonalCovector R A).codRestrict (J R A) (fun x => by
      change smoothDiagonalCovector R A x ∈ RingHom.ker (smoothDiagonalMultiplication R A)
      rw [← smoothDiagonalCovector_range R A]
      exact ⟨x, rfl⟩)).comp (exteriorPower.oneEquiv (U R A) (V R A)).toLinearMap)

set_option backward.isDefEq.respectTransparency false in
private theorem pOne_f : pOneToIdeal R A ≫ (localSES R A).f =
    (P R A).complex.d 1 0 ≫ pZeroToRing R A := by
  ext x
  change smoothDiagonalCovector R A (exteriorPower.oneEquiv (U R A) (V R A) x) =
    exteriorPower.zeroEquiv (U R A) (V R A) (contract (smoothDiagonalCovector R A) 0 x)
  exact (zeroEquiv_contract_one _ _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem pZero_g : pZeroToRing R A ≫ (localSES R A).g =
    (P R A).π.f 0 ≫ (HomologicalComplex.singleObjXSelf (.down ℕ) 0 (localSES R A).X₃).hom := by
  have hπ : (P R A).π.f 0 =
      covectorAugmentation (β R A) (smoothDiagonalCovector R A) := by
    simp only [P, smoothDiagonalResolution, covectorResolution, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
  rw [hπ]
  ext x
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem localizedSES_class :
    (localSES_exact R A).extClass =
      (P R A).extMk (-(pOneToIdeal R A)) 2 rfl (by
        have := (localSES_exact R A).mono_f
        have h₀ := differential_comp_extracted (S := localSES R A) (P R A) (pZeroToRing R A)
          (pOneToIdeal R A) (pOne_f R A)
        exact (Preadditive.comp_neg _ _).trans ((congrArg Neg.neg h₀).trans (neg_zero))) :=
  extClass_eq_negative_cocycle (localSES_exact R A) (P R A) (pZeroToRing R A)
    (pOneToIdeal R A) (pZero_g R A) (pOne_f R A)

set_option backward.isDefEq.respectTransparency false in
private theorem localSESIso_one_ideal (x : (diagonalSES R A).X₁) :
    ((localSESIso R A).hom.τ₁ ((1 : U R A) ⊗ₜ[D R A, α R A] x)).1 =
      α R A ((show KaehlerDifferential.ideal R A from x) : D R A) := by
  let E := localSESIso R A
  let x' := (1 : U R A) ⊗ₜ[D R A, α R A] x
  have h := congrArg (fun f : (L R A).obj (diagonalSES R A).X₁ ⟶ (localSES R A).X₂ =>
    f x') E.hom.comm₁₂
  change ((E.hom.τ₁ x' : J R A)).1 =
    (regularExtensionIso R A).hom ((L R A).map (diagonalSES R A).f x') at h
  change ((E.hom.τ₁ x' : J R A)).1 =
    (regularExtensionIso R A).hom ((1 : U R A) ⊗ₜ[D R A, α R A]
       (show (diagonalSES R A).X₂ from ((show KaehlerDifferential.ideal R A from x) : D R A))) at h
  exact h.trans (extendScalarsRegularIso_one (D := D R A) (B := U R A) _)

set_option backward.isDefEq.respectTransparency false in
private theorem pOneToIdeal_on_generator (w : Ω[A⁄R]) :
    pOneToIdeal R A (exteriorPower.ιMulti (U R A) 1 (fun _ =>
        (1 : U R A) ⊗ₜ[D R A] ((1 : D R A) ⊗ₜ[A] w))) =
      (localSESIso R A).hom.τ₁
        ((1 : U R A) ⊗ₜ[D R A, α R A] diagonalLiftSection R A w) := by
  apply Subtype.ext
  change smoothDiagonalCovector R A (exteriorPower.oneEquiv (U R A) (V R A)
        (exteriorPower.ιMulti (U R A) 1
          (fun _ => (1 : U R A) ⊗ₜ[D R A] ((1 : D R A) ⊗ₜ[A] w)))) = _
  rw [exteriorPower.oneEquiv_ιMulti, localSESIso_one_ideal]
  change extendCovector (U R A) (diagonalLift R A)
    ((1 : U R A) ⊗ₜ[D R A] ((1 : D R A) ⊗ₜ[A] w)) = _
  rw [extendCovector_tmul, diagonalLift_tmul, mul_one, mul_one]

set_option backward.isDefEq.respectTransparency false in
private theorem localIdealCocycle_on_extension (ell : Module.Dual A Ω[A⁄R])
    (x : (diagonalSES R A).X₁) :
    localIdealCocycle R A (intoIdealHom R A (ModuleCat.of A A) ell)
        ((localSESIso R A).hom.τ₁ ((1 : U R A) ⊗ₜ[D R A, α R A] x)) =
      ell (KaehlerDifferential.fromIdeal R A (show KaehlerDifferential.ideal R A from x)) := by
  let E := localSESIso R A
  let x' : (L R A).obj (diagonalSES R A).X₁ := (1 : U R A) ⊗ₜ[D R A, α R A] x
  have h₁ : E.hom.τ₁ ≫ E.inv.τ₁ = 𝟙 _ := (ShortComplex.π₁.mapIso E).hom_inv_id
  have hcancel : E.inv.τ₁ (E.hom.τ₁ x') = x' :=
    congrArg (fun f : ((diagonalSES R A).map (L R A)).X₁ ⟶ ((diagonalSES R A).map (L R A)).X₁ =>
      f x') h₁
  change E.hom.τ₃ ((L R A).map (intoIdealHom R A (ModuleCat.of A A) ell)
    (E.inv.τ₁ (E.hom.τ₁ x'))) = _
  rw [hcancel]
  exact smoothDiagonalExtensionIso_unit R A _

set_option backward.isDefEq.respectTransparency false in
private theorem localIdealCocycle_on_generator (ell : Module.Dual A Ω[A⁄R]) (w : Ω[A⁄R]) :
    localIdealCocycle R A (intoIdealHom R A (ModuleCat.of A A) ell)
        (pOneToIdeal R A (exteriorPower.ιMulti (U R A) 1 (fun _ =>
          (1 : U R A) ⊗ₜ[D R A] ((1 : D R A) ⊗ₜ[A] w)))) = ell w := by
  rw [pOneToIdeal_on_generator, localIdealCocycle_on_extension, fromIdeal_diagonalLiftSection]

set_option backward.isDefEq.respectTransparency false in
private theorem smoothForm_on_generator (ell : Module.Dual A Ω[A⁄R]) (w : Ω[A⁄R]) :
    smoothDiagonalFormCocycle R A (ModuleCat.of A A) 1
      (ell.comp (exteriorPower.oneEquiv A Ω[A⁄R]).toLinearMap)
      (exteriorPower.ιMulti (U R A) 1 (fun _ =>
        (1 : U R A) ⊗ₜ[D R A] ((1 : D R A) ⊗ₜ[A] w))) = ell w := by
  let : Algebra (U R A) A := (β R A).toAlgebra
  rw [localized_form_on_wedge]
  change ell (exteriorPower.oneEquiv A Ω[A⁄R] (exteriorPower.ιMulti A 1
    (fun _ => smoothGeneratorReduction R A ((1 : A) ⊗ₜ[U R A]
      ((1 : U R A) ⊗ₜ[D R A] ((1 : D R A) ⊗ₜ[A] w)))))) = _
  rw [exteriorPower.oneEquiv_ιMulti, smoothGeneratorReduction_one]

set_option backward.isDefEq.respectTransparency false in
private theorem localIdealCocycle_comp_pOne (ell : Module.Dual A Ω[A⁄R]) :
    pOneToIdeal R A ≫ localIdealCocycle R A (intoIdealHom R A (ModuleCat.of A A) ell) =
      smoothDiagonalFormCocycle R A (ModuleCat.of A A) 1
        (ell.comp (exteriorPower.oneEquiv A Ω[A⁄R]).toLinearMap) := by
  let e := exteriorPower.oneEquiv (U R A) (V R A)
  let q := localIdealCocycle R A (intoIdealHom R A (ModuleCat.of A A) ell)
  let φ := smoothDiagonalFormCocycle R A (ModuleCat.of A A) 1
    (ell.comp (exteriorPower.oneEquiv A Ω[A⁄R]).toLinearMap)
  let a : V R A →ₗ[U R A] Qlocal R A := (pOneToIdeal R A ≫ q).hom.comp e.symm.toLinearMap
  let b : V R A →ₗ[U R A] Qlocal R A := φ.hom.comp e.symm.toLinearMap
  let gen (w : Ω[A⁄R]) : V R A := (1 : U R A) ⊗ₜ[D R A] ((1 : D R A) ⊗ₜ[A] w)
  have hgen (w : Ω[A⁄R]) : a (gen w) = b (gen w) := by
    have hg : e.symm (gen w) = exteriorPower.ιMulti (U R A) 1 (fun _ => gen w) := by
      apply e.injective
      simp [e]
    change q (pOneToIdeal R A (e.symm (gen w))) = φ (e.symm (gen w))
    rw [hg]
    exact (localIdealCocycle_on_generator R A ell w).trans (smoothForm_on_generator R A ell w).symm
  have hab : a = b := by
    apply LinearMap.ext
    intro w
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul u x =>
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
      | tmul s z =>
        have ht : u ⊗ₜ[D R A] (s ⊗ₜ[A] z) = (u * α R A s) • gen z := by
          calc
            _ = u ⊗ₜ[D R A] (s • ((1 : D R A) ⊗ₜ[A] z)) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
            _ = (s • u) ⊗ₜ[D R A] ((1 : D R A) ⊗ₜ[A] z) :=
              (TensorProduct.smul_tmul _ _ _).symm
            _ = _ := by dsimp only [gen]; rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.smul_def, mul_comm]
        rw [ht, map_smul, map_smul, hgen]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  have h := DFunLike.congr_fun hab (e w)
  change q (pOneToIdeal R A (e.symm (e w))) = φ (e.symm (e w)) at h
  rw [LinearEquiv.symm_apply_apply] at h
  change q (pOneToIdeal R A w) = φ w
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- A preimage of a diagonal difference under the localized Koszul covector
reduces to the corresponding universal differential. This does not require
using the chosen section as the preimage. -/
theorem smoothGeneratorReduction_of_covector_eq (v : smoothDiagonalGenerators R A) (a : A)
    (hv : smoothDiagonalCovector R A v = algebraMap (Envelope R A) (smoothDiagonalEnvelope R A)
      ((1 : A) ⊗ₜ[R] a - a ⊗ₜ[R] (1 : A))) :
    letI : Algebra (smoothDiagonalEnvelope R A) A := (smoothDiagonalMultiplication R A).toAlgebra
    smoothGeneratorReduction R A ((1 : A) ⊗ₜ[smoothDiagonalEnvelope R A] v) =
      KaehlerDifferential.D R A a := by
  let _ : Algebra (U R A) A := (β R A).toAlgebra
  apply (Module.evalEquiv A Ω[A⁄R]).injective
  apply LinearMap.ext
  intro ell
  let z := exteriorPower.ιMulti (U R A) 1 (fun _ => v)
  let x : (diagonalSES R A).X₁ :=
    ⟨(1 : A) ⊗ₜ[R] a - a ⊗ₜ[R] (1 : A),
      KaehlerDifferential.one_smul_sub_smul_one_mem_ideal R a⟩
  have hz : pOneToIdeal R A z = (localSESIso R A).hom.τ₁
      ((1 : U R A) ⊗ₜ[D R A,α R A] x) := by
    apply Subtype.ext
    rw [localSESIso_one_ideal]
    change smoothDiagonalCovector R A ((exteriorPower.oneEquiv (U R A) (V R A)) z) = _
    rw [show (exteriorPower.oneEquiv (U R A) (V R A)) z = v from
      exteriorPower.oneEquiv_ιMulti (fun _ : Fin 1 => v)]
    exact hv
  let f := smoothDiagonalFormCocycle R A (ModuleCat.of A A) 1
    (ell.comp (exteriorPower.oneEquiv A Ω[A⁄R]).toLinearMap)
  have hf : f z = ell (smoothGeneratorReduction R A ((1 : A) ⊗ₜ[U R A] v)) := by
    dsimp only [f,z]
    rw [localized_form_on_wedge]
    change ell (exteriorPower.oneEquiv A Ω[A⁄R] (exteriorPower.ιMulti A 1
      (fun _ => smoothGeneratorReduction R A ((1 : A) ⊗ₜ[U R A] v)))) = _
    rw [exteriorPower.oneEquiv_ιMulti]
  change ell (smoothGeneratorReduction R A ((1 : A) ⊗ₜ[U R A] v)) = _
  rw [← hf]
  have he := congrArg (fun q : (P R A).complex.X 1 ⟶ Qlocal R A => q z)
    (localIdealCocycle_comp_pOne R A ell)
  change localIdealCocycle R A (intoIdealHom R A (ModuleCat.of A A) ell) (pOneToIdeal R A z) = f z at he
  rw [← he, hz, localIdealCocycle_on_extension]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem localizedConnectingClass_neg (ell : Module.Dual A Ω[A⁄R]) :
    smoothLocalExt R A 1 ((diagonalSES_exact R A).extClass.comp
      (Ext.mk₀ (intoIdealHom R A (ModuleCat.of A A) ell)) (add_zero 1)) =
      -smoothLocalExt R A 1 (smoothDiagonalCohomologyClass R A (ModuleCat.of A A) 1
        (ell.comp (exteriorPower.oneEquiv A Ω[A⁄R]).toLinearMap)) := by
  let q := localIdealCocycle R A (intoIdealHom R A (ModuleCat.of A A) ell)
  rw [localConnecting_comp, localizedSES_class, ProjectiveResolution.extMk_comp_mk₀, smoothLocalExt_form]
  let φ := smoothDiagonalFormCocycle R A (ModuleCat.of A A) 1
    (ell.comp (exteriorPower.oneEquiv A Ω[A⁄R]).toLinearMap)
  have hh : (-(pOneToIdeal R A)) ≫ q = -φ :=
    (Preadditive.neg_comp _ _).trans (congrArg Neg.neg (localIdealCocycle_comp_pOne R A ell))
  have hc := smoothDiagonalFormCocycle_closed R A (ModuleCat.of A A) 1
    (ell.comp (exteriorPower.oneEquiv A Ω[A⁄R]).toLinearMap)
  have hc' : (P R A).complex.d 2 1 ≫ (-φ) = 0 := by
    simpa only [Preadditive.comp_neg, neg_zero] using congrArg Neg.neg hc
  rw [(P R A).neg_extMk φ 2 rfl hc]
  exact ResolvedYoneda.extMk_congr (P R A) _ _ hh



set_option backward.isDefEq.respectTransparency false in
private theorem smoothLocalExt_neg_one
    (x : relativeCohomology R A (ModuleCat.of A A) 1) :
    smoothLocalExt R A 1 (-x) = -smoothLocalExt R A 1 x := by
  let : PreservesFiniteLimits (L R A) := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (smoothDiagonalLocalization_flat R A)
  let e := smoothDiagonalExtensionIso R A
  let X := diagonal R A
  have hm : (-x).mapExactFunctor (L R A) = -(x.mapExactFunctor (L R A)) :=
    ((L R A).mapExtAddHom X X 1).map_neg x
  have hn := smoothLocalExt_intertwines R A (-x)
  have hp := smoothLocalExt_intertwines R A x
  change ((-x).mapExactFunctor (L R A)).comp (Ext.mk₀ e.hom) (add_zero 1) =
    (Ext.mk₀ e.hom).comp (smoothLocalExt R A 1 (-x)) (zero_add 1) at hn
  change (x.mapExactFunctor (L R A)).comp (Ext.mk₀ e.hom) (add_zero 1) =
    (Ext.mk₀ e.hom).comp (smoothLocalExt R A 1 x) (zero_add 1) at hp
  rw [hm, Ext.neg_comp, hp, ← Ext.comp_neg] at hn
  have hh := congrArg (fun y : Ext ((L R A).obj X) (Qlocal R A) 1 =>
    (Ext.mk₀ e.inv).comp y (zero_add 1)) hn.symm
  simpa only [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    e.inv_hom_id, Ext.mk₀_id_comp] using hh

set_option backward.isDefEq.respectTransparency false in
/-- The normalized smooth degree-one class is the negative of the native
connecting class, since Mathlib projects its mapping cone by `-fst`. -/
theorem smoothAffineHKRClass_one_intrinsic (ell : Module.Dual A Ω[A⁄R]) :
    smoothAffineHKRClass R A 1 (exteriorPower.ιMulti A 1 (fun _ => ell)) =
      -(conormalExtOne R A (ModuleCat.of A A) ell) := by
  rw [smoothAffineHKRClass_one_form R A ell]
  let x : relativeCohomology R A (ModuleCat.of A A) 1 :=
    (diagonalSES_exact R A).extClass.comp (Ext.mk₀ (intoIdealHom R A (ModuleCat.of A A) ell)) (add_zero 1)
  let y := smoothDiagonalCohomologyClass R A (ModuleCat.of A A) 1
      (ell.comp (exteriorPower.oneEquiv A Ω[A⁄R]).toLinearMap)
  change y = -x
  apply (smoothLocalExt R A 1).injective
  rw [smoothLocalExt_neg_one, localizedConnectingClass_neg R A ell, neg_neg]

end LocalNormalization
end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
