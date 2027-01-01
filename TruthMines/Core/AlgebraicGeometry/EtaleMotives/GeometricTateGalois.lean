module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleTatePullback
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdicGeometricGalois

/-!
# Galois comparison for actual geometric Tate coefficients

The action on the geometric roots of unity comes from the actual
geometric scheme automorphism and the restriction of global units. A
primitive root basis turns the coefficient factor in this action into
the native cyclotomic character.
-/

@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry

noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Finite

variable {K : Type} [Field K] [IsSepClosed K] {Y : Scheme.{0}}
variable (p : Y ⟶ Spec (CommRingCat.of K)) (n : ℕ) [NeZero n]
variable (hn : (n : K) ≠ 0) (ζ : rootsOfUnity n K)
variable (hζ : IsPrimitiveRoot (ζ : Kˣ) n)

/-- Compare the actual discrete coefficient sheaf to the actual root
kernel using a single primitive root. -/
def finiteTateBasisIso :
    adicCoeff (ZMod n) Y ≅ muProEtaleSheaf Y n :=
  (discreteCoefficientIso Y (ZMod n)).symm ≪≫
    (constantSheaf (Scheme.ProEt.topology Y) Ab.{1}).mapIso (finiteRootBasisValueIso ζ hζ) ≪≫
      geometricRootSepClosedIso p n hn

/-- The basis sends actual constant coefficient functions to actual
constant root sections. -/
theorem finiteTateBasisIso_raw :
    discreteCoefficientRaw Y (ZMod n) ≫ (finiteTateBasisIso p n hn ζ hζ).hom.hom =
      (Functor.const Y.ProEtᵒᵖ).map (finiteRootBasisValueIso ζ hζ).hom ≫
        geometricRootRaw p n := by
  rw [← discreteCoefficientIso_unit Y (ZMod n)]
  let J := Scheme.ProEt.topology Y
  let b := (Functor.const Y.ProEtᵒᵖ).map (finiteRootBasisValueIso ζ hζ).hom
  change (toSheafify J _ ≫ (discreteCoefficientIso Y (ZMod n)).hom.hom) ≫
      (discreteCoefficientIso Y (ZMod n)).inv.hom ≫ sheafifyMap J b ≫
        (geometricRootSepClosedIso p n hn).hom.hom = _
  let C := (constantSheaf (Scheme.ProEt.topology Y) Ab.{1}).obj
    (AddCommGrpCat.of (ULift.{1} (ZMod n)))
  have ee := congrArg (fun h : C ⟶ C => h.hom) (discreteCoefficientIso Y (ZMod n)).hom_inv_id
  change (discreteCoefficientIso Y (ZMod n)).hom.hom ≫
      (discreteCoefficientIso Y (ZMod n)).inv.hom = 𝟙 _ at ee
  rw [Category.assoc, ← Category.assoc (discreteCoefficientIso Y (ZMod n)).hom.hom,
    ee, Category.id_comp,
    ← Category.assoc, ← toSheafify_naturality, Category.assoc, geometricRootSepClosedIso_hom]

theorem finiteTateBasisIso_root (U : Y.ProEtᵒᵖ)
    (a : ZMod n) :
    muProEtaleRoot Y n U ((finiteTateBasisIso p n hn ζ hζ).hom.hom.app U
      (ULift.up (ContinuousMap.const U.unop.left a))) =
        fieldRootSection (U.unop.hom ≫ p) n (Additive.toMul (finiteRootBasisEquiv ζ hζ a)) := by
  have e := congrArg (fun k : discreteCoefficientPres Y (ZMod n) ⟶ (muProEtaleSheaf Y n).obj =>
    k.app U (ULift.up a)) (finiteTateBasisIso_raw p n hn ζ hζ)
  change (finiteTateBasisIso p n hn ζ hζ).hom.hom.app U
      (ULift.up (ContinuousMap.const U.unop.left a)) =
    (geometricRootRaw p n).app U (ULift.up (finiteRootBasisEquiv ζ hζ a)) at e
  rw [e, geometricRootRaw_value]

end Finite

section Restriction

variable {X Y : Scheme.{0}} (g : X ⟶ Y) (n : ℕ)

/-- The root pullback really is the restriction of the ring section
along the actual base-change projection. -/
theorem muProEtaleToPush_root (U : Y.ProEtᵒᵖ) (a : (muProEtaleSheaf Y n).obj.obj U) :
    muProEtaleRoot X n ((proBase g).op.obj U) ((muProEtaleToPush g n).hom.app U a) =
      restrictRootsOfUnity (pullback.fst U.unop.hom g).appTop.hom n
        (muProEtaleRoot Y n U a) := by
  have e := congrArg (fun k : muProEtaleSheaf Y n ⟶ (pushImage g).obj (gmProEtaleSheaf X) =>
    k.hom.app U a) (muProEtaleToPush_inclusion g n)
  apply Subtype.ext
  exact congrArg (fun z : ULift.{1} (Additive (Γ(pullback U.unop.hom g, ⊤)ˣ)) =>
    Additive.toMul z.down) e

end Restriction

section Galois

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
variable (l : ℕ) [Fact l.Prime] [NeZero (l : Ω)]



local notation "Yg" => geometricScheme K Ω f
local notation "p" => pullback.snd f (fieldSpecMap K Ω)

lemma fieldSectionMap_specAutomorphism {U : Scheme.{0}} (h : U ⟶ Spec (CommRingCat.of Ω))
    (σ : Ω ≃ₐ[K] Ω) :
    fieldSectionMap (h ≫ specAutomorphism K Ω σ) = (fieldSectionMap h).comp σ.toRingHom := by
  change ((Scheme.ΓSpecIso (CommRingCat.of Ω)).inv ≫
      (h ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)).appTop).hom =
    (CommRingCat.ofHom σ.toRingHom ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv ≫ h.appTop).hom
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

/-- The actual pullback of a scalar root by a geometric automorphism acts
on the base scalar by the given field automorphism. -/
lemma geometricScalarRootRestriction (σ : Ω ≃ₐ[K] Ω) (n : ℕ)
    (U : (Yg).ProEtᵒᵖ) (r : rootsOfUnity n Ω) :
    restrictRootsOfUnity (pullback.fst U.unop.hom (geometricAutomorphism K Ω f σ)).appTop.hom n
      (fieldRootSection (U.unop.hom ≫ p) n r) =
      fieldRootSection (((proBase (geometricAutomorphism K Ω f σ)).op.obj U).unop.hom ≫ p)
        n (restrictRootsOfUnity σ.toRingHom n r) := by
  rw [fieldRootSection_comp]
  have e : pullback.fst U.unop.hom (geometricAutomorphism K Ω f σ) ≫ U.unop.hom ≫ p =
      (((proBase (geometricAutomorphism K Ω f σ)).op.obj U).unop.hom ≫ p) ≫
        specAutomorphism K Ω σ := by
    rw [← Category.assoc, pullback.condition, Category.assoc, geometricAutomorphism_snd,
      ← Category.assoc]
    rfl
  rw [e]
  apply Subtype.ext
  apply Units.ext
  let q := ((proBase (geometricAutomorphism K Ω f σ)).op.obj U).unop.hom ≫ p
  change fieldSectionMap (q ≫ specAutomorphism K Ω σ) (r.val : Ω) =
    fieldSectionMap q (σ (r.val : Ω))
  exact congrArg (fun k : Ω →+* Γ(pullback U.unop.hom (geometricAutomorphism K Ω f σ), ⊤) =>
    k (r.val : Ω)) (fieldSectionMap_specAutomorphism K Ω q σ)

variable [IsSepClosure K Ω]

/-- The native finite cyclotomic factor acts on the actual root basis. -/
theorem finiteRootBasis_galois (σ : Ω ≃ₐ[K] Ω) (j : ℕ)
    (ζ : rootsOfUnity (l^j) Ω) (hζ : IsPrimitiveRoot (ζ : Ωˣ) (l^j))
    (a : ZMod (l^j)) :
    restrictRootsOfUnity σ.toRingHom (l^j) (Additive.toMul (finiteRootBasisEquiv ζ hζ a)) =
      Additive.toMul (finiteRootBasisEquiv ζ hζ
        ((geometricCyclotomicCharacter K Ω l σ).val.toZModPow j * a)) := by
  let r := Additive.toMul (finiteRootBasisEquiv ζ hζ a)
  let c := (geometricCyclotomicCharacter K Ω l σ).val.toZModPow j
  apply Subtype.ext
  apply Units.ext
  change σ (r.val : Ω) = (↑(↑(Additive.toMul (finiteRootBasisEquiv ζ hζ (c*a))) : Ωˣ) : Ω)
  have hr : (r.val : Ω) ^ l^j = 1 := by
    exact congrArg (fun x : Ωˣ => (x : Ω)) ((mem_rootsOfUnity (l^j) r.val).mp r.property)
  rw [geometricCyclotomicCharacter_spec K Ω l σ _ hr]
  have e : c*a = c.val • a := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  rw [e, map_nsmul]
  rfl

variable [IsSepClosed Ω]

/-- On the genuine finite root sheaf the geometric pullback is exactly
the ordinary coefficient pullback times the native finite cyclotomic scalar. -/
theorem finiteTateBasis_galois (σ : Ω ≃ₐ[K] Ω) (j : ℕ)
    (ζ : rootsOfUnity (l^j) Ω) (hζ : IsPrimitiveRoot (ζ : Ωˣ) (l^j)) :
    let e := finiteTateBasisIso p (l^j)
      (by exact_mod_cast pow_ne_zero j (NeZero.ne (l : Ω))) ζ hζ
    let g := geometricAutomorphism K Ω f σ
    let c := (geometricCyclotomicCharacter K Ω l σ).val.toZModPow j
    e.hom ≫ muProEtaleToPush g (l^j) =
      coefficientScalar (ZMod (l^j)) Yg c ≫ coefficientToPush (ZMod (l^j)) g ≫
        (pushImage g).map e.hom := by
  dsimp only
  let hn : ((l^j : ℕ) : Ω) ≠ 0 := by exact_mod_cast pow_ne_zero j (NeZero.ne (l : Ω))
  let e := finiteTateBasisIso p (l^j) hn ζ hζ
  let g := geometricAutomorphism K Ω f σ
  let c := (geometricCyclotomicCharacter K Ω l σ).val.toZModPow j
  change e.hom ≫ muProEtaleToPush g (l^j) =
    coefficientScalar (ZMod (l^j)) Yg c ≫ coefficientToPush (ZMod (l^j)) g ≫
      (pushImage g).map e.hom
  apply (cancel_epi (discreteCoefficientIso Yg (ZMod (l^j))).hom).mp
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (Scheme.ProEt.topology Yg) _ _
    ((pushImage g).obj (muProEtaleSheaf Yg (l^j))).property
  change toSheafify _ _ ≫ (discreteCoefficientIso Yg (ZMod (l^j))).hom.hom ≫
      e.hom.hom ≫ (muProEtaleToPush g (l^j)).hom =
    toSheafify _ _ ≫ (discreteCoefficientIso Yg (ZMod (l^j))).hom.hom ≫
      (coefficientScalar (ZMod (l^j)) Yg c).hom ≫ (coefficientToPush (ZMod (l^j)) g).hom ≫
        ((pushImage g).map e.hom).hom
  simp only [←Category.assoc, discreteCoefficientIso_unit]
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  let V := (proBase g).op.obj U
  change (muProEtaleToPush g (l^j)).hom.app U
    (e.hom.hom.app U (ULift.up (ContinuousMap.const U.unop.left a.down))) =
      e.hom.hom.app V (ULift.up (ContinuousMap.const V.unop.left (c*a.down)))
  apply muProEtaleRoot_injective
  rw [muProEtaleToPush_root, finiteTateBasisIso_root, finiteTateBasisIso_root,
    geometricScalarRootRestriction, finiteRootBasis_galois]

end Galois

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
