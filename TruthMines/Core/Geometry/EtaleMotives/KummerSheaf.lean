module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TruthMines.Core.Geometry.EtaleMotives.EtaleSite

/-!
# The Kummer exact sequence of étale sheaves

For any scheme `X : Scheme.{u}` and natural number `n : ℕ`:
- `gmSheaf X` is the multiplicative group sheaf `U ↦ Γ(U, 𝒪_U)ˣ` (written additively) on the
  small étale site `X.smallEtaleTopology`, shown to be a sheaf via representability by
  `Spec (ULift ℤ)[T;T⁻¹]` and subcanonicity of `Scheme.etaleTopology`.
- `gmPowHom X n : gmSheaf X ⟶ gmSheaf X` is the `n`-th power endomorphism `u ↦ u ^ n`.
- `muSheaf X n` is the sheaf of `n`-th roots of unity `U ↦ rootsOfUnity n Γ(U, 𝒪_U)`
  (written additively), shown to be the categorical kernel of `gmPowHom X n`.
- When `IsUnit (n : Γ(X, ⊤))`, we construct for every affine open `Spec R → U` and unit `u ∈ Rˣ`
  the standard étale Kummer cover `Spec R[T]/(T^n - u) → Spec R` (using Mathlib's
  `StandardEtalePair`), proving it is étale and surjective, and deduce that `gmPowHom X n` is
  locally surjective and hence an epimorphism of étale sheaves.
- We conclude the Kummer short exact sequence `kummerShortComplex_shortExact` and its long exact
  sequence in étale cohomology (`kummerLongSequence_exact`, `kummerConnecting_eq_zero_iff`,
  `kummer_exact_at_H1_mu`, `kummer_exact_at_H1_gm`).

References:
- J. S. Milne, *Étale Cohomology*, Ch. II, §2 (II.2.18) and Ch. III, §4.
- The Stacks Project, Tag 03PK (Section 59.28), Tag 03PL (Lemma 59.28.1).
-/

@[expose] public section

universe u

open CategoryTheory Opposite Limits AlgebraicGeometry Polynomial

namespace TruthMines.Core.Geometry.EtaleMotives

/-! ### Representability and sheaf property of `𝔾_m` -/

/-- The coordinate ring `(ULift ℤ)[T;T⁻¹]` representing `𝔾_m` in universe `u`. -/
noncomputable abbrev laurentBase : CommRingCat.{u} :=
  CommRingCat.of (LaurentPolynomial (ULift.{u} ℤ))

/-- The tautological unit `T` in `(ULift ℤ)[T;T⁻¹]`. -/
noncomputable def laurentUnitT : (LaurentPolynomial (ULift.{u} ℤ))ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
    by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩

private lemma laurentUnitT_zpow (n : ℤ) :
    ((laurentUnitT.{u} ^ n : (LaurentPolynomial (ULift.{u} ℤ))ˣ) :
      LaurentPolynomial (ULift.{u} ℤ)) = LaurentPolynomial.T n := by
  induction n using Int.induction_on with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ k hk =>
    rw [zpow_add_one, Units.val_mul, hk]
    change LaurentPolynomial.T (k : ℤ) * LaurentPolynomial.T 1 = _
    rw [← LaurentPolynomial.T_add]
  | pred k hk =>
    rw [zpow_sub_one, Units.val_mul, hk]
    change LaurentPolynomial.T (-k : ℤ) * LaurentPolynomial.T (-1) = _
    rw [← LaurentPolynomial.T_add]
    rfl

/-- Ring homomorphisms `(ULift ℤ)[T;T⁻¹] →+* S` correspond bijectively to units `Sˣ`. -/
noncomputable def laurentRingHomEquivUnits (S : Type u) [CommRing S] :
    (laurentBase.{u} ⟶ CommRingCat.of S) ≃ Sˣ where
  toFun f := Units.map f.hom.toMonoidHom laurentUnitT.{u}
  invFun u := CommRingCat.ofHom (LaurentPolynomial.eval₂ (Int.castRingHom S |>.comp
    (ULift.ringEquiv (R := ℤ)).toRingHom) u)
  left_inv f := by
    have hT : ∀ n : ℤ,
        (LaurentPolynomial.eval₂ ((Int.castRingHom S).comp (ULift.ringEquiv (R := ℤ)).toRingHom)
          (Units.map f.hom.toMonoidHom laurentUnitT.{u})) (LaurentPolynomial.T n) =
        f.hom (LaurentPolynomial.T n) := by
      intro n
      rw [LaurentPolynomial.eval₂_T, ← map_zpow (Units.map f.hom.toMonoidHom) laurentUnitT.{u} n]
      change f.hom ((laurentUnitT.{u} ^ n : _) : LaurentPolynomial (ULift.{u} ℤ)) =
        f.hom (LaurentPolynomial.T n)
      rw [laurentUnitT_zpow]
    have hC : ∀ r : ULift.{u} ℤ,
        (LaurentPolynomial.eval₂ ((Int.castRingHom S).comp (ULift.ringEquiv (R := ℤ)).toRingHom)
          (Units.map f.hom.toMonoidHom laurentUnitT.{u})) (LaurentPolynomial.C r) =
        f.hom (LaurentPolynomial.C r) := by
      intro r
      have hr : r = ULift.up r.down := rfl
      rw [hr, LaurentPolynomial.eval₂_C]
      have hcast : (LaurentPolynomial.C (ULift.up r.down) : LaurentPolynomial (ULift.{u} ℤ)) =
          (r.down : LaurentPolynomial (ULift.{u} ℤ)) := by
        rw [← map_intCast (LaurentPolynomial.C : ULift.{u} ℤ →+* _) r.down]
        rfl
      rw [hcast, map_intCast]
      rfl
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    induction p using LaurentPolynomial.induction_on with
    | h_C r => exact hC r
    | h_add hp hq =>
      dsimp only [CommRingCat.hom_ofHom] at hp hq ⊢
      rw [map_add, map_add, hp, hq]
    | h_C_mul_T n r _ =>
      dsimp only [CommRingCat.hom_ofHom]
      rw [map_mul, map_mul, hC, hT]
    | h_C_mul_T_Z n r _ =>
      dsimp only [CommRingCat.hom_ofHom]
      rw [map_mul, map_mul, hC, hT]
  right_inv u := by
    ext
    change (LaurentPolynomial.eval₂ ((Int.castRingHom S).comp (ULift.ringEquiv (R := ℤ)).toRingHom)
      u) (LaurentPolynomial.T 1) = (u : S)
    rw [LaurentPolynomial.eval₂_T, zpow_one]

lemma laurentRingHomEquivUnits_symm_comp {S T : Type u} [CommRing S] [CommRing T]
    (g : CommRingCat.of S ⟶ CommRingCat.of T) (u : Sˣ) :
    (laurentRingHomEquivUnits S).symm u ≫ g =
      (laurentRingHomEquivUnits T).symm (Units.map g.hom.toMonoidHom u) := by
  apply (laurentRingHomEquivUnits T).injective
  simp only [Equiv.apply_symm_apply]
  ext
  change g.hom ((LaurentPolynomial.eval₂
    ((Int.castRingHom S).comp (ULift.ringEquiv (R := ℤ)).toRingHom) u)
    (LaurentPolynomial.T 1)) = g.hom (u : S)
  rw [LaurentPolynomial.eval₂_T, zpow_one]

/-- The presheaf of types `U ↦ Γ(U, 𝒪_U)ˣ` on `Scheme.{u}`. -/
noncomputable def gmTypePresheaf : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj U := Γ(U.unop, ⊤)ˣ
  map {U V} f := TypeCat.ofHom (Units.map f.unop.appTop.hom.toMonoidHom)
  map_id U := by
    ext u
    simp
  map_comp {U V W} f g := by
    ext u
    change ((g.unop ≫ f.unop).appTop.hom (u : Γ(U.unop, ⊤)) : Γ(W.unop, ⊤)) =
      (f.unop.appTop ≫ g.unop.appTop).hom (u : Γ(U.unop, ⊤))
    exact congrArg (fun φ ↦ φ.hom (u : Γ(U.unop, ⊤))) (Scheme.Hom.comp_appTop g.unop f.unop)

/-- `gmTypePresheaf` is represented by `Spec (ULift ℤ)[T;T⁻¹]`. -/
noncomputable def gmTypePresheafIsoYoneda :
    gmTypePresheaf.{u} ≅ yoneda.obj (Spec laurentBase.{u}) :=
  NatIso.ofComponents
    (fun U ↦ Equiv.toIso <|
      (laurentRingHomEquivUnits Γ(U.unop, ⊤)).symm.trans
        ((opEquiv (Scheme.Γ.rightOp.obj U.unop) (op laurentBase.{u})).symm.trans
          (AlgebraicGeometry.ΓSpec.adjunction.homEquiv U.unop (op laurentBase.{u}))))
    (by
      intro U V f
      ext u
      change AlgebraicGeometry.ΓSpec.adjunction.homEquiv V.unop (op laurentBase.{u})
          (((laurentRingHomEquivUnits Γ(V.unop, ⊤)).symm
            (Units.map f.unop.appTop.hom.toMonoidHom u)).op) =
        f.unop ≫ AlgebraicGeometry.ΓSpec.adjunction.homEquiv U.unop (op laurentBase.{u})
          (((laurentRingHomEquivUnits Γ(U.unop, ⊤)).symm u).op)
      let u' : Γ(U.unop, ⊤)ˣ := u
      rw [← laurentRingHomEquivUnits_symm_comp f.unop.appTop u']
      exact (AlgebraicGeometry.ΓSpec.adjunction.homEquiv_naturality_left
        f.unop (((laurentRingHomEquivUnits Γ(U.unop, ⊤)).symm u').op)))

/-- `gmTypePresheaf` is a sheaf for the big étale topology. -/
lemma isSheaf_gmTypePresheaf_etale :
    Presieve.IsSheaf Scheme.etaleTopology.{u} gmTypePresheaf.{u} := by
  rw [← isSheaf_iff_isSheaf_of_type]
  rw [Presheaf.isSheaf_of_iso_iff gmTypePresheafIsoYoneda]
  rw [isSheaf_iff_isSheaf_of_type]
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

/-- The presheaf `U ↦ Additive (Γ(U.left, ⊤)ˣ)` on the small étale site `X.Etale`. -/
noncomputable def gmPresheaf (X : Scheme.{u}) : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (Additive (Γ(U.unop.left, ⊤)ˣ))
  map {U V} f := AddCommGrpCat.ofHom
    (MonoidHom.toAdditive (Units.map f.unop.left.appTop.hom.toMonoidHom))
  map_id U := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro (u : Additive (Γ(U.unop.left, ⊤)ˣ))
    change Additive.ofMul (Units.map (Scheme.Hom.appTop (𝟙 U.unop.left)).hom.toMonoidHom
      (Additive.toMul u)) = u
    simp
  map_comp {U V W} f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro (u : Additive (Γ(U.unop.left, ⊤)ˣ))
    apply Additive.toMul.injective
    apply Units.ext
    change ((g.unop.left ≫ f.unop.left).appTop.hom ((Additive.toMul u : Γ(U.unop.left, ⊤)ˣ) : _)) =
      (f.unop.left.appTop ≫ g.unop.left.appTop).hom ((Additive.toMul u : Γ(U.unop.left, ⊤)ˣ) : _)
    exact congrArg (fun φ ↦ φ.hom ((Additive.toMul u : Γ(U.unop.left, ⊤)ˣ) : _))
      (Scheme.Hom.comp_appTop g.unop.left f.unop.left)

/-- The multiplicative group sheaf `𝔾_m` on the small étale site of `X`. -/
noncomputable def gmSheaf (X : Scheme.{u}) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} where
  obj := gmPresheaf X
  property := by
    have : (Scheme.Etale.forget X ⋙ Over.forget X).IsContinuous
        X.smallEtaleTopology Scheme.etaleTopology.{u} :=
      Functor.isContinuous_comp _ _ _ (X.overGrothendieckTopology @Etale) _
    apply Presheaf.isSheaf_of_isSheaf_comp X.smallEtaleTopology (gmPresheaf X)
      (forget AddCommGrpCat.{u})
    have hcomp : Presieve.IsSheaf X.smallEtaleTopology
        ((Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ gmTypePresheaf.{u}) :=
      (Scheme.Etale.forget X ⋙ Over.forget X).op_comp_isSheaf_of_isSheaf_type
        X.smallEtaleTopology isSheaf_gmTypePresheaf_etale
    have hiso : ((Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ gmTypePresheaf.{u}) ≅
        (gmPresheaf X ⋙ forget AddCommGrpCat.{u}) :=
      NatIso.ofComponents (fun U ↦ Equiv.toIso (Additive.ofMul : Γ(U.unop.left, ⊤)ˣ ≃ _))
        (by intro U V f; rfl)
    exact (Presheaf.isSheaf_of_iso_iff hiso).mp
      ((isSheaf_iff_isSheaf_of_type X.smallEtaleTopology _).mpr hcomp)

/-- The `n`-th power endomorphism `u ↦ u ^ n` of `𝔾_m`. -/
noncomputable def gmPowHom (X : Scheme.{u}) (n : ℕ) : gmSheaf X ⟶ gmSheaf X :=
  n • 𝟙 (gmSheaf X)

@[simp]
lemma gmPowHom_app_apply (X : Scheme.{u}) (n : ℕ) (U : X.Etaleᵒᵖ)
    (u : Additive (Γ(U.unop.left, ⊤)ˣ)) :
    (gmPowHom X n).hom.app U u = Additive.ofMul (Additive.toMul u ^ n) := by
  change n • u = _
  simp [ofMul_pow]

/-- The presheaf `U ↦ Additive (rootsOfUnity n Γ(U.left, ⊤))` on `X.Etale`. -/
noncomputable def muPresheaf (X : Scheme.{u}) (n : ℕ) : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (Additive (rootsOfUnity n Γ(U.unop.left, ⊤)))
  map {U V} f := AddCommGrpCat.ofHom
    (MonoidHom.toAdditive (restrictRootsOfUnity f.unop.left.appTop.hom n))
  map_id U := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro (ζ : Additive (rootsOfUnity n Γ(U.unop.left, ⊤)))
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    change (Scheme.Hom.appTop (𝟙 U.unop.left)).hom
      (((Additive.toMul ζ : rootsOfUnity n Γ(U.unop.left, ⊤)) : Γ(U.unop.left, ⊤)ˣ) : _) = _
    simp
    rfl
  map_comp {U V W} f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro (ζ : Additive (rootsOfUnity n Γ(U.unop.left, ⊤)))
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    change ((g.unop.left ≫ f.unop.left).appTop.hom
        (((Additive.toMul ζ : rootsOfUnity n Γ(U.unop.left, ⊤)) : Γ(U.unop.left, ⊤)ˣ) : _)) =
      (f.unop.left.appTop ≫ g.unop.left.appTop).hom
        (((Additive.toMul ζ : rootsOfUnity n Γ(U.unop.left, ⊤)) : Γ(U.unop.left, ⊤)ˣ) : _)
    exact congrArg (fun φ ↦ φ.hom
      (((Additive.toMul ζ : rootsOfUnity n Γ(U.unop.left, ⊤)) : Γ(U.unop.left, ⊤)ˣ) : _))
      (Scheme.Hom.comp_appTop g.unop.left f.unop.left)

/-- The inclusion `μ_n ⟶ 𝔾_m` as a morphism of presheaves on `X.Etale`. -/
noncomputable def muToGmPresheaf (X : Scheme.{u}) (n : ℕ) :
    muPresheaf X n ⟶ gmPresheaf X where
  app U := AddCommGrpCat.ofHom (MonoidHom.toAdditive (rootsOfUnity n Γ(U.unop.left, ⊤)).subtype)
  naturality {U V} f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro ζ
    apply Additive.toMul.injective
    apply Units.ext
    rfl

lemma muToGmPresheaf_comp_gmPowHom (X : Scheme.{u}) (n : ℕ) :
    muToGmPresheaf X n ≫ (gmPowHom X n).hom = 0 := by
  ext U ζ
  have hζ : ((Additive.toMul (ζ : Additive (rootsOfUnity n Γ(U.unop.left, ⊤))) :
      rootsOfUnity n Γ(U.unop.left, ⊤)) : Γ(U.unop.left, ⊤)ˣ) ^ n = 1 :=
    (mem_rootsOfUnity n _).mp (Additive.toMul (ζ : Additive (rootsOfUnity n Γ(U.unop.left, ⊤)))).2
  change n • (Additive.ofMul ((Additive.toMul (ζ : Additive (rootsOfUnity n Γ(U.unop.left, ⊤))) :
      rootsOfUnity n Γ(U.unop.left, ⊤)) : Γ(U.unop.left, ⊤)ˣ)) = 0
  rw [← ofMul_pow, hζ]
  rfl

/-- `μ_n` is the kernel of `gmPowHom X n` at the level of presheaves. -/
noncomputable def isLimitMuPresheaf (X : Scheme.{u}) (n : ℕ) :
    IsLimit (KernelFork.ofι (muToGmPresheaf X n) (muToGmPresheaf_comp_gmPowHom X n)) := by
  refine Fork.IsLimit.mk _ (fun s ↦ {
      app := fun U ↦ AddCommGrpCat.ofHom
        { toFun := fun x ↦ Additive.ofMul ⟨Additive.toMul (s.ι.app U x), by
            rw [mem_rootsOfUnity]
            have hx := congrArg (fun φ : s.pt ⟶ gmPresheaf X ↦ φ.app U x) s.condition
            let y : Additive (Γ(U.unop.left, ⊤)ˣ) := s.ι.app U x
            change n • Additive.ofMul (Additive.toMul y) = 0 at hx
            rw [← ofMul_pow] at hx
            exact congrArg Additive.toMul hx⟩
          map_zero' := by
            apply Additive.toMul.injective
            apply Subtype.ext
            let s0 : Additive (Γ(U.unop.left, ⊤)ˣ) := s.ι.app U 0
            have hz : s0 = 0 := map_zero (s.ι.app U).hom
            exact congrArg Additive.toMul hz
          map_add' := fun x y ↦ by
            apply Additive.toMul.injective
            apply Subtype.ext
            let sxy : Additive (Γ(U.unop.left, ⊤)ˣ) := s.ι.app U (x + y)
            let sx : Additive (Γ(U.unop.left, ⊤)ˣ) := s.ι.app U x
            let sy : Additive (Γ(U.unop.left, ⊤)ˣ) := s.ι.app U y
            have ha : sxy = sx + sy := map_add (s.ι.app U).hom x y
            exact congrArg Additive.toMul ha }
      naturality := fun U V f ↦ by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro x
        apply Additive.toMul.injective
        apply Subtype.ext
        exact congrArg Additive.toMul (congrArg (fun φ : s.pt.obj U ⟶ (gmPresheaf X).obj V ↦ φ.hom x)
          (s.ι.naturality f)) })
    (fun s ↦ by
      apply NatTrans.ext
      funext U
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      rfl)
    (fun s m hm ↦ by
      apply NatTrans.ext
      funext U
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      apply Additive.toMul.injective
      apply Subtype.ext
      exact congrArg Additive.toMul (congrArg (fun φ : s.pt ⟶ gmPresheaf X ↦ φ.app U x) hm))

/-- The sheaf `μ_n` of `n`-th roots of unity on the small étale site of `X`. -/
noncomputable def muSheaf (X : Scheme.{u}) (n : ℕ) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} where
  obj := muPresheaf X n
  property := by
    let F : WalkingParallelPair ⥤ Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
      parallelPair (gmPowHom X n) 0
    let e : parallelPair (gmPowHom X n).hom 0 ≅ F ⋙ sheafToPresheaf X.smallEtaleTopology _ :=
      parallelPair.ext (Iso.refl _) (Iso.refl _) rfl (by simp [F])
    let E : Cone (F ⋙ sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
      (Cone.postcompose e.hom).obj
        (KernelFork.ofι (muToGmPresheaf X n) (muToGmPresheaf_comp_gmPowHom X n))
    exact CategoryTheory.Sheaf.isSheaf_of_isLimit F E
      ((IsLimit.postcomposeHomEquiv e _).symm (isLimitMuPresheaf X n))

/-- The canonical inclusion `μ_n ⟶ 𝔾_m` of étale sheaves. -/
noncomputable def muToGm (X : Scheme.{u}) (n : ℕ) : muSheaf X n ⟶ gmSheaf X :=
  ⟨muToGmPresheaf X n⟩

lemma muToGm_comp_gmPowHom (X : Scheme.{u}) (n : ℕ) :
    muToGm X n ≫ gmPowHom X n = 0 :=
  Sheaf.hom_ext (muToGmPresheaf_comp_gmPowHom X n)

/-- `μ_n` is the categorical kernel of `gmPowHom X n` in `Sheaf X.smallEtaleTopology Ab`. -/
noncomputable def isLimitMuSheaf (X : Scheme.{u}) (n : ℕ) :
    IsLimit (KernelFork.ofι (muToGm X n) (muToGm_comp_gmPowHom X n)) :=
  KernelFork.IsLimit.ofι _ _
    (fun {T} k hk ↦ ⟨(isLimitMuPresheaf X n).lift
      (KernelFork.ofι k.hom (congrArg InducedCategory.Hom.hom hk))⟩)
    (fun {T} k hk ↦ Sheaf.hom_ext ((isLimitMuPresheaf X n).fac _ .zero))
    (fun {T} k hk m hm ↦ Sheaf.hom_ext <|
      (isLimitMuPresheaf X n).uniq (KernelFork.ofι k.hom (congrArg InducedCategory.Hom.hom hk))
        m.hom (fun j ↦ by
          cases j with
          | zero => exact congrArg InducedCategory.Hom.hom hm
          | one =>
            have h0 : m.hom ≫ (muToGm X n).hom = k.hom := congrArg InducedCategory.Hom.hom hm
            change m.hom ≫ (muToGm X n).hom ≫ (gmPowHom X n).hom =
              k.hom ≫ (gmPowHom X n).hom
            rw [← Category.assoc, h0]))

/-! ### Standard étale Kummer cover `Spec R[T]/(T^n - u) → Spec R` -/

/-- The standard étale pair `(X^n - u, 1)` extracting an `n`-th root of a unit `u ∈ Rˣ` when
`n` is invertible in `R` and `0 < n`. -/
noncomputable def kummerStandardEtalePair (R : Type u) [CommRing R] (n : ℕ)
    (hn : IsUnit (n : R)) (u : Rˣ) (hn_pos : 0 < n) : StandardEtalePair R where
  f := X ^ n - C (u : R)
  monic_f := Polynomial.monic_X_pow_sub_C (u : R) hn_pos.ne'
  g := 1
  cond := by
    refine ⟨C ((hn.unit⁻¹ : Rˣ) : R) * C ((u⁻¹ : Rˣ) : R) * X, -C ((u⁻¹ : Rˣ) : R), 1, ?_⟩
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, pow_one]
    have hX : X ^ (n - 1) * X = (X : R[X]) ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn_pos]
    calc
      C (n : R) * X ^ (n - 1) * (C ((hn.unit⁻¹ : Rˣ) : R) * C ((u⁻¹ : Rˣ) : R) * X) +
          (X ^ n - C (u : R)) * -C ((u⁻¹ : Rˣ) : R)
          = (C (n : R) * C ((hn.unit⁻¹ : Rˣ) : R)) * C ((u⁻¹ : Rˣ) : R) * (X ^ (n - 1) * X) -
            C ((u⁻¹ : Rˣ) : R) * X ^ n + C (u : R) * C ((u⁻¹ : Rˣ) : R) := by ring
      _ = C ((n : R) * (hn.unit⁻¹ : Rˣ)) * C ((u⁻¹ : Rˣ) : R) * X ^ n -
            C ((u⁻¹ : Rˣ) : R) * X ^ n + C ((u : R) * (u⁻¹ : Rˣ)) := by
            rw [hX, ← map_mul, ← map_mul, ← map_mul]
      _ = 1 := by
            have hn' : (n : R) * ((hn.unit⁻¹ : Rˣ) : R) = 1 := hn.mul_val_inv
            have hu' : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
            rw [hn', hu', map_one, one_mul]
            ring

/-- In the Kummer standard étale algebra, the tautological root `P.X` is a unit whose `n`-th
power equals `u`. -/
lemma kummerStandardEtalePair_X_pow (R : Type u) [CommRing R] (n : ℕ)
    (hn : IsUnit (n : R)) (u : Rˣ) (hn_pos : 0 < n) :
    (kummerStandardEtalePair R n hn u hn_pos).X ^ n =
      algebraMap R (kummerStandardEtalePair R n hn u hn_pos).Ring (u : R) := by
  have hf := (kummerStandardEtalePair R n hn u hn_pos).hasMap_X.1
  change aeval (kummerStandardEtalePair R n hn u hn_pos).X (X ^ n - C (u : R)) = 0 at hf
  rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hf
  exact hf

lemma isUnit_kummerStandardEtalePair_X (R : Type u) [CommRing R] (n : ℕ)
    (hn : IsUnit (n : R)) (u : Rˣ) (hn_pos : 0 < n) :
    IsUnit (kummerStandardEtalePair R n hn u hn_pos).X := by
  refine IsUnit.of_mul_eq_one
    ((kummerStandardEtalePair R n hn u hn_pos).X ^ (n - 1) *
      algebraMap R _ ((u⁻¹ : Rˣ) : R)) ?_
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn_pos,
    kummerStandardEtalePair_X_pow, ← map_mul, u.mul_inv, map_one]

/-- The Kummer cover `Spec R[T]/(T^n - u) ⟶ Spec R` is étale. -/
instance etale_spec_kummerStandardEtalePair (R : Type u) [CommRing R] (n : ℕ)
    (hn : IsUnit (n : R)) (u : Rˣ) (hn_pos : 0 < n) :
    Etale (Spec.map (CommRingCat.ofHom
      (algebraMap R (kummerStandardEtalePair R n hn u hn_pos).Ring))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.mpr inferInstance

/-- The Kummer cover `Spec R[T]/(T^n - u) ⟶ Spec R` is surjective. -/
instance surjective_spec_kummerStandardEtalePair (R : Type u) [CommRing R] (n : ℕ)
    (hn : IsUnit (n : R)) (u : Rˣ) (hn_pos : 0 < n) :
    Surjective (Spec.map (CommRingCat.ofHom
      (algebraMap R (kummerStandardEtalePair R n hn u hn_pos).Ring))) := by
  constructor
  intro p
  let p' : PrimeSpectrum R := p
  let P := kummerStandardEtalePair R n hn u hn_pos
  let κ := p'.asIdeal.ResidueField
  let q : κ[X] := X ^ n - C (algebraMap R κ (u : R))
  have hq_monic : q.Monic := Polynomial.monic_X_pow_sub_C _ hn_pos.ne'
  have hq_deg : q.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hq_monic.ne_zero, Polynomial.natDegree_X_pow_sub_C]
    exact_mod_cast hn_pos.ne'
  let B := AdjoinRoot q
  have : Nontrivial B := AdjoinRoot.nontrivial q hq_deg
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  have hmap : P.HasMap (AdjoinRoot.root q) := by
    refine ⟨?_, ?_⟩
    · change aeval (AdjoinRoot.root q) (X ^ n - C (u : R)) = 0
      rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
      have hroot : Polynomial.eval₂ (algebraMap κ B) (AdjoinRoot.root q) q = 0 :=
        AdjoinRoot.eval₂_root q
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at hroot
      exact hroot.trans (IsScalarTower.algebraMap_apply R κ B (u : R)).symm
    · change IsUnit (aeval (AdjoinRoot.root q) (1 : R[X]))
      simp
  let φ : P.Ring →ₐ[R] B := P.lift (AdjoinRoot.root q) hmap
  refine ⟨⟨m.comap φ.toRingHom, hm.isPrime.comap φ.toRingHom⟩, ?_⟩
  apply PrimeSpectrum.ext
  change (m.comap φ.toRingHom).comap (algebraMap R P.Ring) = p'.asIdeal
  rw [Ideal.comap_comap, show φ.toRingHom.comp (algebraMap R P.Ring) = algebraMap R B from
    φ.comp_algebraMap]
  rw [IsScalarTower.algebraMap_eq R κ B, ← Ideal.comap_comap]
  have hbot : m.comap (algebraMap κ B) = ⊥ :=
    (Ideal.eq_bot_or_top _).resolve_right (Ideal.IsPrime.ne_top (hm.isPrime.comap _))
  rw [hbot]
  exact p'.asIdeal.ker_algebraMap_residueField

/-! ### The Kummer short exact sequence and long exact sequence -/

/-- The Kummer short complex `0 ⟶ μ_n ⟶ 𝔾_m ⟶ 𝔾_m ⟶ 0` in `Sheaf X.smallEtaleTopology Ab`. -/
noncomputable def kummerShortComplex (X : Scheme.{u}) (n : ℕ) :
    ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  ShortComplex.mk (muToGm X n) (gmPowHom X n) (muToGm_comp_gmPowHom X n)

/-- For any scheme `X` with `n` invertible in `Γ(X, 𝒪_X)`, the `n`-th power map
`gmPowHom X n : 𝔾_m ⟶ 𝔾_m` is locally surjective on `X.smallEtaleTopology`. -/
lemma isLocallySurjective_gmPowHom (X : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) :
    Sheaf.IsLocallySurjective (gmPowHom X n) := by
  constructor
  intro U u
  by_cases hn0 : n = 0
  · subst hn0
    rw [Nat.cast_zero, isUnit_zero_iff] at hn
    have hemp : IsEmpty U.left := by
      refine ⟨fun x ↦ ?_⟩
      let i := U.left.affineCover.idx x
      obtain ⟨y, _⟩ := U.left.affineCover.covers x
      have hzero : (0 : Γ(U.left.affineCover.X i, ⊤)) = 1 := by
        have h := congrArg ((U.left.affineCover.f i ≫ U.hom).appTop.hom) hn
        simpa using h
      let y' : PrimeSpectrum Γ(U.left.affineCover.X i, ⊤) :=
        (U.left.affineCover.X i).isoSpec.hom y
      have htop : y'.asIdeal = ⊤ := by
        rw [Ideal.eq_top_iff_one, ← hzero]
        exact y'.asIdeal.zero_mem
      exact y'.2.ne_top htop
    have hmem : Sieve.ofArrows (fun i : PEmpty.{1} ↦ PEmpty.elim i)
        (fun i : PEmpty.{1} ↦ (PEmpty.elim i : _ ⟶ U)) ∈ X.smallEtaleTopology U := by
      rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      ext w
      exact hemp.elim w
    refine GrothendieckTopology.superset_covering _ ?_ hmem
    rintro V f ⟨_, _, _, ⟨i⟩, _⟩
    exact PEmpty.elim i
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    let 𝒰 := U.left.affineCover
    let R (i : 𝒰.I₀) : Type u := Γ(𝒰.X i, ⊤)
    let u₀ : Additive (Γ(U.left, ⊤)ˣ) := u
    let uR (i : 𝒰.I₀) : (R i)ˣ := Units.map (𝒰.f i).appTop.hom.toMonoidHom (Additive.toMul u₀)
    let hnR (i : 𝒰.I₀) : IsUnit (n : R i) := by
      have := hn.map ((𝒰.f i ≫ U.hom).appTop.hom)
      simpa using this
    let P (i : 𝒰.I₀) : StandardEtalePair (R i) :=
      kummerStandardEtalePair (R i) n (hnR i) (uR i) hn_pos
    let Z (i : 𝒰.I₀) : X.Etale :=
      MorphismProperty.Over.mk ⊤
        (Spec.map (CommRingCat.ofHom (algebraMap (R i) (P i).Ring)) ≫
          (𝒰.X i).isoSpec.inv ≫ 𝒰.f i ≫ U.hom)
        (by
          have : Etale (𝒰.f i) := inferInstance
          have : Etale U.hom := U.prop
          infer_instance)
    let g (i : 𝒰.I₀) : Z i ⟶ U :=
      MorphismProperty.Over.homMk
        (Spec.map (CommRingCat.ofHom (algebraMap (R i) (P i).Ring)) ≫
          (𝒰.X i).isoSpec.inv ≫ 𝒰.f i)
        (by
          show (Spec.map (CommRingCat.ofHom (algebraMap (R i) (P i).Ring)) ≫
            (𝒰.X i).isoSpec.inv ≫ 𝒰.f i) ≫ U.hom =
            Spec.map (CommRingCat.ofHom (algebraMap (R i) (P i).Ring)) ≫
              (𝒰.X i).isoSpec.inv ≫ 𝒰.f i ≫ U.hom
          simp)
    have hmem : Sieve.ofArrows Z g ∈ X.smallEtaleTopology U := by
      rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      ext w
      simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
      obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq w
      let y' : Spec (CommRingCat.of (R i)) := (𝒰.X i).isoSpec.hom y
      obtain ⟨z, hz⟩ :=
        (surjective_spec_kummerStandardEtalePair (R i) n (hnR i) (uR i) hn_pos).surj y'
      refine ⟨i, z, ?_⟩
      change (𝒰.f i) ((𝒰.X i).isoSpec.inv
        (Spec.map (CommRingCat.ofHom (algebraMap (R i) (P i).Ring)) z)) = 𝒰.f i y
      rw [hz]
      change (𝒰.f i) (((𝒰.X i).isoSpec.hom ≫ (𝒰.X i).isoSpec.inv) y) = 𝒰.f i y
      simp
    refine GrothendieckTopology.superset_covering _ ?_ hmem
    rintro V f ⟨_, h, _, ⟨i⟩, rfl⟩
    have hmem_gi : Presheaf.imageSieve (gmPowHom X n).hom u (g i) := by
      let e : CommRingCat.of (P i).Ring ⟶ Γ(Spec (CommRingCat.of (P i).Ring), ⊤) :=
        (Scheme.ΓSpecIso (CommRingCat.of (P i).Ring)).inv
      let tUnit : (Γ((Z i).left, ⊤))ˣ :=
        Units.map e.hom.toMonoidHom
          (isUnit_kummerStandardEtalePair_X (R i) n (hnR i) (uR i) hn_pos).unit
      refine ⟨(Additive.ofMul tUnit : Additive (Γ((Z i).left, ⊤)ˣ)), ?_⟩
      change n • (Additive.ofMul tUnit) = (gmPresheaf X).map (g i).op u₀
      rw [← ofMul_pow]
      apply Additive.toMul.injective
      apply Units.ext
      change (e.hom (P i).X) ^ n = (g i).left.appTop.hom ((Additive.toMul u₀ : Γ(U.left, ⊤)ˣ) : _)
      rw [← map_pow, kummerStandardEtalePair_X_pow]
      have hcomm := Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (algebraMap (R i) (P i).Ring))
      have hnat := congrArg (fun φ : CommRingCat.of (R i) ⟶ Γ(Spec (CommRingCat.of (P i).Ring), ⊤) ↦
        φ.hom (uR i : R i)) hcomm
      change (CommRingCat.ofHom (algebraMap (R i) (P i).Ring) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (P i).Ring)).inv).hom (uR i : R i) = _
      rw [hnat]
      have hg_app : (g i).left.appTop =
          (𝒰.f i).appTop ≫ (𝒰.X i).isoSpec.inv.appTop ≫
            (Spec.map (CommRingCat.ofHom (algebraMap (R i) (P i).Ring))).appTop := by
        change Scheme.Hom.appTop
          (Spec.map (CommRingCat.ofHom (algebraMap (R i) (P i).Ring)) ≫
            (𝒰.X i).isoSpec.inv ≫ 𝒰.f i) = _
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Category.assoc]
      rw [hg_app]
      change (Spec.map (CommRingCat.ofHom (algebraMap (R i) (P i).Ring))).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (R i))).inv.hom
            (((𝒰.f i).appTop.hom) ((Additive.toMul u₀ : Γ(U.left, ⊤)ˣ) : _))) =
        (Spec.map (CommRingCat.ofHom (algebraMap (R i) (P i).Ring))).appTop.hom
          ((𝒰.X i).isoSpec.inv.appTop.hom
            (((𝒰.f i).appTop.hom) ((Additive.toMul u₀ : Γ(U.left, ⊤)ˣ) : _)))
      congr 1
      have hiso : (𝒰.X i).isoSpec.inv.appTop = (Scheme.ΓSpecIso (CommRingCat.of (R i))).inv := by
        have h1 : (𝒰.X i).isoSpec.hom.appTop ≫ (𝒰.X i).isoSpec.inv.appTop =
            𝟙 (Γ(Spec (CommRingCat.of (R i)), ⊤)) := by
          rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
          rfl
        have h2 : (𝒰.X i).isoSpec.hom.appTop = (Scheme.ΓSpecIso (CommRingCat.of (R i))).hom :=
          Scheme.toSpecΓ_appTop (𝒰.X i)
        rw [h2] at h1
        calc (𝒰.X i).isoSpec.inv.appTop
            = ((Scheme.ΓSpecIso (CommRingCat.of (R i))).inv ≫
                (Scheme.ΓSpecIso (CommRingCat.of (R i))).hom) ≫
                (𝒰.X i).isoSpec.inv.appTop := by simp
          _ = (Scheme.ΓSpecIso (CommRingCat.of (R i))).inv ≫
                ((Scheme.ΓSpecIso (CommRingCat.of (R i))).hom ≫
                  (𝒰.X i).isoSpec.inv.appTop) := Category.assoc _ _ _
          _ = (Scheme.ΓSpecIso (CommRingCat.of (R i))).inv := by rw [h1, Category.comp_id]
      rw [hiso]
    exact Sieve.downward_closed _ hmem_gi h

/-- For any scheme `X` with `n` invertible in `Γ(X, 𝒪_X)`, the `n`-th power map
`gmPowHom X n : 𝔾_m ⟶ 𝔾_m` is an epimorphism of étale sheaves. -/
theorem epi_gmPowHom (X : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) :
    Epi (gmPowHom X n) :=
  haveI := isLocallySurjective_gmPowHom X n hn
  Sheaf.epi_of_isLocallySurjective (gmPowHom X n)

/-- **Kummer short exact sequence of étale sheaves** (Milne Ch. II, §2, II.2.18 / Tag 03PL):
for any scheme `X` and `n : ℕ` invertible in `Γ(X, 𝒪_X)`,
`0 ⟶ μ_n ⟶ 𝔾_m --(·^n)--> 𝔾_m ⟶ 0` is short exact in `Sheaf X.smallEtaleTopology Ab`. -/
theorem kummerShortComplex_shortExact (X : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) :
    (kummerShortComplex X n).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel (kummerShortComplex X n) (isLimitMuSheaf X n)
  mono_f := Limits.mono_of_isLimit_fork (isLimitMuSheaf X n)
  epi_g := epi_gmPowHom X n hn

/-- The action of `gmPowHom X n` on degree-`q` étale cohomology is multiplication by `n`. -/
lemma etaleH_map_gmPowHom (X : Scheme.{u}) (n q : ℕ) (x : etaleH X (gmSheaf X) q) :
    CategoryTheory.Sheaf.H.map (gmPowHom X n) q x = n • x := by
  induction n with
  | zero =>
    rw [gmPowHom, zero_smul, zero_smul]
    change ((CategoryTheory.Sheaf.functorH X.smallEtaleTopology q).map 0).hom x = 0
    rw [Functor.map_zero]
    rfl
  | succ k hk =>
    have hsplit : gmPowHom X (k + 1) = gmPowHom X k + 𝟙 (gmSheaf X) := by
      simp [gmPowHom, add_smul]
    rw [hsplit, CategoryTheory.Sheaf.H.map_add_apply, hk,
      CategoryTheory.Sheaf.H.map_id_apply, succ_nsmul]

/-- **Kummer long exact sequence in étale cohomology** (all degrees `q`, `q + 1`):
`H^q(X, μ_n) → H^q(X, 𝔾_m) →[·n] H^q(X, 𝔾_m) →[δ] H^{q+1}(X, μ_n) → H^{q+1}(X, 𝔾_m) →[·n] H^{q+1}(X, 𝔾_m)`. -/
theorem kummerLongSequence_exact (X : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤)))
    (q₀ q₁ : ℕ) (h : q₀ + 1 = q₁) :
    (CategoryTheory.Sheaf.H.longSequence (kummerShortComplex_shortExact X n hn) q₀ q₁ h).Exact :=
  CategoryTheory.Sheaf.H.longSequence_exact (kummerShortComplex_shortExact X n hn) q₀ q₁ h

/-- Explicit low-degree Kummer connecting homomorphism
`δ : Γ(X, 𝒪_X)ˣ →+ H¹_ét(X, μ_n)`. -/
noncomputable def kummerConnecting (X : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) :
    Additive (Γ(X, ⊤)ˣ) →+ etaleH X (muSheaf X n) 1 :=
  (CategoryTheory.Sheaf.H.δ (kummerShortComplex_shortExact X n hn) 0 1 rfl).comp
    (CategoryTheory.Sheaf.H.equiv₀ (gmSheaf X) (isTerminalEtale X)).symm.toAddMonoidHom

/-- The kernel of the Kummer connecting homomorphism `Γ(X, 𝒪_X)ˣ →+ H¹_ét(X, μ_n)` is precisely
the subgroup of `n`-th powers `(Γ(X, 𝒪_X)ˣ)^n`. -/
theorem kummerConnecting_eq_zero_iff (X : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤)))
    (u : Γ(X, ⊤)ˣ) :
    kummerConnecting X n hn (Additive.ofMul u) = 0 ↔ ∃ v : Γ(X, ⊤)ˣ, v ^ n = u := by
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := CategoryTheory.Sheaf.H.longSequence_equiv₀_exact₃
      (kummerShortComplex_shortExact X n hn) (isTerminalEtale X) (Additive.ofMul u) hu
    let v₀ : Additive (Γ(X, ⊤)ˣ) := v
    refine ⟨Additive.toMul v₀, ?_⟩
    change n • Additive.ofMul (Additive.toMul v₀) = Additive.ofMul u at hv
    rw [← ofMul_pow] at hv
    exact congrArg Additive.toMul hv
  · rintro ⟨v, rfl⟩
    let e₀ := CategoryTheory.Sheaf.H.equiv₀ (gmSheaf X) (isTerminalEtale X)
    let v₀ : (gmSheaf X).obj.obj (op (terminalEtale X)) := Additive.ofMul v
    let hv_app : (gmPowHom X n).hom.app (op (terminalEtale X)) v₀ =
        Additive.ofMul (v ^ n) :=
      gmPowHom_app_apply X n (op (terminalEtale X)) (Additive.ofMul v)
    have heq : e₀.symm (Additive.ofMul (v ^ n)) =
        CategoryTheory.Sheaf.H.map (gmPowHom X n) 0 (e₀.symm v₀) := by
      rw [CategoryTheory.Sheaf.H.equiv₀_symm_naturality (isTerminalEtale X) (gmPowHom X n) v₀]
      exact congrArg e₀.symm hv_app.symm
    change CategoryTheory.Sheaf.H.δ (kummerShortComplex_shortExact X n hn) 0 1 rfl
      (e₀.symm (Additive.ofMul (v ^ n))) = 0
    rw [heq]
    exact congrArg (fun f ↦ f.hom (e₀.symm (Additive.ofMul v)))
      ((CategoryTheory.Sheaf.H.longSequence_exact
        (kummerShortComplex_shortExact X n hn) 0 1 rfl).zero 1)

/-- Exactness at `H¹_ét(X, μ_n)`: the image of `kummerConnecting` equals the kernel of
`H¹_ét(X, μ_n) → H¹_ét(X, 𝔾_m)`. -/
theorem kummer_exact_at_H1_mu (X : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤)))
    (α : etaleH X (muSheaf X n) 1) :
    CategoryTheory.Sheaf.H.map (muToGm X n) 1 α = 0 ↔
      ∃ u : Γ(X, ⊤)ˣ, kummerConnecting X n hn (Additive.ofMul u) = α := by
  constructor
  · intro hα
    obtain ⟨β, hβ⟩ := CategoryTheory.Sheaf.H.longSequence_exact₁
      (kummerShortComplex_shortExact X n hn) α hα rfl
    refine ⟨Additive.toMul (CategoryTheory.Sheaf.H.equiv₀ (gmSheaf X) (isTerminalEtale X) β), ?_⟩
    let e₀ := CategoryTheory.Sheaf.H.equiv₀ (kummerShortComplex X n).X₃ (isTerminalEtale X)
    change CategoryTheory.Sheaf.H.δ (kummerShortComplex_shortExact X n hn) 0 1 rfl
      (e₀.symm (e₀ β)) = α
    exact (congrArg (CategoryTheory.Sheaf.H.δ (kummerShortComplex_shortExact X n hn) 0 1 rfl)
      (e₀.symm_apply_apply β)).trans hβ
  · rintro ⟨u, rfl⟩
    exact congrArg (fun f ↦ f.hom
      ((CategoryTheory.Sheaf.H.equiv₀ (gmSheaf X) (isTerminalEtale X)).symm (Additive.ofMul u)))
      ((CategoryTheory.Sheaf.H.longSequence_exact
        (kummerShortComplex_shortExact X n hn) 0 1 rfl).zero 2)

/-- Exactness at `H¹_ét(X, 𝔾_m)`: the image of `H¹_ét(X, μ_n) → H¹_ét(X, 𝔾_m)` is precisely
the `n`-torsion `H¹_ét(X, 𝔾_m)[n]`. -/
theorem kummer_exact_at_H1_gm (X : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤)))
    (β : etaleH X (gmSheaf X) 1) :
    n • β = 0 ↔ ∃ α : etaleH X (muSheaf X n) 1, CategoryTheory.Sheaf.H.map (muToGm X n) 1 α = β := by
  rw [← etaleH_map_gmPowHom X n 1 β]
  constructor
  · exact CategoryTheory.Sheaf.H.longSequence_exact₂ (kummerShortComplex_shortExact X n hn) β
  · rintro ⟨α, rfl⟩
    exact congrArg (fun f ↦ f.hom α)
      (((CategoryTheory.Sheaf.H.longSequence_exact
        (kummerShortComplex_shortExact X n hn) 1 2 rfl).sc 0).zero)

end TruthMines.Core.Geometry.EtaleMotives
