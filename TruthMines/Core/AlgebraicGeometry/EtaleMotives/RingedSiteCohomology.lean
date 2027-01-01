module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RingedSiteInduction

/-!
# Cohomology of modules on an arbitrary ringed site

The canonical comparison from Ext of the unit module sheaf to
cohomology of the underlying abelian sheaf is an additive equivalence
in every degree, naturally in the coefficient module and compatible
with connecting homomorphisms. This proves Stacks Project,
Lemma 21.12.4 (tag 03FD), global part, for arbitrary commutative
coefficient ring sheaves, without a terminal-object hypothesis. The
usual enough-injectives instances of the two native categories are
established for essentially small sites and for the small étale site
in RingedSiteGrothendieck. Here the comparison itself is independent
of the site-object, site-morphism, and coefficient universes.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Functor Limits Opposite Abelian
universe u v w a b
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {D : Type u} [Category.{v} D] {J : GrothendieckTopology D}
variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
variable (S : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [EnoughInjectives (Sheaf J Ab.{w})]
variable [EnoughInjectives (SheafOfModules.{w} (asRingSheaf S))]
variable [HasExt.{a} (Sheaf J Ab.{w})]

/-- The constant integer sheaf used in the native definition of sheaf cohomology. -/
abbrev constantIntegerSheaf :=
  (constantSheaf J Ab.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ))

attribute [local instance] ringedSite_toAb_finiteColimits

variable [HasExt.{b} (SheafOfModules.{w} (asRingSheaf S))]

/-- The Ext comparison induced by the unit of induction-forgetful
adjunction and the exact forgetful functor. -/
def inducedExtMap (A : Sheaf J Ab.{w}) (M : SheafOfModules.{w} (asRingSheaf S))
    (n : ℕ) :
    Ext.{b} ((sheafInduced S).obj A) M n →+
      Ext.{a} A ((SheafOfModules.toSheaf (asRingSheaf S)).obj M) n where
  toFun x := (Ext.mk₀ ((sheafInducedAdj S).unit.app A)).comp
    (x.mapExactFunctor (SheafOfModules.toSheaf (asRingSheaf S))) (zero_add n)
  map_zero' := by rw [Ext.mapExactFunctor_zero, Ext.comp_zero]
  map_add' x y := by rw [Ext.mapExactFunctor_add, Ext.comp_add]

theorem inducedExtMap_mk₀ (A : Sheaf J Ab.{w})
    {M : SheafOfModules.{w} (asRingSheaf S)} (g : (sheafInduced S).obj A ⟶ M) :
    inducedExtMap S A M 0 (Ext.mk₀ g) = Ext.mk₀ ((sheafInducedAdj S).homEquiv A M g) := by
  change (Ext.mk₀ ((sheafInducedAdj S).unit.app A)).comp
    ((Ext.mk₀ g).mapExactFunctor (SheafOfModules.toSheaf (asRingSheaf S))) (zero_add 0) = _
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Adjunction.homEquiv_unit]

theorem inducedExtMap_postcomp (A : Sheaf J Ab.{w})
    {M N : SheafOfModules.{w} (asRingSheaf S)} (g : M ⟶ N) (n : ℕ)
    (x : Ext.{b} ((sheafInduced S).obj A) M n) :
    inducedExtMap S A N n (x.comp (Ext.mk₀ g) (add_zero n)) =
      (inducedExtMap S A M n x).comp
        (Ext.mk₀ ((SheafOfModules.toSheaf (asRingSheaf S)).map g)) (add_zero n) := by
  change (Ext.mk₀ ((sheafInducedAdj S).unit.app A)).comp
    ((x.comp (Ext.mk₀ g) (add_zero n)).mapExactFunctor
      (SheafOfModules.toSheaf (asRingSheaf S))) (zero_add n) = _
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
  rfl

theorem inducedExtMap_connect (A : Sheaf J Ab.{w})
    {Q : ShortComplex (SheafOfModules.{w} (asRingSheaf S))} (hQ : Q.ShortExact)
    (n : ℕ) (x : Ext.{b} ((sheafInduced S).obj A) Q.X₃ n) :
    inducedExtMap S A Q.X₁ (n+1) (x.comp hQ.extClass rfl) =
      (inducedExtMap S A Q.X₃ n x).comp
        (hQ.map_of_exact (SheafOfModules.toSheaf (asRingSheaf S))).extClass rfl := by
  change (Ext.mk₀ ((sheafInducedAdj S).unit.app A)).comp
    ((x.comp hQ.extClass rfl).mapExactFunctor
      (SheafOfModules.toSheaf (asRingSheaf S))) (zero_add (n+1)) = _
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    ← Ext.comp_assoc _ _ _ (zero_add n) rfl (show 0+n+1=n+1 by omega)]
  rfl

/-- The Ext comparison for every torsion-free source, all coefficient
modules, and all nonnegative degrees. -/
theorem inducedExtMap_bijective (A : Sheaf J Ab.{w}) (hA : IsTorsionFreeSheaf A)
    (M : SheafOfModules.{w} (asRingSheaf S)) (n : ℕ) :
    Function.Bijective (inducedExtMap S A M n) := by
  let G := SheafOfModules.toSheaf (asRingSheaf S)
  let B := (sheafInduced S).obj A
  induction n generalizing M with
  | zero =>
    constructor
    · intro x y hxy
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective B M).2 x
      obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective B M).2 y
      rw [inducedExtMap_mk₀, inducedExtMap_mk₀] at hxy
      exact congrArg Ext.mk₀ (((sheafInducedAdj S).homEquiv A M).injective
        ((Ext.mk₀_bijective A (G.obj M)).1 hxy))
    · intro y
      obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective A (G.obj M)).2 y
      refine ⟨Ext.mk₀ (((sheafInducedAdj S).homEquiv A M).symm f), ?_⟩
      rw [inducedExtMap_mk₀, Equiv.apply_symm_apply]
  | succ n ih =>
    let Q := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
    have hQ : Q.ShortExact := {
      exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel Q.f) }
    let R := Q.map G
    have hR : R.ShortExact := hQ.map_of_exact G
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ B hQ x (Ext.eq_zero_of_injective _) rfl
      have hz' : (inducedExtMap S A Q.X₃ n z).comp hR.extClass rfl = 0 := by
        change _ = 0
        rw [← inducedExtMap_connect S A hQ, hz]
        exact hx
      obtain ⟨w, hw⟩ := Ext.covariant_sequence_exact₃ A hR _ rfl hz'
      obtain ⟨v, hv⟩ := (ih Q.X₂).2 w
      have he : v.comp (Ext.mk₀ Q.g) (add_zero n) = z := by
        apply (ih Q.X₃).1
        rw [inducedExtMap_postcomp, hv]
        exact hw
      rw [← hz, ← he, Ext.comp_assoc_of_second_deg_zero, hQ.comp_extClass, Ext.comp_zero]
    · intro y
      have hy : y.comp (Ext.mk₀ R.f) (add_zero (n+1)) = 0 :=
        ext_forget_injective_vanishes S (Injective.under M) n hA _
      obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ A hR y hy rfl
      obtain ⟨w, hw⟩ := (ih Q.X₃).2 z
      refine ⟨w.comp hQ.extClass rfl, ?_⟩
      change inducedExtMap S A Q.X₁ (n+1) (w.comp hQ.extClass rfl) = y
      rw [inducedExtMap_connect, hw]
      exact hz


/-- Morphisms from the constant integer sheaf correspond to actual
compatible global sections of the module sheaf. -/
def constantHomSections (M : SheafOfModules.{w} (asRingSheaf S)) :
    (constantIntegerSheaf (J := J) ⟶
      (SheafOfModules.toSheaf (asRingSheaf S)).obj M) ≃ M.sections :=
  ((sheafificationAdjunction J Ab.{w}).homEquiv _ _).trans {
    toFun f := M.val.sectionsMk
      (fun U => f.app U (ULift.up 1)) (by
        intro U V g
        exact (ConcreteCategory.congr_hom (f.naturality g) (ULift.up 1)).symm)
    invFun s := {
      app U := (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (s.val U)
      naturality := by
        intro U V g
        apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
        change ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (s.val V)) (ULift.up 1) =
          M.val.map g ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (s.val U) (ULift.up 1))
        have hV := (AddCommGrpCat.uliftZMultiplesAddEquiv
          (((SheafOfModules.toSheaf (asRingSheaf S)).obj M).obj.obj V)).apply_symm_apply (s.val V)
        have hU := (AddCommGrpCat.uliftZMultiplesAddEquiv
          (((SheafOfModules.toSheaf (asRingSheaf S)).obj M).obj.obj U)).apply_symm_apply (s.val U)
        change ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (s.val V)) (ULift.up 1) = s.val V at hV
        change ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm (s.val U)) (ULift.up 1) = s.val U at hU
        rw [hV, hU, M.val.sections_property s g] }
    left_inv f := by
      apply NatTrans.ext
      funext U
      exact (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm_apply_apply (f.app U)
    right_inv s := by
      ext U
      exact (AddCommGrpCat.uliftZMultiplesAddEquiv _).apply_symm_apply (s.val U) }

theorem constantHomSections_natural {M N : SheafOfModules.{w} (asRingSheaf S)}
    (f : constantIntegerSheaf (J := J) ⟶ (SheafOfModules.toSheaf (asRingSheaf S)).obj M)
    (g : M ⟶ N) : constantHomSections S N (f ≫ (SheafOfModules.toSheaf (asRingSheaf S)).map g) =
      SheafOfModules.sectionsMap g (constantHomSections S M f) := by
  apply PresheafOfModules.sections_ext
  intro U
  let f₀ : (presheafToSheaf J Ab.{w}).obj
      ((Functor.const Dᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ))) ⟶
      (SheafOfModules.toSheaf (asRingSheaf S)).obj M := f
  have h := (sheafificationAdjunction J Ab.{w}).homEquiv_naturality_right f₀
    ((SheafOfModules.toSheaf (asRingSheaf S)).map g)
  exact congr($(h).app U (ULift.up 1))

/-- The constant integer sheaf is torsion-free without a terminal-object hypothesis. -/
theorem constantIntegerSheaf_torsionFree :
    IsTorsionFreeSheaf (constantIntegerSheaf (J := J)) :=
  torsionFreeSheaf_sheafify ((Functor.const Dᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ))) (by
    intro U
    change Module.IsTorsionFree ℤ (ULift.{w} ℤ)
    let e : ULift.{w} ℤ ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
    exact e.injective.moduleIsTorsionFree e (fun _ _ => rfl))

/-- The induced constant generator represents global module sections. -/
def inducedGeneratorHomEquiv (M : SheafOfModules.{w} (asRingSheaf S)) :
    ((sheafInduced S).obj (constantIntegerSheaf (J := J)) ⟶ M) ≃
      (SheafOfModules.unit (asRingSheaf S) ⟶ M) :=
  ((sheafInducedAdj S).homEquiv _ M).trans ((constantHomSections S M).trans M.unitHomEquiv.symm)

theorem inducedGeneratorHomEquiv_natural {M N : SheafOfModules.{w} (asRingSheaf S)}
    (f : (sheafInduced S).obj (constantIntegerSheaf (J := J)) ⟶ M) (g : M ⟶ N) :
    inducedGeneratorHomEquiv S N (f ≫ g) = inducedGeneratorHomEquiv S M f ≫ g := by
  apply N.unitHomEquiv.injective
  simp only [inducedGeneratorHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
    SheafOfModules.unitHomEquiv_comp_apply, Adjunction.homEquiv_naturality_right]
  exact constantHomSections_natural S _ g

/-- Induction of the constant integers is canonically the unit module. -/
def inducedGeneratorIso :
    (sheafInduced S).obj (constantIntegerSheaf (J := J)) ≅ SheafOfModules.unit (asRingSheaf S) where
  hom := (inducedGeneratorHomEquiv S _).symm (𝟙 _)
  inv := inducedGeneratorHomEquiv S _ (𝟙 _)
  hom_inv_id := by
    apply (inducedGeneratorHomEquiv S _).injective
    rw [inducedGeneratorHomEquiv_natural]
    simp
  inv_hom_id := by
    have h := inducedGeneratorHomEquiv_natural S
      (𝟙 ((sheafInduced S).obj (constantIntegerSheaf (J := J))))
      ((inducedGeneratorHomEquiv S _).symm (𝟙 (SheafOfModules.unit (asRingSheaf S))))
    simpa only [Category.id_comp, Equiv.apply_symm_apply] using h.symm

/-- The canonical integer-to-unit map, sending one to one at each chart. -/
def moduleGeneratorToAb : constantIntegerSheaf (J := J) ⟶
    (SheafOfModules.toSheaf (asRingSheaf S)).obj (SheafOfModules.unit (asRingSheaf S)) :=
  (sheafInducedAdj S).homEquiv _ _ (inducedGeneratorIso S).hom

/-- The canonical cohomology comparison. -/
def moduleCohomologyMap
    (M : SheafOfModules.{w} (asRingSheaf S)) (n : ℕ) :
    Ext.{b} (SheafOfModules.unit (asRingSheaf S)) M n →+
      ((SheafOfModules.toSheaf (asRingSheaf S)).obj M).H n where
  toFun x := (Ext.mk₀ (moduleGeneratorToAb S)).comp
    (x.mapExactFunctor (SheafOfModules.toSheaf (asRingSheaf S))) (zero_add n)
  map_zero' := by rw [Ext.mapExactFunctor_zero, Ext.comp_zero]
  map_add' x y := by rw [Ext.mapExactFunctor_add, Ext.comp_add]

theorem moduleCohomologyMap_bijective (M : SheafOfModules.{w} (asRingSheaf S)) (n : ℕ) :
    Function.Bijective (moduleCohomologyMap S M n) := by
  let e : Ext.{b} (SheafOfModules.unit (asRingSheaf S)) M n ≃+
      Ext.{b} ((sheafInduced S).obj (constantIntegerSheaf (J := J))) M n :=
    { toFun := fun x => (Ext.mk₀ (inducedGeneratorIso S).hom).comp x (zero_add n)
      invFun := fun x => (Ext.mk₀ (inducedGeneratorIso S).inv).comp x (zero_add n)
      left_inv := by intro x; simp [Ext.mk₀_comp_mk₀_assoc]
      right_inv := by intro x; simp [Ext.mk₀_comp_mk₀_assoc]
      map_add' := by intro x y; rw [Ext.comp_add] }
  have h : ⇑(moduleCohomologyMap S M n) =
      ⇑(inducedExtMap S (constantIntegerSheaf (J := J)) M n) ∘ ⇑e := by
    funext x
    change (Ext.mk₀ (moduleGeneratorToAb S)).comp
      (x.mapExactFunctor (SheafOfModules.toSheaf (asRingSheaf S))) (zero_add n) =
      (Ext.mk₀ ((sheafInducedAdj S).unit.app (constantIntegerSheaf (J := J)))).comp
      (((Ext.mk₀ (inducedGeneratorIso S).hom).comp x (zero_add n)).mapExactFunctor
        (SheafOfModules.toSheaf (asRingSheaf S))) (zero_add n)
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, moduleGeneratorToAb,
      Adjunction.homEquiv_unit]
  rw [h]
  exact (inducedExtMap_bijective S _ constantIntegerSheaf_torsionFree M n).comp e.bijective

/-- The canonical comparison, for every ring sheaf and all degrees. -/
def moduleCohomologyEquiv
    (M : SheafOfModules.{w} (asRingSheaf S)) (n : ℕ) :
    Ext.{b} (SheafOfModules.unit (asRingSheaf S)) M n ≃+
      ((SheafOfModules.toSheaf (asRingSheaf S)).obj M).H n :=
  AddEquiv.ofBijective (moduleCohomologyMap S M n) (moduleCohomologyMap_bijective S M n)

theorem moduleCohomologyEquiv_apply (M : SheafOfModules.{w} (asRingSheaf S))
    (n : ℕ) (x : Ext.{b} (SheafOfModules.unit (asRingSheaf S)) M n) :
    moduleCohomologyEquiv S M n x =
      (Ext.mk₀ (moduleGeneratorToAb S)).comp
        (x.mapExactFunctor (SheafOfModules.toSheaf (asRingSheaf S))) (zero_add n) := rfl

theorem moduleCohomologyEquiv_postcomp {M N : SheafOfModules.{w} (asRingSheaf S)}
    (g : M ⟶ N) (n : ℕ) (x : Ext.{b} (SheafOfModules.unit (asRingSheaf S)) M n) :
    moduleCohomologyEquiv S N n (x.comp (Ext.mk₀ g) (add_zero n)) =
      Sheaf.H.map ((SheafOfModules.toSheaf (asRingSheaf S)).map g) n
        (moduleCohomologyEquiv S M n x) := by
  rw [moduleCohomologyEquiv_apply, moduleCohomologyEquiv_apply]
  change _ = ((Ext.mk₀ (moduleGeneratorToAb S)).comp
    (x.mapExactFunctor (SheafOfModules.toSheaf (asRingSheaf S))) (zero_add n)).comp
      (Ext.mk₀ ((SheafOfModules.toSheaf (asRingSheaf S)).map g)) (add_zero n)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero]


theorem moduleCohomologyEquiv_connect
    {Q : ShortComplex (SheafOfModules.{w} (asRingSheaf S))} (hQ : Q.ShortExact)
    (n : ℕ) (x : Ext.{b} (SheafOfModules.unit (asRingSheaf S)) Q.X₃ n) :
    moduleCohomologyEquiv S Q.X₁ (n+1) (x.comp hQ.extClass rfl) =
      (moduleCohomologyEquiv S Q.X₃ n x).comp
        (hQ.map_of_exact (SheafOfModules.toSheaf (asRingSheaf S))).extClass rfl := by
  rw [moduleCohomologyEquiv_apply, moduleCohomologyEquiv_apply,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    ← Ext.comp_assoc _ _ _ (zero_add n) rfl (show 0+n+1=n+1 by omega)]

theorem moduleGeneratorToAb_one (U : Dᵒᵖ) :
    (((sheafificationAdjunction J Ab.{w}).homEquiv
      ((Functor.const Dᵒᵖ).obj (AddCommGrpCat.of (ULift.{w} ℤ)))
      ((SheafOfModules.toSheaf (asRingSheaf S)).obj (SheafOfModules.unit (asRingSheaf S))))
        (moduleGeneratorToAb S)).app U (ULift.up 1) =
      (1 : (asRingSheaf S).obj.obj U) := by
  have h := (inducedGeneratorHomEquiv S
    (SheafOfModules.unit (asRingSheaf S))).apply_symm_apply (𝟙 _)
  change (inducedGeneratorHomEquiv S _ (inducedGeneratorIso S).hom) = 𝟙 _ at h
  have h' := congrArg ((SheafOfModules.unit (asRingSheaf S)).unitHomEquiv) h
  simp only [inducedGeneratorHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply] at h'
  exact congrArg (fun s : (SheafOfModules.unit (asRingSheaf S)).sections => s.val U) h'

theorem moduleCohomologyEquiv_degreeZero
    {M : SheafOfModules.{w} (asRingSheaf S)} (f : SheafOfModules.unit (asRingSheaf S) ⟶ M) :
    constantHomSections S M (Ext.homEquiv₀ (moduleCohomologyEquiv S M 0 (Ext.mk₀ f))) =
      M.unitHomEquiv f := by
  rw [moduleCohomologyEquiv_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  have h : Ext.homEquiv₀ (Ext.mk₀ (moduleGeneratorToAb S ≫
      (SheafOfModules.toSheaf (asRingSheaf S)).map f)) =
      moduleGeneratorToAb S ≫ (SheafOfModules.toSheaf (asRingSheaf S)).map f := by
    apply (Ext.mk₀_bijective _ _).1
    exact Ext.mk₀_homEquiv₀_apply _
  rw [h, constantHomSections_natural]
  apply PresheafOfModules.sections_ext
  intro U
  exact congrArg (fun x : (SheafOfModules.unit (asRingSheaf S)).val.obj U => f.val.app U x)
    (moduleGeneratorToAb_one S U)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
