module
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
/-!
# Right derived functors represented by Ext

For an additive left exact functor to abelian groups represented by
an object through a natural additive Hom equivalence, its ordinary
right derived functors identify naturally with native Ext in every
degree. The comparison is compatible with precomposition of the
representing objects and the corresponding natural transformation.
The proof constructs the comparison on actual injective resolutions
using Mathlib's Ext cocycle representatives and the true homology
cokernel; it does not identify universe sizes of Hom and coefficient groups.
-/
@[expose] public section
open CategoryTheory Limits Opposite Abelian HomologicalComplex
universe u v w
noncomputable section
namespace TruthMines.Core.CategoryTheory.RepresentedRightDerived
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (K : CochainComplex Ab.{w} ℕ) (n : ℕ)
variable (x : K.X n) (hx : K.d n (n+1) x = 0)

abbrev eltHom (A : Ab.{w}) := (AddCommGrpCat.uliftZMultiplesAddEquiv A).symm

theorem eltHom_apply (A : Ab.{w}) (a : A) : eltHom A a ⟨(1 : ℤ)⟩ = a := by
  exact (AddCommGrpCat.uliftZMultiplesAddEquiv A).apply_symm_apply a

include hx in
theorem eltHom_comp_zero :
    eltHom (K.X n) x ≫ K.d n (n+1) = 0 := by
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
  change K.d n (n+1) (eltHom (K.X n) x ⟨1⟩) = 0
  rw [eltHom_apply, hx]

def cycleLiftElt : K.cycles n :=
  K.liftCycles (eltHom (K.X n) x) (n+1) (by simp [CochainComplex.next]) (eltHom_comp_zero K n x hx) ⟨1⟩

@[simp]
theorem cycleLiftElt_iCycles : K.iCycles n (cycleLiftElt K n x hx) = x := by
  have h := ConcreteCategory.congr_hom
    (K.liftCycles_i (eltHom (K.X n) x) (n+1) (by simp [CochainComplex.next]) (eltHom_comp_zero K n x hx)) ⟨1⟩
  exact h.trans (eltHom_apply _ _)

section Represented
variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C] [HasExt.{w} C]
variable (P : C) (T : C ⥤ Ab.{w}) [T.Additive]
variable (e : ∀ M, (P ⟶ M) ≃+ T.obj M)
variable (he : ∀ {M N : C} (f : M ⟶ N) (g : P ⟶ M), e N (g ≫ f) = T.map f (e M g))
variable {F : C} (I : InjectiveResolution F)

abbrev secComplex := (T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex

def cycleRepresentative (n : ℕ) (z : (secComplex T I).cycles n) : P ⟶ I.cocomplex.X n :=
  (e _).symm ((secComplex T I).iCycles n z)

omit [EnoughInjectives C] [HasExt C] in
include he in
theorem cycleRepresentative_zero (n : ℕ) (z : (secComplex T I).cycles n) :
    cycleRepresentative P T e I n z ≫ I.cocomplex.d n (n+1) = 0 := by
  apply (e _).injective
  rw [he, map_zero, cycleRepresentative, AddEquiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom ((secComplex T I).iCycles_d n (n+1)) z

omit [EnoughInjectives C] in
theorem extMk_congr {n : ℕ} {f g : P ⟶ I.cocomplex.X n}
    (h : f = g) (hf : f ≫ I.cocomplex.d n (n+1) = 0)
    (hg : g ≫ I.cocomplex.d n (n+1) = 0) :
    I.extMk f (n+1) rfl hf = I.extMk g (n+1) rfl hg := by
  subst g
  rfl

def cycleToExt (n : ℕ) :
    (secComplex T I).cycles n ⟶ AddCommGrpCat.of (Ext.{w} P F n) :=
  AddCommGrpCat.ofHom {
    toFun z := I.extMk (cycleRepresentative P T e I n z) (n+1) rfl
      (cycleRepresentative_zero P T e he I n z)
    map_zero' := by
      have h : cycleRepresentative P T e I n 0 = 0 :=
        (congrArg (e _).symm (map_zero ((secComplex T I).iCycles n).hom)).trans (map_zero _)
      exact (extMk_congr P I h _ (by simp)).trans (I.extMk_zero _ _)
    map_add' z y := by
      rw [I.add_extMk]
      apply extMk_congr P I
      exact (congrArg (e _).symm (map_add ((secComplex T I).iCycles n).hom z y)).trans
        (map_add (e _).symm _ _) }

omit [EnoughInjectives C] in
theorem cycleToExt_apply (n : ℕ) (z : (secComplex T I).cycles n) :
    cycleToExt P T e he I n z =
      I.extMk (cycleRepresentative P T e I n z) (n+1) rfl
        (cycleRepresentative_zero P T e he I n z) := rfl

omit [EnoughInjectives C] in
include he in
theorem toCycles_cycleToExt_zero (n : ℕ) :
    (secComplex T I).toCycles n (n+1) ≫ cycleToExt P T e he I (n+1) = 0 := by
  ext x
  let z := (secComplex T I).toCycles n (n+1) x
  change cycleToExt P T e he I (n+1) z = 0
  rw [cycleToExt_apply]
  rw [I.extMk_eq_zero_iff _ _ _ _ n rfl]
  refine ⟨(e _).symm x, ?_⟩
  apply (e _).injective
  rw [he, AddEquiv.apply_symm_apply, cycleRepresentative, AddEquiv.apply_symm_apply]
  exact (ConcreteCategory.congr_hom ((secComplex T I).toCycles_i n (n+1)) x).symm

def homologyToExt (n : ℕ) :
    (secComplex T I).homology (n+1) ⟶ AddCommGrpCat.of (Ext.{w} P F (n+1)) :=
  ((secComplex T I).homologyIsCokernel (i := n) (j := n+1) (by simp)).desc
    (CokernelCofork.ofπ _ (toCycles_cycleToExt_zero P T e he I n))

omit [EnoughInjectives C] in
@[reassoc (attr := simp)]
theorem homologyπ_homologyToExt (n : ℕ) :
    (secComplex T I).homologyπ (n+1) ≫ homologyToExt P T e he I n =
      cycleToExt P T e he I (n+1) :=
  ((secComplex T I).homologyIsCokernel (i := n) (j := n+1) (by simp)).fac _ WalkingParallelPair.one

omit [EnoughInjectives C] in
include he in
theorem cycleToExt_surjective (n : ℕ) : Function.Surjective (cycleToExt P T e he I n) := by
  intro a
  obtain ⟨f,hf,rfl⟩ := I.extMk_surjective a (n+1) rfl
  let x := e _ f
  have hx : (secComplex T I).d n (n+1) x = 0 := by
    change T.map (I.cocomplex.d n (n+1)) (e _ f) = 0
    rw [← he, hf, map_zero]
  refine ⟨cycleLiftElt (secComplex T I) n x hx, ?_⟩
  rw [cycleToExt_apply]
  apply extMk_congr P I
  apply (e _).injective
  rw [cycleRepresentative, AddEquiv.apply_symm_apply, cycleLiftElt_iCycles]

instance homologyToExt_epi (n : ℕ) : Epi (homologyToExt P T e he I n) := by
  rw [AddCommGrpCat.epi_iff_surjective]
  intro y
  obtain ⟨z,hz⟩ := cycleToExt_surjective P T e he I (n+1) y
  refine ⟨(secComplex T I).homologyπ (n+1) z, ?_⟩
  exact (ConcreteCategory.congr_hom (homologyπ_homologyToExt P T e he I n) z).trans hz

instance homologyToExt_mono (n : ℕ) : Mono (homologyToExt P T e he I n) := by
  rw [AddCommGrpCat.mono_iff_injective]
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  have hS := (AddCommGrpCat.epi_iff_surjective ((secComplex T I).homologyπ (n+1))).1 inferInstance
  obtain ⟨z,rfl⟩ := hS x
  have hz : cycleToExt P T e he I (n+1) z = 0 :=
    (ConcreteCategory.congr_hom (homologyπ_homologyToExt P T e he I n) z).symm.trans hx
  rw [cycleToExt_apply] at hz
  obtain ⟨g,hg⟩ := (I.extMk_eq_zero_iff _ _ _ _ n rfl).1 hz
  have h : (secComplex T I).toCycles n (n+1) (e _ g) = z := by
    apply (AddCommGrpCat.mono_iff_injective ((secComplex T I).iCycles (n+1))).1 inferInstance
    rw [← ConcreteCategory.comp_apply, toCycles_i]
    change T.map (I.cocomplex.d n (n+1)) (e _ g) = _
    rw [← he, hg, cycleRepresentative, AddEquiv.apply_symm_apply]
  rw [← h, ← ConcreteCategory.comp_apply, toCycles_comp_homologyπ]
  rfl

def homologyToExtIso (n : ℕ) :
    (secComplex T I).homology (n+1) ≅ AddCommGrpCat.of (Ext.{w} P F (n+1)) :=
  @asIso _ _ _ _ (homologyToExt P T e he I n) (isIso_of_mono_of_epi _)


variable {G : C} (J : InjectiveResolution G) (f : F ⟶ G) (φ : I.Hom J f)

omit [EnoughInjectives C] in
theorem cycleToExt_natural (n : ℕ) :
    cyclesMap ((T.mapHomologicalComplex (.up ℕ)).map φ.hom) n ≫ cycleToExt P T e he J n =
      cycleToExt P T e he I n ≫ (extFunctorObj P n).map f := by
  ext z
  let k := (T.mapHomologicalComplex (.up ℕ)).map φ.hom
  change cycleToExt P T e he J n (cyclesMap k n z) =
    (cycleToExt P T e he I n z).comp (Ext.mk₀ f) (add_zero n)
  rw [cycleToExt_apply, cycleToExt_apply, I.extMk_comp_mk₀ _ _ _ _ φ]
  apply extMk_congr P J
  apply (e _).injective
  rw [cycleRepresentative, AddEquiv.apply_symm_apply, he, cycleRepresentative, AddEquiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom (cyclesMap_i k n) z

theorem homologyToExt_natural (n : ℕ) :
    homologyMap ((T.mapHomologicalComplex (.up ℕ)).map φ.hom) (n+1) ≫
      homologyToExt P T e he J n =
    homologyToExt P T e he I n ≫ (extFunctorObj P (n+1)).map f := by
  apply (cancel_epi ((secComplex T I).homologyπ (n+1))).1
  rw [homologyπ_naturality_assoc, homologyπ_homologyToExt,
    ← Category.assoc, homologyπ_homologyToExt, cycleToExt_natural P T e he I J f φ (n+1)]

def rightDerivedRepresentedPositiveIso (n : ℕ) :
    T.rightDerived (n+1) ≅ extFunctorObj P (n+1) :=
  NatIso.ofComponents (fun F => (injectiveResolution F).isoRightDerivedObj T (n+1) ≪≫
    homologyToExtIso P T e he (injectiveResolution F) n) (by
    intro F G f
    let I := injectiveResolution F
    let J := injectiveResolution G
    let φ : I.Hom J f := ⟨InjectiveResolution.desc f J I, by
      simpa only [CochainComplex.single₀_map_f_zero] using InjectiveResolution.desc_commutes_zero f J I⟩
    have h := InjectiveResolution.isoRightDerivedObj_hom_naturality f I J φ.hom
      (by simpa only [CochainComplex.single₀_map_f_zero] using φ.ι_f_zero_comp_hom_f_zero) T (n+1)
    change (T.rightDerived (n+1)).map f ≫ (J.isoRightDerivedObj T (n+1)).hom ≫
      homologyToExt P T e he J n =
      ((I.isoRightDerivedObj T (n+1)).hom ≫ homologyToExt P T e he I n) ≫
        (extFunctorObj P (n+1)).map f
    rw [reassoc_of% h, Category.assoc]
    change (I.isoRightDerivedObj T (n+1)).hom ≫ homologyMap ((T.mapHomologicalComplex _).map φ.hom) (n+1) ≫
      homologyToExt P T e he J n = _
    rw [homologyToExt_natural P T e he I J f φ n])

variable [PreservesFiniteLimits T]

def rightDerivedRepresentedZeroIso : T.rightDerived 0 ≅ extFunctorObj P 0 :=
  T.rightDerivedZeroIsoSelf ≪≫ NatIso.ofComponents
    (fun F => ((e F).symm.trans (Ext.addEquiv₀ (X := P) (Y := F)).symm).toAddCommGrpIso) (by
      intro F G f
      ext x
      obtain ⟨g,rfl⟩ := (e F).surjective x
      change (Ext.addEquiv₀ (X := P) (Y := G)).symm ((e G).symm (T.map f (e F g))) =
        ((Ext.addEquiv₀ (X := P) (Y := F)).symm ((e F).symm (e F g))).comp (Ext.mk₀ f) rfl
      rw [← he, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
      change Ext.mk₀ (g ≫ f) = (Ext.mk₀ g).comp (Ext.mk₀ f) rfl
      exact (Ext.mk₀_comp_mk₀ _ _).symm)

/-- The all-degree natural Ext comparison for a genuinely represented left exact functor. -/
def rightDerivedRepresentedIso (n : ℕ) :
    T.rightDerived n ≅ extFunctorObj P n :=
  match n with
  | 0 => rightDerivedRepresentedZeroIso P T e he
  | n+1 => rightDerivedRepresentedPositiveIso P T e he n


section Change
variable (Q : C) (S : C ⥤ Ab.{w}) [S.Additive] [PreservesFiniteLimits S]
variable (eS : ∀ M, (Q ⟶ M) ≃+ S.obj M)
variable (heS : ∀ {M N : C} (f : M ⟶ N) (g : Q ⟶ M), eS N (g ≫ f) = S.map f (eS M g))
variable (h : Q ⟶ P) (τ : T ⟶ S)
variable (ht : ∀ (M : C) (g : P ⟶ M), eS M (h ≫ g) = τ.app M (e M g))

omit [EnoughInjectives C] [PreservesFiniteLimits T] [PreservesFiniteLimits S] in
include ht in
theorem cycleToExt_change (n : ℕ) :
    cyclesMap ((τ.mapHomologicalComplex (.up ℕ)).app I.cocomplex) n ≫
      cycleToExt Q S eS heS I n =
    cycleToExt P T e he I n ≫ ((extFunctor n).map h.op).app F := by
  ext z
  let k := (τ.mapHomologicalComplex (.up ℕ)).app I.cocomplex
  change cycleToExt Q S eS heS I n (cyclesMap k n z) =
    (Ext.mk₀ h).comp (cycleToExt P T e he I n z) (zero_add n)
  rw [cycleToExt_apply, cycleToExt_apply, I.mk₀_comp_extMk]
  apply extMk_congr Q I
  apply (eS _).injective
  rw [cycleRepresentative, AddEquiv.apply_symm_apply, ht,
    cycleRepresentative, AddEquiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom (cyclesMap_i k n) z

omit [PreservesFiniteLimits T] [PreservesFiniteLimits S] in
include ht in
theorem homologyToExt_change (n : ℕ) :
    homologyMap ((τ.mapHomologicalComplex (.up ℕ)).app I.cocomplex) (n+1) ≫
      homologyToExt Q S eS heS I n =
    homologyToExt P T e he I n ≫ ((extFunctor (n+1)).map h.op).app F := by
  apply (cancel_epi ((secComplex T I).homologyπ (n+1))).1
  rw [homologyπ_naturality_assoc, homologyπ_homologyToExt,
    ← Category.assoc, homologyπ_homologyToExt, cycleToExt_change P T e he I Q S eS heS h τ ht (n+1)]

omit [HasExt C] [PreservesFiniteLimits T] [PreservesFiniteLimits S] in
include I in
theorem toRightDerivedZero_change :
    τ.app F ≫ S.toRightDerivedZero.app F = T.toRightDerivedZero.app F ≫ (τ.rightDerived 0).app F := by
  let k := (τ.mapHomologicalComplex (.up ℕ)).app I.cocomplex
  have hc : τ.app F ≫ I.toRightDerivedZero' S =
      I.toRightDerivedZero' T ≫ cyclesMap k 0 := by
    apply (cancel_mono (iCycles _ 0)).1
    simp only [Category.assoc, InjectiveResolution.toRightDerivedZero'_comp_iCycles,
      cyclesMap_i, InjectiveResolution.toRightDerivedZero'_comp_iCycles_assoc]
    exact (τ.naturality (I.ι.f 0)).symm
  rw [I.toRightDerivedZero_eq S, I.toRightDerivedZero_eq T,
    InjectiveResolution.rightDerived_app_eq τ I 0]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change τ.app F ≫ I.toRightDerivedZero' S ≫ homologyπ _ 0 ≫ (I.isoRightDerivedObj S 0).inv =
    I.toRightDerivedZero' T ≫ homologyπ _ 0 ≫ homologyMap k 0 ≫ (I.isoRightDerivedObj S 0).inv
  rw [reassoc_of% hc]
  have hp := (homologyπ_naturality k 0).symm
  erw [reassoc_of% hp]

def underivedRepresentedZeroIso (P : C) (T : C ⥤ Ab.{w})
    (e : ∀ M, (P ⟶ M) ≃+ T.obj M) (F : C) : T.obj F ≅ (extFunctorObj P 0).obj F :=
  ((e F).symm.trans (Ext.addEquiv₀ (X := P) (Y := F)).symm).toAddCommGrpIso

omit [EnoughInjectives C] [T.Additive] [PreservesFiniteLimits T] [S.Additive] [PreservesFiniteLimits S] in
include ht in
theorem underivedRepresentedZero_change :
    τ.app F ≫ (underivedRepresentedZeroIso Q S eS F).hom =
      (underivedRepresentedZeroIso P T e F).hom ≫ ((extFunctor 0).map h.op).app F := by
  ext x
  obtain ⟨g,rfl⟩ := (e F).surjective x
  change (Ext.addEquiv₀ (X := Q) (Y := F)).symm ((eS F).symm (τ.app F (e F g))) =
    (Ext.mk₀ h).comp ((Ext.addEquiv₀ (X := P) (Y := F)).symm ((e F).symm (e F g))) rfl
  rw [← ht, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  change Ext.mk₀ (h ≫ g) = (Ext.mk₀ h).comp (Ext.mk₀ g) rfl
  exact (Ext.mk₀_comp_mk₀ _ _).symm

include ht in
/-- Change of the representing object is exactly native Ext precomposition. -/
theorem rightDerivedRepresented_change (n : ℕ) :
    (τ.rightDerived n).app F ≫ (rightDerivedRepresentedIso Q S eS heS n).hom.app F =
      (rightDerivedRepresentedIso P T e he n).hom.app F ≫ ((extFunctor n).map h.op).app F := by
  cases n with
  | zero =>
    apply (cancel_epi (T.toRightDerivedZero.app F)).1
    change T.toRightDerivedZero.app F ≫
      (τ.rightDerived 0).app F ≫ (S.rightDerivedZeroIsoSelf.hom.app F) ≫
        (underivedRepresentedZeroIso Q S eS F).hom =
      T.toRightDerivedZero.app F ≫ (T.rightDerivedZeroIsoSelf.hom.app F ≫
        (underivedRepresentedZeroIso P T e F).hom) ≫ ((extFunctor 0).map h.op).app F
    have hNat := toRightDerivedZero_change T (injectiveResolution F) S τ
    erw [← Category.assoc, ← hNat]
    simp only [Category.assoc, Functor.rightDerivedZeroIsoSelf_inv_hom_id_app_assoc]
    exact underivedRepresentedZero_change P T e Q S eS h τ ht
  | succ n =>
    let I := injectiveResolution F
    change (τ.rightDerived (n+1)).app F ≫ (I.isoRightDerivedObj S (n+1)).hom ≫
      homologyToExt Q S eS heS I n =
      ((I.isoRightDerivedObj T (n+1)).hom ≫ homologyToExt P T e he I n) ≫
        ((extFunctor (n+1)).map h.op).app F
    rw [InjectiveResolution.rightDerived_app_eq τ I (n+1)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    change (I.isoRightDerivedObj T (n+1)).hom ≫
      homologyMap ((τ.mapHomologicalComplex _).app I.cocomplex) (n+1) ≫
        homologyToExt Q S eS heS I n = _
    rw [homologyToExt_change P T e he I Q S eS heS h τ ht n]

end Change
end Represented
end TruthMines.Core.CategoryTheory.RepresentedRightDerived
