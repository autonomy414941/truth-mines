module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Relative Hochschild homology valued in modules over the algebra

Use genuine left derived extension along the multiplication homomorphism.
Restriction of scalars gives the usual Tor over the enveloping algebra.
For a ground-flat algebra this is the standard Tor model of ordinary
relative Hochschild homology. No bar-complex comparison is assumed in
the formal statements below.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

open scoped ChangeOfRings

/-- Extension of scalars is additive as the left adjoint of the additive
restriction functor. -/
scoped instance extendScalarsAdditive {S A : Type u} [CommRing S] [CommRing A]
    (f : S →+* A) : (ModuleCat.extendScalars.{u,u,u} f).Additive :=
  (ModuleCat.extendRestrictScalarsAdj f).left_adjoint_additive

section TensorExtension

variable {D B : Type u} [CommRing D] [CommRing B] [Algebra D B]

/-- Actual categorical extension of scalars written as the usual tensor
product with the given algebra. -/
def extendScalarsTensorIso (M : ModuleCat.{u} D) :
    (ModuleCat.extendScalars (algebraMap D B)).obj M ≅ ModuleCat.of B (B ⊗[D] M) := by
  let X := (ModuleCat.restrictScalars (algebraMap D B)).obj (ModuleCat.of B B)
  letI : Module B X := inferInstanceAs (Module B B)
  letI : IsScalarTower D B X :=
    ⟨fun d b x => by
      change (d • b) * (show B from x) = algebraMap D B d * (b * (show B from x))
      rw [Algebra.smul_def, mul_assoc]⟩
  let e : X ≃ₗ[B] B :=
    { AddEquiv.refl B with map_smul' := fun _ _ => rfl }
  exact (TensorProduct.AlgebraTensorModule.congr e (LinearEquiv.refl D M)).toModuleIso

@[simp] theorem extendScalarsTensorIso_tmul (M : ModuleCat.{u} D) (b : B) (m : M) :
    (extendScalarsTensorIso (B := B) M).hom (b ⊗ₜ[D,algebraMap D B] m) = b ⊗ₜ[D] m :=
  rfl

end TensorExtension

section Multiplication

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The enveloping algebra of a commutative algebra. -/
abbrev Envelope := A ⊗[R] A

/-- The multiplication map of the commutative enveloping algebra. -/
abbrev multiplication : Envelope R A →+* A :=
  (Algebra.TensorProduct.lmul'' (S := A) R).toRingHom

/-- Multiplication on the enveloping algebra is surjective. -/
theorem multiplication_surjective : Function.Surjective (multiplication R A) := by
  intro a
  use a ⊗ₜ[R] (1 : A)
  change Algebra.TensorProduct.lmul' R (a ⊗ₜ[R] (1 : A)) = a
  rw [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]

/-- The algebra itself, made into a module along multiplication. -/
abbrev diagonal : ModuleCat.{u} (Envelope R A) :=
  (ModuleCat.restrictScalars (multiplication R A)).obj (ModuleCat.of A A)

/-- Relative Hochschild homology in the ordinary enveloping-algebra Tor model,
with the algebra-module structure built into the scalar extension. For a
ground-flat algebra this computes classical relative Hochschild homology. -/
abbrev relative (n : ℕ) : ModuleCat.{u} A :=
  ((ModuleCat.extendScalars (multiplication R A)).leftDerived n).obj (diagonal R A)

/-- The standard Tor description, as an enveloping-algebra module. -/
abbrev relativeTor (n : ℕ) : ModuleCat.{u} (Envelope R A) :=
  (((CategoryTheory.Tor (ModuleCat.{u} (Envelope R A))) n).obj (diagonal R A)).obj (diagonal R A)

/-- Ordinary enveloping-algebra derived Ext of the diagonal with the symmetric
bimodule obtained by restricting an `A`-module along multiplication. -/
abbrev relativeCohomology (M : ModuleCat.{u} A) (n : ℕ) :=
  CategoryTheory.Abelian.Ext (diagonal R A) ((ModuleCat.restrictScalars (multiplication R A)).obj M) n

end Multiplication

section ChangeOfRings

variable {S A B : Type u} [CommRing S] [CommRing A] [CommRing B]

/-- Restricting derived scalar extension gives the actual native Tor
with the restriction of the scalar-extension ring in the left slot. -/
def restrictDerivedExtensionIsoTor (f : S →+* A) (X : ModuleCat.{u} S) (n : ℕ) :
    (ModuleCat.restrictScalars f).obj (((ModuleCat.extendScalars f).leftDerived n).obj X) ≅
      (((CategoryTheory.Tor (ModuleCat.{u} S)) n).obj
        ((ModuleCat.restrictScalars f).obj (ModuleCat.of A A))).obj X := by
  let E := ModuleCat.extendScalars.{u,u,u} f
  let F := ModuleCat.restrictScalars.{u,u,u} f
  let P := ProjectiveResolution.of X
  let K := (E.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  refine F.mapIso (P.isoLeftDerivedObj E n) ≪≫ ?_ ≪≫
    (P.isoLeftDerivedObj ((tensoringLeft (ModuleCat.{u} S)).obj
      (F.obj (ModuleCat.of A A))) n).symm
  change F.obj (K.homology n) ≅ ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homology n
  exact ((K.sc n).mapHomologyIso F).symm

/-- The algebra-valued Hochschild Tor after restriction is native
enveloping-algebra Tor on both diagonal modules. -/
def relativeToTor (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ) :
    (ModuleCat.restrictScalars (multiplication R A)).obj (relative R A n) ≅
      relativeTor R A n :=
  restrictDerivedExtensionIsoTor (multiplication R A) (diagonal R A) n

/-- The scalar-extension comparison on an entire chain complex. -/
def extendScalarsCompOnComplex (f : S →+* A) (g : A →+* B)
    (K : ChainComplex (ModuleCat.{u} S) ℕ) :
    ((ModuleCat.extendScalars (g.comp f)).mapHomologicalComplex (ComplexShape.down ℕ)).obj K ≅
      ((ModuleCat.extendScalars g).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.down ℕ)).obj K) := by
  let e := ModuleCat.extendScalarsComp f g
  refine HomologicalComplex.Hom.isoOfComponents (fun i => e.app (K.X i)) ?_
  intro i j _
  exact (e.hom.naturality (K.d i j)).symm

/-- The canonical comparison of successive scalar extensions is natural on chain maps. -/
theorem extendScalarsCompOnComplex_naturality (f : S →+* A) (g : A →+* B)
    {K L : ChainComplex (ModuleCat.{u} S) ℕ} (v : K ⟶ L) :
    ((ModuleCat.extendScalars (g.comp f)).mapHomologicalComplex (ComplexShape.down ℕ)).map v ≫
        (extendScalarsCompOnComplex f g L).hom =
      (extendScalarsCompOnComplex f g K).hom ≫
        ((ModuleCat.extendScalars g).mapHomologicalComplex (ComplexShape.down ℕ)).map
          (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.down ℕ)).map v) := by
  ext i : 1
  exact (ModuleCat.extendScalarsComp f g).hom.naturality (v.f i)

/-- If the first ring map is flat, the derived composite extension can be
computed by extending the argument before deriving the second extension. -/
def flatExtensionComposition (f : S →+* A) (g : A →+* B) (hf : f.Flat)
    (X : ModuleCat.{u} S) (n : ℕ) :
    ((ModuleCat.extendScalars (g.comp f)).leftDerived n).obj X ≅
      ((ModuleCat.extendScalars g).leftDerived n).obj ((ModuleCat.extendScalars f).obj X) := by
  let P := ProjectiveResolution.of X
  let E := ModuleCat.extendScalars.{u,u,u} f
  let G := ModuleCat.extendScalars.{u,u,u} g
  let H := ModuleCat.extendScalars.{u,u,u} (g.comp f)
  letI : Limits.PreservesFiniteLimits E := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  letI : E.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj f)
  let P' := E.mapProjectiveResolution P
  exact P.isoLeftDerivedObj H n ≪≫
    HomologicalComplex.homologyMapIso (extendScalarsCompOnComplex f g P.complex) n ≪≫
      (P'.isoLeftDerivedObj G n).symm

/-- The flat comparison, with the composite ring homomorphism specified
by an equality to an existing ring map. -/
def flatExtensionCompositionOfCompEq (f : S →+* A) (g : A →+* B) (hf : f.Flat)
    (X : ModuleCat.{u} S) {p : S →+* B} (hp : g.comp f = p) (n : ℕ) :
    ((ModuleCat.extendScalars p).leftDerived n).obj X ≅
      ((ModuleCat.extendScalars g).leftDerived n).obj ((ModuleCat.extendScalars f).obj X) := by
  subst p
  exact flatExtensionComposition f g hf X n

@[simp]
theorem flatExtensionCompositionOfCompEq_rfl (f : S →+* A) (g : A →+* B) (hf : f.Flat)
    (X : ModuleCat.{u} S) (n : ℕ) :
    flatExtensionCompositionOfCompEq f g hf X rfl n = flatExtensionComposition f g hf X n := rfl

/-- The flat first-extension comparison is natural in the input module. -/
@[reassoc] theorem flatExtensionComposition_naturality (f : S →+* A) (g : A →+* B)
    (hf : f.Flat) (n : ℕ) {X Y : ModuleCat.{u} S} (k : X ⟶ Y) :
    ((ModuleCat.extendScalars (g.comp f)).leftDerived n).map k ≫
        (flatExtensionComposition f g hf Y n).hom =
      (flatExtensionComposition f g hf X n).hom ≫
        ((ModuleCat.extendScalars g).leftDerived n).map ((ModuleCat.extendScalars f).map k) := by
  let E := ModuleCat.extendScalars.{u,u,u} f
  let G := ModuleCat.extendScalars.{u,u,u} g
  let H := ModuleCat.extendScalars.{u,u,u} (g.comp f)
  let P := ProjectiveResolution.of X
  let Q := ProjectiveResolution.of Y
  let l := ProjectiveResolution.lift k P Q
  let _ : Limits.PreservesFiniteLimits E := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let _ : E.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj f)
  let P' := E.mapProjectiveResolution P
  let Q' := E.mapProjectiveResolution Q
  let C := E.mapHomologicalComplex (ComplexShape.down ℕ)
  let l' : P'.complex ⟶ Q'.complex := C.map l
  have hl' : l' ≫ Q'.π = P'.π ≫ (ChainComplex.single₀ _).map (E.map k) := by
    change C.map l ≫ (C.map Q.π ≫
        (HomologicalComplex.singleMapHomologicalComplex E (ComplexShape.down ℕ) 0).hom.app Y) =
      (C.map P.π ≫
        (HomologicalComplex.singleMapHomologicalComplex E (ComplexShape.down ℕ) 0).hom.app X) ≫ _
    rw [← Category.assoc, ← C.map_comp, ProjectiveResolution.lift_commutes, C.map_comp,
      Category.assoc, Category.assoc]
    congr 1
    exact (HomologicalComplex.singleMapHomologicalComplex E (ComplexShape.down ℕ) 0).hom.naturality k
  have hl₀ : l'.f 0 ≫ Q'.π.f 0 = P'.π.f 0 ≫ E.map k := by
    have w := congrArg (fun t => t.f 0) hl'
    change (l' ≫ Q'.π).f 0 = (P'.π ≫ (ChainComplex.single₀ _).map (E.map k)).f 0 at w
    simp only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] at w
    exact w
  let HH := HomologicalComplex.homologyFunctor (ModuleCat.{u} B) (ComplexShape.down ℕ) n
  let HP := H.mapHomologicalComplex (ComplexShape.down ℕ)
  let GP := G.mapHomologicalComplex (ComplexShape.down ℕ)
  let cP := extendScalarsCompOnComplex f g P.complex
  let cQ := extendScalarsCompOnComplex f g Q.complex
  change (H.leftDerived n).map k ≫
      ((Q.isoLeftDerivedObj H n).hom ≫ HH.map cQ.hom ≫ (Q'.isoLeftDerivedObj G n).inv) =
    ((P.isoLeftDerivedObj H n).hom ≫ HH.map cP.hom ≫ (P'.isoLeftDerivedObj G n).inv) ≫
      (G.leftDerived n).map (E.map k)
  have hd :
      (H.leftDerived n).map k ≫ (Q.isoLeftDerivedObj H n).hom =
        (P.isoLeftDerivedObj H n).hom ≫ HH.map (HP.map l) :=
    ProjectiveResolution.isoLeftDerivedObj_hom_naturality k P Q l
      (ProjectiveResolution.lift_commutes_zero k P Q) H n
  have hd' :
      (P'.isoLeftDerivedObj G n).inv ≫ (G.leftDerived n).map (E.map k) =
        HH.map (GP.map l') ≫ (Q'.isoLeftDerivedObj G n).inv :=
    ProjectiveResolution.isoLeftDerivedObj_inv_naturality (E.map k) P' Q' l' hl₀ G n
  have hnat : HP.map l ≫ cQ.hom = cP.hom ≫ GP.map l' :=
    extendScalarsCompOnComplex_naturality f g l
  have hmap : HH.map (HP.map l) ≫ HH.map cQ.hom =
      HH.map cP.hom ≫ HH.map (GP.map l') := by
    exact (HH.map_comp _ _).symm.trans ((congrArg HH.map hnat).trans (HH.map_comp _ _))
  let a := (P.isoLeftDerivedObj H n).hom
  let b := (Q.isoLeftDerivedObj H n).hom
  let c := HH.map cQ.hom
  let c' := HH.map cP.hom
  let d := (Q'.isoLeftDerivedObj G n).inv
  let d' := (P'.isoLeftDerivedObj G n).inv
  let u := HH.map (HP.map l)
  let u' := HH.map (GP.map l')
  let kH := (H.leftDerived n).map k
  let kG := (G.leftDerived n).map (E.map k)
  change kH ≫ (b ≫ c ≫ d) = (a ≫ c' ≫ d') ≫ kG
  calc
    _ = (kH ≫ b) ≫ (c ≫ d) := (Category.assoc kH b _).symm
    _ = (a ≫ u) ≫ (c ≫ d) := congrArg (fun m => m ≫ (c ≫ d)) hd
    _ = a ≫ ((u ≫ c) ≫ d) := (Category.assoc a u _).trans
      (congrArg (fun m => a ≫ m) (Category.assoc u c d).symm)
    _ = a ≫ ((c' ≫ u') ≫ d) := congrArg (fun m => a ≫ (m ≫ d)) hmap
    _ = a ≫ (c' ≫ (u' ≫ d)) := congrArg (fun m => a ≫ m) (Category.assoc c' u' d)
    _ = a ≫ (c' ≫ (d' ≫ kG)) := congrArg (fun m => a ≫ (c' ≫ m)) hd'.symm
    _ = (a ≫ c' ≫ d') ≫ kG :=
      (congrArg (fun m => a ≫ m) (Category.assoc c' d' kG).symm).trans
        (Category.assoc a (c' ≫ d') kG).symm

/-- The flat first-extension comparison as a natural isomorphism. -/
def flatExtensionCompositionNatIso (f : S →+* A) (g : A →+* B) (hf : f.Flat) (n : ℕ) :
    (ModuleCat.extendScalars (g.comp f)).leftDerived n ≅
      ModuleCat.extendScalars f ⋙ (ModuleCat.extendScalars g).leftDerived n :=
  NatIso.ofComponents (fun X => flatExtensionComposition f g hf X n)
    (fun k => flatExtensionComposition_naturality f g hf n k)

/-- Flat scalar extension of the result commutes with forming the left derived
extension of scalars; the comparison is induced by exactness on homology. -/
def exactExtensionAfterDerived (f : S →+* A) (g : A →+* B) (hg : g.Flat)
    (X : ModuleCat.{u} S) (n : ℕ) :
    (ModuleCat.extendScalars g).obj (((ModuleCat.extendScalars f).leftDerived n).obj X) ≅
      ((ModuleCat.extendScalars (g.comp f)).leftDerived n).obj X := by
  let E := ModuleCat.extendScalars.{u,u,u} f
  let G := ModuleCat.extendScalars.{u,u,u} g
  let H := ModuleCat.extendScalars.{u,u,u} (g.comp f)
  letI : Limits.PreservesFiniteLimits G := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hg
  let P := ProjectiveResolution.of X
  let K := (E.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  refine G.mapIso (P.isoLeftDerivedObj E n) ≪≫ ?_ ≪≫
    HomologicalComplex.homologyMapIso (extendScalarsCompOnComplex f g P.complex).symm n ≪≫
      (P.isoLeftDerivedObj H n).symm
  exact ((K.sc n).mapHomologyIso G).symm

/-- The underived extension comparison for a specified composite ring map. -/
def underivedCompOfCompEq (f : S →+* A) (g : A →+* B) {h : S →+* B} (hh : g.comp f = h) :
    ModuleCat.extendScalars.{u,u,u} h ≅ ModuleCat.extendScalars f ⋙ ModuleCat.extendScalars g := by
  subst h
  exact ModuleCat.extendScalarsComp f g

set_option backward.isDefEq.respectTransparency false in
/-- The underived comparison sends a unit pure tensor to iterated unit tensors. -/
theorem underivedCompOfCompEq_one (f : S →+* A) (g : A →+* B) {h : S →+* B}
    (hh : g.comp f = h) (X : ModuleCat.{u} S) (x : X) :
    (underivedCompOfCompEq f g hh).hom.app X ((1 : B) ⊗ₜ[S,h] x) =
      (1 : B) ⊗ₜ[A,g] ((1 : A) ⊗ₜ[S,f] x) := by
  subst h
  exact ModuleCat.extendScalarsComp_hom_app_one_tmul f g X x

set_option backward.isDefEq.respectTransparency false in
/-- The inverse composition comparison multiplies the outer scalars of an iterated tensor. -/
theorem underivedCompOfCompEq_inv_tmul (f : S →+* A) (g : A →+* B) {h : S →+* B}
    (e : g.comp f = h) (M : ModuleCat.{u} S) (t : B) (s : A) (m : M) :
    (underivedCompOfCompEq f g e).inv.app M (t ⊗ₜ[A,g] (s ⊗ₜ[S,f] m)) =
      (t * g s) ⊗ₜ[S,h] m := by
  let J := (underivedCompOfCompEq f g e).app M
  apply (ModuleCat.mono_iff_injective J.hom).mp (inferInstance : Mono J.hom)
  have lin : (t * g s) ⊗ₜ[S,h] m =
      (t * g s) • ((1 : B) ⊗ₜ[S,h] m :
        (ModuleCat.extendScalars h).obj M) := by
    rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
  have tmulBalance :
      (t ⊗ₜ[A,g] (s ⊗ₜ[S,f] m) :
        (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M)) =
        (t * g s) • ((1 : B) ⊗ₜ[A,g] ((1 : A) ⊗ₜ[S,f] m) :
          (ModuleCat.extendScalars g).obj ((ModuleCat.extendScalars f).obj M)) := by
    let V := (ModuleCat.extendScalars f).obj M
    let v : V := (1 : A) ⊗ₜ[S,f] m
    have hv : s • v = s ⊗ₜ[S,f] m :=
      (ModuleCat.ExtendScalars.smul_tmul (M := M) f s 1 m).trans
        (congrArg (fun x : A => x ⊗ₜ[S,f] m) (mul_one s))
    let T' := (ModuleCat.restrictScalars g).obj (ModuleCat.of B B)
    have bal : (t ⊗ₜ[A,g] (s • v) : (ModuleCat.extendScalars g).obj V) =
        (g s * t) ⊗ₜ[A,g] v := by
      have e := TensorProduct.smul_tmul (R := A) (M := T') (N := V) s
        (show T' from t) v
      exact e.symm
    calc
      _ = t ⊗ₜ[A,g] (s • v) := congrArg (fun x : V => t ⊗ₜ[A,g] x) hv.symm
      _ = (g s * t) ⊗ₜ[A,g] v := bal
      _ = (t * g s) ⊗ₜ[A,g] v :=
        congrArg (fun x : B => x ⊗ₜ[A,g] v) (mul_comm (g s) t)
      _ = _ := ((ModuleCat.ExtendScalars.smul_tmul (M := V) g (t * g s) 1 v).trans
        (congrArg (fun x : B => x ⊗ₜ[A,g] v) (mul_one (t * g s)))).symm
  have unit : J.hom ((1 : B) ⊗ₜ[S,h] m) =
      (1 : B) ⊗ₜ[A,g] ((1 : A) ⊗ₜ[S,f] m) :=
    underivedCompOfCompEq_one f g e M m
  change J.hom (J.inv _) = J.hom _
  calc
    _ = _ := congrArg
      (fun j : (ModuleCat.extendScalars f ⋙ ModuleCat.extendScalars g).obj M ⟶
          (ModuleCat.extendScalars f ⋙ ModuleCat.extendScalars g).obj M =>
        j (t ⊗ₜ[A,g] (s ⊗ₜ[S,f] m))) J.inv_hom_id
    _ = _ := by
      rw [lin, map_smul, unit]
      exact tmulBalance


end ChangeOfRings

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
