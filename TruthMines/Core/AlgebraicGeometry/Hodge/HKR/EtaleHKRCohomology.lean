module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CanonicalAffineHKR
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.EtaleBaseChange
public import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# Étale pullback on affine Hochschild cohomology

This constructs the native self-Ext pullback before any HKR comparison:
flat extension to the new ground envelope followed by the projection onto
the actual étale diagonal summand. The cut is unital and preserves Yoneda
composition. The diagonal ideal exact sequence identifies its degree-one
action with étale Kähler-dual base change. Taking ordered products then
gives the cohomological HKR base-change isomorphism in every degree.

Compare Weibel–Geller, Theorem 0.1, for the existing Tor comparison, and
Calaque–Rossi–Van den Bergh, Proposition 5.5 and Theorems 5.6 and 7.3, for
the characteristic-zero calculus functoriality in their Lie-algebroid model.
This module uses the ordinary affine Ext model over arbitrary commutative
base, not the global or Todd-corrected statements.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.EtaleHKR

section ScalarProjector

variable {k C : Type*} [CommRing k] [Category C] [Abelian C] [Linear k C] [HasExt C]
  {X Y : C} (i : Y ⟶ X) (p : X ⟶ Y)

private def cutExt {n : ℕ} (x : Ext X X n) : Ext Y Y n :=
  ((Ext.mk₀ i).comp x (zero_add n)).comp (Ext.mk₀ p) (add_zero n)

private theorem scalarExt_central {n : ℕ} (x : Ext X X n) (s : k) :
    (Ext.mk₀ (s • 𝟙 X)).comp x (zero_add n) =
      x.comp (Ext.mk₀ (s • 𝟙 X)) (add_zero n) := by
  rw [← Ext.smul_eq_comp_mk₀, Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]

private theorem cutExt_intertwines {n : ℕ} (x : Ext X X n) (s : k)
    (hi : i ≫ p = 𝟙 Y) (hproj : p ≫ i = s • 𝟙 X) :
    (Ext.mk₀ p).comp (cutExt i p x) (zero_add n) =
      x.comp (Ext.mk₀ p) (add_zero n) := by
  calc
    _ = ((Ext.mk₀ (p ≫ i)).comp x (zero_add n)).comp (Ext.mk₀ p) (add_zero n) := by
      rw [cutExt, ← Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega),
        ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    _ = (x.comp (Ext.mk₀ (p ≫ i)) (add_zero n)).comp (Ext.mk₀ p) (add_zero n) := by
      rw [hproj, scalarExt_central]
    _ = _ := by
      rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Category.assoc, hi, Category.comp_id]

private theorem cutExt_multiplicative {n m : ℕ} (x : Ext X X n) (y : Ext X X m) (s : k)
    (hi : i ≫ p = 𝟙 Y) (hproj : p ≫ i = s • 𝟙 X) :
    (cutExt i p x).comp (cutExt i p y) rfl = cutExt i p (x.comp y rfl) := by
  calc
    _ = ((Ext.mk₀ i).comp x (zero_add n)).comp
        ((Ext.mk₀ p).comp (cutExt i p y) (zero_add m)) rfl := by
      rw [cutExt, Ext.comp_assoc_of_second_deg_zero]
    _ = ((Ext.mk₀ i).comp x (zero_add n)).comp (y.comp (Ext.mk₀ p) (add_zero m)) rfl := by
      rw [cutExt_intertwines i p y s hi hproj]
    _ = (Ext.mk₀ i).comp ((x.comp y rfl).comp (Ext.mk₀ p) (add_zero (n + m))) (zero_add (n + m)) := by
      rw [Ext.comp_assoc (Ext.mk₀ i) x (y.comp (Ext.mk₀ p) (add_zero m)) (zero_add n) rfl (by omega),
        Ext.comp_assoc x y (Ext.mk₀ p) rfl (add_zero m) (by omega)]
    _ = _ := (Ext.comp_assoc (Ext.mk₀ i) (x.comp y rfl) (Ext.mk₀ p)
      (zero_add (n + m)) (add_zero (n + m)) (by omega)).symm

private theorem cutExt_unit (hi : i ≫ p = 𝟙 Y) :
    cutExt i p (Ext.mk₀ (𝟙 X)) = Ext.mk₀ (𝟙 Y) := by
  rw [cutExt, Ext.comp_mk₀_id, Ext.mk₀_comp_mk₀, hi]

end ScalarProjector

section RestrictedDiagonalSection

universe u
variable {S D B : Type u} [CommRing S] [CommRing D] [CommRing B]
  (q : S →+* D) (p : D →+* B) (hp : Function.Surjective p) (e : D)
  (he : p e = 1) (hk : ∀ x, p x = 0 → x * e = 0)

private abbrev resRing (f : S →+* D) := (ModuleCat.restrictScalars f).obj (ModuleCat.of D D)

include hk in
private theorem same_image_mul (x y : D) (hxy : p x = p y) : x * e = y * e := by
  have h := hk (x - y) (by rw [map_sub, hxy, sub_self])
  exact sub_eq_zero.mp ((sub_mul x y e).symm.trans h)

private def restrictedProjection : resRing q ⟶ resRing (p.comp q) :=
  ModuleCat.ofHom (X := resRing q) (Y := resRing (p.comp q))
    { toFun := p
      map_add' := map_add _
      map_smul' := fun a x => map_mul p (q a) x }

set_option backward.isDefEq.respectTransparency false in
private def restrictedSection : resRing (p.comp q) ⟶ resRing q := by
  let u (x : B) : D := (hp x).choose
  have hu (x : B) : p (u x) = x := (hp x).choose_spec
  refine ModuleCat.ofHom (X := resRing (p.comp q)) (Y := resRing q) ?_
  exact
    { toFun := fun x => u x * e
      map_add' := fun x y => by
        change u (x + y) * e = u x * e + u y * e
        rw [← add_mul]
        exact same_image_mul p e hk _ _ (by rw [hu, map_add, hu, hu])
      map_smul' := fun a x => by
        change u (p (q a) * (show B from x)) * e = q a * (u x * e)
        rw [← mul_assoc]
        exact same_image_mul p e hk _ _ (by rw [hu, map_mul, hu]) }

set_option backward.isDefEq.respectTransparency false in
include he in
private theorem section_projection :
    restrictedSection q p hp e hk ≫ restrictedProjection q p = 𝟙 _ := by
  ext x
  change p ((hp x).choose * e) = x
  rw [map_mul, (hp x).choose_spec, he, mul_one]

set_option backward.isDefEq.respectTransparency false in
private theorem projection_section (t : S) (ht : q t = e) :
    restrictedProjection q p ≫ restrictedSection q p hp e hk =
      t • 𝟙 (resRing q) := by
  ext x
  change (hp (p x)).choose * e = q t * (show D from x)
  rw [ht, mul_comm e x]
  exact same_image_mul p e hk _ _ (hp (p x)).choose_spec

end RestrictedDiagonalSection

section ConnectingProjection

variable {C : Type*} [Category C] [Abelian C] [HasExt C]
  {S T : ShortComplex C}

private theorem cutExt_connecting (hs : S.ShortExact) (ht : T.ShortExact) (e : S ⟶ T)
    (i : T.X₃ ⟶ S.X₃) (hi : i ≫ e.τ₃ = 𝟙 T.X₃) (φ : S.X₁ ⟶ S.X₃) (ψ : T.X₁ ⟶ T.X₃)
    (hφ : φ ≫ e.τ₃ = e.τ₁ ≫ ψ) :
    cutExt i e.τ₃ (hs.extClass.comp (Ext.mk₀ φ) (add_zero 1)) =
      ht.extClass.comp (Ext.mk₀ ψ) (add_zero 1) := by
  have h : (hs.extClass.comp (Ext.mk₀ φ) (add_zero 1)).comp (Ext.mk₀ e.τ₃) (add_zero 1) =
      (Ext.mk₀ e.τ₃).comp (ht.extClass.comp (Ext.mk₀ ψ) (add_zero 1)) (zero_add 1) := by
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hφ,
      ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, hs.extClass_naturality ht e]
    exact Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) (by omega)
  rw [cutExt, Ext.comp_assoc _ _ _ (zero_add 1) (add_zero 1) (by omega), h,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hi, Ext.mk₀_id_comp]

end ConnectingProjection

section ActualEtaleProjector

open CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings ModuleCat.Algebra

universe u
variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.Etale A B]

/-- The ring map of the ground envelopes. -/
abbrev etaleEnvelopeMap := (envelopeMap R A B).toRingHom
/-- Extend modules along the ring map of the ground envelopes. -/
abbrev etaleEnvelopeExtension := ModuleCat.extendScalars.{u, u, u} (etaleEnvelopeMap R A B)

private def chooseProjector : Envelope R B :=
  (exists_liftedEtaleDiagonal R A B).choose

private theorem projectorIdempotent :
    IsIdempotentElem (balance R A B (chooseProjector R A B)) :=
  (exists_liftedEtaleDiagonal R A B).choose_spec.1

private theorem projectorAway :
    letI : Algebra (Envelope A B) B := (multiplication A B).toAlgebra
    IsLocalization.Away (balance R A B (chooseProjector R A B)) B :=
  (exists_liftedEtaleDiagonal R A B).choose_spec.2

private theorem projectorMultiplication :
    multiplication A B (balance R A B (chooseProjector R A B)) = 1 := by
  have hu := liftedEtaleDiagonalUnit R A B _ (projectorAway R A B)
  rw [← multiplication_balance R A B] at hu
  apply (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp
  exact (projectorIdempotent R A B).map (multiplication A B)

private theorem projectorKills (x : Envelope A B) (hx : multiplication A B x = 0) :
    x * balance R A B (chooseProjector R A B) = 0 := by
  let e := balance R A B (chooseProjector R A B)
  let : Algebra (Envelope A B) B := (multiplication A B).toAlgebra
  let : IsLocalization.Away e B := projectorAway R A B
  have hx' : algebraMap (Envelope A B) B x = 0 := hx
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers e) B x).mp hx'
  cases n with
  | zero =>
    change e ^ 0 * x = 0 at hn
    rw [pow_zero, one_mul] at hn
    rw [hn, zero_mul]
  | succ n =>
    change e ^ (n + 1) * x = 0 at hn
    rw [(projectorIdempotent R A B).pow_succ_eq n, mul_comm] at hn
    exact hn

private def diagResIso :
    diagonal R B ≅ resRing ((multiplication A B).comp (balance R A B).toRingHom) := by
  let q := (balance R A B).toRingHom
  let p := multiplication A B
  have heq : multiplication R B = p.comp q := RingHom.ext (fun z => (multiplication_balance R A B z).symm)
  exact ModuleCat.restrictScalarsComp'App q p (multiplication R B) heq _ ≪≫
    (ModuleCat.restrictScalarsComp'App q p (p.comp q) rfl _).symm

private def balancedSection : diagonal R B ⟶ balancedModule R A B :=
  (diagResIso R A B).hom ≫ restrictedSection (balance R A B).toRingHom (multiplication A B)
    (multiplication_surjective A B) (balance R A B (chooseProjector R A B))
    (projectorKills R A B)

omit [Algebra.Etale A B] in
private theorem balancedMultiplication_eq :
    balancedMultiplication R A B =
      restrictedProjection (balance R A B).toRingHom (multiplication A B) ≫
        (diagResIso R A B).inv := by
  ext x
  rfl

private theorem split_balancedMultiplication :
    balancedSection R A B ≫ balancedMultiplication R A B = 𝟙 _ := by
  let e := diagResIso R A B
  let i := restrictedSection (balance R A B).toRingHom (multiplication A B)
    (multiplication_surjective A B) (balance R A B (chooseProjector R A B))
    (projectorKills R A B)
  let p := restrictedProjection (balance R A B).toRingHom (multiplication A B)
  have h : i ≫ p = 𝟙 _ :=
    section_projection _ _ _ _ (projectorMultiplication R A B) (projectorKills R A B)
  rw [balancedMultiplication_eq]
  change (e.hom ≫ i) ≫ (p ≫ e.inv) = 𝟙 _
  calc
    _ = e.hom ≫ (i ≫ p) ≫ e.inv := by simp only [Category.assoc]
    _ = _ := by rw [h, Category.id_comp, Iso.hom_inv_id]

private theorem balancedMultiplication_split :
    balancedMultiplication R A B ≫ balancedSection R A B =
      chooseProjector R A B • 𝟙 _ := by
  let e := diagResIso R A B
  let i := restrictedSection (balance R A B).toRingHom (multiplication A B)
    (multiplication_surjective A B) (balance R A B (chooseProjector R A B))
    (projectorKills R A B)
  let p := restrictedProjection (balance R A B).toRingHom (multiplication A B)
  rw [balancedMultiplication_eq, balancedSection]
  change (p ≫ e.inv) ≫ (e.hom ≫ i) = _
  calc
    _ = p ≫ i := by simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := projection_section _ _ _ _ (projectorKills R A B) _ rfl

/-- Project the extended diagonal onto the new diagonal via balanced multiplication. -/
def extendedDiagonalProjection : (etaleEnvelopeExtension R A B).obj (diagonal R A) ⟶ diagonal R B :=
  (extendDiagonalIso R A B).hom ≫ balancedMultiplication R A B

omit [Algebra.Etale A B] in
/-- The native projection uses the same balanced multiplication as the Tor base-change map. -/
theorem extendedDiagonalProjection_eq :
    extendedDiagonalProjection R A B = (extendDiagonalIso R A B).hom ≫ balancedMultiplication R A B := rfl

private def extendedDiagonalSection : diagonal R B ⟶ (etaleEnvelopeExtension R A B).obj (diagonal R A) :=
  balancedSection R A B ≫ (extendDiagonalIso R A B).inv

private theorem extendedDiagonalSection_extendedDiagonalProjection : extendedDiagonalSection R A B ≫ extendedDiagonalProjection R A B = 𝟙 _ := by
  simp [extendedDiagonalProjection, extendedDiagonalSection, Category.assoc, split_balancedMultiplication]

private theorem extendedDiagonalProjection_extendedDiagonalSection :
    extendedDiagonalProjection R A B ≫ extendedDiagonalSection R A B = chooseProjector R A B • 𝟙 _ := by
  simp only [extendedDiagonalProjection, extendedDiagonalSection, Category.assoc]
  rw [← Category.assoc (balancedMultiplication R A B), balancedMultiplication_split]
  simp [Linear.comp_smul, Linear.smul_comp]

local instance flatFirst : PreservesFiniteLimits (etaleEnvelopeExtension R A B) :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (envelopeMap_flat R A B)

/-- Pull back a native diagonal self-Ext class by flat extension and the étale cut. -/
@[no_expose] def etaleCohomologyPullback {n : ℕ} (x : relativeCohomology R A (ModuleCat.of A A) n) :
    relativeCohomology R B (ModuleCat.of B B) n :=
  cutExt (extendedDiagonalSection R A B) (extendedDiagonalProjection R A B) (x.mapExactFunctor (etaleEnvelopeExtension R A B))

/-- Flat extension of the class intertwines the canonical diagonal projection
with the pulled-back class. -/
theorem etaleCohomologyPullback_intertwines {n : ℕ} (x : relativeCohomology R A (ModuleCat.of A A) n) :
    (Ext.mk₀ (extendedDiagonalProjection R A B)).comp (etaleCohomologyPullback R A B x) (zero_add n) =
      (x.mapExactFunctor (etaleEnvelopeExtension R A B)).comp (Ext.mk₀ (extendedDiagonalProjection R A B)) (add_zero n) :=
  cutExt_intertwines _ _ _ (chooseProjector R A B) (extendedDiagonalSection_extendedDiagonalProjection R A B) (extendedDiagonalProjection_extendedDiagonalSection R A B)

set_option backward.isDefEq.respectTransparency false in
/-- Intertwining the canonical projection characterizes the étale pullback;
it is independent of the chosen lift of the balanced idempotent. -/
theorem etaleCohomologyPullback_unique {n : ℕ}
    (x : relativeCohomology R A (ModuleCat.of A A) n)
    (y : relativeCohomology R B (ModuleCat.of B B) n)
    (hy : (Ext.mk₀ (extendedDiagonalProjection R A B)).comp y (zero_add n) =
      (x.mapExactFunctor (etaleEnvelopeExtension R A B)).comp
        (Ext.mk₀ (extendedDiagonalProjection R A B)) (add_zero n)) :
    y = etaleCohomologyPullback R A B x := by
  let p := extendedDiagonalProjection R A B
  let i := extendedDiagonalSection R A B
  have hi : i ≫ p = 𝟙 _ := extendedDiagonalSection_extendedDiagonalProjection R A B
  have hyp : (Ext.mk₀ p).comp y (zero_add n) =
      (Ext.mk₀ p).comp (etaleCohomologyPullback R A B x) (zero_add n) :=
    hy.trans (etaleCohomologyPullback_intertwines R A B x).symm
  have cancel (z : relativeCohomology R B (ModuleCat.of B B) n) :
      (Ext.mk₀ i).comp ((Ext.mk₀ p).comp z (zero_add n)) (zero_add n) = z := by
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hi, Ext.mk₀_id_comp]
  exact (cancel y).symm.trans ((congrArg (fun z => (Ext.mk₀ i).comp z (zero_add n)) hyp).trans
    (cancel (etaleCohomologyPullback R A B x)))

/-- The native étale pullback preserves Yoneda composition in all degrees. -/
theorem etaleCohomologyPullback_mul_degree {n m k : ℕ}
    (x : relativeCohomology R A (ModuleCat.of A A) n)
    (y : relativeCohomology R A (ModuleCat.of A A) m) (h : n + m = k) :
    (etaleCohomologyPullback R A B x).comp (etaleCohomologyPullback R A B y) h =
      etaleCohomologyPullback R A B (x.comp y h) := by
  subst k
  rw [etaleCohomologyPullback, etaleCohomologyPullback, etaleCohomologyPullback, Ext.mapExactFunctor_comp,
    cutExt_multiplicative _ _ _ _ (chooseProjector R A B) (extendedDiagonalSection_extendedDiagonalProjection R A B) (extendedDiagonalProjection_extendedDiagonalSection R A B)]

/-- The class of the identity on the diagonal is preserved by étale pullback. -/
theorem etaleCohomologyPullback_unit :
    etaleCohomologyPullback R A B (Ext.mk₀ (𝟙 (diagonal R A))) = Ext.mk₀ (𝟙 (diagonal R B)) := by
  rw [etaleCohomologyPullback, Ext.mapExactFunctor_mk₀, (etaleEnvelopeExtension R A B).map_id,
    cutExt_unit _ _ (extendedDiagonalSection_extendedDiagonalProjection R A B)]

open DiagonalDegreeOne

private def idealRestrict : (diagonalSES R A).X₁ ⟶
    (ModuleCat.restrictScalars (etaleEnvelopeMap R A B)).obj (diagonalSES R B).X₁ :=
  ModuleCat.ofHom (X := (diagonalSES R A).X₁)
    (Y := (ModuleCat.restrictScalars (etaleEnvelopeMap R A B)).obj (diagonalSES R B).X₁)
    { toFun := fun x => ⟨etaleEnvelopeMap R A B x.1, by
        change multiplication R B (etaleEnvelopeMap R A B x.1) = 0
        rw [show multiplication R B (etaleEnvelopeMap R A B x.1) = algebraMap A B (multiplication R A x.1) from
          DFunLike.congr_fun (multiplication_comp_envelopeMap R A B) x.1]
        rw [show multiplication R A x.1 = 0 from x.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add (etaleEnvelopeMap R A B) x.1 y.1)
      map_smul' := fun s x => Subtype.ext (map_mul (etaleEnvelopeMap R A B) s x.1) }

private def qIdeal : (etaleEnvelopeExtension R A B).obj (diagonalSES R A).X₁ ⟶ (diagonalSES R B).X₁ :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars (etaleEnvelopeMap R A B) (idealRestrict R A B)

private def qMiddle : (etaleEnvelopeExtension R A B).obj (diagonalSES R A).X₂ ⟶ (diagonalSES R B).X₂ :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars (etaleEnvelopeMap R A B) (quotientHom (etaleEnvelopeMap R A B))

omit [Algebra.Etale A B] in
private theorem qIdeal_one (x : (diagonalSES R A).X₁) :
    qIdeal R A B ((1 : Envelope R B) ⊗ₜ[Envelope R A, (etaleEnvelopeMap R A B)] x) =
      idealRestrict R A B x := by
  have H := (ModuleCat.ExtendRestrictScalarsAdj.homEquiv (etaleEnvelopeMap R A B)).apply_symm_apply (idealRestrict R A B)
  exact congrArg (fun g : (diagonalSES R A).X₁ ⟶
    (ModuleCat.restrictScalars (etaleEnvelopeMap R A B)).obj (diagonalSES R B).X₁ => g x) H

omit [Algebra.Etale A B] in
private theorem qMiddle_one (x : (diagonalSES R A).X₂) :
    qMiddle R A B ((1 : Envelope R B) ⊗ₜ[Envelope R A, (etaleEnvelopeMap R A B)] x) =
      etaleEnvelopeMap R A B x := by
  have H := (ModuleCat.ExtendRestrictScalarsAdj.homEquiv (etaleEnvelopeMap R A B)).apply_symm_apply
    (quotientHom (etaleEnvelopeMap R A B))
  exact congrArg (fun g : (diagonalSES R A).X₂ ⟶
    (ModuleCat.restrictScalars (etaleEnvelopeMap R A B)).obj (diagonalSES R B).X₂ => g x) H

set_option backward.isDefEq.respectTransparency false in
omit [Algebra.Etale A B] in
/-- On a unit pure tensor, the diagonal projection is the algebra homomorphism. -/
theorem extendedDiagonalProjection_one (a : diagonal R A) :
    extendedDiagonalProjection R A B ((1 : Envelope R B) ⊗ₜ[Envelope R A, (etaleEnvelopeMap R A B)] a) =
      algebraMap A B (show A from a) := by
  change balancedMultiplication R A B ((extendDiagonalIso R A B).hom
    ((1 : Envelope R B) ⊗ₜ[Envelope R A, (etaleEnvelopeMap R A B)] a)) = _
  have H := balancedMultiplication_extendDiagonalIso_tmul R A B (1 : Envelope R B) (show A from a)
  simpa only [map_one, one_mul] using H

set_option backward.isDefEq.respectTransparency false in
private def qSES : (diagonalSES R A).map (etaleEnvelopeExtension R A B) ⟶ diagonalSES R B where
  τ₁ := qIdeal R A B
  τ₂ := qMiddle R A B
  τ₃ := extendedDiagonalProjection R A B
  comm₁₂ := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change (diagonalSES R B).f (qIdeal R A B _) =
      qMiddle R A B ((1 : Envelope R B) ⊗ₜ[Envelope R A, (etaleEnvelopeMap R A B)] ((diagonalSES R A).f x))
    rw [qIdeal_one, qMiddle_one]
    rfl
  comm₂₃ := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change (diagonalSES R B).g (qMiddle R A B _) =
      extendedDiagonalProjection R A B ((1 : Envelope R B) ⊗ₜ[Envelope R A, (etaleEnvelopeMap R A B)] ((diagonalSES R A).g x))
    rw [qMiddle_one, extendedDiagonalProjection_one]
    exact DFunLike.congr_fun (multiplication_comp_envelopeMap R A B) x

private abbrev kaehlerBC :
    IsBaseChange B (KaehlerDifferential.map R R A B) :=
  KaehlerDifferential.isBaseChange_of_formallyEtale R A B

/-- Canonical pullback on Kähler covectors along an étale map. -/
@[no_expose] def etaleKaehlerDualPullback : Module.Dual A Ω[A⁄R] →ₗ[A] Module.Dual B Ω[B⁄R] :=
  (kaehlerBC R A B).toDual

/-- Evaluate a pulled-back Kähler covector on a form from the source. -/
theorem etaleKaehlerDualPullback_on_map (l : Module.Dual A Ω[A⁄R]) (v : Ω[A⁄R]) :
    etaleKaehlerDualPullback R A B l (KaehlerDifferential.map R R A B v) =
      algebraMap A B (l v) := by
  unfold etaleKaehlerDualPullback
  exact (kaehlerBC R A B).toDual_comp_apply l v

set_option backward.isDefEq.respectTransparency false in
omit [Algebra.Etale A B] in
private theorem fromIdeal_comparison (x : KaehlerDifferential.ideal R A) :
    KaehlerDifferential.fromIdeal R B (idealRestrict R A B x) =
      KaehlerDifferential.map R R A B (KaehlerDifferential.fromIdeal R A x) := by
  let S := Envelope R A
  let W := Set.range (fun a : A => (1 : A) ⊗ₜ[R] a - a ⊗ₜ[R] (1 : A))
  have eqI : Submodule.span S W = (KaehlerDifferential.ideal R A) :=
    KaehlerDifferential.span_range_eq_ideal R A
  let xI (s : S) (hs : s ∈ Submodule.span S W) : KaehlerDifferential.ideal R A :=
    ⟨s, eqI ▸ hs⟩
  have h (s : S) (hs : s ∈ Submodule.span S W) :
      KaehlerDifferential.fromIdeal R B (idealRestrict R A B (xI s hs)) =
        KaehlerDifferential.map R R A B (KaehlerDifferential.fromIdeal R A (xI s hs)) := by
    refine Submodule.span_induction (p := fun s hs =>
      KaehlerDifferential.fromIdeal R B (idealRestrict R A B (xI s hs)) =
        KaehlerDifferential.map R R A B (KaehlerDifferential.fromIdeal R A (xI s hs)))
      ?_ ?_ ?_ ?_ hs
    · rintro _ ⟨a, rfl⟩
      have heta :
          idealRestrict R A B
              (xI (1 ⊗ₜ[R] a - a ⊗ₜ[R] 1) (Submodule.subset_span (Set.mem_range_self a))) =
            (⟨1 ⊗ₜ[R] algebraMap A B a - algebraMap A B a ⊗ₜ[R] 1,
              KaehlerDifferential.one_smul_sub_smul_one_mem_ideal R (algebraMap A B a)⟩ :
                KaehlerDifferential.ideal R B) := by
        apply Subtype.ext
        change etaleEnvelopeMap R A B (1 ⊗ₜ[R] a - a ⊗ₜ[R] 1) =
          1 ⊗ₜ[R] algebraMap A B a - algebraMap A B a ⊗ₜ[R] 1
        simp [etaleEnvelopeMap, envelopeMap]
      rw [heta]
      change KaehlerDifferential.D R B (algebraMap A B a) =
        KaehlerDifferential.map R R A B (KaehlerDifferential.D R A a)
      exact (KaehlerDifferential.map_D R R A B a).symm
    · change KaehlerDifferential.fromIdeal R B (idealRestrict R A B 0) =
        KaehlerDifferential.map R R A B (KaehlerDifferential.fromIdeal R A 0)
      rw [(idealRestrict R A B).hom.map_zero, map_zero, map_zero, map_zero]
    · intro a b ha hb eₐ e_b
      change KaehlerDifferential.fromIdeal R B
          (idealRestrict R A B (xI a ha + xI b hb)) =
        KaehlerDifferential.map R R A B (KaehlerDifferential.fromIdeal R A (xI a ha + xI b hb))
      rw [(idealRestrict R A B).hom.map_add, map_add, map_add, map_add, eₐ, e_b]
    · intro r a ha ea
      change KaehlerDifferential.fromIdeal R B (idealRestrict R A B (r • xI a ha)) =
        KaehlerDifferential.map R R A B (KaehlerDifferential.fromIdeal R A (r • xI a ha))
      rw [show idealRestrict R A B (r • xI a ha) = (etaleEnvelopeMap R A B r) • idealRestrict R A B (xI a ha) from
        (idealRestrict R A B).hom.map_smul r (xI a ha)]
      rw [(KaehlerDifferential.fromIdeal R B).map_smul, (KaehlerDifferential.fromIdeal R A).map_smul,
        envelope_smul_kaehler R B, envelope_smul_kaehler R A,
        (KaehlerDifferential.map R R A B).map_smul, ea]
      rw [show multiplication R B (etaleEnvelopeMap R A B r) = algebraMap A B (multiplication R A r) from
        DFunLike.congr_fun (multiplication_comp_envelopeMap R A B) r, IsScalarTower.algebraMap_smul]
  exact h x.1 (eqI.symm ▸ x.2)

set_option backward.isDefEq.respectTransparency false in
private theorem qSES_ideal_square (a : Module.Dual A Ω[A⁄R]) :
    (etaleEnvelopeExtension R A B).map (intoIdealHom R A (ModuleCat.of A A) a) ≫ (qSES R A B).τ₃ =
      (qSES R A B).τ₁ ≫ intoIdealHom R B (ModuleCat.of B B) (etaleKaehlerDualPullback R A B a) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change extendedDiagonalProjection R A B ((1 : Envelope R B) ⊗ₜ[Envelope R A, (etaleEnvelopeMap R A B)]
      ((intoIdealHom R A (ModuleCat.of A A) a) x)) =
    intoIdealHom R B (ModuleCat.of B B) (etaleKaehlerDualPullback R A B a) (qIdeal R A B
      ((1 : Envelope R B) ⊗ₜ[Envelope R A, (etaleEnvelopeMap R A B)] x))
  rw [extendedDiagonalProjection_one, qIdeal_one]
  change algebraMap A B (a (KaehlerDifferential.fromIdeal R A x)) =
    etaleKaehlerDualPullback R A B a (KaehlerDifferential.fromIdeal R B (idealRestrict R A B x))
  rw [fromIdeal_comparison R A B]
  exact (etaleKaehlerDualPullback_on_map R A B a _).symm

private theorem etaleCohomologyPullback_conormal (a : Module.Dual A Ω[A⁄R]) :
    etaleCohomologyPullback R A B (conormalExtOne R A (ModuleCat.of A A) a) =
      conormalExtOne R B (ModuleCat.of B B) (etaleKaehlerDualPullback R A B a) := by
  change cutExt (extendedDiagonalSection R A B) (extendedDiagonalProjection R A B) (((diagonalSES_exact R A).extClass.comp
    (Ext.mk₀ (intoIdealHom R A (ModuleCat.of A A) a)) (add_zero 1)).mapExactFunctor (etaleEnvelopeExtension R A B)) = _
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_mk₀]
  exact cutExt_connecting ((diagonalSES_exact R A).map_of_exact (etaleEnvelopeExtension R A B))
    (diagonalSES_exact R B) (qSES R A B) (extendedDiagonalSection R A B) (extendedDiagonalSection_extendedDiagonalProjection R A B)
    _ _ (qSES_ideal_square R A B a)

private def kaehlerDualBaseChange [Algebra.Smooth R A] :
    B ⊗[A] Module.Dual A Ω[A⁄R] ≃ₗ[B] Module.Dual B Ω[B⁄R] := by
  let M := Ω[A⁄R]
  let N := Ω[B⁄R]
  let j := KaehlerDifferential.map R R A B
  let h := kaehlerBC R A B
  let e₀ := TensorProduct.comm A B (Module.Dual A M)
  let e₁ := dualTensorHomEquiv A M B
  let e₂ := (LinearMap.liftBaseChangeEquiv B (R := A) (M := M) (N := B)).restrictScalars A
  let e₃ := (LinearEquiv.congrLeft B B h.equiv).restrictScalars A
  let e : B ⊗[A] Module.Dual A M ≃ₗ[A] Module.Dual B N :=
    e₀.trans (e₁.trans (e₂.trans e₃))
  let g := (etaleKaehlerDualPullback R A B).liftBaseChange B
  have hg : g.restrictScalars A = e.toLinearMap := by
    apply TensorProduct.ext'
    intro b l
    apply h.algHom_ext
    intro v
    have he : h.equiv.symm (j v) = (1 : B) ⊗ₜ[A] v := by
      exact h.equiv_symm_apply v
    change (g (b ⊗ₜ[A] l)) (j v) =
      ((LinearMap.liftBaseChangeEquiv B (R := A)) (dualTensorHomEquiv A M B (l ⊗ₜ[A] b))) (h.equiv.symm (j v))
    rw [he, LinearMap.liftBaseChange_one_tmul, dualTensorHomEquiv_tmul]
    have hdual : etaleKaehlerDualPullback R A B l (j v) = algebraMap A B (l v) :=
      etaleKaehlerDualPullback_on_map R A B l v
    simp [g, hdual, Algebra.smul_def, mul_comm]
  refine LinearEquiv.ofBijective g ?_
  change Function.Bijective (g.restrictScalars A)
  rw [hg]
  exact e.bijective

private theorem kaehlerDualBaseChange_tmul [Algebra.Smooth R A]
    (b : B) (l : Module.Dual A Ω[A⁄R]) :
    kaehlerDualBaseChange R A B (b ⊗ₜ[A] l) = b • etaleKaehlerDualPullback R A B l :=
  LinearMap.liftBaseChange_tmul B (etaleKaehlerDualPullback R A B) b l

/-- True exterior base change of the Kähler differentials for an étale map. -/
def etaleFormsBaseChange (n : ℕ) :
    B ⊗[A] (⋀[A]^n Ω[A⁄R]) ≃ₗ[B] (⋀[B]^n Ω[B⁄R]) :=
  (exteriorBaseChange A B Ω[A⁄R] n).trans
    (exteriorGeneratorEquiv (A := B) (KaehlerDifferential.isBaseChange_of_formallyEtale R A B).equiv n)

/-- True exterior base change of the finite projective Kähler dual. -/
@[no_expose] def etalePolyvectorsBaseChange [Algebra.Smooth R A] (n : ℕ) :
    B ⊗[A] (⋀[A]^n (Module.Dual A Ω[A⁄R])) ≃ₗ[B] (⋀[B]^n (Module.Dual B Ω[B⁄R])) :=
  (exteriorBaseChange A B (Module.Dual A Ω[A⁄R]) n).trans
    (exteriorGeneratorEquiv (A := B) (kaehlerDualBaseChange R A B) n)

/-- On a wedge of covectors, base change acts by the Kähler-dual pullback in each slot. -/
theorem etalePolyvectorsBaseChange_tmul_wedge [Algebra.Smooth R A]
    (n : ℕ) (b : B) (v : Fin n → Module.Dual A Ω[A⁄R]) :
    etalePolyvectorsBaseChange R A B n (b ⊗ₜ[A] exteriorPower.ιMulti A n v) =
      b • exteriorPower.ιMulti B n (fun i => etaleKaehlerDualPullback R A B (v i)) := by
  rw [etalePolyvectorsBaseChange, LinearEquiv.trans_apply, exteriorBaseChange_tmul_ιMulti, map_smul]
  apply congrArg (b • ·)
  change exteriorPower.map n (kaehlerDualBaseChange R A B).toLinearMap
    (exteriorPower.ιMulti B n (fun i => (1 : B) ⊗ₜ[A] v i)) = _
  rw [exteriorPower.map_apply_ιMulti]
  apply congrArg (exteriorPower.ιMulti B n)
  funext i
  change kaehlerDualBaseChange R A B ((1 : B) ⊗ₜ[A] v i) = _
  rw [kaehlerDualBaseChange_tmul, one_smul]

private def etaleCohomologyPullbackAdd (n : ℕ) :
    relativeCohomology R A (ModuleCat.of A A) n →+ relativeCohomology R B (ModuleCat.of B B) n where
  toFun := etaleCohomologyPullback R A B
  map_zero' := by rw [etaleCohomologyPullback, cutExt, Ext.mapExactFunctor_zero, Ext.comp_zero, Ext.zero_comp]
  map_add' := fun x y => by
    simp only [etaleCohomologyPullback, cutExt, Ext.mapExactFunctor_add, Ext.comp_add, Ext.add_comp]

set_option backward.isDefEq.respectTransparency false in
omit [Algebra.Etale A B] in
private theorem diagScalar_apply (a : A) (x : diagonal R A) :
    (show A from (a • 𝟙 (diagonal R A)) x) = a * (show A from x) := by
  change (show A from ((a • 𝟙 (diagonal R A)).hom) x) = _
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [Algebra.Etale A B] in
private theorem extendedDiagonalProjection_scalar (a : A) :
    (etaleEnvelopeExtension R A B).map (a • 𝟙 (diagonal R A)) ≫ extendedDiagonalProjection R A B =
      extendedDiagonalProjection R A B ≫ ((algebraMap A B a) • 𝟙 (diagonal R B)) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change extendedDiagonalProjection R A B ((1 : Envelope R B) ⊗ₜ[Envelope R A, (etaleEnvelopeMap R A B)]
      ((a • 𝟙 (diagonal R A)) x)) =
    ((algebraMap A B a) • 𝟙 (diagonal R B)) (extendedDiagonalProjection R A B
      ((1 : Envelope R B) ⊗ₜ[Envelope R A, (etaleEnvelopeMap R A B)] x))
  rw [extendedDiagonalProjection_one, extendedDiagonalProjection_one]
  have ha := diagScalar_apply R A a x
  have hb := diagScalar_apply R B (algebraMap A B a) (show diagonal R B from algebraMap A B (show A from x))
  exact (congrArg (algebraMap A B) ha).trans ((map_mul _ _ _).trans hb.symm)

private theorem etaleCohomologyPullback_scalar (a : A) :
    etaleCohomologyPullback R A B (Ext.mk₀ (a • 𝟙 (diagonal R A))) =
      Ext.mk₀ ((algebraMap A B a) • 𝟙 (diagonal R B)) := by
  rw [etaleCohomologyPullback, Ext.mapExactFunctor_mk₀, cutExt, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  apply congrArg Ext.mk₀
  calc
    _ = extendedDiagonalSection R A B ≫ ((etaleEnvelopeExtension R A B).map (a • 𝟙 (diagonal R A)) ≫ extendedDiagonalProjection R A B) :=
      Category.assoc _ _ _
    _ = extendedDiagonalSection R A B ≫ (extendedDiagonalProjection R A B ≫ ((algebraMap A B a) • 𝟙 (diagonal R B))) :=
      by
        apply congrArg (extendedDiagonalSection R A B ≫ ·)
        convert extendedDiagonalProjection_scalar R A B a using 1
        · apply congrArg (fun g : diagonal R A ⟶ diagonal R A => (etaleEnvelopeExtension R A B).map g ≫ extendedDiagonalProjection R A B)
          apply ModuleCat.hom_ext
          let : SMulCommClass (Envelope R A) A (diagonal R A) :=
            ⟨fun s a x => by
              change multiplication R A s * (a * (show A from x)) =
                a * (multiplication R A s * (show A from x))
              ac_rfl⟩
          simp only [ModuleCat.hom_smul]
          apply LinearMap.ext
          intro x
          simp only [LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply]
          change multiplication R A (algebraMap A (Envelope R A) a) * (show A from x) =
            a * (show A from x)
          rw [multiplication_algebraMap]
        · apply congrArg (fun g : diagonal R B ⟶ diagonal R B => extendedDiagonalProjection R A B ≫ g)
          apply ModuleCat.hom_ext
          let : SMulCommClass (Envelope R B) B (diagonal R B) :=
            ⟨fun s b x => by
              change multiplication R B s * (b * (show B from x)) =
                b * (multiplication R B s * (show B from x))
              ac_rfl⟩
          simp only [ModuleCat.hom_smul]
          apply LinearMap.ext
          intro x
          simp only [LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply]
          change multiplication R B (algebraMap B (Envelope R B) (algebraMap A B a)) * (show B from x) =
            algebraMap A B a * (show B from x)
          rw [multiplication_algebraMap]
    _ = _ := by rw [← Category.assoc, extendedDiagonalSection_extendedDiagonalProjection, Category.id_comp]

local instance restrictedExtModule (n : ℕ) :
    Module A (relativeCohomology R B (ModuleCat.of B B) n) :=
  Module.compHom _ (algebraMap A B)

local instance restrictedExtTower (n : ℕ) :
    IsScalarTower A B (relativeCohomology R B (ModuleCat.of B B) n) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

private def etaleCohomologyPullbackLinear (n : ℕ) :
    relativeCohomology R A (ModuleCat.of A A) n →ₗ[A] relativeCohomology R B (ModuleCat.of B B) n where
  __ := etaleCohomologyPullbackAdd R A B n
  map_smul' a x := by
    change etaleCohomologyPullback R A B (a • x) = (algebraMap A B a) • etaleCohomologyPullback R A B x
    rw [Ext.smul_eq_comp_mk₀, Ext.smul_eq_comp_mk₀ (etaleCohomologyPullback R A B x),
      ← etaleCohomologyPullback_mul_degree R A B, etaleCohomologyPullback_scalar]

private theorem etaleCohomologyPullback_monomial (n : ℕ) (v : Fin n → Module.Dual A Ω[A⁄R]) :
    etaleCohomologyPullback R A B (intrinsicYonedaMonomial R A n v) =
      intrinsicYonedaMonomial R B n (fun i => etaleKaehlerDualPullback R A B (v i)) := by
  induction n with
  | zero => exact etaleCohomologyPullback_unit R A B
  | succ n ih =>
    rw [intrinsicYonedaMonomial, intrinsicYonedaMonomial, ← etaleCohomologyPullback_mul_degree R A B]
    have hn : etaleCohomologyPullback R A B (-(conormalExtOne R A (ModuleCat.of A A) (v 0))) =
        -etaleCohomologyPullback R A B (conormalExtOne R A (ModuleCat.of A A) (v 0)) :=
      map_neg (etaleCohomologyPullbackAdd R A B 1) (conormalExtOne R A (ModuleCat.of A A) (v 0))
    rw [hn, etaleCohomologyPullback_conormal, ih]

/-- Scalar extension of native diagonal self-Ext pullback. -/
@[no_expose] def etaleHHBaseChange (n : ℕ) :
    B ⊗[A] relativeCohomology R A (ModuleCat.of A A) n →ₗ[B]
    relativeCohomology R B (ModuleCat.of B B) n :=
  (etaleCohomologyPullbackLinear R A B n).liftBaseChange B

/-- The base-change map is the scalar multiple of native pullback on pure tensors. -/
@[simp] theorem etaleHHBaseChange_tmul (n : ℕ) (b : B)
    (x : relativeCohomology R A (ModuleCat.of A A) n) :
    etaleHHBaseChange R A B n (b ⊗ₜ[A] x) = b • etaleCohomologyPullback R A B x :=
  LinearMap.liftBaseChange_tmul B (etaleCohomologyPullbackLinear R A B n) b x

section SmoothEtale

variable [Algebra.Smooth R A] [Algebra.Smooth R B]

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back an intrinsic HKR class agrees with the exterior pullback on a unit tensor. -/
theorem etaleCohomologyPullback_exterior (n : ℕ) (z : ⋀[A]^n (Module.Dual A Ω[A⁄R])) :
    etaleCohomologyPullback R A B (intrinsicSmoothAffineHKRClass R A n z) =
      intrinsicSmoothAffineHKRClass R B n
        (etalePolyvectorsBaseChange R A B n ((1 : B) ⊗ₜ[A] z)) := by
  let g := (etaleCohomologyPullbackLinear R A B n).comp (intrinsicSmoothAffineHKRClass R A n).toLinearMap
  let h := (((intrinsicSmoothAffineHKRClass R B n).toLinearMap.comp
    (etalePolyvectorsBaseChange R A B n).toLinearMap).restrictScalars A).comp
    (TensorProduct.mk A B (⋀[A]^n (Module.Dual A Ω[A⁄R])) (1 : B))
  have hg : g = h := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change etaleCohomologyPullback R A B (intrinsicSmoothAffineHKRClass R A n (exteriorPower.ιMulti A n v)) =
      intrinsicSmoothAffineHKRClass R B n
        (etalePolyvectorsBaseChange R A B n ((1 : B) ⊗ₜ[A] exteriorPower.ιMulti A n v))
    rw [intrinsicSmoothAffineHKRClass_on_wedge, etalePolyvectorsBaseChange_tmul_wedge, one_smul,
      intrinsicSmoothAffineHKRClass_on_wedge, etaleCohomologyPullback_monomial]
  exact LinearMap.congr_fun hg z

set_option backward.isDefEq.respectTransparency false in
/-- The native cohomological pullback agrees with the true exterior pullback
under the intrinsic smooth affine HKR isomorphisms. -/
theorem etaleHHBaseChange_exterior (n : ℕ) :
    (etaleHHBaseChange R A B n).comp
        (AlgebraTensorModule.lTensor B B (intrinsicSmoothAffineHKRClass R A n).toLinearMap) =
      (intrinsicSmoothAffineHKRClass R B n).toLinearMap.comp
        (etalePolyvectorsBaseChange R A B n).toLinearMap := by
  apply LinearMap.restrictScalars_injective A
  apply TensorProduct.ext'
  intro b z
  change etaleHHBaseChange R A B n (b ⊗ₜ[A] intrinsicSmoothAffineHKRClass R A n z) =
    intrinsicSmoothAffineHKRClass R B n (etalePolyvectorsBaseChange R A B n (b ⊗ₜ[A] z))
  rw [etaleHHBaseChange_tmul]
  rw [etaleCohomologyPullback_exterior, show b ⊗ₜ[A] z = b • ((1 : B) ⊗ₜ[A] z) by simp [TensorProduct.smul_tmul'],
    map_smul, map_smul]

private theorem etaleHHBaseChange_bijective (n : ℕ) :
    Function.Bijective (etaleHHBaseChange R A B n) := by
  let e := LinearEquiv.baseChange A B _ _ (intrinsicSmoothAffineHKRClass R A n)
  have h : (etaleHHBaseChange R A B n).comp e.toLinearMap =
      ((etalePolyvectorsBaseChange R A B n).trans (intrinsicSmoothAffineHKRClass R B n)).toLinearMap :=
    etaleHHBaseChange_exterior R A B n
  have H : Function.Bijective (fun z => etaleHHBaseChange R A B n (e z)) := by
    change Function.Bijective (⇑((etaleHHBaseChange R A B n).comp e.toLinearMap))
    rw [h]
    exact LinearEquiv.bijective _
  exact (Function.Bijective.of_comp_iff (etaleHHBaseChange R A B n) e.bijective).mp H

/-- Étale base change of ordinary smooth affine Hochschild cohomology. -/
@[no_expose] def etaleHochschildCohomologyIso (n : ℕ) :
    B ⊗[A] relativeCohomology R A (ModuleCat.of A A) n ≃ₗ[B]
      relativeCohomology R B (ModuleCat.of B B) n :=
  LinearEquiv.ofBijective (etaleHHBaseChange R A B n) (etaleHHBaseChange_bijective R A B n)

/-- The cohomological isomorphism is the scalar extension of the native pullback. -/
@[simp] theorem etaleHochschildCohomologyIso_toLinearMap (n : ℕ) :
    (etaleHochschildCohomologyIso R A B n).toLinearMap = etaleHHBaseChange R A B n := by
  apply LinearMap.ext
  intro x
  change etaleHochschildCohomologyIso R A B n x = _
  rw [etaleHochschildCohomologyIso, LinearEquiv.ofBijective_apply]

end SmoothEtale

set_option backward.isDefEq.respectTransparency false in
/-- On wedges of Kähler forms, base change applies the differential map in every slot. -/
theorem etaleFormsBaseChange_tmul_wedge (n : ℕ) (b : B) (v : Fin n → Ω[A⁄R]) :
    etaleFormsBaseChange R A B n (b ⊗ₜ[A] exteriorPower.ιMulti A n v) =
      b • exteriorPower.ιMulti B n (fun i => KaehlerDifferential.map R R A B (v i)) := by
  rw [etaleFormsBaseChange, LinearEquiv.trans_apply, exteriorBaseChange_tmul_ιMulti, map_smul]
  apply congrArg (b • ·)
  change exteriorPower.map n (kaehlerBC R A B).equiv.toLinearMap
    (exteriorPower.ιMulti B n (fun i => (1 : B) ⊗ₜ[A] v i)) = _
  rw [exteriorPower.map_apply_ιMulti]
  apply congrArg (exteriorPower.ιMulti B n)
  funext i
  change (kaehlerBC R A B).equiv ((1 : B) ⊗ₜ[A] v i) = _
  rw [IsBaseChange.equiv_tmul, one_smul]

end ActualEtaleProjector

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.EtaleHKR
