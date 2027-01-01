module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricMuComparison
public import TruthMines.Core.NumberTheory.PadicHodge.KummerTransition
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AdicIntegralComparison

/-!
# The actual finite roots-of-unity tower on the pro-étale site

The transition maps are powers on the roots in the actual multiplicative
group. Over a separably closed field the canonical finite constant
comparisons respect all transitions of this tower.
-/

@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
open TruthMines.Core.NumberTheory.PadicHodge

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{u})

lemma gmProEtalePower_comp (m d : ℕ) :
    gmProEtalePower X d ≫ gmProEtalePower X m = gmProEtalePower X (m*d) := by
  simp [gmProEtalePower, mul_smul]

/-- The power transition between actual pro-étale roots-of-unity kernels. -/
def muProEtaleTransition (q m d : ℕ) (h : q = m*d) :
    muProEtaleSheaf X q ⟶ muProEtaleSheaf X m :=
  kernel.lift _ (muProEtaleInclusion X q ≫ gmProEtalePower X d) (by
    rw [Category.assoc, gmProEtalePower_comp, ← h]
    exact kernel.condition _)

@[simp] lemma muProEtaleTransition_inclusion (q m d : ℕ) (h : q = m*d) :
    muProEtaleTransition X q m d h ≫ muProEtaleInclusion X m =
      muProEtaleInclusion X q ≫ gmProEtalePower X d :=
  kernel.lift_ι _ _ _

theorem muProEtaleTransition_root (q m d : ℕ) (h : q = m*d) (U : X.ProEtᵒᵖ)
    (a : (muProEtaleSheaf X q).obj.obj U) :
    (muProEtaleRoot X m U ((muProEtaleTransition X q m d h).hom.app U a) :
      Γ(U.unop.left, ⊤)ˣ) = (muProEtaleRoot X q U a : Γ(U.unop.left, ⊤)ˣ) ^ d := by
  have e := congrArg (fun g : muProEtaleSheaf X q ⟶ gmProEtaleSheaf X =>
    g.hom.app U a) (muProEtaleTransition_inclusion X q m d h)
  change (muProEtaleInclusion X m).hom.app U
      ((muProEtaleTransition X q m d h).hom.app U a) =
    (gmProEtalePower X d).hom.app U ((muProEtaleInclusion X q).hom.app U a) at e
  rw [gmProEtalePower_app] at e
  exact congrArg (fun z : ULift.{u+1} (Additive (Γ(U.unop.left, ⊤)ˣ)) =>
    Additive.toMul z.down) e

lemma muProEtaleTransition_comp {q m k d e : ℕ}
    (h₁ : q = m*d) (h₂ : m = k*e) (h₃ : q = k*(e*d)) :
    muProEtaleTransition X q m d h₁ ≫ muProEtaleTransition X m k e h₂ =
      muProEtaleTransition X q k (e*d) h₃ := by
  apply (cancel_mono (muProEtaleInclusion X k)).mp
  rw [Category.assoc, muProEtaleTransition_inclusion, ← Category.assoc,
    muProEtaleTransition_inclusion, Category.assoc, gmProEtalePower_comp,
    muProEtaleTransition_inclusion]

lemma muProEtaleTransition_one (n : ℕ) :
    muProEtaleTransition X n n 1 (Nat.mul_one n).symm = 𝟙 _ := by
  apply (cancel_mono (muProEtaleInclusion X n)).mp
  rw [muProEtaleTransition_inclusion, Category.id_comp]
  simp [gmProEtalePower]

variable (l : ℕ)

/-- The true inverse system of the l-power roots-of-unity sheaves. -/
def finiteMuDiagram : ℕᵒᵖ ⥤ proAb X where
  obj n := muProEtaleSheaf X (l ^ n.unop)
  map {m n} f := muProEtaleTransition X (l ^ m.unop) (l ^ n.unop)
    (l ^ (m.unop-n.unop)) (by
      rw [← pow_add, Nat.add_sub_of_le (leOfHom f.unop)])
  map_id n := by
    simp [muProEtaleTransition_one]
  map_comp {i j k} f g := by
    have hij := leOfHom f.unop
    have hjk := leOfHom g.unop
    apply (cancel_mono (muProEtaleInclusion X (l ^ k.unop))).mp
    rw [muProEtaleTransition_inclusion, Category.assoc, muProEtaleTransition_inclusion,
      ← Category.assoc, muProEtaleTransition_inclusion, Category.assoc, gmProEtalePower_comp,
      ← pow_add]
    have ee : i.unop-k.unop = (j.unop-k.unop)+(i.unop-j.unop) := by omega
    rw [ee]

section BaseField

variable {K : Type} [Field K] {Y : Scheme.{0}}

/-- Reindex the existing native field power transition by an equality of
the root orders. -/
def rootsPowerOfEq (q m d : ℕ) (h : q = m*d) : rootsOfUnity q K →* rootsOfUnity m K := by
  subst q
  exact rootsPower m d

@[simp] lemma rootsPowerOfEq_val (q m d : ℕ) (h : q = m*d) (a : rootsOfUnity q K) :
    (rootsPowerOfEq q m d h a : Kˣ) = (a : Kˣ)^d := by
  subst q
  rfl

/-- The value morphism for the actual additive constant root groups. -/
def rootConstantValuePower (q m d : ℕ) (h : q = m*d) :
    AddCommGrpCat.of (ULift.{1} (Additive (rootsOfUnity q K))) ⟶
      AddCommGrpCat.of (ULift.{1} (Additive (rootsOfUnity m K))) :=
  AddCommGrpCat.ofHom
    { toFun := fun a => ULift.up (Additive.ofMul (rootsPowerOfEq q m d h (Additive.toMul a.down)))
      map_zero' := by
        apply ULift.ext
        exact map_zero (rootsPowerOfEq (K := K) q m d h).toAdditive
      map_add' a b := by
        apply ULift.ext
        exact map_add (rootsPowerOfEq (K := K) q m d h).toAdditive a.down b.down }

/-- Constant-sheaf transition induced by the actual field power map. -/
def geometricRootConstantTransition (q m d : ℕ) (h : q = m*d) :
    geometricRootConstantSheaf K Y q ⟶ geometricRootConstantSheaf K Y m :=
  (constantSheaf (Scheme.ProEt.topology Y) Ab.{1}).map (rootConstantValuePower q m d h)

variable (f : Y ⟶ Spec (CommRingCat.of K))

lemma geometricRootToGm_power (q m d : ℕ) (h : q = m*d) :
    geometricRootConstantTransition (K := K) (Y := Y) q m d h ≫ geometricRootToGm f m =
      geometricRootToGm f q ≫ gmProEtalePower Y d := by
  let J := Scheme.ProEt.topology Y
  let g : geometricRootConstantPres K Y q ⟶ geometricRootConstantPres K Y m :=
    (Functor.const Y.ProEtᵒᵖ).map (rootConstantValuePower (K := K) q m d h)
  apply Sheaf.hom_ext
  apply sheafify_hom_ext J _ _ (gmProEtaleSheaf Y).property
  change toSheafify J (geometricRootConstantPres K Y q) ≫
      sheafifyMap J g ≫ (geometricRootToGm f m).hom =
    toSheafify J (geometricRootConstantPres K Y q) ≫
      (geometricRootToGm f q).hom ≫ (gmProEtalePower Y d).hom
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc,
    geometricRootToGm_unit, ← Category.assoc, geometricRootToGm_unit]
  ext U a
  change (geometricRootToGmRaw f m).app U ((g.app U) a) =
    (gmProEtalePower Y d).hom.app U ((geometricRootToGmRaw f q).app U a)
  rw [gmProEtalePower_app]
  apply ULift.ext
  apply Additive.toMul.injective
  change Units.map (fieldSectionMap (U.unop.hom ≫ f)).toMonoidHom
      (rootsPowerOfEq q m d h (Additive.toMul a.down) : Kˣ) =
    (Units.map (fieldSectionMap (U.unop.hom ≫ f)).toMonoidHom
      ((Additive.toMul a.down : rootsOfUnity q K) : Kˣ)) ^ d
  rw [rootsPowerOfEq_val, map_pow]

/-- The canonical comparison with actual roots-of-unity sheaves commutes
with every true power transition. -/
theorem geometricRootToMu_transition (q m d : ℕ) (h : q = m*d) :
    geometricRootConstantTransition (K := K) (Y := Y) q m d h ≫ geometricRootToMu f m =
      geometricRootToMu f q ≫ muProEtaleTransition Y q m d h := by
  apply (cancel_mono (muProEtaleInclusion Y m)).mp
  rw [Category.assoc, Category.assoc, muProEtaleTransition_inclusion, ← Category.assoc]
  change geometricRootConstantTransition (K := K) (Y := Y) q m d h ≫
      (geometricRootToMu f m ≫ muProEtaleInclusion Y m) =
    (geometricRootToMu f q ≫ muProEtaleInclusion Y q) ≫ gmProEtalePower Y d
  rw [geometricRootToMu, geometricRootToMu, muProEtaleInclusion, muProEtaleInclusion,
    kernel.lift_ι, kernel.lift_ι]
  exact geometricRootToGm_power f q m d h

section SepClosed

variable [IsSepClosed K] (l : ℕ) [Fact l.Prime] [NeZero (l : K)]

abbrev finiteGeometricMuIso (n : ℕᵒᵖ) :
    geometricRootConstantSheaf K Y (l ^ n.unop) ≅ (finiteMuDiagram Y l).obj n :=
  geometricRootSepClosedIso f (l ^ n.unop) (by
    exact_mod_cast (pow_ne_zero n.unop (NeZero.ne (l : K))))

/-- The finite constant root tower, canonically transported from the
actual geometric roots-of-unity tower. -/
def finiteGeometricRootConstantDiagram : ℕᵒᵖ ⥤ proAb Y :=
  (finiteMuDiagram Y l).copyObj (fun n => geometricRootConstantSheaf K Y (l ^ n.unop))
    (fun n => (finiteGeometricMuIso f l n).symm)

def finiteGeometricMuDiagramIso :
    finiteGeometricRootConstantDiagram f l ≅ finiteMuDiagram Y l :=
  ((finiteMuDiagram Y l).isoCopyObj _ (fun n => (finiteGeometricMuIso f l n).symm)).symm

/-- Its arrows are exactly the constant sheaf maps induced by actual field
power transitions, not arbitrary transported morphisms. -/
theorem finiteGeometricRootConstantDiagram_map {m n : ℕᵒᵖ} (g : m ⟶ n) :
    (finiteGeometricRootConstantDiagram f l).map g =
      geometricRootConstantTransition (K := K) (Y := Y) (l ^ m.unop) (l ^ n.unop)
        (l ^ (m.unop-n.unop)) (by rw [← pow_add, Nat.add_sub_of_le (leOfHom g.unop)]) := by
  apply (cancel_mono (finiteGeometricMuIso f l n).hom).mp
  change (finiteGeometricMuIso f l m).hom ≫ (finiteMuDiagram Y l).map g ≫
      (finiteGeometricMuIso f l n).inv ≫ (finiteGeometricMuIso f l n).hom = _
  rw [Iso.inv_hom_id, Category.comp_id]
  change _ ≫ muProEtaleTransition Y (l ^ m.unop) (l ^ n.unop) (l ^ (m.unop-n.unop))
    (by rw [← pow_add, Nat.add_sub_of_le (leOfHom g.unop)]) = _
  rw [geometricRootSepClosedIso_hom, geometricRootSepClosedIso_hom]
  exact (geometricRootToMu_transition f _ _ _ _).symm

end SepClosed
end BaseField

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
