module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleSite
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Category.Ring.Limits
/-!
# The ring-valued small étale structure sheaf

Stacks Project, Section 35.8. The actual structure presheaf assigns
the ring of global sections of each étale scheme. Its underlying
presheaf is represented on the big site by the affine line over
the integers. Subcanonicity and continuity give the actual small
étale sheaf of commutative rings, including the large site universe.
-/
@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry Polynomial
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
abbrev affineLineRing : CommRingCat.{u} := CommRingCat.of ((ULift.{u} ℤ)[X])

def affineLineHomEquiv (S : Type u) [CommRing S] : (affineLineRing.{u} ⟶ CommRingCat.of S) ≃ S where
  toFun φ := φ Polynomial.X
  invFun z := CommRingCat.ofHom (Polynomial.eval₂RingHom
    ((Int.castRingHom S).comp (ULift.ringEquiv (R := ℤ)).toRingHom) z)
  left_inv φ := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · ext z
      obtain ⟨z⟩ := z
      change Polynomial.eval₂ _ _ (Polynomial.C (ULift.up z)) = φ (Polynomial.C (ULift.up z))
      rw [Polynomial.eval₂_C]
      have hcast : (Polynomial.C (ULift.up z) : (ULift.{u} ℤ)[X]) = (z : _) := by
        rw [← map_intCast (Polynomial.C : ULift.{u} ℤ →+* _) z]
        rfl
      rw [hcast,map_intCast]
      rfl
    · exact Polynomial.eval₂_X _ _
  right_inv z := Polynomial.eval₂_X _ _

theorem affineLineHom_natural {S T : Type u} [CommRing S] [CommRing T]
    (g : CommRingCat.of S ⟶ CommRingCat.of T) (z : S) :
    (affineLineHomEquiv S).symm z ≫ g = (affineLineHomEquiv T).symm (g z) := by
  apply (affineLineHomEquiv T).injective
  rw [Equiv.apply_symm_apply]
  change g (Polynomial.eval₂ _ z Polynomial.X) = g z
  rw [Polynomial.eval₂_X]

abbrev ringTypePresheaf : Scheme.{u}ᵒᵖ ⥤ Type u :=
  Scheme.Γ ⋙ forget CommRingCat.{u}

def ringTypePresheafIsoYoneda : ringTypePresheaf.{u} ≅ yoneda.obj (Spec affineLineRing.{u}) :=
  NatIso.ofComponents (fun U => Equiv.toIso <|
    (affineLineHomEquiv Γ(U.unop,⊤)).symm.trans
      ((opEquiv (Scheme.Γ.rightOp.obj U.unop) (op affineLineRing.{u})).symm.trans
        (_root_.AlgebraicGeometry.ΓSpec.adjunction.homEquiv U.unop (op affineLineRing.{u})))) (by
    intro U V f
    ext z
    change _root_.AlgebraicGeometry.ΓSpec.adjunction.homEquiv V.unop (op affineLineRing.{u})
        (((affineLineHomEquiv Γ(V.unop,⊤)).symm (f.unop.appTop z)).op) =
      f.unop ≫ _root_.AlgebraicGeometry.ΓSpec.adjunction.homEquiv U.unop (op affineLineRing.{u})
        (((affineLineHomEquiv Γ(U.unop,⊤)).symm z).op)
    rw [← affineLineHom_natural f.unop.appTop z]
    exact (_root_.AlgebraicGeometry.ΓSpec.adjunction.homEquiv_naturality_left f.unop
      (((affineLineHomEquiv Γ(U.unop,⊤)).symm z).op)))

theorem ringTypePresheaf_isSheaf : Presieve.IsSheaf Scheme.etaleTopology.{u} ringTypePresheaf.{u} := by
  rw [← isSheaf_iff_isSheaf_of_type]
  rw [Presheaf.isSheaf_of_iso_iff ringTypePresheafIsoYoneda]
  rw [isSheaf_iff_isSheaf_of_type]
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

/-- A limit cone of commutative rings is detected on underlying types, including large shape universes. -/
private def ringLimitOfUnderlying {J : Type*} [Category J] {F : J ⥤ CommRingCat.{u}} (c : Cone F)
    (hc : IsLimit ((forget CommRingCat.{u}).mapCone c)) : IsLimit c := by
  have hext {x y : c.pt} (h : ∀ j, c.π.app j x = c.π.app j y) : x = y := by
    let f : PUnit.{u+1} ⟶ c.pt := TypeCat.ofHom (fun _ => x)
    let g : PUnit.{u+1} ⟶ c.pt := TypeCat.ofHom (fun _ => y)
    have hfg : f = g := hc.hom_ext (fun j => ConcreteCategory.hom_ext _ _ (fun _ => h j))
    exact congrArg (fun k : PUnit.{u+1} ⟶ c.pt => k PUnit.unit) hfg
  let L (d : Cone F) : d.pt → c.pt := hc.lift ((forget CommRingCat.{u}).mapCone d)
  have hfac (d : Cone F) (j : J) (z : d.pt) :
      c.π.app j (L d z) = d.π.app j z :=
    congrArg (fun m : (d.pt : Type u) ⟶ (F.obj j : Type u) => m z)
      (hc.fac ((forget CommRingCat.{u}).mapCone d) j)
  let lift (d : Cone F) : d.pt →+* c.pt :=
    { toFun := L d
      map_zero' := by
        apply hext
        intro j
        rw [hfac,map_zero,map_zero]
      map_one' := by
        apply hext
        intro j
        rw [hfac,map_one,map_one]
      map_add' := by
        intro x y
        apply hext
        intro j
        change c.π.app j (L d (x+y)) =
          c.π.app j (L d x + L d y)
        simp only [hfac,map_add]
      map_mul' := by
        intro x y
        apply hext
        intro j
        change c.π.app j (L d (x*y)) =
          c.π.app j (L d x * L d y)
        simp only [hfac,map_mul] }
  refine { lift := fun d => CommRingCat.ofHom (lift d)
           fac := ?_
           uniq := ?_ }
  · intro d j
    apply CommRingCat.hom_ext
    ext x
    exact hfac d j x
  · intro d m hm
    apply CommRingCat.hom_ext
    ext x
    apply hext
    intro j
    have h := congrArg (fun f : d.pt ⟶ F.obj j => f x) (hm j)
    exact h.trans (hfac d j x).symm

variable (X : Scheme.{u})
abbrev structurePresheaf : X.Etaleᵒᵖ ⥤ CommRingCat.{u} :=
  (Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ

/-- The actual ring-valued small étale structure sheaf. -/
def structureSheaf : Sheaf X.smallEtaleTopology CommRingCat.{u} where
  obj := structurePresheaf X
  property := by
    have : (Scheme.Etale.forget X ⋙ Over.forget X).IsContinuous
        X.smallEtaleTopology Scheme.etaleTopology.{u} :=
      Functor.isContinuous_comp _ _ _ (X.overGrothendieckTopology @Etale) _
    have h : Presheaf.IsSheaf X.smallEtaleTopology (structurePresheaf X ⋙ forget CommRingCat.{u}) :=
      (isSheaf_iff_isSheaf_of_type X.smallEtaleTopology _).mpr
        ((Scheme.Etale.forget X ⋙ Over.forget X).op_comp_isSheaf_of_isSheaf_type
          X.smallEtaleTopology ringTypePresheaf_isSheaf)
    rw [Presheaf.isSheaf_iff_isLimit] at h ⊢
    exact fun V S hS => (h S hS).map (fun hc => ringLimitOfUnderlying _ hc)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
